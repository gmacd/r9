use super::sched::start_context;
use super::*;
use crate::arch::{
    Forked, aspace_fork_pages, aspace_kernel, aspace_make, aspace_switch, fork_state,
    fork_state_free, kstack_alloc,
};
use crate::devroot;
use crate::segment::Segment;

/// Make a kernel process running `entry(arg)`: a free slot, a kernel stack
/// and a context that starts [`proc_start`](super::sched::proc_start) on the stack.  The process is
/// ready to run as soon as this returns.  Panics when the table or the
/// kernel stacks are exhausted.
pub fn kproc(name: &str, entry: fn(usize), arg: usize) -> Pid {
    TABLE.with(|table| {
        let idx = table.free_slot().expect("kproc: out of processes");
        let stack = kstack_alloc().expect("kproc: out of kernel stacks");
        let pid = table.next_pid;
        table.next_pid += 1;
        let owner = table.owner;

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        proc.start_times();
        let bytes = name.as_bytes();
        let len = bytes.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&bytes[..len]);
        proc.args = Args::new();
        proc.program = ProgramFile::new();
        proc.parent = up().unwrap_or(0);
        proc.entry = Some((entry, arg));
        proc.user_entry = None;
        proc.user_state = None;
        proc.dying = false;
        proc.notes = None;
        proc.note_group = 0;
        (proc.user, proc.is_closed) = (owner, false);
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.wait = Wait::Uninterrupted;
        proc.sleep_point = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.space = None;
        proc.fdg = None;
        proc.cwd = None;
        proc.ns = None;
        proc.env = None;
        proc.errstr = ErrStr::new();
        start_context(idx, stack);

        table.make_ready(idx);
        pid
    })
}

/// Make a user process that runs `loaded` with the file-descriptor group `fdg`, whose
/// first run enters the machine's user mode through [`crate::arch::enter_user_args`].  No
/// exec gave it its arguments, so it has none to show.  The group is set before the
/// process is queued, so it holds its descriptors when it first runs; a process made
/// without one holds none.  The process starts at `/` as its current directory and
/// with a fresh boot name space, an empty environment and a note group of its
/// own.  It belongs to the host's owner.  The process is ready to run as soon as this returns.
///
/// Only a kernel process calls this.  This CPU has the space of `loaded` loaded from filling
/// it, and unloads it before the process is queued, since that may run and end on another CPU,
/// which then frees the space.
/// Panics when the table, the kernel stacks or the heap are exhausted, so no
/// system call makes a process this way.
pub fn uproc_loaded(name: &str, loaded: Loaded, fdg: Option<Arc<FdGroup>>) -> Pid {
    let cwd = devroot::root().expect("uproc: out of memory");
    let ns = crate::namespace::boot().expect("uproc: out of memory");
    let env = EnvGroup::new().expect("uproc: out of memory");
    let notes = note::Notes::new().expect("uproc: out of memory");
    TABLE.with(|table| {
        let idx = table.free_slot().expect("uproc: out of processes");
        let stack = kstack_alloc().expect("uproc: out of kernel stacks");
        let pid = table.next_pid;
        table.next_pid += 1;
        let (note_group, user) = (table.new_note_group(), table.owner);

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        proc.start_times();
        let bytes = name.as_bytes();
        let len = bytes.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&bytes[..len]);
        proc.args = Args::new();
        proc.program = ProgramFile::new();
        proc.parent = up().unwrap_or(0);
        proc.entry = None;
        proc.user_entry = Some(UserEntry {
            entry: loaded.entry,
            sp: loaded.sp,
            argc: loaded.argc,
            argv: loaded.argv,
            thread: 0,
        });
        proc.user_state = None;
        proc.dying = false;
        proc.notes = Some(notes);
        proc.note_group = note_group;
        (proc.user, proc.is_closed) = (user, false);
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.wait = Wait::Uninterrupted;
        proc.sleep_point = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.space = Some(loaded.space);
        proc.file = loaded.file;
        proc.fdg = fdg;
        proc.cwd = Some(cwd);
        proc.ns = Some(ns);
        proc.env = Some(env);
        proc.errstr = ErrStr::new();
        start_context(idx, stack);

        aspace_kernel();
        table.make_ready(idx);
        pid
    })
}

/// The error strings of a fork that is short of something.
pub(super) const ERR_NOCOPY: &str = "rfork: cannot copy the address space";
pub(super) const ERR_NOSTATE: &str = "rfork: cannot make the child's saved state";
pub(super) const ERR_NOPROCS: &str = "rfork: out of processes";
pub(super) const ERR_NOSTACKS: &str = "rfork: out of kernel stacks";

/// The groups a process has or is given: its descriptors, its name space and its
/// environment.  They drop in this order, as [`close_files`](super::exit::close_files)
/// says of a process that ends.
struct Groups {
    fdg: Option<Arc<FdGroup>>,
    ns: Option<Arc<crate::namespace::Nspace>>,
    env: Option<Arc<EnvGroup>>,
}

impl Groups {
    /// The groups `flags` asks for, made from the running process's: a copy of each
    /// one named by [`RFFDG`], [`RFNAMEG`] and [`RFENVG`], a clean one for
    /// [`RFCFDG`], [`RFCNAMEG`] and [`RFCENVG`], which is empty but for the boot name
    /// space, and the running process's own for the rest.  The copies share the Chans.
    fn new(flags: u64) -> crate::Result<Groups> {
        let fdg = if flags & RFCFDG != 0 {
            Some(FdGroup::shared()?)
        } else {
            match current_fds() {
                Some(group) if flags & RFFDG != 0 => Some(FdGroup::copy(&group)?),
                None if flags & RFFDG != 0 => Some(FdGroup::shared()?),
                group => group,
            }
        };
        let ns = if flags & RFCNAMEG != 0 {
            crate::namespace::boot()?
        } else if flags & RFNAMEG != 0 {
            current_ns().copy()?
        } else {
            current_ns()
        };
        let env = if flags & RFCENVG != 0 {
            EnvGroup::new()?
        } else if flags & RFENVG != 0 {
            current_env().copy()?
        } else {
            current_env()
        };
        Ok(Groups { fdg, ns: Some(ns), env: Some(env) })
    }

    /// Exchange these groups for those of `proc`.
    fn swap(&mut self, proc: &mut Proc) {
        core::mem::swap(&mut self.fdg, &mut proc.fdg);
        core::mem::swap(&mut self.ns, &mut proc.ns);
        core::mem::swap(&mut self.env, &mut proc.env);
    }
}

/// Give the running process the groups `flags`, which has not [`RFPROC`], asks for in
/// place of its own, as [`Groups::new`] says, and with [`RFNOTEG`] a new note group.  The
/// other processes in the old groups stay there.  The new ones are made first, so a
/// failure changes nothing; they go in together in one hold of the table lock, and
/// what the process had drops after it, since that may close files and sleep.
/// The current directory keeps its name, so after [`RFCNAMEG`] a relative path is looked
/// up from that name in the clean name space.  Panics when no process runs.
pub fn regroup(flags: u64) -> crate::Result<()> {
    let me = up().expect("regroup: no process runs");
    let mut groups = Groups::new(flags)?;
    with_table(|table| {
        let idx = table.slot_of(me).expect("regroup: process has no slot");
        if flags & RFNOTEG != 0 {
            table.procs[idx].note_group = table.new_note_group();
        }
        groups.swap(&mut table.procs[idx]);
    });
    Ok(())
}

/// Make a copy of `own`, the space of the running process, with its text and what is attached, at
/// the same addresses.  Each page is copied when one of the two first writes it.  On failure
/// nothing is left of it.  The machine takes a few pages at a time and interrupts come in between,
/// so a large program holds off nobody.  Nobody maps or unmaps anything in `own` meanwhile, but
/// they may again before a copy that failed is given back, which takes as long as it had taken.  Others
/// that have it may write: the child has all that was written before something the caller has seen.
fn copy_space(own: &Space) -> crate::Result<Arc<Space>> {
    let mut failed = None;
    let copied = own.change(|| {
        let (segments, text) =
            own.layout.with_leaf(|contents| (contents.segments, contents.text.clone()));
        let stacks = stacks::copy_list(own)?;
        let child = Space::new(aspace_make().ok_or(ERR_NOCOPY)?, segments, None)?;
        child.layout.with_leaf(|contents| contents.stacks = stacks);
        let copied = copy_pages(own.aspace(), child.aspace())
            .and_then(|()| match text {
                Some(text) if !text.map(child.aspace()) => Err(ERR_NOCOPY),
                text => {
                    child.layout.with_leaf(|contents| contents.text = text);
                    Ok(())
                }
            })
            .and_then(|()| attach::share(own, &child));
        if let Err(err) = copied {
            failed = Some(child);
            return Err(err);
        }
        aspace_switch(own.aspace());
        Ok(child)
    });
    if let Some(child) = failed {
        space::discard(child);
    }
    copied
}

/// How many steps of [`copy_pages`] the running process takes before it looks whether it is to end.
const STEPS: usize = 16;

/// Give the space `to` the pages of `from`, for both to have until one writes them.  A large copy
/// stops with [`ERR_INTERRUPTED`](crate::dev::ERR_INTERRUPTED) soon after a note or a kill, and what
/// is there by then has yet to be given back.
fn copy_pages(from: AddrSpace, to: AddrSpace) -> crate::Result<()> {
    let mut forked = Forked::To(0);
    let mut steps = 0;
    while let Forked::To(at) = forked {
        steps += 1;
        if steps % STEPS == 0 {
            check_interrupted()?;
        }
        forked = aspace_fork_pages(from, to, at);
    }
    if forked == Forked::Failed { Err(ERR_NOCOPY) } else { Ok(()) }
}

/// Make a child of the running process that is a copy of it: a copy of
/// its address space, whose pages are copied as they are written, the same segments,
/// and the caller's register state with the call's return value zeroed,
/// so the child returns from the call with 0 and the caller gets the
/// child's pid.  `frame` is the machine's opaque handle to the trap frame
/// of the call that made the fork, which the machine builds the child's
/// saved state from.  `flags` has passed the checks the system call
/// dispatch makes: [`RFPROC`] is set, [`RFNOWAIT`] makes the child
/// parentless so nobody collects it, and the child's groups are the ones
/// [`Groups::new`] gives, the caller's own where no flag says otherwise.
/// The groups are made before the hold of the table lock
/// that makes the child, and dropped after it when there is no child to take
/// them, since a drop may close Chans.  The child shares the caller's current
/// directory, like Plan 9's dot: a `chdir` in either process changes only its
/// own.  It shares the text the caller runs, with the file that came from, and the memory it
/// has attached, at the same addresses, and belongs to the same user.
/// It has the caller's name, arguments and program until it execs.  It has the
/// caller's note handler, stops after an exec if the caller would,
/// and at its first system call if the caller is traced, and is in its note group
/// unless [`RFNOTEG`] starts a new one.
/// A caller that was killed or got a note meanwhile fails with
/// [`ERR_INTERRUPTED`](crate::dev::ERR_INTERRUPTED): a note to its group would have
/// missed the child.  So a large program to which notes come more often than a copy of it takes
/// must fork in its handler, where none is due.
/// On failure everything made so far is
/// freed, the caller's own address space is loaded again, and the error
/// returned.  When something was short it is tried again [without](broken::with_room) the
/// processes that are kept after a fault.  Panics when called with no process running.
pub fn rfork(flags: u64, frame: usize) -> crate::Result<Pid> {
    broken::with_room(|| try_rfork(flags, frame))
}

/// Try [`rfork`] once.
#[inline(never)]
fn try_rfork(flags: u64, frame: usize) -> crate::Result<Pid> {
    let kin = Kin::new(flags)?;
    let mut space = Some(copy_space(&kin.own)?);
    let child = match fork_state(frame) {
        Some(state) => add_child(kin, flags, Start::Copy(state), &mut space)
            .inspect_err(|_| fork_state_free(state)),
        None => Err(ERR_NOSTATE),
    };
    if let Some(space) = space {
        space::discard(space);
    }
    child
}

/// How a process starts that joins the space of the running one.
#[derive(Clone, Copy)]
pub struct Thread {
    /// Where its program starts.
    pub entry: usize,
    /// How long its stack is.
    pub stack_len: usize,
    /// What it starts with, as its argument and as its thread pointer.
    pub arg: usize,
}

/// Make a child of the running process that has the same memory, and not a copy, and that starts as
/// `thread` says, on a [stack](stacks) of its own.  All else is as for [`rfork`], but that it has
/// only the note handler of the caller, and not one that runs.
/// Fails with [`ERR_BADADDR`](crate::dev::ERR_BADADDR) when the entry is not in the text.
pub fn rfork_thread(flags: u64, thread: Thread) -> crate::Result<Pid> {
    broken::with_room(|| try_rfork_thread(flags, thread))
}

/// Try [`rfork_thread`] once.
#[inline(never)]
fn try_rfork_thread(flags: u64, thread: Thread) -> crate::Result<Pid> {
    let kin = Kin::new(flags)?;
    let space = Arc::clone(&kin.own);
    let is_text = |segment: &&Segment| segment.perms.exec;
    if space.with_layout(|layout| layout.find(thread.entry).filter(is_text).is_none()) {
        return Err(crate::dev::ERR_BADADDR);
    }
    let stack = stacks::map(&space, thread.stack_len)?;
    let entry = UserEntry {
        entry: thread.entry,
        sp: stack.top,
        argc: thread.arg,
        argv: 0,
        thread: thread.arg,
    };
    add_child(kin, flags, Start::Joined(entry, stack.base), &mut Some(Arc::clone(&space)))
        .inspect_err(|_| stacks::unmap(&space, stack.base))
}

/// What the running process hands on to a child, but for the memory.
struct Kin {
    parent: Pid,
    own: Arc<Space>,
    file: Option<Arc<Chan>>,
    cwd: Option<Arc<Chan>>,
    groups: Groups,
    notes: Box<note::Notes>,
}

impl Kin {
    fn new(flags: u64) -> crate::Result<Kin> {
        let parent = up().expect("rfork: no process to fork from");
        let (own, file, cwd) = with_table(|table| {
            let proc = &table.procs[table.slot_of(parent).expect("rfork: process has no slot")];
            (proc.space.clone(), proc.file.clone(), proc.cwd.clone())
        });
        let own = own.ok_or("rfork: the caller has no address space")?;
        let groups = Groups::new(flags)?;
        Ok(Kin { parent, own, file, cwd, groups, notes: note::Notes::new()? })
    }
}

/// How a child starts.
#[derive(Clone, Copy)]
enum Start {
    /// From the state that the machine saved, as a copy of the caller.
    Copy(usize),
    /// At an entry, on the stack that is there.
    Joined(UserEntry, usize),
}

/// Make the child of the running process that has `kin`, and `space` as its memory, and starts by
/// `start`.  A failure leaves `space` to the caller.  Else only the child has it, which may have
/// ended, and freed it, before this returns.
fn add_child(
    kin: Kin,
    flags: u64,
    start: Start,
    space: &mut Option<Arc<Space>>,
) -> crate::Result<Pid> {
    let Kin { parent: me, own, file, cwd, mut groups, notes } = kin;
    let mut given = Some((notes, file, cwd));
    let child = TABLE.with(|table| {
        let my_idx = table.slot_of(me).expect("rfork: process has no slot");
        let parent = &table.procs[my_idx];
        if parent.must_wake() {
            return Err(crate::dev::ERR_INTERRUPTED);
        }
        let kept = if parent.user == table.owner { 0 } else { NPROC_KEPT };
        let idx = table.free_slot_in(NPROC - kept).ok_or(ERR_NOPROCS)?;
        let stack = kstack_alloc().ok_or(ERR_NOSTACKS)?;
        let (mut notes, file, cwd) = given.take().expect("it is given once");
        let parent = &table.procs[my_idx];
        let (name, args, program) = (parent.name, parent.args, parent.program);
        let (mut note_group, user) = (parent.note_group, parent.user);
        let is_closed = parent.is_closed;
        let stops = match start {
            Start::Copy(_) => parent.stops.inherited(),
            Start::Joined(..) => parent.stops.joined(stop::is_any_held(table, my_idx)),
        };
        if let Some(parent) = &parent.notes {
            match start {
                Start::Copy(_) => notes.inherit(parent),
                Start::Joined(..) => notes.inherit_handler(parent),
            }
        }
        let (user_state, user_entry, thread_stack) = match start {
            Start::Copy(state) => (Some(state), None, parent.thread_stack),
            Start::Joined(entry, stack) => (None, Some(entry), Some(stack)),
        };
        if flags & RFNOTEG != 0 {
            note_group = table.new_note_group();
        }
        let pid = table.next_pid;
        table.next_pid += 1;

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        proc.start_times();
        proc.name = name;
        proc.args = args;
        proc.stops = stops;
        proc.program = program;
        proc.parent = if flags & RFNOWAIT != 0 { 0 } else { me };
        proc.entry = None;
        proc.user_entry = user_entry;
        proc.user_state = user_state;
        crate::arch::fp_save(&mut proc.fp);
        proc.dying = false;
        proc.notes = Some(notes);
        proc.note_group = note_group;
        (proc.user, proc.is_closed) = (user, is_closed);
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.wait = Wait::Uninterrupted;
        proc.sleep_point = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.space = space.take();
        proc.thread_stack = thread_stack;
        (proc.file, proc.cwd) = (file, cwd);
        groups.swap(proc);
        proc.errstr = ErrStr::new();
        start_context(idx, stack);

        table.make_ready(idx);
        Ok(pid)
    });
    drop((groups, given, own));
    child
}
