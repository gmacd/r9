use super::sched::start_context;
use super::*;
use crate::arch::{
    Forked, aspace_fork_pages, aspace_kernel, aspace_make, aspace_switch, fork_state,
    fork_state_free, kstack_alloc,
};
use crate::devroot;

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
/// so a large program holds off nobody.  Nobody maps or unmaps anything in `own` meanwhile.
fn copy_space(own: &Space) -> crate::Result<Arc<Space>> {
    own.change(|| {
        let (segments, text) =
            own.layout.with_leaf(|contents| (contents.segments, contents.text.clone()));
        let child = Space::new(aspace_make().ok_or(ERR_NOCOPY)?, segments, None)?;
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
            space::discard(child);
            return Err(err);
        }
        aspace_switch(own.aspace());
        Ok(child)
    })
}

/// Give the space `to` the pages of `from`, for both to have until one writes them.
fn copy_pages(from: AddrSpace, to: AddrSpace) -> crate::Result<()> {
    let mut forked = Forked::To(0);
    while let Forked::To(at) = forked {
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
/// missed the child.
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
    let me = up().expect("rfork: no process to fork from");
    let (own, mut child_files) = with_table(|table| {
        let proc = &table.procs[table.slot_of(me).expect("rfork: process has no slot")];
        (proc.space.clone(), (proc.file.clone(), proc.cwd.clone()))
    });
    let Some(own) = own else {
        return Err("rfork: the caller has no address space");
    };
    let mut groups = Groups::new(flags)?;
    let mut child_notes = Some(note::Notes::new()?);
    let child_space = copy_space(&own)?;
    let child_state = match fork_state(frame) {
        Some(state) => state,
        None => {
            space::discard(child_space);
            return Err(ERR_NOSTATE);
        }
    };
    let mut child_space = Some(child_space);
    let child = TABLE.with(|table| {
        let parent = &table.procs[table.slot_of(me).expect("rfork: process has no slot")];
        if parent.must_wake() {
            return Err(crate::dev::ERR_INTERRUPTED);
        }
        let kept = if parent.user == table.owner { 0 } else { NPROC_KEPT };
        let Some(idx) = table.free_slot_in(NPROC - kept) else {
            return Err(ERR_NOPROCS);
        };
        let stack = match kstack_alloc() {
            Some(stack) => stack,
            None => return Err(ERR_NOSTACKS),
        };
        let parent = &table.procs[table.slot_of(me).expect("rfork: process has no slot")];
        let (name, args, program) = (parent.name, parent.args, parent.program);
        let (mut note_group, user) = (parent.note_group, parent.user);
        let is_closed = parent.is_closed;
        let stops = parent.stops.inherited();
        if let (Some(child), Some(parent)) = (&mut child_notes, &parent.notes) {
            child.inherit(parent);
        }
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
        proc.user_entry = None;
        proc.user_state = Some(child_state);
        crate::arch::fp_save(&mut proc.fp);
        proc.dying = false;
        proc.notes = child_notes.take();
        proc.note_group = note_group;
        (proc.user, proc.is_closed) = (user, is_closed);
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.wait = Wait::Uninterrupted;
        proc.sleep_point = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.space = child_space.take();
        (proc.file, proc.cwd) = core::mem::take(&mut child_files);
        groups.swap(proc);
        proc.errstr = ErrStr::new();
        start_context(idx, stack);

        table.make_ready(idx);
        Ok(pid)
    });
    match child {
        Ok(pid) => Ok(pid),
        Err(err) => {
            drop((groups, child_files, child_notes));
            fork_state_free(child_state);
            if let Some(space) = child_space {
                space::discard(space);
            }
            Err(err)
        }
    }
}
