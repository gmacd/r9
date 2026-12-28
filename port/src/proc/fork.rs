use super::sched::proc_start;
use super::*;
use crate::arch::{
    Copied, aspace_copy_pages, aspace_make, fork_state, fork_state_free, kstack_alloc,
};
use crate::devroot;

/// Make a kernel process running `entry(arg)`: a free slot, a kernel stack
/// and a context that starts [`proc_start`] on the stack.  The process is
/// ready to run as soon as this returns.  Panics when the table or the
/// kernel stacks are exhausted.
pub fn kproc(name: &str, entry: fn(usize), arg: usize) -> Pid {
    TABLE.with(|table| {
        let idx = table.free_slot().expect("kproc: out of processes");
        let stack = kstack_alloc().expect("kproc: out of kernel stacks");
        let pid = table.next_pid;
        table.next_pid += 1;

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        let bytes = name.as_bytes();
        let len = bytes.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&bytes[..len]);
        proc.args = Args::new();
        proc.state = State::Ready;
        proc.parent = up().unwrap_or(0);
        proc.entry = Some((entry, arg));
        proc.user_entry = None;
        proc.user_args = None;
        proc.user_state = None;
        proc.dying = false;
        proc.notes = None;
        proc.note_group = 0;
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.wait = Wait::Uninterrupted;
        proc.sleep_point = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.segments = Segments::new();
        proc.aspace = None;
        proc.fdg = None;
        proc.cwd = None;
        proc.ns = None;
        proc.env = None;
        proc.errstr = ErrStr::new();
        crate::arch::context_new(&mut proc.ctx, stack, proc_start);

        table.runq.push(pid);
        pid
    })
}

/// Make a user process running at the user address `entry` with the user
/// stack pointer `sp`, in the address space `aspace` with the segments
/// `segments` and the file-descriptor group `fdg`, entering user mode with
/// no arguments: the entry takes a count of zero in x0 and a null
/// pointer in x1.  The group is set before the process is queued, so it
/// holds its descriptors when it first runs; a process made without one
/// holds none.  The process starts at `/` as its current directory and
/// with a fresh boot name space, an empty environment and a note group of its
/// own.  The process is ready to run as soon as this returns.
/// Panics when the table, the kernel stacks or the heap are exhausted.
pub fn uproc(
    name: &str,
    aspace: AddrSpace,
    segments: Segments,
    entry: usize,
    sp: usize,
    fdg: Option<Arc<FdGroup>>,
) -> Pid {
    uproc_args(name, aspace, segments, entry, sp, fdg, None)
}

/// Make a user process running at the user address `entry` with the user
/// stack pointer `sp`, in the address space `aspace` with the segments
/// `segments` and the file-descriptor group `fdg`, whose first run enters
/// the machine's user mode through [`crate::arch::enter_user_args`] with
/// `args`, the argument count and the address of the argument array the
/// entry takes in x0 and x1, or with no arguments when `args` is `None`.
/// The rest is as [`uproc`] says.
/// Panics when the table, the kernel stacks or the heap are exhausted, so no
/// system call makes a process this way.
pub fn uproc_args(
    name: &str,
    aspace: AddrSpace,
    segments: Segments,
    entry: usize,
    sp: usize,
    fdg: Option<Arc<FdGroup>>,
    args: Option<(usize, usize)>,
) -> Pid {
    let cwd = devroot::root().expect("uproc: out of memory");
    let ns = crate::namespace::boot().expect("uproc: out of memory");
    let env = EnvGroup::new().expect("uproc: out of memory");
    let notes = note::Notes::new().expect("uproc: out of memory");
    TABLE.with(|table| {
        let idx = table.free_slot().expect("uproc: out of processes");
        let stack = kstack_alloc().expect("uproc: out of kernel stacks");
        let pid = table.next_pid;
        table.next_pid += 1;
        let note_group = table.new_note_group();

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        let bytes = name.as_bytes();
        let len = bytes.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&bytes[..len]);
        proc.args = Args::new();
        proc.state = State::Ready;
        proc.parent = up().unwrap_or(0);
        proc.entry = None;
        proc.user_entry = Some((entry, sp));
        proc.user_args = args;
        proc.user_state = None;
        proc.dying = false;
        proc.notes = Some(notes);
        proc.note_group = note_group;
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.wait = Wait::Uninterrupted;
        proc.sleep_point = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.segments = segments;
        proc.aspace = Some(aspace);
        proc.fdg = fdg;
        proc.cwd = Some(cwd);
        proc.ns = Some(ns);
        proc.env = Some(env);
        proc.errstr = ErrStr::new();
        crate::arch::context_new(&mut proc.ctx, stack, proc_start);

        table.runq.push(pid);
        pid
    })
}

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

/// Copy `from`, the running process's address space, into a new one, or give `None`
/// with nothing left of it when the machine has no space or page for it.  The machine
/// copies a few pages at a time and interrupts come in between, so a large program holds
/// off nobody.  Neither space changes meanwhile: the process is in this call, and nobody
/// else knows the new one.
fn copy_aspace(from: AddrSpace) -> Option<AddrSpace> {
    let to = aspace_make()?;
    let mut at = 0;
    loop {
        match aspace_copy_pages(from, to, at) {
            Copied::To(next) => at = next,
            Copied::All => return Some(to),
            Copied::Failed => {
                discard_aspace(to);
                return None;
            }
        }
    }
}

/// Make a child of the running process that is a copy of it: a copy of
/// its address space with every mapped page copied, the same segments,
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
/// own.  It shares the memory the caller has attached, at the same addresses.
/// It has the caller's name and arguments until it execs.  It has the
/// caller's note handler, and is in its note group unless [`RFNOTEG`] starts a new one.
/// A caller that was killed or got a note meanwhile fails with
/// [`ERR_INTERRUPTED`](crate::dev::ERR_INTERRUPTED): a note to its group would have
/// missed the child.
/// On failure everything made so far is
/// freed, the caller's own address space is loaded again, and the error
/// returned.  Panics when called with no process running.
pub fn rfork(flags: u64, frame: usize) -> crate::Result<Pid> {
    let me = up().expect("rfork: no process to fork from");
    let (parent_aspace, parent_segments, mut child_cwd) = with_table(|table| {
        let idx = table.slot_of(me).expect("rfork: process has no slot");
        (table.procs[idx].aspace, table.procs[idx].segments, table.procs[idx].cwd.clone())
    });
    let Some(parent_aspace) = parent_aspace else {
        return Err("rfork: the caller has no address space");
    };
    let mut groups = Groups::new(flags)?;
    let mut child_notes = Some(note::Notes::new()?);
    let child_aspace = copy_aspace(parent_aspace).ok_or("rfork: cannot copy the address space")?;
    let mut child_attached = attach::share(parent_aspace, child_aspace)?;
    let child_state = match fork_state(frame) {
        Some(state) => state,
        None => {
            attach::discard_child(child_attached, child_aspace);
            return Err("rfork: cannot make the child's saved state");
        }
    };
    let child = TABLE.with(|table| {
        if table.procs[table.slot_of(me).expect("rfork: process has no slot")].must_wake() {
            return Err(crate::dev::ERR_INTERRUPTED);
        }
        let Some(idx) = table.free_slot() else {
            return Err("rfork: out of processes");
        };
        let stack = match kstack_alloc() {
            Some(stack) => stack,
            None => return Err("rfork: out of kernel stacks"),
        };
        let parent = &table.procs[table.slot_of(me).expect("rfork: process has no slot")];
        let (name, args, mut note_group) = (parent.name, parent.args, parent.note_group);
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
        proc.name = name;
        proc.args = args;
        proc.state = State::Ready;
        proc.parent = if flags & RFNOWAIT != 0 { 0 } else { me };
        proc.entry = None;
        proc.user_entry = None;
        proc.user_args = None;
        proc.user_state = Some(child_state);
        crate::arch::fp_save(&mut proc.fp);
        proc.dying = false;
        proc.notes = child_notes.take();
        proc.note_group = note_group;
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.wait = Wait::Uninterrupted;
        proc.sleep_point = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.segments = parent_segments;
        proc.aspace = Some(child_aspace);
        proc.attached = core::mem::take(&mut child_attached);
        proc.cwd = child_cwd.take();
        groups.swap(proc);
        proc.errstr = ErrStr::new();
        crate::arch::context_new(&mut proc.ctx, stack, proc_start);

        table.runq.push(pid);
        Ok(pid)
    });
    match child {
        Ok(pid) => Ok(pid),
        Err(err) => {
            drop((groups, child_cwd, child_notes));
            fork_state_free(child_state);
            attach::discard_child(child_attached, child_aspace);
            Err(err)
        }
    }
}
