use super::exit::die;
use super::*;
use crate::arch::{
    AddrSpace, IntrStatus, KStackHandle, aspace_free, aspace_kernel, aspace_switch,
    fork_state_free, kstack_release,
};

/// The FIFO run queue of ready processes: a ring of pids, the oldest at
/// `head`.  It never holds more than `NPROC` pids, since a process is on
/// the queue only while its slot exists.
pub(crate) struct RunQueue {
    procs: [Pid; NPROC],
    head: usize,
    pub(super) len: usize,
}

impl RunQueue {
    pub(super) const fn new() -> RunQueue {
        RunQueue { procs: [0; NPROC], head: 0, len: 0 }
    }

    pub(crate) fn push(&mut self, pid: Pid) {
        debug_assert!(self.len < NPROC);
        self.procs[(self.head + self.len) % NPROC] = pid;
        self.len += 1;
    }

    fn pop(&mut self) -> Option<Pid> {
        if self.len == 0 {
            return None;
        }
        let pid = self.procs[self.head];
        self.head = (self.head + 1) % NPROC;
        self.len -= 1;
        Some(pid)
    }
}

/// Put the caller back on the run queue and let the scheduler pick the next
/// process, which may be the caller again.
pub fn yield_now() {
    let pid = up().expect("yield_now: no process to yield");
    TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("yield_now: unknown process");
        let proc = &mut table.procs[idx];
        debug_assert!(proc.state == State::Running);
        proc.state = State::Ready;
        table.runq.push(pid);
    });
    sched();
}

/// Preempt the running process when the timer tick has marked a reschedule
/// due: requeue the process and switch to this CPU's scheduler.  The
/// machine calls this from the IRQ return path, after the interrupt
/// handlers have run and the interrupt is ended at the controller; the
/// module comment says why preemption happens only with a process
/// running, from a context with interrupts enabled, and outside any
/// [`IrqLock`].
///
/// The requeue happens under the table lock and reads the process's state,
/// so the two windows a wakeup can open are covered.  Only a
/// [`Running`](State::Running) process is requeued, as [`Ready`](State::Ready)
/// behind whatever is already queued, and only a requeued process is switched
/// out here.  A process that has marked itself [`Sleeping`](State::Sleeping)
/// but has not yet switched is not requeued: it switches out on its own, and
/// its wakeup requeues it.  A process a wakeup has already made
/// [`Ready`](State::Ready) in that window is not queued twice and likewise
/// switches out on its own, so neither is left running and off the queue.
///
/// The switch saves the process's context where the interrupt caught it,
/// on its kernel stack with the trap frame above it; the scheduler picks
/// the process again and the switch lands back here, and the process
/// returns through the normal exception return to the code the interrupt
/// cut into.
pub fn preempt_check() {
    let Some(pid) = up() else {
        return;
    };
    if !mach().preempt_due.load(Ordering::Relaxed) {
        return;
    }
    let requeued = with_table(|table| {
        let idx = table.slot_of(pid).expect("preempt: unknown process");
        let proc = &mut table.procs[idx];
        if proc.state == State::Running {
            proc.state = State::Ready;
            table.runq.push(pid);
            true
        } else {
            false
        }
    });
    if requeued {
        sched();
    }
}

/// Switch from the running process to this CPU's scheduler context.  The
/// process clears this CPU's current-process field before the switch, so
/// the scheduler and everything it runs see no current process until
/// [`pick_next`] sets the next one.  The switch runs with interrupts
/// masked; the state found before masking is restored on whichever side the
/// switch lands, so each side of the switch sees the interrupt state it had.
pub fn sched() {
    let status = crate::arch::splhi();
    let pid = up().expect("sched: no process to switch from");
    let ctx = TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("sched: unknown process");
        &raw mut table.procs[idx].ctx
    });
    mach().current.store(NO_PROCESS, Ordering::Relaxed);
    // SAFETY: `ctx` is the running process's context, which stays valid
    // until the switch completes; the scheduler's context is this CPU's own,
    // untouched by any other CPU or interrupt handler with interrupts masked
    // across the switch.
    unsafe { crate::arch::switch(ctx, mach().sched_ctx.get()) };
    crate::arch::splx(status);
}

/// The entry every process starts on: a kernel process runs its function
/// and then exits, and a user process enters the machine's user mode at
/// its entry address, or from the saved user state a child of [`rfork`]
/// holds.  The scheduler has set this CPU's current process before
/// switching here, so the process's entry is found through [`up`].  The
/// scheduler loads the process's address space before the switch, so the
/// user entry and stack pointer — and the saved state, the parent's, from
/// the same address space this process's copy was made from — name
/// addresses mapped in it.  The run that enters a saved user state frees
/// it, so the slot holds none from here on: a later reap of this process
/// finds no state to free a second time.  The scheduler switches here
/// with interrupts masked; a process runs with them enabled, and [`sched`]
/// restores the enabled state on each switch back to the scheduler.
pub(super) extern "C" fn proc_start() -> ! {
    crate::arch::splx(IntrStatus::Enabled);

    let pid = up().expect("proc_start: no current process");
    let start = TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("proc_start: unknown process");
        let proc = &mut table.procs[idx];
        let start = match (proc.entry, proc.user_entry, proc.user_state, proc.user_args) {
            (Some((entry, arg)), None, None, None) => Start::Kernel(entry, arg),
            (None, Some((entry, sp)), None, args) => Start::User(entry, sp, args),
            (None, None, Some(state), None) => Start::UserState(state),
            _ => panic!("proc_start: process without an entry"),
        };
        proc.user_state = None;
        start
    });
    match start {
        Start::Kernel(entry, arg) => {
            entry(arg);
            exit(pid);
        }
        Start::User(entry, sp, args) => {
            // The scheduler loaded the process's address space before the
            // switch here, so `entry` and `sp` name addresses mapped in it,
            // and the process runs with interrupts enabled: user mode starts
            // with them enabled and every general register cleared, except
            // that a process carrying arguments takes the count in x0 and the
            // pair array's address in x1.
            // SAFETY: as `crate::arch::enter_user`'s and
            // `crate::arch::enter_user_args`'s safety comments say.
            unsafe {
                match args {
                    None => crate::arch::enter_user(entry, sp),
                    Some((argc, argv)) => crate::arch::enter_user_args(entry, sp, argc, argv),
                }
            };
            unreachable!("enter_user returned to the kernel");
        }
        Start::UserState(state) => {
            // SAFETY: as `crate::arch::enter_user_state`'s safety comment
            // says.
            unsafe { crate::arch::enter_user_state(state) };
            unreachable!("enter_user_state returned to the kernel");
        }
    }
}

/// What a process's first run does: run a kernel function with an
/// argument, enter user mode at an address and stack pointer — carrying the
/// argument count and the address of the argument array in x0 and x1 when
/// it holds them — or enter user mode from a saved state.
enum Start {
    Kernel(fn(usize), usize),
    User(usize, usize, Option<(usize, usize)>),
    UserState(usize),
}

/// Exit the running process: mark it dead or a zombie with an empty
/// reason, drop its file-descriptor group and its current directory
/// outside the table lock, and switch to the scheduler.  This never
/// returns.
fn exit(pid: Pid) -> ! {
    let (fdg, cwd) = with_table(|table| die(table, pid, DeathReason::new()));
    drop(fdg);
    drop(cwd);
    sched();
    unreachable!("exit: a dead process was scheduled again");
}

/// Pop the oldest ready process, mark it running and the current process
/// of this CPU, and return its pid, or `None` when the run queue is empty.
/// A reschedule marked due is cleared here, with the tick count the mark
/// was built from: a mark left standing names no running process's slice,
/// and the process just picked runs its own slice of [`SLICE_TICKS`] ticks
/// before the next tick marks one due.
///
/// A picked process [`kill`] has marked to die is never run: it is ended
/// with a short "killed" reason and reaped here, its descriptor group,
/// current directory, stack and address space dropped outside the table
/// lock, and the next process picked.  A process is on the run queue only once it has
/// switched away or never ran, so its slot is safe to free here, and no
/// process runs while this happens.
pub(super) fn pick_next() -> Option<Pid> {
    loop {
        let (picked, fdg, cwd) = TABLE.with(|table| {
            let Some(pid) = table.runq.pop() else {
                return (Picked::Empty, None, None);
            };
            let idx = table.slot_of(pid).expect("scheduler: queued process missing");
            if table.procs[idx].dying {
                let (fdg, cwd) = die(table, pid, DeathReason::from_bytes(b"killed"));
                return (Picked::Killed(pid), fdg, cwd);
            }
            let proc = &mut table.procs[idx];
            debug_assert!(proc.state == State::Ready);
            proc.state = State::Running;
            mach().current.store(pid, Ordering::Relaxed);
            mach().preempt_due.store(false, Ordering::Relaxed);
            mach().slice_ticks.store(0, Ordering::Relaxed);
            (Picked::Running(pid), None, None)
        });
        match picked {
            Picked::Empty => return None,
            Picked::Killed(pid) => {
                drop(fdg);
                drop(cwd);
                if let Some((stack, aspace, state)) = reap(pid) {
                    if let Some(aspace) = aspace {
                        aspace_free(aspace);
                    }
                    if let Some(stack) = stack {
                        kstack_release(stack);
                    }
                    if let Some(state) = state {
                        fork_state_free(state);
                    }
                }
            }
            Picked::Running(pid) => return Some(pid),
        }
    }
}

/// What one pick of [`pick_next`] decided.
enum Picked {
    /// The run queue was empty.
    Empty,
    /// A process marked to die was picked and ended as killed; the
    /// scheduler reaps it and picks again.
    Killed(Pid),
    /// A process was picked, marked running and the current process of
    /// this CPU.
    Running(Pid),
}

/// Free a dead process's stack, address space and saved user state after
/// the scheduler has switched away from it, and return what the caller
/// must release outside the table lock.  A [`Dead`](State::Dead) process
/// has its slot freed at once.  A [`Zombie`](State::Zombie) process keeps
/// its slot, which holds its reason until the parent collects it with
/// [`wait`]: when a parent that can still collect it lives, this hold
/// wakes the sleeper of the parent's [`wait_rendez`](Proc::wait_rendez);
/// a zombie whose parent is gone or cannot collect it has its slot freed
/// here, as no one will collect it.  A process that is neither keeps its
/// slot and returns `None`.  A process holds a saved user state only
/// until its first run, which frees it, so a state comes back only for a
/// process killed before it ran.
pub(super) fn reap(pid: Pid) -> Option<(Option<KStackHandle>, Option<AddrSpace>, Option<usize>)> {
    TABLE.with(|table| {
        let idx = table.slot_of(pid)?;
        match table.procs[idx].state {
            State::Dead => {
                let proc = &mut table.procs[idx];
                let stack = proc.stack.take();
                let aspace = proc.aspace.take();
                let state = proc.user_state.take();
                proc.pid = 0;
                proc.state = State::Free;
                Some((stack, aspace, state))
            }
            State::Zombie => {
                let parent = table.procs[idx].parent;
                let parent_idx = if parent == 0 { None } else { table.slot_of(parent) };
                let keep = parent_idx.is_some_and(|pidx| {
                    matches!(
                        table.procs[pidx].state,
                        State::Running | State::Ready | State::Sleeping
                    )
                });
                if keep {
                    let pidx = parent_idx.expect("zombie with a live parent has a slot");
                    let sleeper = table.procs[pidx].wait_rendez.take_sleeper();
                    if sleeper != 0 {
                        crate::sleep::wake_process(table, sleeper);
                    }
                } else {
                    let proc = &mut table.procs[idx];
                    proc.pid = 0;
                    proc.parent = 0;
                    proc.reason = DeathReason::new();
                    proc.state = State::Free;
                }
                let proc = &mut table.procs[idx];
                let stack = proc.stack.take();
                let aspace = proc.aspace.take();
                let state = proc.user_state.take();
                Some((stack, aspace, state))
            }
            _ => None,
        }
    })
}

/// Run the scheduler loop for this CPU: pick the next ready process, or
/// idle when there is none.  The idle runs with interrupts masked, as its
/// contract in [`crate::arch::idle`] says: the wait ends when an interrupt
/// becomes pending, and the scheduler unmasks after it returns so the
/// pending handler runs before the next pick, and no wakeup is lost.  The
/// address space follows the process: switching to one that has a user
/// address space loads it, and switching to one that has none disables
/// the machine's user-address walks rather than leaving the last process's
/// table loaded, so a kernel process that touches a low user address
/// faults at the access instead of silently reading or writing the
/// previous process's user pages, and every kernel process runs in the
/// address-space state the kernel boots in.  The idle establishes that state
/// too, before waiting, so it never runs under the last process's table.
/// After a switch back from a process, free it first when it exited: the
/// process is no longer running on its stack, so it can be freed then, with
/// its stack and address space released outside the table lock.  Never
/// returns.
pub fn scheduler() -> ! {
    let mach = mach();
    loop {
        let status = crate::arch::splhi();
        let Some(pid) = pick_next() else {
            aspace_kernel();
            crate::arch::idle();
            crate::arch::splx(status);
            continue;
        };

        let (ctx, aspace) = TABLE.with(|table| {
            let idx = table.slot_of(pid).expect("scheduler: process missing");
            (&raw mut table.procs[idx].ctx, table.procs[idx].aspace)
        });
        match aspace {
            Some(aspace) => aspace_switch(aspace),
            None => aspace_kernel(),
        }
        // SAFETY: the scheduler's context is this CPU's own, and `ctx` is
        // the picked process's context, valid until the switch completes.
        // Interrupts are masked across the switch.
        unsafe { crate::arch::switch(mach.sched_ctx.get(), ctx) };

        if let Some((stack, aspace, state)) = reap(pid) {
            if let Some(aspace) = aspace {
                aspace_free(aspace);
            }
            if let Some(stack) = stack {
                kstack_release(stack);
            }
            if let Some(state) = state {
                fork_state_free(state);
            }
        }
        crate::arch::splx(status);
    }
}
