use super::exit::{close_files, die};
use super::*;
use crate::arch::{
    AddrSpace, IntrStatus, KStackHandle, aspace_free, aspace_kernel, aspace_switch,
    fork_state_free, kstack_release,
};

/// How long the processes that have used up their slices may go without [`SHARE_NS`], in
/// nanoseconds, before one of them goes ahead of those that have not.
pub(super) const PATIENCE_NS: u64 = 100_000_000;

/// The time the processes that have used up their slices get between them in every
/// [`PATIENCE_NS`], give or take the slice that runs then, and the time each has
/// before it is the next one's turn.
pub(super) const SHARE_NS: u64 = 10_000_000;

/// The ready processes, in two queues, each the oldest first.  Those that have used up a
/// slice and not slept since are in `spent`, and run when `fresh` is empty.  So a program
/// that waits for something runs soon after it comes, whatever else computes.
///
/// A wake cuts the slice of a process of `spent` short, so they get what is left between
/// the others.  Such a process stays the first until it has run for [`SHARE_NS`], so that
/// each gets that much in its turn, however long and short the gaps are.  When all of them had
/// less than that for [`PATIENCE_NS`], the first goes ahead of `fresh` for a whole slice,
/// and then `fresh` has its turn.  With `n` of them one may have to wait about `n` times
/// that long.  It may hold a lock, and whoever waits for the lock then waits as long.
pub(crate) struct RunQueue {
    fresh: Ring,
    spent: Ring,
    /// When the processes of `spent` last had their share, or the first of them came.
    share_since: u64,
    /// How long those that are in `spent` again have run since then, in nanoseconds.
    share: u64,
    /// When the process that runs was taken off.
    popped_at: u64,
}

impl RunQueue {
    pub(super) const fn new() -> RunQueue {
        RunQueue { fresh: Ring::new(), spent: Ring::new(), share_since: 0, share: 0, popped_at: 0 }
    }

    /// Take the process to run next, and say whether it goes ahead for the long wait.
    pub(super) fn pop(&mut self, now: u64) -> Option<(Pid, bool)> {
        self.popped_at = now;
        let is_due = now.saturating_sub(self.share_since) >= PATIENCE_NS;
        if self.fresh.len > 0 && (self.spent.len == 0 || !is_due) {
            return self.fresh.pop().map(|pid| (pid, false));
        }
        let goes_ahead = self.fresh.len > 0;
        if goes_ahead {
            self.start_share(now);
        }
        self.spent.pop().map(|pid| (pid, goes_ahead))
    }

    /// Count `ran`, for how long a process of `spent` has just run.
    fn count_share(&mut self, ran: u64, now: u64) {
        self.share += ran;
        if self.share >= SHARE_NS {
            self.start_share(now);
        }
    }

    fn start_share(&mut self, now: u64) {
        self.share_since = now;
        self.share = 0;
    }

    #[cfg(test)]
    pub(super) fn len(&self) -> usize {
        self.fresh.len + self.spent.len
    }
}

/// A queue of pids, the oldest at `head`.  It never holds more than `NPROC`, since a
/// process is on a queue only while its slot exists.
struct Ring {
    procs: [Pid; NPROC],
    head: usize,
    len: usize,
}

impl Ring {
    const fn new() -> Ring {
        Ring { procs: [0; NPROC], head: 0, len: 0 }
    }

    fn push(&mut self, pid: Pid) {
        debug_assert!(self.len < NPROC);
        self.procs[(self.head + self.len) % NPROC] = pid;
        self.len += 1;
    }

    fn push_first(&mut self, pid: Pid) {
        debug_assert!(self.len < NPROC);
        self.head = (self.head + NPROC - 1) % NPROC;
        self.procs[self.head] = pid;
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

impl Table {
    /// Make the process in the slot `idx`, which is new or was asleep, ready to run, with
    /// a whole slice.  When the one that runs now has used up its own, a reschedule is
    /// due, so that an interrupt that wakes a process returns to that one.
    pub(crate) fn make_ready(&mut self, idx: usize) {
        let proc = &mut self.procs[idx];
        proc.state = State::Ready;
        proc.is_spent = false;
        self.runq.fresh.push(proc.pid);
        let running = up().and_then(|pid| self.slot_of(pid)).map(|idx| &self.procs[idx]);
        if running.is_some_and(|proc| proc.state == State::Running && proc.is_spent) {
            mach().preempt_due.store(true, Ordering::Relaxed);
        }
    }

    /// Put the running process, in the slot `idx`, among those that have used up their
    /// slices: behind them, unless it is one, its turn is not over and it does not yield.
    fn requeue(&mut self, idx: usize, yields: bool) {
        let now = crate::arch::monotonic_ns();
        let proc = &mut self.procs[idx];
        proc.state = State::Ready;
        if proc.is_spent {
            let ran = now.saturating_sub(self.runq.popped_at);
            proc.turn += ran;
            self.runq.count_share(ran, now);
            if proc.turn < SHARE_NS && !yields {
                self.runq.spent.push_first(proc.pid);
                return;
            }
        } else if self.runq.spent.len == 0 {
            self.runq.start_share(now);
        }
        proc.is_spent = true;
        proc.turn = 0;
        self.runq.spent.push(proc.pid);
    }
}

/// Put the caller back on the run queue, behind every other process there, and let the
/// scheduler pick the next one, which may be the caller again.
pub fn yield_now() {
    let pid = up().expect("yield_now: no process to yield");
    TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("yield_now: unknown process");
        debug_assert!(table.procs[idx].state == State::Running);
        table.requeue(idx, true);
    });
    sched();
}

/// Preempt the running process when the timer tick or [`Table::make_ready`] has marked a
/// reschedule due: requeue the process and switch to this CPU's scheduler.  The
/// machine calls this from the IRQ return path, after the interrupt
/// handlers have run and the interrupt is ended at the controller; the
/// module comment says why preemption happens only with a process
/// running, from a context with interrupts enabled, and outside any
/// [`IrqLock`].
///
/// The requeue happens under the table lock and reads the process's state,
/// so the two windows a wakeup can open are covered.  Only a
/// [`Running`](State::Running) process is requeued, as [`Ready`](State::Ready), and
/// only a requeued process is switched out here.  A process that has marked itself
/// [`Sleeping`](State::Sleeping) but has not yet switched is not requeued: it switches
/// out on its own, and its wakeup requeues it.  A process a wakeup has already made
/// [`Ready`](State::Ready) in that window is not queued twice and likewise switches out
/// on its own, so neither is left running and off the queue.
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
        if table.procs[idx].state == State::Running {
            table.requeue(idx, false);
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
        let proc = &mut table.procs[idx];
        if proc.aspace.is_some() {
            crate::arch::fp_save(&mut proc.fp);
        }
        &raw mut proc.ctx
    });
    mach().current.store(NO_PROCESS, Ordering::Relaxed);
    // SAFETY: `ctx` is the running process's context, which stays valid
    // until the switch completes; the scheduler's context is this CPU's own,
    // untouched by any other CPU or interrupt handler with interrupts masked
    // across the switch.
    unsafe { crate::arch::switch(ctx, mach().sched_ctx.get()) };
    crate::arch::splx(status);
}

/// The entry every process starts on: a kernel process runs its function and then
/// exits, and a user process enters the machine's user mode at its entry address, or
/// from the saved user state a child of [`rfork`] holds.  The scheduler has set this
/// CPU's current process before switching here, so the process's entry is found through
/// [`up`].  The scheduler loads the process's address space before the switch, so the
/// user entry and stack pointer — and the saved state, the parent's, from the same
/// address space this process's copy was made from — name addresses mapped in it.  The
/// run that enters a saved user state frees it, so the slot holds none from here on: a
/// later reap of this process finds no state to free a second time.  A user process
/// [`kill`] marked before it first ran, or a note it has no handler for, ends here
/// instead, before its saved state is taken out of the slot, so the reap frees the
/// state.  The scheduler switches here with interrupts masked: a kernel process runs
/// with them enabled, a user process keeps them masked until it enters user mode, which
/// enables them, and [`sched`] restores the enabled state on each switch back to the
/// scheduler.
pub(super) extern "C" fn proc_start() -> ! {
    let pid = up().expect("proc_start: no current process");
    let is_user = TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("proc_start: unknown process");
        table.procs[idx].entry.is_none()
    });
    if is_user {
        note::before_user(None);
    }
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
            crate::arch::splx(IntrStatus::Enabled);
            entry(arg);
            exit(pid);
        }
        Start::User(entry, sp, args) => {
            // The scheduler loaded the process's address space before the
            // switch here, so `entry` and `sp` name addresses mapped in it:
            // user mode starts with interrupts enabled and every general
            // register cleared, except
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

/// Exit the running process: close its files, mark it dead or a zombie with
/// an empty reason, and switch to the scheduler.  This never returns.
fn exit(pid: Pid) -> ! {
    close_files(pid);
    with_table(|table| die(table, pid, DeathReason::new()));
    sched();
    unreachable!("exit: a dead process was scheduled again");
}

/// Take the next process off the [`RunQueue`], mark it running and the current process
/// of this CPU, and return its pid, or `None` when the run queue is empty.
/// A reschedule marked due is cleared here, with the tick count the mark
/// was built from: a mark left standing names no running process's slice,
/// and the process just picked runs its own slice of [`SLICE_TICKS`] ticks
/// before the next tick marks one due.  One that goes ahead for its long wait is as good
/// as one that slept, so nothing cuts that slice short.  A process [`kill`] has marked to die
/// is picked like any other: it may hold locks in the middle of a system
/// call, so it runs on to its next return to user mode and ends there.
pub(super) fn pick_next() -> Option<Pid> {
    TABLE.with(|table| {
        let (pid, goes_ahead) = table.runq.pop(crate::arch::monotonic_ns())?;
        let idx = table.slot_of(pid).expect("scheduler: queued process missing");
        let proc = &mut table.procs[idx];
        debug_assert!(proc.state == State::Ready);
        proc.state = State::Running;
        proc.is_spent &= !goes_ahead;
        mach().current.store(pid, Ordering::Relaxed);
        mach().preempt_due.store(false, Ordering::Relaxed);
        mach().slice_ticks.store(0, Ordering::Relaxed);
        Some(pid)
    })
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
/// The floating-point and vector registers of a process with a user address space are
/// loaded with it, and [`sched`] saves them; the kernel does not use them.
/// After a switch back from a process, free it first when it exited: the
/// process is no longer running on its stack, so it can be freed then, with
/// its stack and address space released outside the table lock and with interrupts
/// enabled, since a large space takes long.  No process runs before that is done.
/// Never returns.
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
            let proc = &mut table.procs[idx];
            if proc.aspace.is_some() {
                crate::arch::fp_load(&proc.fp);
            }
            (&raw mut proc.ctx, proc.aspace)
        });
        match aspace {
            Some(aspace) => aspace_switch(aspace),
            None => aspace_kernel(),
        }
        // SAFETY: the scheduler's context is this CPU's own, and `ctx` is
        // the picked process's context, valid until the switch completes.
        // Interrupts are masked across the switch.
        unsafe { crate::arch::switch(mach.sched_ctx.get(), ctx) };
        crate::arch::splx(status);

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
}
