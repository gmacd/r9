use super::exit::{close_files, die};
use super::*;
use crate::arch::{
    AddrSpace, ArchContext, IntrStatus, KStackHandle, aspace_free, aspace_kernel, aspace_switch,
    fork_state_free, kstack_release,
};
use core::cell::SyncUnsafeCell;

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
}

/// Where in the [`RunQueue`] a process goes.
#[derive(Clone, Copy)]
pub(super) enum Place {
    /// Behind those of `fresh`.
    Fresh,
    /// Behind those of `spent`.
    Spent,
    /// Before those of `spent`, since its turn is not over.
    SpentFirst,
}

impl RunQueue {
    pub(super) const fn new() -> RunQueue {
        RunQueue { fresh: Ring::new(), spent: Ring::new(), share_since: 0, share: 0 }
    }

    /// Take the process to run next, and say whether it goes ahead for the long wait.
    pub(super) fn pop(&mut self, now: u64) -> Option<(Pid, bool)> {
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

    fn push(&mut self, pid: Pid, place: Place) {
        match place {
            Place::Fresh => self.fresh.push(pid),
            Place::Spent => self.spent.push(pid),
            Place::SpentFirst => self.spent.push_first(pid),
        }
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

/// The saved context of the process in each slot.  They are not in the table, since a switch
/// uses one while other CPUs have the table.  A context belongs to whoever makes the process, then
/// to the CPU that picks it, and is the next one's after [`leave`]: each of them had the
/// table lock in between, so what one CPU saved is there for the next that loads it.
static CONTEXTS: [SyncUnsafeCell<ArchContext>; NPROC] =
    [const { SyncUnsafeCell::new(ArchContext::empty()) }; NPROC];

/// The context of the process in the slot `idx`.
pub(super) fn context(idx: usize) -> *mut ArchContext {
    CONTEXTS[idx].get()
}

/// Have the process in the slot `idx`, which is being made in this hold of the table lock,
/// start in [`proc_start`] on `stack`.
pub(super) fn start_context(idx: usize, stack: KStackHandle) {
    // SAFETY: the slot was free, so no CPU uses its context, and none picks the new process
    // before the lock is released.
    crate::arch::context_new(unsafe { &mut *context(idx) }, stack, proc_start);
}

impl Table {
    /// Make the process in the slot `idx`, which is new or was asleep, ready to run, with
    /// a whole slice.  When the one that runs now on this CPU has used up its own, a
    /// reschedule is due, so that an interrupt that wakes a process returns to that one.
    pub(crate) fn make_ready(&mut self, idx: usize) {
        self.procs[idx].is_spent = false;
        self.enqueue(idx, Place::Fresh);
        let running = up().and_then(|pid| self.slot_of(pid)).map(|idx| &self.procs[idx]);
        if running.is_some_and(|proc| proc.state == State::Running && proc.is_spent) {
            mach().preempt_due.store(true, Ordering::Relaxed);
        }
    }

    /// Make the process in the slot `idx` ready, and put it on the run queue at `place`.  While
    /// a CPU is on its stack no other may pick it, so [`leave`] puts it there then.
    fn enqueue(&mut self, idx: usize, place: Place) {
        let proc = &mut self.procs[idx];
        proc.state = State::Ready;
        proc.place = place;
        if !proc.is_on_cpu {
            self.runq.push(proc.pid, place);
        }
    }

    /// Put the running process, in the slot `idx`, among those that have used up their
    /// slices: behind them, unless it is one, its turn is not over and it does not yield.
    fn requeue(&mut self, idx: usize, yields: bool) {
        let now = crate::arch::monotonic_ns();
        let proc = &mut self.procs[idx];
        if proc.is_spent {
            let ran = now.saturating_sub(mach().picked_at.load(Ordering::Relaxed));
            proc.turn += ran;
            self.runq.count_share(ran, now);
            if proc.turn < SHARE_NS && !yields {
                self.enqueue(idx, Place::SpentFirst);
                return;
            }
        } else if self.runq.spent.len == 0 {
            self.runq.start_share(now);
        }
        proc.is_spent = true;
        proc.turn = 0;
        self.enqueue(idx, Place::Spent);
    }
}

/// Have the caller go back on the run queue once it has switched away, behind every other
/// process there, and let the scheduler pick the next one, which may be the caller again.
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
/// out on its own, and its wakeup makes it ready.  A process a wakeup has already made
/// [`Ready`](State::Ready) in that window likewise switches out on its own, and [`leave`]
/// queues it once, so neither is left running and off the queue.
///
/// Interrupts are masked here, so the process stays on this CPU until it switches.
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
        context(idx)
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
/// scheduler finds no state to free a second time when this process ends.  A user process
/// [`kill`] marked before it first ran, or a note it has no handler for, ends here
/// instead, before its saved state is taken out of the slot, so the scheduler frees
/// it.  The scheduler switches here with interrupts masked: a kernel process runs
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
        let start = match (proc.entry, proc.user_entry, proc.user_state) {
            (Some((entry, arg)), None, None) => Start::Kernel(entry, arg),
            (None, Some(entry), None) => Start::User(entry),
            (None, None, Some(state)) => Start::UserState(state),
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
        Start::User(UserEntry { entry, sp, argc, argv }) => {
            // SAFETY: the scheduler loaded the process's address space before the
            // switch here, and whoever made the process gave addresses mapped in it.
            unsafe { crate::arch::enter_user_args(entry, sp, argc, argv) };
            unreachable!("enter_user_args returned to the kernel");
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
/// argument, start a program, or enter user mode from a saved state.
enum Start {
    Kernel(fn(usize), usize),
    User(UserEntry),
    UserState(usize),
}

/// Exit the running process: close its files, mark it dead with
/// an empty reason, and switch to the scheduler.  This never returns.
fn exit(pid: Pid) -> ! {
    close_files(pid);
    with_table(|table| die(table, pid, DeathReason::new()));
    sched();
    unreachable!("exit: a dead process was scheduled again");
}

/// A process that this CPU is to run: its pid, slot and address space.
pub(super) struct Picked {
    pub(super) pid: Pid,
    idx: usize,
    aspace: Option<AddrSpace>,
}

/// Take the next process off the [`RunQueue`], mark it running, on a CPU and the current
/// process of this one, load its floating-point and vector registers when it has a user
/// address space, and return it, or `None` when the run queue is empty.
/// A reschedule marked due is cleared here, with the tick count the mark
/// was built from: a mark left standing names no running process's slice,
/// and the process just picked runs its own slice of [`SLICE_TICKS`] ticks
/// before the next tick marks one due.  One that goes ahead for its long wait is as good
/// as one that slept, so nothing cuts that slice short.  A process [`kill`] has marked to die
/// is picked like any other: it may hold locks in the middle of a system
/// call, so it runs on to its next return to user mode and ends there.
pub(super) fn pick_next() -> Option<Picked> {
    TABLE.with(|table| {
        let now = crate::arch::monotonic_ns();
        let (pid, goes_ahead) = table.runq.pop(now)?;
        let idx = table.slot_of(pid).expect("scheduler: queued process missing");
        let proc = &mut table.procs[idx];
        debug_assert!(proc.state == State::Ready && !proc.is_on_cpu);
        proc.state = State::Running;
        proc.is_on_cpu = true;
        proc.is_spent &= !goes_ahead;
        if proc.aspace.is_some() {
            crate::arch::fp_load(&proc.fp);
        }
        let mach = mach();
        mach.current.store(pid, Ordering::Relaxed);
        mach.preempt_due.store(false, Ordering::Relaxed);
        mach.slice_ticks.store(0, Ordering::Relaxed);
        mach.picked_at.store(now, Ordering::Relaxed);
        Some(Picked { pid, idx, aspace: proc.aspace })
    })
}

/// What a process that has ended leaves for the scheduler to give back, which takes long and
/// so is done with no lock held.  A process holds a saved user state only
/// until its first run, which frees it, so there is one only for a process killed before it ran.
struct Remains {
    stack: Option<KStackHandle>,
    aspace: Option<AddrSpace>,
    user_state: Option<usize>,
}

impl Remains {
    fn give_back(self) {
        if let Some(aspace) = self.aspace {
            aspace_free(aspace);
        }
        if let Some(stack) = self.stack {
            kstack_release(stack);
        }
        if let Some(state) = self.user_state {
            fork_state_free(state);
        }
    }
}

/// Let go of the process `pid`, which has switched away from this CPU and whose space is not
/// loaded here any more.  One that is ready by now goes on the run queue, where any CPU
/// may pick it, and one that sleeps goes there when it is woken.  So the scheduler does
/// not look at either again.  Of one that has ended this returns what is left.
fn leave(pid: Pid) -> Option<Remains> {
    TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("scheduler: process missing");
        let proc = &mut table.procs[idx];
        proc.is_on_cpu = false;
        match proc.state {
            State::Ready => table.runq.push(pid, proc.place),
            State::Dead => {
                return Some(Remains {
                    stack: proc.stack.take(),
                    aspace: proc.aspace.take(),
                    user_state: proc.user_state.take(),
                });
            }
            _ => debug_assert!(proc.state == State::Sleeping),
        }
        None
    })
}

/// Announce the end of the [`Dead`](State::Dead) process `pid`, which has given back all it
/// had.  When it has a parent it becomes a [`Zombie`](State::Zombie), which the parent can
/// collect, and this hold wakes the sleeper of the parent's
/// [`wait_rendez`](Proc::wait_rendez).  Otherwise nobody will collect it, and its slot is free.
fn announce(pid: Pid) {
    TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("scheduler: dead process missing");
        let proc = &mut table.procs[idx];
        debug_assert!(proc.state == State::Dead);
        let parent = proc.parent;
        if parent == 0 {
            proc.vacate();
            return;
        }
        proc.state = State::Zombie;
        let parent = table.slot_of(parent).expect("scheduler: a parent has a slot");
        let sleeper = table.procs[parent].wait_rendez.take_sleeper();
        if sleeper != 0 {
            crate::sleep::wake_process(table, sleeper);
        }
    });
}

/// Do what follows the switch back from the process `pid` to this CPU's scheduler: unload
/// its address space, [`leave`] it, restore the interrupt state `status`, and when it has
/// ended give back what it had and then [`announce`] its end.
pub(super) fn after_switch(pid: Pid, status: IntrStatus) {
    aspace_kernel();
    let remains = leave(pid);
    crate::arch::splx(status);
    if let Some(remains) = remains {
        remains.give_back();
        announce(pid);
    }
}

/// Run the scheduler loop for this CPU: pick the next ready process, or
/// idle when there is none.  The idle runs with interrupts masked, as its
/// contract in [`crate::arch::idle`] says: the wait ends when an interrupt
/// becomes pending, and the scheduler unmasks after it returns so the
/// pending handler runs before the next pick, and no wakeup is lost.
///
/// The address space follows the process: switching to one that has a user
/// address space loads it, and after the switch back the machine's user-address
/// walks are disabled.  So the scheduler, the idle and every kernel process run in the
/// address-space state the kernel boots in, where an access to a low user address faults
/// instead of silently reading or writing some process's user pages, and no CPU has
/// the space of a process that runs, or ends, on another.
/// The floating-point and vector registers of a process with a user address space are
/// loaded with it, and [`sched`] saves them; the kernel does not use them.
///
/// After a switch back from a process that ended, free it first: the
/// process is no longer running on its stack, so it can be freed then, with
/// its stack and address space released outside the table lock and with interrupts
/// enabled, since a large space takes long.  This CPU runs no process before that is done.
/// The scheduler stays on its CPU, so it finds the CPU's state once.
/// Never returns.
pub fn scheduler() -> ! {
    let mach = mach();
    let status = crate::arch::splhi();
    aspace_kernel();
    crate::arch::splx(status);
    loop {
        let status = crate::arch::splhi();
        let Some(next) = pick_next() else {
            crate::arch::idle();
            crate::arch::splx(status);
            continue;
        };
        if let Some(aspace) = next.aspace {
            aspace_switch(aspace);
        }
        // SAFETY: the scheduler's context is this CPU's own, and the pick made the
        // process's context this CPU's until `after_switch`.
        // Interrupts are masked across the switch.
        unsafe { crate::arch::switch(mach.sched_ctx.get(), context(next.idx)) };
        after_switch(next.pid, status);
    }
}
