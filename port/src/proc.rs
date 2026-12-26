//! Kernel processes and the scheduler: the process table, the run queue,
//! and the loop that runs ready processes on each CPU.
//!
//! A fixed table of [`NPROC`] [`Proc`]s and one FIFO run queue sit behind a
//! single interrupt-masking [`IrqLock`], so finding a free slot, queueing a
//! process and picking the next one are atomic against interrupts.
//!
//! Lock rule: the table lock is never held across a context switch, and
//! interrupts are masked across one.  [`kproc`] and [`yield_now`] arrange
//! the process under the lock, drop it, and only then switch; [`sched`]
//! masks interrupts for the whole switch and restores the state it found on
//! whichever side the switch lands.  A context pointer taken from a slot
//! under the lock may still be switched to after the lock is dropped: the
//! table is static memory whose slot states change only under the lock, a
//! slot is freed only after the process that last ran on it has switched
//! away from it, and interrupts are masked across the switch, so no other
//! CPU or interrupt handler can free or reuse the slot while a switch to it
//! is in flight.
//!
//! A process runs with interrupts enabled: the scheduler switches to it
//! with them masked, and [`proc_start`] unmasks them on the process's first
//! run, while [`sched`] restores the enabled state on each switch back.
//! The scheduler idles with interrupts masked: the wait ends when an
//! interrupt becomes pending, and the scheduler unmasks after it returns so
//! the pending handler runs before the next pick.
//!
//! The saved-context type, context creation and switching, kernel stacks
//! and idle come from [`crate::arch`]; that module's comment says why the
//! machine interface is `extern "Rust"` functions rather than a trait.

use core::sync::atomic::Ordering;

use crate::arch::{ArchContext, IntrStatus, KStackHandle, kstack_alloc, kstack_release};
use crate::mach::{NO_PROCESS, mach};
use crate::mcslock::IrqLock;

/// The number of process table slots.
pub const NPROC: usize = 64;

/// The process name, in bytes, held in a fixed array.
const NAME_LEN: usize = 28;

/// A process identifier: never reused while the kernel runs.
pub type Pid = usize;

/// What a process is doing.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum State {
    /// The slot is free for [`kproc`].
    Free,
    /// Queued on the run queue, waiting to run.
    Ready,
    /// Running on its CPU.
    Running,
    /// Asleep on a [`Rendez`](crate::sleep::Rendez) or in a timed sleep,
    /// until a wakeup or a timeout makes it ready again.
    Sleeping,
    /// Returned from its function.  The scheduler frees its stack and slot
    /// after switching away from it, never while running on it.
    Dead,
}

/// One process table slot: the process, its saved context, and its kernel
/// stack.
#[derive(Clone, Copy)]
pub(crate) struct Proc {
    pub(crate) pid: Pid,
    name: [u8; NAME_LEN],
    pub(crate) state: State,
    /// The function the process runs and its argument, kept until the
    /// process first runs.
    entry: Option<(fn(usize), usize)>,
    /// The process's pending timed sleep, set while it sleeps with a
    /// deadline and cleared when the sleep ends or the hook wakes it.
    pub(crate) timeout: Option<Timeout>,
    /// The next waiter behind this process in a
    /// [`QLock`](crate::qlock::QLock) queue, or 0 when this process is the
    /// last waiter or waits on no qlock.
    pub(crate) qnext: Pid,
    ctx: ArchContext,
    stack: Option<KStackHandle>,
}

impl Proc {
    const fn new() -> Proc {
        Proc {
            pid: 0,
            name: [0; NAME_LEN],
            state: State::Free,
            entry: None,
            timeout: None,
            qnext: 0,
            ctx: ArchContext::empty(),
            stack: None,
        }
    }
}

/// The FIFO run queue of ready processes: a ring of pids, the oldest at
/// `head`.  It never holds more than `NPROC` pids, since a process is on
/// the queue only while its slot exists.
pub(crate) struct RunQueue {
    procs: [Pid; NPROC],
    head: usize,
    len: usize,
}

impl RunQueue {
    const fn new() -> RunQueue {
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

/// One pending timed sleep: the deadline on the hook's clock, and the sleep
/// point the process sleeps on when it sleeps on one.  A process has at
/// most one timed sleep, held in its slot under the table lock, so the
/// fields are plain.
#[derive(Clone, Copy)]
pub(crate) struct Timeout {
    pub(crate) deadline: u64,
    pub(crate) rendez: Option<SleepPoint>,
}

/// A sleep point a timed process sleeps on, held as a raw pointer for as
/// long as the process is blocked in the sleep.  The sleep point outlives
/// the sleep: a sleep point on the sleeper's own kernel stack is freed only
/// when the process exits and its slot is freed, and a static sleep point
/// lives as long as the kernel.  The pointer is dereferenced only under the
/// table lock, by [`crate::sleep::timer_tick`] as it wakes the sleeper.
#[derive(Clone, Copy)]
pub(crate) struct SleepPoint(*const crate::sleep::Rendez);

// SAFETY: the pointer names a sleep point that stays valid while a process
// sleeps on it, and the table is only ever touched under its lock, so the
// pointer crosses threads with the table and never races a sleep or a
// wakeup.
unsafe impl Send for SleepPoint {}

impl SleepPoint {
    pub(crate) fn new(rendez: &crate::sleep::Rendez) -> Self {
        SleepPoint(rendez as *const crate::sleep::Rendez)
    }

    /// The sleep point this stands for.
    pub(crate) const fn get(&self) -> *const crate::sleep::Rendez {
        self.0
    }
}

/// The process table and run queue, behind one interrupt-masking lock.
pub(crate) struct Table {
    next_pid: Pid,
    pub(crate) procs: [Proc; NPROC],
    pub(crate) runq: RunQueue,
}

impl Table {
    const fn new() -> Table {
        Table { next_pid: 1, procs: [Proc::new(); NPROC], runq: RunQueue::new() }
    }

    /// The slot of the first free process, or `None` when the table is
    /// full.
    fn free_slot(&self) -> Option<usize> {
        self.procs.iter().position(|proc| proc.state == State::Free)
    }

    /// The slot holding `pid`, or `None` when no live process holds it.
    pub(crate) fn slot_of(&self, pid: Pid) -> Option<usize> {
        self.procs.iter().position(|proc| proc.pid == pid)
    }
}

static TABLE: IrqLock<Table> = IrqLock::new("procs", Table::new());

/// Run `f` with the process table, under its lock and with interrupts
/// masked.  The sleeping operations in [`crate::sleep`] arrange a process's
/// state and their own wait records in one hold of this lock, so a wakeup
/// cannot run between the condition test and the process going to sleep.
/// Callers must not switch context or block inside `f`.
pub(crate) fn with_table<R>(f: impl FnOnce(&mut Table) -> R) -> R {
    TABLE.with(f)
}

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
        proc.state = State::Ready;
        proc.entry = Some((entry, arg));
        proc.timeout = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        crate::arch::context_new(&mut proc.ctx, stack, proc_start);

        table.runq.push(pid);
        pid
    })
}

/// The process running on this CPU, or `None` when the scheduler itself is
/// running.
pub fn up() -> Option<Pid> {
    let current = mach().current.load(Ordering::Relaxed);
    if current == NO_PROCESS { None } else { Some(current) }
}

/// Whether the process `pid` has exited: true once it is dead, and once
/// the scheduler has freed its slot.  A pid that was never live also
/// reports dead.
pub fn is_dead(pid: Pid) -> bool {
    TABLE.with(|table| match table.slot_of(pid) {
        None => true,
        Some(idx) => table.procs[idx].state == State::Dead,
    })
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

/// The entry every kernel process starts on: it runs the process's function
/// and then exits.  The scheduler has set this CPU's current process before
/// switching here, so the function and argument are found through [`up`].
/// The scheduler switches here with interrupts masked; a process runs with
/// them enabled, and [`sched`] restores the enabled state on each switch
/// back to the scheduler.
extern "C" fn proc_start() -> ! {
    crate::arch::splx(IntrStatus::Enabled);

    let pid = up().expect("proc_start: no current process");
    let (entry, arg) = TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("proc_start: unknown process");
        table.procs[idx].entry.expect("proc_start: process without an entry")
    });
    entry(arg);
    exit(pid);
}

/// Mark the running process dead.  A dead process is never queued again;
/// the scheduler frees its slot and stack after switching away from it.
fn mark_dead(pid: Pid) {
    TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("mark_dead: unknown process");
        table.procs[idx].state = State::Dead;
    });
}

/// Exit the running process: mark it dead and switch to the scheduler.
/// This never returns.
fn exit(pid: Pid) -> ! {
    mark_dead(pid);
    sched();
    unreachable!("exit: a dead process was scheduled again");
}

/// Pop the oldest ready process, mark it running and the current process
/// of this CPU, and return its pid, or `None` when the run queue is empty.
fn pick_next() -> Option<Pid> {
    let mach = mach();
    TABLE.with(|table| {
        let pid = table.runq.pop()?;
        let idx = table.slot_of(pid).expect("scheduler: queued process missing");
        let proc = &mut table.procs[idx];
        debug_assert!(proc.state == State::Ready);
        proc.state = State::Running;
        mach.current.store(pid, Ordering::Relaxed);
        Some(pid)
    })
}

/// Free a dead process's slot after the scheduler has switched away from
/// it, and return its kernel stack for the caller to release outside the
/// table lock.  A process that is not dead keeps its slot.
fn reap(pid: Pid) -> Option<KStackHandle> {
    TABLE.with(|table| {
        let idx = table.slot_of(pid)?;
        let proc = &mut table.procs[idx];
        if proc.state != State::Dead {
            return None;
        }
        let stack = proc.stack.take();
        proc.pid = 0;
        proc.state = State::Free;
        stack
    })
}

/// Run the scheduler loop for this CPU: pick the next ready process, or
/// idle when there is none.  The idle runs with interrupts masked, as its
/// contract in [`crate::arch::idle`] says: the wait ends when an interrupt
/// becomes pending, and the scheduler unmasks after it returns so the
/// pending handler runs before the next pick, and no wakeup is lost.  After
/// a switch back from a process, free it first when it exited: the process
/// is no longer running on its stack, so it can be freed then, with the
/// stack released outside the table lock.  Never returns.
pub fn scheduler() -> ! {
    let mach = mach();
    loop {
        let status = crate::arch::splhi();
        let Some(pid) = pick_next() else {
            crate::arch::idle();
            crate::arch::splx(status);
            continue;
        };

        let ctx = TABLE.with(|table| {
            let idx = table.slot_of(pid).expect("scheduler: process missing");
            &raw mut table.procs[idx].ctx
        });
        // SAFETY: the scheduler's context is this CPU's own, and `ctx` is
        // the picked process's context, valid until the switch completes.
        // Interrupts are masked across the switch.
        unsafe { crate::arch::switch(mach.sched_ctx.get(), ctx) };

        if let Some(stack) = reap(pid) {
            kstack_release(stack);
        }
        crate::arch::splx(status);
    }
}

/// The lock the tests of this crate's process table take, so the tests
/// that share the one static table and this CPU's [`Mach`] run one at a
/// time.  The tests in [`crate::sleep`] and [`crate::qlock`] take it too.
#[cfg(test)]
pub(crate) static TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Take [`TEST_LOCK`], recovering a guard even when an earlier test
/// panicked while holding it.
#[cfg(test)]
pub(crate) fn lock_for_test() -> std::sync::MutexGuard<'static, ()> {
    match TEST_LOCK.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    }
}

/// Put the table back to its boot state: every slot free, an empty run
/// queue, pids starting again at one, and this CPU with no current
/// process.
#[cfg(test)]
pub(crate) fn reset_for_test() {
    TABLE.with(|table| {
        *table = Table::new();
    });
    mach().current.store(NO_PROCESS, Ordering::Relaxed);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn noop(_arg: usize) {}

    /// `kproc` gives each process a new pid, a free slot in the ready state
    /// and the name it was given.
    #[test]
    fn kproc_allocates_slots_and_names() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let b = kproc("b", noop, 0);
        assert_eq!(a, 1);
        assert_eq!(b, 2);

        TABLE.with(|table| {
            assert_eq!(table.runq.len, 2);
            for (idx, proc) in table.procs.iter().enumerate() {
                match proc.pid {
                    0 => assert_eq!(proc.state, State::Free),
                    pid if pid == a || pid == b => {
                        assert_eq!(proc.state, State::Ready);
                        assert_eq!(idx, if pid == a { 0 } else { 1 });
                    }
                    other => panic!("unexpected pid {other}"),
                }
            }
            assert_eq!(&table.procs[0].name[..1], b"a");
            assert_eq!(&table.procs[1].name[..1], b"b");
        });

        reset_for_test();
    }

    /// A name longer than [`NAME_LEN`] is truncated, not rejected.
    #[test]
    fn kproc_truncates_long_names() {
        let _guard = lock_for_test();
        reset_for_test();

        let long = "x".repeat(NAME_LEN + 10);
        let pid = kproc(&long, noop, 0);
        TABLE.with(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(&table.procs[idx].name[..], &long.as_bytes()[..NAME_LEN]);
        });

        reset_for_test();
    }

    /// The table holds [`NPROC`] processes; the next `kproc` panics.
    #[test]
    #[should_panic(expected = "kproc: out of processes")]
    fn kproc_panics_when_the_table_is_full() {
        let _guard = lock_for_test();
        reset_for_test();

        for _ in 0..NPROC {
            kproc("p", noop, 0);
        }
        kproc("overflow", noop, 0);
    }

    /// The run queue hands processes out oldest first, and the pick marks
    /// the process running and current.
    #[test]
    fn run_queue_is_fifo() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let b = kproc("b", noop, 0);
        let c = kproc("c", noop, 0);

        assert_eq!(pick_next(), Some(a));
        assert_eq!(pick_next(), Some(b));
        assert_eq!(pick_next(), Some(c));
        assert_eq!(pick_next(), None);
        assert_eq!(up(), Some(c));

        TABLE.with(|table| {
            assert_eq!(table.runq.len, 0);
            assert_eq!(table.procs[0].state, State::Running);
        });

        reset_for_test();
    }

    /// `yield_now` puts the caller back on the run queue behind the
    /// processes already there.  The test build's context switch does
    /// nothing, so the caller simply carries on after yielding.
    #[test]
    fn yield_now_requeues_the_caller() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let b = kproc("b", noop, 0);

        assert_eq!(pick_next(), Some(a));
        yield_now();
        assert_eq!(pick_next(), Some(b));
        yield_now();
        assert_eq!(pick_next(), Some(a));
        assert_eq!(pick_next(), Some(b));
        assert_eq!(pick_next(), None);

        reset_for_test();
    }

    /// A process switching to the scheduler leaves this CPU with no current
    /// process: on the scheduler side [`up`] reports `None` until the
    /// scheduler picks the next process.
    #[test]
    fn sched_clears_the_current_process() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        assert_eq!(pick_next(), Some(a));
        assert_eq!(up(), Some(a));

        sched();
        assert_eq!(up(), None);

        reset_for_test();
    }

    /// A process that exits becomes dead, the reap frees its slot and
    /// returns its stack, and the next `kproc` reuses the slot.
    #[test]
    fn slot_is_reused_after_exit() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let stack = TABLE.with(|table| table.procs[0].stack.expect("process has a stack"));
        assert_eq!(pick_next(), Some(a));

        mark_dead(a);
        assert_eq!(reap(a), Some(stack));

        TABLE.with(|table| {
            assert_eq!(table.procs[0].state, State::Free);
            assert_eq!(table.procs[0].pid, 0);
        });

        let b = kproc("b", noop, 0);
        assert_ne!(b, a);
        TABLE.with(|table| {
            assert_eq!(table.procs[0].pid, b);
            assert_eq!(table.procs[0].state, State::Ready);
        });

        reset_for_test();
    }
}
