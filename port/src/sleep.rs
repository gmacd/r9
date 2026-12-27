//! Sleeping and wakeup: Plan 9's `sleep`/`wakeup` on a [`Rendez`], the
//! timed sleep [`Rendez::tsleep`], the unconditional [`sleep_ms`], and the
//! hook the timer tick drives to fire pending timeouts.
//!
//! A [`Rendez`] is a sleep point that holds one sleeper at a time, as in
//! Plan 9.  [`Rendez::sleep`] tests its condition and puts the process to
//! sleep in one hold of the process table lock, and [`Rendez::wakeup`]
//! makes the sleeper ready in one hold of the same lock, so a wakeup that
//! runs between the condition test and the switch cannot be lost.  The
//! table lock masks interrupts, so [`Rendez::wakeup`] and [`timer_tick`]
//! are safe to call from an interrupt handler.
//!
//! A process keeps its pending timed sleep in its process table slot, and
//! the deadlines come from the machine's monotonic clock
//! ([`monotonic_ns`](crate::arch::monotonic_ns)), so the hook scans the
//! process table and allocates nothing.
//!
//! A sleeper's pid and its [`State::Sleeping`](crate::proc::State) state
//! are set and cleared together under the table lock, so a [`Rendez`]'s
//! sleeper field names the process asleep on it whenever that state holds.

use core::sync::atomic::{AtomicUsize, Ordering};

use crate::arch;
use crate::proc::{self, Pid, SleepPoint, State, with_table};

/// A sleep point: one process sleeps on it at a time, as in Plan 9.  Its
/// fields are touched only under the process table lock, which
/// [`Rendez::sleep`], [`Rendez::wakeup`] and [`timer_tick`] hold across
/// the whole operation; the atomics make the type sound to share.
///
/// The condition passed to [`Rendez::sleep`] and [`Rendez::tsleep`] runs
/// under the process table lock, so it must not sleep, take a
/// [`QLock`](crate::qlock::QLock), or call into [`crate::proc`]: doing so
/// sleeps or switches with the lock held, or takes it a second time.  It
/// may take an [`IrqLock`](crate::mcslock::IrqLock) whose holders never
/// take the process table lock or wake anyone.
pub struct Rendez {
    /// The pid of the one process sleeping here, or 0 when none does.
    sleeper: AtomicUsize,
}

impl Rendez {
    /// A sleep point with no sleeper.
    pub const fn new() -> Self {
        Self { sleeper: AtomicUsize::new(0) }
    }

    /// Sleep until `cond` is true, switching to the scheduler in between,
    /// and return once it is.  A [`Rendez::wakeup`] that runs between the
    /// test and the switch still ends the sleep: the test and the sleep
    /// happen in one hold of the process table lock, which [`wakeup`] also
    /// takes.  `cond` runs under that lock, so it keeps to what [`Rendez`]
    /// says a condition may do.
    ///
    /// Panics when called with no process running, when a second process
    /// sleeps on the same [`Rendez`], or when the sleeper's slot is gone.
    pub fn sleep(&self, cond: impl Fn() -> bool) {
        let pid = proc::up().expect("rendez: sleep with no process");
        loop {
            let asleep = with_table(|table| {
                if cond() {
                    self.clear_sleeper(pid);
                    return false;
                }
                sleep_process(table, pid);
                if self.sleeper.swap(pid, Ordering::Relaxed) != 0 {
                    panic!("rendez: second sleeper");
                }
                true
            });
            if !asleep {
                return;
            }
            proc::sched();
        }
    }

    /// Make the process sleeping here ready to run, whether called from a
    /// process or from an interrupt handler.  Does nothing when no process
    /// sleeps here, and leaves a sleeper the timeout hook already woke
    /// alone.
    pub fn wakeup(&self) {
        with_table(|table| {
            let pid = self.take_sleeper();
            if pid != 0 {
                wake_process(table, pid);
            }
        });
    }

    /// Put `pid` in the sleeper field and return the pid that slept here
    /// before, or 0 when no process did: a caller that already holds the
    /// process table lock uses this to sleep on this point, and a pid it
    /// gets back names a second sleeper the caller must reject.  The
    /// caller marks the process asleep with [`sleep_process`] in the same
    /// hold.
    pub(crate) fn swap_sleeper(&self, pid: Pid) -> Pid {
        self.sleeper.swap(pid, Ordering::Relaxed)
    }

    /// Take the sleeper out of this point, returning its pid, or 0 when no
    /// process sleeps here: a caller that already holds the process table
    /// lock uses this to wake the sleeper with [`wake_process`] in the same
    /// hold.
    pub(crate) fn take_sleeper(&self) -> Pid {
        self.sleeper.swap(0, Ordering::Relaxed)
    }

    /// Whether a process sleeps here.  The answer is only as fresh as the
    /// last hold of the table lock, so it is a hint for a caller waiting
    /// for a sleeper to arrive, not a synchronisation point.
    pub fn is_sleeping(&self) -> bool {
        self.sleeper.load(Ordering::Relaxed) != 0
    }

    /// Sleep until `cond` is true or `ms` milliseconds have passed, and
    /// return whether `cond` is true.  The deadline comes from the
    /// machine's monotonic clock, so the sleep ends at the first tick at
    /// or after the deadline, never before.  A [`Rendez::wakeup`] that runs
    /// before the deadline ends the sleep early, and the loop tests `cond`
    /// again.
    ///
    /// Panics when called with no process running, or when a second process
    /// sleeps on the same [`Rendez`].
    pub fn tsleep(&self, cond: impl Fn() -> bool, ms: u64) -> bool {
        let pid = proc::up().expect("tsleep: no process to sleep");
        let deadline = arch::monotonic_ns().wrapping_add(ms.saturating_mul(1_000_000));
        let mut registered = false;
        loop {
            let outcome = with_table(|table| {
                if cond() {
                    clear_timeout(table, pid);
                    self.clear_sleeper(pid);
                    return Outcome::Cond;
                }
                if registered && !has_timeout(table, pid) {
                    self.clear_sleeper(pid);
                    return Outcome::TimedOut;
                }
                sleep_process(table, pid);
                if self.sleeper.swap(pid, Ordering::Relaxed) != 0 {
                    panic!("tsleep: second sleeper");
                }
                set_timeout(table, pid, deadline, Some(SleepPoint::new(self)));
                registered = true;
                Outcome::Asleep
            });
            match outcome {
                Outcome::Cond => return true,
                Outcome::TimedOut => return false,
                Outcome::Asleep => proc::sched(),
            }
        }
    }

    /// Clear the sleeper field when it still names `pid`, on the paths
    /// that end a timed sleep without a [`wakeup`] having done it.
    fn clear_sleeper(&self, pid: Pid) {
        self.sleeper.compare_exchange(pid, 0, Ordering::Relaxed, Ordering::Relaxed).ok();
    }
}

impl Default for Rendez {
    fn default() -> Self {
        Self::new()
    }
}

/// What one hold of the table lock in [`Rendez::tsleep`] decided.
enum Outcome {
    /// The condition is true; the sleep ends.
    Cond,
    /// The timeout hook already woke the process; the sleep ends.
    TimedOut,
    /// The process went to sleep; switch to the scheduler.
    Asleep,
}

/// Sleep for `ms` milliseconds, without a condition, and return nothing.
/// The deadline comes from the machine's monotonic clock, so the sleep ends
/// at the first tick at or after the deadline, never before.
///
/// Panics when called with no process running.
pub fn sleep_ms(ms: u64) {
    let pid = proc::up().expect("sleep_ms: no process to sleep");
    let deadline = arch::monotonic_ns().wrapping_add(ms.saturating_mul(1_000_000));
    with_table(|table| {
        sleep_process(table, pid);
        set_timeout(table, pid, deadline, None);
    });
    proc::sched();
}

/// The hook the timer tick drives: read the machine's monotonic clock and
/// wake every process whose deadline has passed, clearing the sleep point
/// it sleeps on as it does.  Safe to call from an interrupt handler; it
/// allocates nothing and scans the process table under its lock.
pub fn timer_tick() {
    with_table(|table| {
        let now = arch::monotonic_ns();
        let mut idx = 0;
        while idx < table.procs.len() {
            let Some(timeout) = table.procs[idx].timeout else {
                idx += 1;
                continue;
            };
            if now.wrapping_sub(timeout.deadline) > u64::MAX / 2 {
                idx += 1;
                continue;
            }
            table.procs[idx].timeout = None;
            let pid = table.procs[idx].pid;
            if let Some(rendez) = timeout.rendez {
                // SAFETY: the pointer names the sleep point this process
                // sleeps on: `tsleep` stored it under this same table lock
                // when the process went to sleep, and the sleep point stays
                // valid while the process is blocked in the sleep, as
                // `SleepPoint`'s comment says.
                let rendez = unsafe { &*rendez.get() };
                rendez.clear_sleeper(pid);
            }
            wake_process(table, pid);
            idx += 1;
        }
    });
}

/// Mark the running process asleep, asserting it is running.  The sleep
/// points of this module and the wait rendez in a process slot
/// ([`Rendez`](crate::proc::Proc)) use it in the one hold of the table
/// lock that puts a process to sleep.
pub(crate) fn sleep_process(table: &mut proc::Table, pid: Pid) {
    let idx = table.slot_of(pid).expect("sleep: sleeper has no slot");
    debug_assert!(table.procs[idx].state == State::Running);
    table.procs[idx].state = State::Sleeping;
}

/// Make the sleeping process `pid` ready and queue it, unless it is no
/// longer asleep.  The sleep points of this module and the wait rendez in
/// a process slot use it in the one hold of the table lock that wakes a
/// sleeper.
pub(crate) fn wake_process(table: &mut proc::Table, pid: Pid) {
    let Some(idx) = table.slot_of(pid) else {
        return;
    };
    if table.procs[idx].state == State::Sleeping {
        table.procs[idx].state = State::Ready;
        table.runq.push(pid);
    }
}

/// Record `pid`'s pending timed sleep: the deadline, and the sleep point
/// when the process sleeps on a [`Rendez`].
fn set_timeout(table: &mut proc::Table, pid: Pid, deadline: u64, rendez: Option<SleepPoint>) {
    let idx = table.slot_of(pid).expect("sleep: timed sleeper has no slot");
    table.procs[idx].timeout = Some(proc::Timeout { deadline, rendez });
}

/// Remove `pid`'s pending timed sleep, if it has one.
fn clear_timeout(table: &mut proc::Table, pid: Pid) {
    let Some(idx) = table.slot_of(pid) else {
        return;
    };
    table.procs[idx].timeout = None;
}

/// Whether `pid` has a pending timed sleep.
fn has_timeout(table: &mut proc::Table, pid: Pid) -> bool {
    let Some(idx) = table.slot_of(pid) else {
        return false;
    };
    table.procs[idx].timeout.is_some()
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::mach;
    use crate::proc::kproc;
    use core::sync::atomic::AtomicUsize;
    use std::sync::MutexGuard;

    fn noop(_arg: usize) {}

    /// Take the crate's table lock and put the table back to its boot
    /// state, so each test starts from a clean table.
    fn setup() -> MutexGuard<'static, ()> {
        let guard = crate::proc::lock_for_test();
        crate::proc::reset_for_test();
        guard
    }

    /// A process in the table, marked running and made this CPU's current
    /// process.  The test build's switch does nothing, so the test sets
    /// the state the scheduler would set when it picks the process.
    fn running_process() -> Pid {
        let pid = kproc("test", noop, 0);
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            table.procs[idx].state = State::Running;
        });
        mach().current.store(pid, Ordering::Relaxed);
        pid
    }

    /// `sleep` returns at once when the condition is already true, and
    /// the process stays running and unrecorded.
    #[test]
    fn sleep_returns_at_once_when_the_condition_is_true() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();

        rendez.sleep(|| true);

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Running);
        });
    }

    /// `sleep` puts the process to sleep and returns once the condition
    /// turns true.  The test build's switch does nothing, so the process
    /// is left asleep in the table; the sleep point is clear again once
    /// `sleep` returns.
    #[test]
    fn sleep_sleeps_until_the_condition_turns_true() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();
        let tests = AtomicUsize::new(0);

        rendez.sleep(|| tests.fetch_add(1, Ordering::Relaxed) > 0);

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
        });
    }

    /// `wakeup` with no sleeper does nothing to any process.
    #[test]
    fn wakeup_with_no_sleeper_does_nothing() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();

        rendez.wakeup();

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Running);
        });
    }

    /// `wakeup` makes the recorded sleeper ready and clears the sleep
    /// point.  The test builds the sleeping state by hand, since the
    /// fake switch cannot run the sleeper to the point where it sleeps.
    #[test]
    fn wakeup_makes_the_sleeper_ready() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();
        with_table(|table| {
            sleep_process(table, pid);
            rendez.sleeper.store(pid, Ordering::Relaxed);
        });

        rendez.wakeup();

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
        });
    }

    /// `tsleep` returns true at once when the condition is already true,
    /// and records no timeout.
    #[test]
    fn tsleep_returns_true_at_once_when_the_condition_is_true() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();

        assert!(rendez.tsleep(|| true, 50));

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert!(table.procs[idx].timeout.is_none());
            assert_eq!(table.procs[idx].state, State::Running);
        });
    }

    /// `tsleep` records a timeout while asleep, cancels it when the
    /// condition turns true, and returns whether the condition held.  The
    /// fake switch does nothing, so the test runs the condition false
    /// once and true on the loop's second pass.
    #[test]
    fn tsleep_sleeps_until_the_condition_turns_true() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();
        let tests = AtomicUsize::new(0);

        assert!(rendez.tsleep(|| tests.fetch_add(1, Ordering::Relaxed) > 0, 50));

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert!(table.procs[idx].timeout.is_none());
        });
    }

    /// A timed sleep that ends by timeout leaves no sleeper behind: the
    /// hook clears the sleep point as it wakes the process, so a second
    /// process can sleep on the same point right away.  The fake switch
    /// cannot run the hook between the sleep and the loop, so the test
    /// builds that state by hand.
    #[test]
    fn a_timed_out_sleeper_leaves_no_sleeper_behind() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();
        with_table(|table| {
            sleep_process(table, pid);
            set_timeout(table, pid, 100, Some(SleepPoint::new(&rendez)));
            rendez.sleeper.store(pid, Ordering::Relaxed);
        });

        arch::set_test_monotonic_ns(200);
        timer_tick();

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert!(table.procs[idx].timeout.is_none());
        });
        rendez.sleep(|| true);
    }

    /// A wakeup that runs after the timeout hook has woken the sleeper
    /// leaves it alone: the hook wakes the process and clears the sleep
    /// point, and the wakeup finds no sleeper to make ready.
    #[test]
    fn wakeup_after_the_hook_leaves_the_woken_sleeper_alone() {
        let _guard = setup();
        let pid = running_process();
        let rendez = Rendez::new();
        with_table(|table| {
            sleep_process(table, pid);
            set_timeout(table, pid, 100, Some(SleepPoint::new(&rendez)));
            rendez.sleeper.store(pid, Ordering::Relaxed);
        });

        arch::set_test_monotonic_ns(200);
        timer_tick();
        rendez.wakeup();

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert!(table.procs[idx].timeout.is_none());
        });
    }

    /// `timer_tick` wakes a sleeper whose deadline has passed and removes
    /// its timeout, and leaves a sleeper whose deadline has not.
    #[test]
    fn timer_tick_wakes_only_the_expired() {
        let _guard = setup();
        let pid = running_process();
        with_table(|table| {
            sleep_process(table, pid);
            set_timeout(table, pid, 100, None);
        });

        arch::set_test_monotonic_ns(50);
        timer_tick();
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
            assert!(table.procs[idx].timeout.is_some());
        });

        arch::set_test_monotonic_ns(200);
        timer_tick();
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert!(table.procs[idx].timeout.is_none());
        });
    }

    /// `sleep_ms` puts the process to sleep with a timeout and returns
    /// when the hook wakes it.  The fake switch does nothing, so the test
    /// checks the table the sleep left behind and wakes it by hand.
    #[test]
    fn sleep_ms_sleeps_until_the_hook_wakes_it() {
        let _guard = setup();
        let pid = running_process();
        arch::set_test_monotonic_ns(1_000);

        sleep_ms(50);

        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            let timeout = table.procs[idx].timeout.expect("process has a timeout");
            assert_eq!(table.procs[idx].state, State::Sleeping);
            assert_eq!(timeout.deadline, 1_000 + 50_000_000);
            assert!(timeout.rendez.is_none());
        });

        arch::set_test_monotonic_ns(1_000 + 50_000_000);
        timer_tick();
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert!(table.procs[idx].timeout.is_none());
        });
    }

    /// A sleep asked for just after a tick is not woken by the next tick
    /// while its deadline has not passed: the deadline is the clock at the
    /// ask, not the last tick's, so a tick before the deadline leaves the
    /// sleeper asleep and the first tick at or after it wakes the process.
    #[test]
    fn a_tick_before_the_deadline_does_not_wake_the_sleeper() {
        let _guard = setup();
        let pid = running_process();
        let start = 1_000_000_000;
        arch::set_test_monotonic_ns(start);

        sleep_ms(50);

        arch::set_test_monotonic_ns(start + 49_000_000);
        timer_tick();
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
            assert!(table.procs[idx].timeout.is_some());
        });

        arch::set_test_monotonic_ns(start + 50_000_000);
        timer_tick();
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert!(table.procs[idx].timeout.is_none());
        });
    }
}
