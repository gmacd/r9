//! Sleeping and wakeup: Plan 9's `sleep`/`wakeup` on a [`Rendez`], the
//! timed sleep [`Rendez::tsleep`], the unconditional [`sleep_ms`], the end of a
//! sleep whose process must not stay asleep, and the hook the timer tick drives
//! to fire pending timeouts.
//!
//! A [`Rendez`] is a sleep point that holds one sleeper at a time, as in
//! Plan 9.  [`Rendez::sleep`] tests its condition and puts the process to
//! sleep in one hold of the process table lock, and [`Rendez::wakeup`]
//! makes the sleeper ready in one hold of the same lock, so a wakeup that
//! runs between the condition test and the switch cannot be lost.  The
//! table lock masks interrupts, so [`Rendez::wakeup`], [`interrupt`] and
//! [`timer_tick`] are safe to call from an interrupt handler.
//!
//! A process may have a reason not to stay asleep, which its table slot holds and
//! [`Proc::must_wake`](crate::proc::Proc::must_wake) tells: that it has been killed, or
//! that a [note](crate::proc::note) is due.  An [`Interruptible`](Wait::Interruptible)
//! sleep ends then, with [`ERR_INTERRUPTED`].  The rules are those of the condition:
//!
//! - The sleeper tests the reason in the hold that puts it to sleep, and whoever
//!   sets the reason calls [`interrupt`] in the hold that sets it.  So either the
//!   sleeper sees the reason and does not sleep, or it is asleep by then and is
//!   woken.
//! - The condition is tested before the reason, each time.  A sleep fails only
//!   when what it waits for is not there, so it never loses what a wakeup told it
//!   of, and a wakeup that comes later finds nobody, as when nobody ever slept.
//! - [`wake_process`] is the one way out of a sleep on a [`Rendez`].  In the hold
//!   that makes the process ready it takes it off its sleep point, which the slot
//!   names, whoever woke it.  So no process is ready and still the sleeper of a
//!   point, a second waker finds no sleeper, and none is queued to run twice.
//!
//! A reason lasts until the process is on its way to user mode, so every such sleep of
//! the call fails.
//!
//! A [`Killable`](Wait::Killable) sleep has only the first of the reasons.  It is for
//! a wait whose interruption costs others something, which is right for a process that
//! dies and not for one that handles a note: the version exchange of a mount.  An
//! [`Uninterrupted`](Wait::Uninterrupted) sleep ignores the reason, for a
//! caller that cannot unwind.  Such a caller says what bounds its wait.
//!
//! A process keeps its pending timed sleep in its process table slot, and
//! the deadlines come from the machine's monotonic clock
//! ([`monotonic_ns`](crate::arch::monotonic_ns)), so the hook scans the
//! process table and allocates nothing.
//!
//! A sleeper's pid and its [`State::Sleeping`](crate::proc::State) state
//! are set and cleared together under the table lock, so a [`Rendez`]'s
//! sleeper field names the process asleep on it whenever that state holds.
//!
//! None of this relies on there being one CPU.  What does is the switch that
//! follows: a process made ready before it has switched out must not be picked by
//! another CPU until its context is saved, however it was woken.

use core::sync::atomic::{AtomicUsize, Ordering};

use crate::arch;
use crate::dev::ERR_INTERRUPTED;
use crate::proc::{self, Pid, SleepPoint, State, with_table};

/// Whether a sleep ends when its process must not stay asleep.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Wait {
    /// It ends, with [`ERR_INTERRUPTED`].
    Interruptible,
    /// It ends so when the process has been killed, and goes on for a note.
    Killable,
    /// It goes on until what it waits for is there.
    Uninterrupted,
}

impl Wait {
    /// Whether the process `pid` must not begin or go on with this sleep.
    pub(crate) fn is_over(self, table: &proc::Table, pid: Pid) -> bool {
        let idx = table.slot_of(pid).expect("sleep: sleeper has no slot");
        self.is_ended_by(&table.procs[idx])
    }

    /// Whether the state of `proc` ends this sleep.
    fn is_ended_by(self, proc: &proc::Proc) -> bool {
        match self {
            Wait::Interruptible => proc.must_wake(),
            Wait::Killable => proc.is_dying(),
            Wait::Uninterrupted => false,
        }
    }
}

/// A sleep point: one process sleeps on it at a time, as in Plan 9.  Its
/// fields are touched only under the process table lock, which
/// [`Rendez::sleep`], [`Rendez::wakeup`] and [`timer_tick`] hold across
/// the whole operation; the atomics make the type sound to share.
///
/// The condition passed to a sleep runs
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
    /// and return once it is, or fail with [`ERR_INTERRUPTED`] once it is not and
    /// the process must not stay asleep.  A [`Rendez::wakeup`] that runs between
    /// the test and the switch still ends the sleep: the test and the sleep
    /// happen in one hold of the process table lock, which [`wakeup`] also
    /// takes.  `cond` runs under that lock, so it keeps to what [`Rendez`]
    /// says a condition may do.
    ///
    /// Panics when called with no process running, when a second process
    /// sleeps on the same [`Rendez`], or when the sleeper's slot is gone.
    pub fn sleep(&self, cond: impl Fn() -> bool) -> crate::Result<()> {
        self.sleep_as(Wait::Interruptible, cond)
    }

    /// Sleep until `cond` is true, as [`Rendez::sleep`] does, whatever happens to
    /// the process meanwhile.
    pub fn sleep_uninterrupted(&self, cond: impl Fn() -> bool) {
        self.sleep_as(Wait::Uninterrupted, cond).expect("nothing interrupts this sleep");
    }

    /// Sleep as [`Rendez::sleep`] does, or as [`Rendez::sleep_uninterrupted`]
    /// does, as `wait` says.
    pub fn sleep_as(&self, wait: Wait, cond: impl Fn() -> bool) -> crate::Result<()> {
        let pid = proc::up().expect("rendez: sleep with no process");
        loop {
            let ended = with_table(|table| {
                if cond() {
                    self.clear_sleeper(pid);
                    return Some(Ok(()));
                }
                if wait.is_over(table, pid) {
                    self.clear_sleeper(pid);
                    return Some(Err(ERR_INTERRUPTED));
                }
                self.put_to_sleep(table, pid, wait);
                None
            });
            if let Some(ended) = ended {
                return ended;
            }
            proc::sched();
        }
    }

    /// Mark the running process `pid` asleep on this point.
    fn put_to_sleep(&self, table: &mut proc::Table, pid: Pid, wait: Wait) {
        sleep_process(table, pid, wait, Some(SleepPoint::new(self)));
        if self.sleeper.swap(pid, Ordering::Relaxed) != 0 {
            panic!("rendez: second sleeper");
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
    /// again.  Nothing else ends it: the deadline bounds the wait.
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
                self.put_to_sleep(table, pid, Wait::Uninterrupted);
                set_timeout(table, pid, deadline);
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

    /// Clear the sleeper field when it still names `pid`.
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

/// Sleep for `ms` milliseconds, without a condition, or fail with
/// [`ERR_INTERRUPTED`] when the process must not stay asleep that long.
/// The deadline comes from the machine's monotonic clock, so the sleep ends
/// at the first tick at or after the deadline, never before.
///
/// Panics when called with no process running.
pub fn sleep_ms(ms: u64) -> crate::Result<()> {
    sleep_ms_as(Wait::Interruptible, ms)
}

/// Sleep for `ms` milliseconds, as [`sleep_ms`] does, whatever happens to the
/// process meanwhile.
pub fn sleep_ms_uninterrupted(ms: u64) {
    sleep_ms_as(Wait::Uninterrupted, ms).expect("nothing interrupts this sleep");
}

fn sleep_ms_as(wait: Wait, ms: u64) -> crate::Result<()> {
    let pid = proc::up().expect("sleep_ms: no process to sleep");
    let deadline = arch::monotonic_ns().wrapping_add(ms.saturating_mul(1_000_000));
    let is_asleep = with_table(|table| {
        if wait.is_over(table, pid) {
            return false;
        }
        sleep_process(table, pid, wait, None);
        set_timeout(table, pid, deadline);
        true
    });
    if is_asleep {
        proc::sched();
    }
    let is_early = !has_passed(deadline, arch::monotonic_ns());
    if is_early && with_table(|table| wait.is_over(table, pid)) {
        return Err(ERR_INTERRUPTED);
    }
    Ok(())
}

/// Whether the clock has reached `deadline` at `now`.
fn has_passed(deadline: u64, now: u64) -> bool {
    now.wrapping_sub(deadline) <= u64::MAX / 2
}

/// The hook the timer tick drives: read the machine's monotonic clock and wake every
/// process whose deadline has passed, and send the alarms that are due.  Safe to call
/// from an interrupt handler; it allocates nothing and scans the process table under
/// its lock.
pub fn timer_tick() {
    with_table(|table| {
        let now = arch::monotonic_ns();
        for idx in 0..table.procs.len() {
            if table.procs[idx].timeout.take_if(|deadline| has_passed(*deadline, now)).is_some() {
                let pid = table.procs[idx].pid;
                wake_process(table, pid);
            }
            proc::note::ring(table, idx, now);
        }
    });
}

/// End the sleep of the process in the slot `idx`, when it is asleep and has a reason
/// that ends that sleep.  Whoever gives a process a reason
/// not to stay asleep calls this in the same hold of the table lock.
pub(crate) fn interrupt(table: &mut proc::Table, idx: usize) {
    let proc = &mut table.procs[idx];
    if proc.state == State::Sleeping && proc.wait.is_ended_by(proc) {
        proc.timeout = None;
        let pid = proc.pid;
        wake_process(table, pid);
    }
}

/// Mark the running process asleep, asserting it is running, in a sleep that
/// `wait` says can be interrupted or not.  `point` is the [`Rendez`] it sleeps on,
/// unless that is the one in its own slot or it sleeps on none.  The sleep
/// points of this module, the wait rendez in a process slot and
/// [`QLock`](crate::qlock::QLock) use it in the one hold of the table
/// lock that puts a process to sleep.
pub(crate) fn sleep_process(
    table: &mut proc::Table,
    pid: Pid,
    wait: Wait,
    point: Option<SleepPoint>,
) {
    let idx = table.slot_of(pid).expect("sleep: sleeper has no slot");
    let proc = &mut table.procs[idx];
    debug_assert!(proc.state == State::Running);
    proc.state = State::Sleeping;
    proc.wait = wait;
    proc.sleep_point = point;
}

/// Make the sleeping process `pid` ready, off the sleep point it sleeps on, and
/// queue it, unless it is no longer asleep.  The sleep points of this module and
/// the wait rendez in a process slot use it in the one hold of the table lock
/// that wakes a sleeper.
pub(crate) fn wake_process(table: &mut proc::Table, pid: Pid) {
    let Some(idx) = table.slot_of(pid) else {
        return;
    };
    let proc = &mut table.procs[idx];
    if proc.state == State::Sleeping {
        proc.wait_rendez.clear_sleeper(pid);
        if let Some(point) = proc.sleep_point.take() {
            // SAFETY: the process stored the pointer as it went to sleep on the
            // point, in a hold of this table lock, and it is taken out in the
            // hold that ends the sleep, so the process is still in the sleep,
            // and the point stays valid until that returns, as `SleepPoint`'s
            // comment says.
            unsafe { &*point.get() }.clear_sleeper(pid);
        }
        proc.state = State::Ready;
        table.runq.push(pid);
    }
}

/// Record the deadline of `pid`'s pending timed sleep.
fn set_timeout(table: &mut proc::Table, pid: Pid, deadline: u64) {
    let idx = table.slot_of(pid).expect("sleep: timed sleeper has no slot");
    table.procs[idx].timeout = Some(deadline);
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
    use crate::proc::{kill_for_test, kproc};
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

        assert_eq!(rendez.sleep(|| true), Ok(()));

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

        assert_eq!(rendez.sleep(|| tests.fetch_add(1, Ordering::Relaxed) > 0), Ok(()));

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
            rendez.put_to_sleep(table, pid, Wait::Interruptible);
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
            rendez.put_to_sleep(table, pid, Wait::Uninterrupted);
            set_timeout(table, pid, 100);
        });

        arch::set_test_monotonic_ns(200);
        timer_tick();

        assert!(!rendez.is_sleeping());
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert!(table.procs[idx].timeout.is_none());
        });
        assert_eq!(rendez.sleep(|| true), Ok(()));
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
            rendez.put_to_sleep(table, pid, Wait::Uninterrupted);
            set_timeout(table, pid, 100);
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
            sleep_process(table, pid, Wait::Interruptible, None);
            set_timeout(table, pid, 100);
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

        assert_eq!(sleep_ms(50), Ok(()));

        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
            assert_eq!(table.procs[idx].timeout, Some(1_000 + 50_000_000));
            assert!(table.procs[idx].sleep_point.is_none());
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

        assert_eq!(sleep_ms(50), Ok(()));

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

    fn state_of(pid: Pid) -> State {
        with_table(|table| table.procs[table.slot_of(pid).expect("a slot")].state)
    }

    /// The number of times `pid` is on the run queue, which this empties.
    fn times_queued(pid: Pid) -> usize {
        core::iter::from_fn(proc::tests::pop_ready).filter(|&ready| ready == pid).count()
    }

    /// Run `sleep` in a new process that is killed at each stop on the way into the
    /// sleep, and then asleep, and give each result to `check`.
    fn killed_at_every_stop<R>(sleep: impl Fn() -> R, check: impl Fn(R)) {
        let _guard = setup();
        for after in 0.. {
            proc::reset_for_test();
            let pid = running_process();
            times_queued(pid);
            let kill = move || {
                kill_for_test(pid);
                assert_ne!(state_of(pid), State::Sleeping, "it sleeps on");
                kill_for_test(pid);
                timer_tick();
            };
            let (result, cut) = arch::preempt_after(after, kill, &sleep);
            check(result);
            let was_woken = usize::from(state_of(pid) == State::Ready);
            assert_eq!(times_queued(pid), was_woken);
            with_table(|table| {
                let proc = &table.procs[table.slot_of(pid).expect("a slot")];
                assert!(proc.sleep_point.is_none() && proc.timeout.is_none());
            });
            if !cut {
                assert!(after > 0 && was_woken == 1);
                return;
            }
        }
    }

    /// A process that is killed before it sleeps, or asleep, comes back with the
    /// error, off its sleep point and on the run queue once.
    #[test]
    fn a_kill_ends_a_sleep_at_every_stop() {
        static POINT: Rendez = Rendez::new();
        arch::set_test_monotonic_ns(0);
        killed_at_every_stop(
            || POINT.sleep(|| false),
            |result| {
                assert_eq!(result, Err(ERR_INTERRUPTED));
                assert!(!POINT.is_sleeping());
                POINT.wakeup();
            },
        );
    }

    /// A kill ends a timed sleep too, but one that is over by then has not failed.
    #[test]
    fn a_kill_ends_a_timed_sleep_at_every_stop() {
        arch::set_test_monotonic_ns(0);
        killed_at_every_stop(|| sleep_ms(50), |result| assert_eq!(result, Err(ERR_INTERRUPTED)));
        let _guard = setup();
        running_process();
        arch::at_next_switch(|| {
            arch::set_test_monotonic_ns(50_000_000);
            timer_tick();
            kill_for_test(1);
        });
        arch::set_test_monotonic_ns(0);
        assert_eq!(sleep_ms(50), Ok(()));
        assert_eq!(state_of(1), State::Ready);
    }

    /// What a sleep waits for comes before a reason not to sleep, and a wakeup and a
    /// kill that both find the sleeper asleep, in either order, make it ready once.
    #[test]
    fn a_wakeup_that_comes_with_the_kill_counts() {
        static POINT: Rendez = Rendez::new();
        static IS_THERE: core::sync::atomic::AtomicBool =
            core::sync::atomic::AtomicBool::new(false);
        let _guard = setup();
        for kill_first in [true, false] {
            proc::reset_for_test();
            let pid = running_process();
            times_queued(pid);
            IS_THERE.store(false, Ordering::Relaxed);
            arch::at_next_switch(move || {
                if kill_first {
                    kill_for_test(pid);
                }
                IS_THERE.store(true, Ordering::Relaxed);
                POINT.wakeup();
                kill_for_test(pid);
            });
            assert_eq!(POINT.sleep(|| IS_THERE.load(Ordering::Relaxed)), Ok(()));
            assert_eq!((state_of(pid), times_queued(pid)), (State::Ready, 1));
            with_table(|table| table.procs[0].state = State::Running);
            mach().current.store(pid, Ordering::Relaxed);
            assert_eq!(POINT.sleep(|| true), Ok(()));
            assert_eq!(POINT.sleep(|| false), Err(ERR_INTERRUPTED));
        }
    }

    /// A kill leaves a sleep that is not interruptible alone, a timed one too, and its
    /// own wakeup ends it.
    #[test]
    fn a_kill_leaves_an_uninterrupted_sleep_alone() {
        static POINT: Rendez = Rendez::new();
        let _guard = setup();
        let pid = running_process();
        arch::set_test_monotonic_ns(0);
        let still_asleep = move || {
            kill_for_test(pid);
            assert_eq!(state_of(pid), State::Sleeping);
        };
        let wakes = move || {
            arch::set_test_monotonic_ns(50_000_000);
            timer_tick();
            assert_eq!(state_of(pid), State::Ready);
        };
        arch::at_next_switch(move || {
            still_asleep();
            wakes();
        });
        sleep_ms_uninterrupted(50);
        with_table(|table| table.procs[0].state = State::Running);
        mach().current.store(pid, Ordering::Relaxed);
        let tests = AtomicUsize::new(0);
        arch::at_next_switch(move || {
            still_asleep();
            POINT.wakeup();
            assert_eq!(state_of(pid), State::Ready);
        });
        POINT.sleep_uninterrupted(|| tests.fetch_add(1, Ordering::Relaxed) > 0);
    }
}
