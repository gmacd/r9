//! `QLock<T>`: a sleeping lock for code that may hold a lock across a
//! sleep, as in Plan 9.  [`QLock::with`] runs a closure with exclusive
//! access to the value; a process that finds the lock held joins a FIFO
//! queue of waiters and sleeps until the lock is free and it is at the
//! head of the queue, and the holder's release wakes the head waiter.
//!
//! The queue is a link field in the process table: each waiter's slot
//! names the waiter behind it, and the lock holds only the head and the
//! tail.  A process waits on at most one qlock, so one link field is
//! enough, the queue has no set limit, and queueing allocates nothing.
//! Waiters are marked asleep and woken under the process table lock, so
//! no sleep point is needed and a wakeup cannot be lost between the queue
//! and the sleep.
//!
//! Lock rule: the qlock's own lock is taken before the process table
//! lock, and never the other way round.  A waiter is queued and marked
//! asleep in one hold that nests the table lock inside the qlock's lock,
//! so a release cannot wake a waiter that has not gone to sleep yet, and
//! nothing that holds the table lock ever takes a qlock's lock, so the
//! two locks cannot deadlock.
//!
//! # Interruption
//!
//! [`QLock::with_interruptible`] is for a lock that is held across a sleep with no
//! bound, such as a read of an empty pipe: a waiter that must not stay asleep, as
//! [`crate::sleep`] says, leaves the queue and fails.  [`QLock::with`] waits for its
//! turn whatever happens, so it is for a lock whose holders are all done soon.
//!
//! A queued waiter runs again for one of two reasons: a release found it at the head,
//! or it was interrupted.  It does not ask which.  In one hold of the qlock's lock it
//! takes the lock when it is at the head and the lock is free, and otherwise
//! unlinks itself:
//!
//! - No turn is lost.  A free lock with a queue has a head that was made ready and
//!   has not run yet: the release that freed the lock woke it, or found it
//!   woken by an interruption.  It is the only one that can take the lock, and it
//!   does, interrupted or not, so it hands on the turn with its own release.  One
//!   that leaves is behind that head, or leaves a lock that is held, whose release
//!   looks at the head there is by then.
//! - No turn goes to a process that has left, and none that has left holds the lock:
//!   both the queue and the held flag change only in holds of the qlock's lock, and
//!   a waiter is in the queue until the hold in which it takes the lock or
//!   leaves.
//! - No interruption is lost.  A waiter tests for one in the hold of the table lock
//!   that puts it to sleep, as every sleeper does.
//!
//! A process that has its turn when it is interrupted goes on with the lock, and its
//! next sleep fails.  None of this relies on there being one CPU.

use core::cell::UnsafeCell;

use crate::dev::ERR_INTERRUPTED;
use crate::lock::IrqLock;
use crate::proc::{self, Pid, State, with_table};
use crate::sleep::{Wait, sleep_process};

/// The qlock's held flag and the head and tail of its FIFO queue of
/// waiter pids, behind an interrupt-masking lock.  A waiter joins at the
/// tail and leaves by taking the lock at the head, or from anywhere when it is
/// interrupted; the links between waiters live in the process table.
struct Inner {
    held: bool,
    head: Pid,
    tail: Pid,
}

impl Inner {
    const fn new() -> Inner {
        Inner { held: false, head: 0, tail: 0 }
    }

    /// Take the waiter `pid` out of the queue.
    fn unlink(&mut self, table: &mut proc::Table, pid: Pid) {
        let next = next_of(table, pid);
        let mut before = 0;
        let mut at = self.head;
        while at != pid {
            assert!(at != 0, "qlock: waiter not in the queue");
            before = at;
            at = next_of(table, at);
        }
        if before == 0 {
            self.head = next;
        } else {
            set_next(table, before, next);
        }
        if next == 0 {
            self.tail = before;
        }
        set_next(table, pid, 0);
    }
}

/// The waiter behind the waiter `pid`, or 0.
fn next_of(table: &proc::Table, pid: Pid) -> Pid {
    table.procs[table.slot_of(pid).expect("qlock: waiter has no slot")].qnext
}

fn set_next(table: &mut proc::Table, pid: Pid, next: Pid) {
    let idx = table.slot_of(pid).expect("qlock: waiter has no slot");
    table.procs[idx].qnext = next;
}

/// A sleeping lock over a value: [`QLock::with`] runs `f` with exclusive
/// access to it, sleeping rather than spinning when the lock is held.
/// The lock is not reentrant, and a panic inside `f` leaves it held.
pub struct QLock<T> {
    data: UnsafeCell<T>,
    inner: IrqLock<Inner>,
}

// SAFETY: the value is reached only through `QLock::with`, which hands it
// to `f` while the lock is held, so no two callers hold a reference to it
// at once, and the qlock's lock makes the held flag and the queue ends
// sound to share.  `T: Send` lets the value be reached from any CPU, and
// `T: Sync` lets the shared references the lock's own code holds be
// shared.
unsafe impl<T: Send + Sync> Sync for QLock<T> {}

impl<T> QLock<T> {
    /// A lock over `value`, free and with no waiters.
    pub const fn new(value: T) -> Self {
        QLock { data: UnsafeCell::new(value), inner: IrqLock::new("qlock", Inner::new()) }
    }

    /// Run `f` with exclusive access to the value, sleeping until the lock
    /// is free and this process is at the head of the queue, and release
    /// the lock once `f` returns.  `f` may sleep.
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        self.acquire(Wait::Uninterrupted).expect("nothing interrupts this wait");
        // SAFETY: the lock is held, so no other caller is inside `f` and no
        // other reference to the value exists while `f` runs, and `f` does
        // not move the value out of the cell.
        let result = unsafe { f(&mut *self.data.get()) };
        self.release();
        result
    }

    /// Run `f` as [`QLock::with`] does, or fail with [`ERR_INTERRUPTED`], without
    /// running it, when the process must not stay asleep and the lock is not free.
    pub fn with_interruptible<R>(
        &self,
        f: impl FnOnce(&mut T) -> crate::Result<R>,
    ) -> crate::Result<R> {
        self.with_as(Wait::Interruptible, f)
    }

    /// Run `f` as [`QLock::with_interruptible`] does, or wait as [`QLock::with`]
    /// does, as `wait` says.
    pub fn with_as<R>(
        &self,
        wait: Wait,
        f: impl FnOnce(&mut T) -> crate::Result<R>,
    ) -> crate::Result<R> {
        self.acquire(wait)?;
        // SAFETY: as in `with`: the lock is held.
        let result = unsafe { f(&mut *self.data.get()) };
        self.release();
        result
    }

    /// Run `f` as [`QLock::with`] does when the lock is free and nobody waits
    /// for it, and otherwise give `None` without sleeping.
    pub fn try_with<R>(&self, f: impl FnOnce(&mut T) -> R) -> Option<R> {
        let taken = self.inner.with(|inner| {
            let is_free = !inner.held && inner.head == 0;
            inner.held |= is_free;
            is_free
        });
        if !taken {
            return None;
        }
        // SAFETY: as in `with`: the lock is held.
        let result = unsafe { f(&mut *self.data.get()) };
        self.release();
        Some(result)
    }

    /// Whether a process holds the lock, for a test that must not wait for it.
    #[cfg(test)]
    pub(crate) fn is_held(&self) -> bool {
        self.inner.with(|inner| inner.held)
    }

    /// Take the free lock for a process that a test does without.
    #[cfg(test)]
    pub(crate) fn hold_for_test(&self) {
        self.inner.with(|inner| assert!(!core::mem::replace(&mut inner.held, true)));
    }

    /// Free the lock that [`hold_for_test`](QLock::hold_for_test) took.
    #[cfg(test)]
    pub(crate) fn release_for_test(&self) {
        self.release();
    }

    /// Have the waiter `pid`, which a test unwound where it slept, take its turn if it
    /// has one, and give it up.
    #[cfg(test)]
    pub(crate) fn unwind_waiter(&self, pid: Pid) {
        if self.take_turn(pid).is_ok() {
            self.release();
        }
    }

    /// Take the lock, or join the queue and sleep until it is this process's turn,
    /// or until it is interrupted, when `wait` allows that.  An error means that the
    /// process does not have the lock and is not in the queue.
    fn acquire(&self, wait: Wait) -> crate::Result<()> {
        let pid = proc::up().expect("qlock: no process to acquire");
        if self.join(pid, wait)? {
            return Ok(());
        }
        proc::sched();
        self.take_turn(pid)
    }

    /// Take the lock for `pid`, the running process, when it is free and nobody waits
    /// for it, and otherwise put `pid` at the tail of the queue, asleep.  Gives whether
    /// it has the lock.
    fn join(&self, pid: Pid, wait: Wait) -> crate::Result<bool> {
        self.inner.with(|inner| {
            if !inner.held && inner.head == 0 {
                inner.held = true;
                return Ok(true);
            }
            with_table(|table| {
                if wait.is_over(table, pid) {
                    return Err(ERR_INTERRUPTED);
                }
                sleep_process(table, pid, wait, None);
                if inner.tail != 0 {
                    set_next(table, inner.tail, pid);
                } else {
                    inner.head = pid;
                }
                inner.tail = pid;
                set_next(table, pid, 0);
                Ok(false)
            })
        })
    }

    /// Take `pid`, which was woken, out of the queue: with the lock when it is its
    /// turn, and otherwise with an error.
    fn take_turn(&self, pid: Pid) -> crate::Result<()> {
        self.inner.with(|inner| {
            let is_turn = !inner.held && inner.head == pid;
            with_table(|table| inner.unlink(table, pid));
            inner.held |= is_turn;
            if is_turn { Ok(()) } else { Err(ERR_INTERRUPTED) }
        })
    }

    /// Free the lock and wake the head waiter, if any, under the qlock's
    /// lock and the table lock nested inside it.
    fn release(&self) {
        self.inner.with(|inner| {
            debug_assert!(inner.held);
            inner.held = false;
            if inner.head != 0 {
                let head = inner.head;
                with_table(|table| {
                    let Some(idx) = table.slot_of(head) else {
                        return;
                    };
                    if table.procs[idx].state == State::Sleeping {
                        table.make_ready(idx);
                    }
                });
            }
        });
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::mach;
    use crate::proc::kproc;
    use core::sync::atomic::Ordering;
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

    /// Queue `pid` as a waiter: at the tail of the queue, linked behind
    /// the waiter before it, and asleep in the table, the state
    /// [`QLock::acquire`] leaves a queuing waiter in.
    fn queue_waiter(lock: &QLock<usize>, pid: Pid) {
        lock.inner.with(|inner| {
            with_table(|table| {
                let idx = table.slot_of(pid).expect("waiter has a slot");
                table.procs[idx].state = State::Sleeping;
                if inner.tail != 0 {
                    let tail_idx = table.slot_of(inner.tail).expect("tail waiter has a slot");
                    table.procs[tail_idx].qnext = pid;
                } else {
                    inner.head = pid;
                }
                inner.tail = pid;
                table.procs[idx].qnext = 0;
            });
        });
    }

    /// The pid of the waiter behind `pid` in the queue, or 0 for the last.
    fn qnext(pid: Pid) -> Pid {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("waiter has a slot");
            table.procs[idx].qnext
        })
    }

    /// `with` runs the closure with the lock taken and the value mutable,
    /// hands back what the closure returns, and releases the lock once the
    /// closure returns.
    #[test]
    fn with_takes_the_lock_and_releases_it() {
        let _guard = setup();
        running_process();
        let lock = QLock::new(0usize);

        let out = lock.with(|value| {
            assert!(lock.inner.with(|inner| inner.held));
            *value += 1;
            *value
        });

        assert_eq!(out, 1);
        assert!(!lock.inner.with(|inner| inner.held));
        assert_eq!(lock.with(|value| *value), 1);
    }

    /// `release` frees the lock and wakes the head waiter, leaving the
    /// waiters behind it asleep in the queue.
    #[test]
    fn release_wakes_the_head_waiter() {
        let _guard = setup();
        running_process();
        let first = kproc("first", noop, 0);
        let second = kproc("second", noop, 0);
        let lock = QLock::new(0usize);

        lock.acquire(Wait::Uninterrupted).expect("its turn");
        queue_waiter(&lock, first);
        queue_waiter(&lock, second);

        lock.release();

        assert!(!lock.inner.with(|inner| inner.held));
        with_table(|table| {
            let idx = table.slot_of(first).expect("waiter has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            let idx = table.slot_of(second).expect("waiter has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
        });
    }

    /// The queue is FIFO and the woken head takes the lock next: taking it
    /// removes the head and leaves the next waiter to be woken by the
    /// following release.
    #[test]
    fn the_head_waiter_takes_the_lock_next() {
        let _guard = setup();
        running_process();
        let first = kproc("first", noop, 0);
        let second = kproc("second", noop, 0);
        let lock = QLock::new(0usize);

        lock.acquire(Wait::Uninterrupted).expect("its turn");
        queue_waiter(&lock, first);
        queue_waiter(&lock, second);
        lock.release();

        lock.take_turn(first).expect("its turn");
        assert!(lock.inner.with(|inner| inner.held));
        assert_eq!(lock.inner.with(|inner| inner.head), second);
        assert_eq!(qnext(second), 0);

        lock.release();
        with_table(|table| {
            let idx = table.slot_of(second).expect("waiter has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
        });
    }

    /// A waiter that takes the lock and leaves nobody behind it empties
    /// the queue, so the next waiter becomes the head and the release wakes
    /// it: contend, drain, and contend again.
    #[test]
    fn a_drained_queue_takes_waiters_again() {
        let _guard = setup();
        let holder = running_process();
        let first = kproc("first", noop, 0);
        let second = kproc("second", noop, 0);
        let lock = QLock::new(0usize);

        lock.acquire(Wait::Uninterrupted).expect("its turn");
        queue_waiter(&lock, first);
        lock.release();
        lock.take_turn(first).expect("its turn");
        assert_eq!(lock.inner.with(|inner| (inner.head, inner.tail)), (0, 0));

        queue_waiter(&lock, second);
        assert_eq!(lock.inner.with(|inner| (inner.head, inner.tail)), (second, second));
        lock.release();
        with_table(|table| {
            let idx = table.slot_of(second).expect("waiter has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
        });

        lock.take_turn(second).expect("its turn");
        lock.release();
        mach().current.store(holder, Ordering::Relaxed);
        lock.with(|value| *value += 1);
        assert_eq!(lock.with(|value| *value), 1);
    }

    /// The queue holds more waiters than a fixed array ever could, in
    /// order, with no limit: each waiter links behind the one before it,
    /// and the head takes the lock next when it is released and woken.
    #[test]
    fn the_queue_has_no_limit() {
        let _guard = setup();
        running_process();
        let mut waiters = [0; crate::proc::NPROC - 2];
        for (i, slot) in waiters.iter_mut().enumerate() {
            *slot = kproc("w", noop, i);
        }
        let lock = QLock::new(0usize);

        lock.acquire(Wait::Uninterrupted).expect("its turn");
        for pid in waiters {
            queue_waiter(&lock, pid);
        }
        assert_eq!(lock.inner.with(|inner| inner.head), waiters[0]);
        assert_eq!(lock.inner.with(|inner| inner.tail), waiters[waiters.len() - 1]);
        for pair in waiters.windows(2) {
            assert_eq!(qnext(pair[0]), pair[1]);
        }

        lock.release();
        lock.take_turn(waiters[0]).expect("its turn");
        assert!(lock.inner.with(|inner| inner.held));
        assert_eq!(lock.inner.with(|inner| inner.head), waiters[1]);
    }

    /// `try_with` takes a free lock and gives it back, and leaves one that is
    /// held, or that a waiter is about to take, alone.
    #[test]
    fn try_with_does_not_wait_or_overtake() {
        let _guard = setup();
        let holder = kproc("holder", noop, 0);
        let waiter = kproc("waiter", noop, 0);
        let run = |pid| {
            with_table(|table| {
                let idx = table.slot_of(pid).expect("process has a slot");
                table.procs[idx].state = State::Running;
            });
            mach().current.store(pid, Ordering::Relaxed);
        };
        run(holder);
        let lock = std::rc::Rc::new(QLock::new(0));
        assert_eq!(lock.try_with(|n| core::mem::replace(n, 1)), Some(0));
        assert_eq!(lock.with(|n| (*n, lock.try_with(|_| ()))), (1, None));

        let shared = std::rc::Rc::clone(&lock);
        let released = move || {
            assert!(shared.try_with(|_| ()).is_none(), "a waiter was overtaken");
            run(waiter);
        };
        lock.inner.with(|inner| (inner.head, inner.tail) = (waiter, waiter));
        run(holder);
        released();
        assert_eq!(lock.take_turn(waiter), Ok(()));
        lock.release();
        assert_eq!(lock.try_with(|n| *n), Some(1));
    }

    /// A waiter that is not to be interrupted keeps its place when it is killed, and
    /// takes its turn.
    #[test]
    fn a_kill_does_not_end_the_wait_for_the_lock() {
        let _guard = setup();
        let waiter = running_process();
        let lock = std::rc::Rc::new(QLock::new(0usize));
        lock.inner.with(|inner| inner.held = true);
        let shared = std::rc::Rc::clone(&lock);
        crate::arch::at_next_switch(move || {
            crate::proc::kill_for_test(waiter);
            assert!(crate::proc::is_asleep(waiter));
            shared.release();
            assert!(!crate::proc::is_asleep(waiter));
            mach().current.store(waiter, Ordering::Relaxed);
        });
        assert_eq!(lock.with(|n| *n), 0);
        assert!(!lock.is_held());
    }

    /// Processes that wait for a lock somebody holds: the test runs as `me`, and the
    /// others only join and leave.
    struct Queue {
        lock: std::rc::Rc<QLock<usize>>,
        me: Pid,
        others: [Pid; 3],
    }

    impl Queue {
        fn new() -> Queue {
            crate::proc::reset_for_test();
            let lock = std::rc::Rc::new(QLock::new(0));
            lock.inner.with(|inner| inner.held = true);
            let me = running_process();
            Queue { lock, me, others: [(); 3].map(|_| kproc("other", noop, 0)) }
        }

        /// Have the process `pid` go to sleep in the queue.
        fn join(lock: &QLock<usize>, pid: Pid) {
            with_table(|table| {
                let idx = table.slot_of(pid).expect("a slot");
                table.procs[idx].state = State::Running;
            });
            assert_eq!(lock.join(pid, Wait::Interruptible), Ok(false));
            assert!(crate::proc::is_asleep(pid));
        }

        /// The waiters, from the head, whose links and tail must agree.
        fn waiters(lock: &QLock<usize>) -> std::vec::Vec<Pid> {
            let (head, tail) = lock.inner.with(|inner| (inner.head, inner.tail));
            let next = |&pid: &Pid| Some(qnext(pid)).filter(|&pid| pid != 0);
            let all: std::vec::Vec<_> =
                core::iter::successors(Some(head).filter(|&pid| pid != 0), next).collect();
            assert_eq!(all.last().copied().unwrap_or(0), tail);
            all
        }

        /// Fail unless the free lock goes to each of `pids` in turn, each of which is
        /// woken for it, and then is free with nobody waiting.
        fn hands_on(lock: &QLock<usize>, pids: &[Pid]) {
            assert_eq!(Queue::waiters(lock), pids);
            for &pid in pids {
                assert!(!crate::proc::is_asleep(pid), "the turn of {pid} was lost");
                assert_eq!(lock.take_turn(pid), Ok(()));
                lock.release();
            }
            assert_eq!(
                lock.inner.with(|inner| (inner.held, inner.head, inner.tail)),
                (false, 0, 0)
            );
        }
    }

    fn kill_waiter(pid: Pid) {
        crate::proc::kill_for_test(pid);
        assert!(!crate::proc::is_asleep(pid), "it sleeps on");
    }

    /// A waiter killed at any stop, at the head of the queue, inside it or at its tail,
    /// leaves without the lock, and the others get their turns in order.
    #[test]
    fn a_killed_waiter_leaves_the_queue() {
        let _guard = setup();
        for (ahead, behind) in [(0, 0), (0, 2), (1, 1), (2, 0)] {
            for after in 0.. {
                let Queue { lock, me, others } = Queue::new();
                others[..ahead].iter().for_each(|&pid| Queue::join(&lock, pid));
                let shared = std::rc::Rc::clone(&lock);
                let kill = move || {
                    others[ahead..ahead + behind].iter().for_each(|&pid| Queue::join(&shared, pid));
                    kill_waiter(me);
                };
                let run = || lock.with_interruptible(|_| -> crate::Result<()> { panic!("it ran") });
                let (left, cut) = crate::arch::preempt_after(after, kill, run);
                assert_eq!(left, Err(ERR_INTERRUPTED));
                assert!(lock.is_held());
                lock.release();
                Queue::hands_on(&lock, &others[..ahead + behind]);
                if !cut {
                    assert!(after > 0);
                    break;
                }
            }
        }
    }

    /// The head waiter is killed at any stop before the lock is released, and at any
    /// after, but for the first stop, which is before it is in the queue.  It has its turn
    /// or leaves, and either way the next has the lock after.
    #[test]
    fn a_waiter_killed_at_its_turn_hands_it_on() {
        let _guard = setup();
        let mut ran = [0; 2];
        for kill_first in [true, false] {
            for (first, second) in (1..7).flat_map(|i| (0..6).map(move |j| (i, j))) {
                let Queue { lock, me, others } = Queue::new();
                let shared = std::rc::Rc::clone(&lock);
                let release = move || {
                    shared.release();
                    assert!(!crate::proc::is_asleep(me), "it was not told of its turn");
                };
                let shared = std::rc::Rc::clone(&lock);
                let steps = move || {
                    Queue::join(&shared, others[0]);
                    if kill_first {
                        kill_waiter(me);
                        crate::arch::preempt_next(second, release);
                    } else {
                        release();
                        crate::arch::preempt_next(second, move || kill_waiter(me));
                    }
                };
                let runs = std::cell::Cell::new(0);
                let run = || {
                    lock.with_interruptible(|_| {
                        runs.set(runs.get() + 1);
                        Ok(())
                    })
                };
                let (result, _) = crate::arch::preempt_after(first, steps, run);
                let has_run = runs.get();
                assert_eq!(result.is_ok(), has_run == 1);
                assert!(kill_first || result.is_ok(), "a turn that was given was not taken");
                ran[has_run] += 1;
                Queue::hands_on(&lock, &others[..1]);
            }
        }
        assert!(ran.iter().all(|&n| n > 0), "{ran:?}");
    }

    /// Two waiters are killed, at any stop of one of them, whichever is ahead and
    /// whichever runs first, with the lock held or released meanwhile: nobody
    /// is left in the queue but the third, who gets the lock.
    #[test]
    fn two_killed_waiters_leave_the_queue() {
        let _guard = setup();
        let cases = (0..16).map(|bits| [1, 2, 4, 8].map(|bit| bits & bit != 0));
        for [is_ahead, runs_first, is_released, killed_last] in cases {
            for after in 0.. {
                let Queue { lock, me, others: [other, third, _] } = Queue::new();
                if is_ahead {
                    Queue::join(&lock, other);
                }
                let shared = std::rc::Rc::clone(&lock);
                let leave = |lock: &QLock<usize>, pid| {
                    if lock.take_turn(pid).is_ok() {
                        lock.release();
                    }
                };
                let steps = move || {
                    if !is_ahead {
                        Queue::join(&shared, other);
                    }
                    Queue::join(&shared, third);
                    if is_released && killed_last {
                        shared.release();
                    }
                    kill_waiter(me);
                    kill_waiter(other);
                    if is_released && !killed_last {
                        shared.release();
                    }
                    if runs_first {
                        leave(&shared, other);
                    }
                };
                let run = || lock.with_interruptible(|_| Ok(()));
                let (result, cut) = crate::arch::preempt_after(after, steps, run);
                assert!(result.is_err() || runs_first || !is_ahead, "it jumped the queue");
                if !runs_first {
                    leave(&lock, other);
                }
                if !is_released {
                    assert!(lock.is_held());
                    lock.release();
                }
                Queue::hands_on(&lock, &[third]);
                if !cut {
                    break;
                }
            }
        }
    }

    /// A process that must not sleep takes a lock that is free, and does not join the
    /// queue of one that is not.
    #[test]
    fn a_killed_process_takes_a_free_lock_only() {
        let _guard = setup();
        let me = running_process();
        crate::proc::kill_for_test(me);
        let lock = QLock::new(0usize);
        lock.with(|_| {
            let contend = || lock.with_interruptible(|_| Ok(()));
            let sleeps = move || assert!(!crate::proc::is_asleep(me), "it went to sleep");
            let (result, _) = crate::arch::preempt_after(usize::MAX, sleeps, contend);
            assert_eq!(result, Err(ERR_INTERRUPTED));
        });
        assert_eq!(lock.with_interruptible(|_| Ok(())), Ok(()));
        Queue::hands_on(&lock, &[]);
    }
}
