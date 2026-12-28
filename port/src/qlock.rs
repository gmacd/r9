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
//! A wait for the lock is not interruptible: a waiter that is killed keeps its
//! place and takes its turn, since most callers could not go on without the lock.
//! What bounds the wait is what the holder does with the lock held.  Where it
//! sleeps for something that may never come, as a read of an empty pipe does, its
//! own sleep must be interruptible, and the waiter waits until the holder's sleep
//! ends.

use core::cell::UnsafeCell;

use crate::mcslock::IrqLock;
use crate::proc::{self, Pid, State, with_table};
use crate::sleep::{Wait, sleep_process};

/// The qlock's held flag and the head and tail of its FIFO queue of
/// waiter pids, behind an interrupt-masking lock.  A waiter joins at the
/// tail and leaves by taking the lock at its head; the links between
/// waiters live in the process table.
struct Inner {
    held: bool,
    head: Pid,
    tail: Pid,
}

impl Inner {
    const fn new() -> Inner {
        Inner { held: false, head: 0, tail: 0 }
    }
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
        self.acquire();
        // SAFETY: the lock is held, so no other caller is inside `f` and no
        // other reference to the value exists while `f` runs, and `f` does
        // not move the value out of the cell.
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

    /// Take the lock, joining the queue and sleeping until it is this
    /// process's turn.  Never returns with the lock untaken.  A waiter at
    /// the head of the queue finds the lock free, for a release frees it
    /// before it wakes the head, and nothing else takes the lock while
    /// waiters are queued.
    fn acquire(&self) {
        let pid = proc::up().expect("qlock: no process to acquire");
        loop {
            let taken = self.inner.with(|inner| {
                if !inner.held && inner.head == 0 {
                    inner.held = true;
                    return true;
                }
                if inner.head == pid {
                    debug_assert!(!inner.held);
                    inner.held = true;
                    with_table(|table| {
                        let idx = table.slot_of(pid).expect("qlock: waiter has no slot");
                        inner.head = table.procs[idx].qnext;
                        table.procs[idx].qnext = 0;
                    });
                    if inner.head == 0 {
                        inner.tail = 0;
                    }
                    return true;
                }
                with_table(|table| {
                    sleep_process(table, pid, Wait::Uninterrupted, None);
                    let idx = table.slot_of(pid).expect("qlock: waiter has no slot");
                    if inner.tail != 0 {
                        let tail_idx =
                            table.slot_of(inner.tail).expect("qlock: tail waiter has no slot");
                        table.procs[tail_idx].qnext = pid;
                    } else {
                        inner.head = pid;
                    }
                    inner.tail = pid;
                    table.procs[idx].qnext = 0;
                });
                false
            });
            if taken {
                return;
            }
            proc::sched();
        }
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
                        table.procs[idx].state = State::Ready;
                        table.runq.push(head);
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

        lock.acquire();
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

        lock.acquire();
        queue_waiter(&lock, first);
        queue_waiter(&lock, second);
        lock.release();

        mach().current.store(first, Ordering::Relaxed);
        lock.acquire();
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

        lock.acquire();
        queue_waiter(&lock, first);
        lock.release();
        mach().current.store(first, Ordering::Relaxed);
        lock.acquire();
        assert_eq!(lock.inner.with(|inner| (inner.head, inner.tail)), (0, 0));

        queue_waiter(&lock, second);
        assert_eq!(lock.inner.with(|inner| (inner.head, inner.tail)), (second, second));
        lock.release();
        with_table(|table| {
            let idx = table.slot_of(second).expect("waiter has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
        });

        mach().current.store(second, Ordering::Relaxed);
        lock.acquire();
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

        lock.acquire();
        for pid in waiters {
            queue_waiter(&lock, pid);
        }
        assert_eq!(lock.inner.with(|inner| inner.head), waiters[0]);
        assert_eq!(lock.inner.with(|inner| inner.tail), waiters[waiters.len() - 1]);
        for pair in waiters.windows(2) {
            assert_eq!(qnext(pair[0]), pair[1]);
        }

        lock.release();
        mach().current.store(waiters[0], Ordering::Relaxed);
        lock.acquire();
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
        assert_eq!(lock.with(|n| *n), 1);
        assert_eq!(lock.try_with(|n| *n), Some(1));
    }

    /// A waiter that is killed keeps its place and takes its turn.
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
}
