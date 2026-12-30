//! Spin locks, which CPUs get in turn.
//!
//! Whoever releases a lock that others wait for offers it to the next of their CPUs, in a circle, so
//! while all CPUs run, a CPU that waits sees each other begin one turn at most before its own.  Under an emulator the host may
//! not be running just that CPU.  So once an offer has stood for [`PATIENCE`] looks, any CPU that waits
//! takes the lock.  A lock that only the next in line may take is of no use for as long as that CPU
//! is away, and with fewer CPUs of the host than of the machine nearly every release would come to that.
//!
//! What a lock is, is in one word, and one compare-and-swap of that word takes it, whoever may do
//! so.  Which CPUs wait is only advice on whom to offer it to: when that is out of date, the offer is
//! to a CPU that doesn't want it, and stands until the patience of another is over.  Nothing is left
//! behind by a CPU that is done.
//!
//! # Memory order
//!
//! - Taking the lock is an acquire that reads what the last release wrote, so the holder sees all
//!   that the last one did.  Where it fails, or only looks, nothing is read under the lock, so
//!   that is relaxed.
//! - Releasing it is a release.
//! - [`close`](SpinLock::close) changes the word in one step, so what the last release did is still
//!   seen by who then reads it with an acquire.
//! - The CPUs that wait are only advice, so all of that is relaxed.
//!
//! A CPU that waits looks again and again and sleeps on no event, so none can be lost.  This holds in
//! the memory model of the language, and so for each architecture.

use core::cell::UnsafeCell;
use core::hint;
use core::ops::{Deref, DerefMut};
use core::sync::atomic::{AtomicU32, Ordering};

use crate::arch::cpu_id;
use crate::mach::MAX_CPUS;

/// How often a CPU looks at a lock that is offered to another before it takes it: some microseconds,
/// which is long for a CPU that runs and waits, and short beside the turns that a host gives to CPUs.
const PATIENCE: u32 = 1000;

/// The states of a lock, but for that of being offered, for which see [`offer_to`].  A holder may
/// have a lock that is closed, so these two are bits.
const FREE: u32 = 0;
const HELD: u32 = 1;
const CLOSED: u32 = 2;

/// The state of a lock that is free and offered to `cpu`.
const fn offer_to(cpu: usize) -> u32 {
    (cpu as u32 + 1) << 2
}

/// The CPU after `cpu` in the circle of those in the set `waiting`, which has one.
fn next_after(cpu: usize, waiting: u32) -> usize {
    const { assert!(MAX_CPUS < 30) };
    let above = waiting & !((2 << cpu) - 1);
    (if above == 0 { waiting } else { above }).trailing_zeros() as usize
}

/// Whether `cpu`, which waits, may take a lock whose state is `seen`, and was for the last `looks` looks.
fn is_for(cpu: usize, seen: u32, looks: u32) -> bool {
    let is_free = seen & (HELD | CLOSED) == 0;
    is_free && (seen == FREE || seen == offer_to(cpu) || looks >= PATIENCE)
}

/// A lock without data.
struct SpinLock {
    _name: &'static str,
    state: AtomicU32,
    /// The CPUs that wait, a bit for each.
    waiting: AtomicU32,
}

impl SpinLock {
    const fn new(name: &'static str) -> SpinLock {
        SpinLock { _name: name, state: AtomicU32::new(FREE), waiting: AtomicU32::new(0) }
    }

    /// Take the lock if its state is `seen`, which is one of a free lock.
    fn take(&self, seen: u32) -> bool {
        self.state.compare_exchange(seen, HELD, Ordering::Acquire, Ordering::Relaxed).is_ok()
    }

    fn lock(&self) {
        if !self.take(FREE) {
            self.wait();
        }
    }

    /// Wait for the lock and take it.
    #[cold]
    fn wait(&self) {
        let cpu = cpu_id();
        self.waiting.fetch_or(1 << cpu, Ordering::Relaxed);
        let (mut last, mut looks) = (HELD, 0);
        loop {
            let seen = self.state.load(Ordering::Relaxed);
            looks = if seen == last { looks + 1 } else { 0 };
            last = seen;
            if is_for(cpu, seen, looks) && self.take(seen) {
                break;
            }
            hint::spin_loop();
        }
        self.waiting.fetch_and(!(1 << cpu), Ordering::Relaxed);
    }

    /// Release the lock, which the caller holds.
    fn unlock(&self) {
        let next = match self.waiting.load(Ordering::Relaxed) {
            0 => FREE,
            waiting => offer_to(next_after(cpu_id(), waiting)),
        };
        if self.state.compare_exchange(HELD, next, Ordering::Release, Ordering::Relaxed).is_err() {
            self.state.store(CLOSED, Ordering::Release);
        }
    }

    /// Let nobody take the lock from now on.  Who holds it may go on.
    fn close(&self) {
        self.state.fetch_or(CLOSED, Ordering::Relaxed);
    }

    /// Whether the lock is closed, and whoever held it then has released it.
    fn is_over(&self) -> bool {
        self.state.load(Ordering::Acquire) & (HELD | CLOSED) == CLOSED
    }
}

/// A lock protecting a `T`, for data never touched from an interrupt
/// handler; use [`IrqLock`] for data that is.  Whichever thread holds the
/// lock uses the `T`, so a lock can only be shared between threads if `T`
/// can be sent between them.
///
/// Of several processes that wait for it on one CPU, only one may be known to wait, so for the
/// others there is no bound.
pub struct Lock<T: ?Sized> {
    lock: SpinLock,
    data: UnsafeCell<T>,
}

// If a Lock is to be moved between threads, its data must implement Send
unsafe impl<T: ?Sized + Send> Send for Lock<T> {}

// If a Lock is to be shared between threads, its data must implement Send
unsafe impl<T: ?Sized + Send> Sync for Lock<T> {}

impl<T> Lock<T> {
    pub const fn new(name: &'static str, data: T) -> Lock<T> {
        Lock { lock: SpinLock::new(name), data: UnsafeCell::new(data) }
    }

    /// Call `f` with the data locked, then release the lock.
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        self.lock.lock();
        f(&mut LockGuard(self))
    }
}

/// A lock that masks interrupts while it is held, for data that interrupt
/// handlers touch.
pub struct IrqLock<T: ?Sized> {
    lock: Lock<T>,
}

impl<T> IrqLock<T> {
    pub const fn new(name: &'static str, data: T) -> IrqLock<T> {
        IrqLock { lock: Lock::new(name, data) }
    }

    /// Do as [`with`](IrqLock::with), where `f` takes no other `IrqLock`.  In the tests
    /// of this crate one that does panics.
    pub fn with_leaf<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        self.with(|data| {
            #[cfg(test)]
            tests::IS_IN_LEAF.set(true);
            let result = f(data);
            #[cfg(test)]
            tests::IS_IN_LEAF.set(false);
            result
        })
    }

    /// Let nobody have the lock from now on: whoever waits for it or asks for it later waits for
    /// good.  This returns at once, and [`is_over`](IrqLock::is_over) says when whoever has it now is
    /// done.
    pub(crate) fn close(&self) {
        self.lock.lock.close();
    }

    /// Whether the lock is [closed](IrqLock::close) and nobody has it any more.
    pub(crate) fn is_over(&self) -> bool {
        self.lock.lock.is_over()
    }

    /// Call `f` with the data locked and interrupts masked, then release the
    /// lock and restore the interrupt state.
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        #[cfg(test)]
        assert!(
            !tests::IS_IN_LEAF.get() || std::thread::panicking(),
            "a lock is taken under one that is a leaf"
        );
        let status = crate::arch::splhi();
        let result = self.lock.with(f);
        crate::arch::splx(status);
        result
    }
}

/// Has the lock, and releases it when it is dropped.
struct LockGuard<'a, T: ?Sized>(&'a Lock<T>);

impl<T: ?Sized> Deref for LockGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        // SAFETY: the guard has the lock, so nobody else uses the data.
        unsafe { &*self.0.data.get() }
    }
}

impl<T: ?Sized> DerefMut for LockGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        // SAFETY: the guard has the lock, so nobody else uses the data.
        unsafe { &mut *self.0.data.get() }
    }
}

impl<T: ?Sized> Drop for LockGuard<'_, T> {
    fn drop(&mut self) {
        self.0.lock.unlock();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{islo, set_test_cpu_id, splhi, splx};
    use std::sync::Barrier;
    use std::thread;

    std::thread_local! {
        /// Whether this thread is in [`IrqLock::with_leaf`].
        pub(super) static IS_IN_LEAF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    const THREADS: usize = 4;
    const INCREMENTS: usize = if cfg!(miri) { 20 } else { 1000 };

    #[test]
    fn irq_lock_masks_interrupts_while_it_holds_the_lock() {
        let lock: IrqLock<usize> = IrqLock::new("irq", 0);
        assert!(islo());
        lock.with(|counter| {
            *counter += 1;
            assert!(!islo());
        });
        assert!(islo());
    }

    #[test]
    fn irq_lock_keeps_interrupts_masked_when_they_were_already() {
        let lock: IrqLock<usize> = IrqLock::new("irq", 0);
        let status = splhi();
        lock.with(|counter| {
            *counter += 1;
            assert!(!islo());
        });
        assert!(!islo());
        splx(status);
        assert!(islo());
    }

    #[test]
    #[should_panic(expected = "under one that is a leaf")]
    fn a_lock_under_a_leaf_is_found() {
        let [leaf, other] = [IrqLock::new("leaf", 0), IrqLock::new("other", 0)];
        leaf.with_leaf(|_| ());
        other.with(|_| leaf.with_leaf(|_| ()));
        leaf.with_leaf(|_| other.with(|_| ()));
    }

    #[test]
    fn the_next_cpu_comes_after_in_the_circle() {
        for (cpu, waiting, next) in [(0, 0b1110, 1), (1, 0b1101, 2), (3, 0b0110, 1), (2, 0b0111, 0)]
        {
            assert_eq!(next_after(cpu, waiting), next, "after {cpu} of {waiting:#b}");
        }
        assert_eq!(next_after(2, 0b0100), 2);
    }

    /// Nobody who waits takes a lock that is held or closed, however long it has been so.
    #[test]
    fn patience_is_only_for_a_free_lock() {
        for looks in [0, PATIENCE, u32::MAX] {
            assert!(is_for(1, FREE, looks) && is_for(1, offer_to(1), looks));
            assert_eq!(is_for(1, offer_to(2), looks), looks >= PATIENCE);
            for seen in [HELD, CLOSED, HELD | CLOSED, offer_to(1) | CLOSED, offer_to(2) | CLOSED] {
                assert!(!is_for(1, seen, looks), "state {seen:#b} after {looks} looks");
            }
        }
    }

    /// A release offers the lock to the next CPU that waits, who takes it at once.  Another takes it
    /// once that one has not come for long, and leaves nothing behind.
    #[test]
    fn an_offer_that_is_not_taken_is_for_all() {
        let lock = SpinLock::new("offered");
        lock.lock();
        lock.waiting.store(1 << 2, Ordering::Relaxed);
        set_test_cpu_id(1);
        lock.unlock();
        assert_eq!(lock.state.load(Ordering::Relaxed), offer_to(2));
        assert!(!lock.take(FREE), "it is not free for all");
        lock.lock();
        assert_eq!(lock.state.load(Ordering::Relaxed), HELD);
        assert_eq!(lock.waiting.load(Ordering::Relaxed), 1 << 2);
        lock.unlock();
        set_test_cpu_id(2);
        lock.lock();
        lock.unlock();
        assert_eq!(lock.state.load(Ordering::Relaxed), FREE);
        assert_eq!(lock.waiting.load(Ordering::Relaxed), 0);
        set_test_cpu_id(0);
    }

    /// Nobody gets a closed lock, whether it was free, held or offered, and it is over once its
    /// holder is done.
    #[test]
    fn a_closed_lock_is_over_after_its_holder() {
        let is_shut = |lock: &SpinLock| {
            let state = lock.state.load(Ordering::Relaxed);
            state & CLOSED != 0 && !lock.take(FREE)
        };
        let free = SpinLock::new("free");
        assert!(!free.is_over());
        free.close();
        assert!(free.is_over() && is_shut(&free));
        let offered = SpinLock::new("offered");
        offered.state.store(offer_to(3), Ordering::Relaxed);
        offered.close();
        assert!(offered.is_over() && is_shut(&offered));
        let held = SpinLock::new("held");
        held.lock();
        held.close();
        assert!(!held.is_over() && is_shut(&held));
        held.waiting.store(1 << 1, Ordering::Relaxed);
        held.unlock();
        assert!(held.is_over() && is_shut(&held));
    }

    #[test]
    fn counter_under_contention() {
        let lock: Lock<usize> = Lock::new("counter", 0);
        let barrier = Barrier::new(THREADS);
        thread::scope(|scope| {
            for cpu in 0..THREADS {
                let (lock, barrier) = (&lock, &barrier);
                scope.spawn(move || {
                    set_test_cpu_id(cpu);
                    barrier.wait();
                    for _ in 0..INCREMENTS {
                        lock.with(|counter| *counter += 1);
                    }
                });
            }
        });
        let count = lock.with(|counter| *counter);
        assert_eq!(count, THREADS * INCREMENTS);
    }
}
