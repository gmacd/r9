//! MCS locks
//!
//! Reference:
//!
//! John M. Mellor-Crummey and Michael L. Scott. 1991. Algorithms
//! for Scalable Synchronization on Shared Memory Multiprocessors.
//! ACM Transactions on Computer Systems 9, 1 (Feb. 1991), 21–65.
//! DOI: https://doi.org/10.1145/103727.103729

use core::cell::UnsafeCell;
use core::hint;
use core::marker::{PhantomData, Send, Sized, Sync};
use core::ops::{Deref, DerefMut};
use core::ptr;
use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

/// Represents a node in the lock structure.  Note, is cacheline
/// aligned.
#[repr(align(64))]
pub struct LockNode {
    next: AtomicPtr<LockNode>,
    locked: AtomicBool,
}

impl LockNode {
    pub const fn new() -> LockNode {
        LockNode { next: AtomicPtr::new(ptr::null_mut()), locked: AtomicBool::new(false) }
    }

    /// Whether the lock whose wait queue the node is on has come to it.
    pub(crate) fn has_lock(&self) -> bool {
        !self.locked.load(Ordering::Acquire)
    }
}

impl Default for LockNode {
    fn default() -> Self {
        Self::new()
    }
}

/// An MCS lock.
pub struct MCSLock {
    _name: &'static str,
    queue: AtomicPtr<LockNode>,
}

impl MCSLock {
    pub const fn new(name: &'static str) -> MCSLock {
        MCSLock { _name: name, queue: AtomicPtr::new(ptr::null_mut()) }
    }

    /// Acquire the lock, linking `node` onto the wait queue and
    /// spinning until the lock is held.
    ///
    /// # Safety
    /// `node` must be a valid, aligned pointer to a `LockNode` that is
    /// not in use by any other lock operation, and it must stay valid
    /// and untouched until the corresponding `unlock`.
    pub unsafe fn lock(&self, node: *mut LockNode) {
        unsafe {
            self.join(node);
            while !(*node).has_lock() {
                hint::spin_loop();
            }
        }
    }

    /// Link `node` onto the wait queue.  The lock is held once [`LockNode::has_lock`].
    ///
    /// # Safety
    /// As for [`lock`](MCSLock::lock).
    unsafe fn join(&self, node: *mut LockNode) {
        unsafe {
            (*node).next.store(ptr::null_mut(), Ordering::Release);
            (*node).locked.store(false, Ordering::Release);
            let predecessor = self.queue.swap(node, Ordering::AcqRel);
            if !predecessor.is_null() {
                (*node).locked.store(true, Ordering::Release);
                (*predecessor).next.store(node, Ordering::Release);
            }
        }
    }

    /// Release the lock, handing it to the next node in the queue.
    ///
    /// # Safety
    /// `node` must be a valid, aligned pointer to a `LockNode` that was
    /// acquired by `lock` on this lock and has not yet been released.
    pub unsafe fn unlock(&self, node: *mut LockNode) {
        unsafe {
            if (*node).next.load(Ordering::Acquire).is_null() {
                if self
                    .queue
                    .compare_exchange(node, ptr::null_mut(), Ordering::AcqRel, Ordering::Relaxed)
                    .is_ok()
                {
                    return;
                }
                while (*node).next.load(Ordering::Acquire).is_null() {
                    hint::spin_loop();
                }
            }
            let next = (*node).next.load(Ordering::Acquire);
            (*next).locked.store(false, Ordering::Release);
        }
    }
}

/// A lock protecting a `T`, for data never touched from an interrupt
/// handler; use [`IrqLock`] for data that is.  Whichever thread holds the
/// lock uses the `T`, so a lock can only be shared between threads if `T`
/// can be sent between them.
pub struct Lock<T: ?Sized> {
    lock: MCSLock,
    data: UnsafeCell<T>,
}

// If a Lock is to be moved between threads, its data must implement Send
unsafe impl<T: ?Sized + Send> Send for Lock<T> {}

// If a Lock is to be shared between threads, its data must implement Send
unsafe impl<T: ?Sized + Send> Sync for Lock<T> {}

impl<T> Lock<T> {
    pub const fn new(name: &'static str, data: T) -> Lock<T> {
        Lock { lock: MCSLock::new(name), data: UnsafeCell::new(data) }
    }

    /// Acquire the lock, returning a guard that releases it on drop.
    pub fn lock<'a>(&'a self, node: &'a mut LockNode) -> LockGuard<'a, T> {
        let node = node as *mut LockNode;
        unsafe { self.lock.lock(node) };
        LockGuard { lock: &self.lock, node, _node: PhantomData, data: &self.data }
    }

    /// Call `f` with the data locked, then release the lock.
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        let mut node = LockNode::new();
        let mut guard = self.lock(&mut node);
        let result = f(&mut guard);
        drop(guard);
        result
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

    /// Wait for the lock with `node`, and never give it up: whoever asks for it from now on
    /// waits for good.  This returns at once, and [`LockNode::has_lock`] says when those
    /// that were before are done with it.
    ///
    /// # Safety
    /// `node` must never have been used.
    pub(crate) unsafe fn join_for_good(&self, node: &'static LockNode) {
        // SAFETY: the node lives for good and is on no other queue, and all in it is atomic.
        unsafe { self.lock.lock.join(ptr::from_ref(node).cast_mut()) };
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

pub struct LockGuard<'a, T: ?Sized + 'a> {
    lock: &'a MCSLock,
    node: *mut LockNode,
    _node: PhantomData<&'a mut LockNode>,
    data: &'a UnsafeCell<T>,
}
impl<T> Deref for LockGuard<'_, T> {
    type Target = T;

    fn deref(&self) -> &T {
        unsafe { &*self.data.get() }
    }
}

impl<T> DerefMut for LockGuard<'_, T> {
    fn deref_mut(&mut self) -> &mut T {
        unsafe { &mut *self.data.get() }
    }
}

impl<T: ?Sized> Drop for LockGuard<'_, T> {
    fn drop(&mut self) {
        unsafe { self.lock.unlock(self.node) };
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{islo, splhi, splx};
    use std::sync::Barrier;
    use std::thread;

    std::thread_local! {
        /// Whether this thread is in [`IrqLock::with_leaf`].
        pub(super) static IS_IN_LEAF: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    }

    const THREADS: usize = 4;
    const INCREMENTS: usize = 1000;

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
    fn counter_under_contention() {
        let lock: Lock<usize> = Lock::new("counter", 0);
        let barrier = Barrier::new(THREADS);
        thread::scope(|scope| {
            for _ in 0..THREADS {
                scope.spawn(|| {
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
