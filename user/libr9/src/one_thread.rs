//! Statics that change, in a process that has one thread.

use core::cell::RefCell;

/// A value only the process's one thread uses.
pub struct OneThread<T>(RefCell<T>);

// SAFETY: a process has one thread, and a fork gives the child a copy, so
// nothing shares the value.
unsafe impl<T> Sync for OneThread<T> {}

impl<T> OneThread<T> {
    pub const fn new(value: T) -> OneThread<T> {
        OneThread(RefCell::new(value))
    }

    /// Run `f` on the value.  It must not come back here for the same value.
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        f(&mut self.0.borrow_mut())
    }

    /// Run `f` on the value, or do nothing when the program ended in the middle of
    /// a change to it.
    pub fn try_with<R>(&self, f: impl FnOnce(&mut T) -> R) -> Option<R> {
        self.0.try_borrow_mut().ok().map(|mut value| f(&mut value))
    }
}
