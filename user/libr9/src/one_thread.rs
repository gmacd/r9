//! Statics that change, in a process that has one thread.

use core::cell::RefCell;
use core::sync::atomic::{Ordering, compiler_fence};

use crate::note::refuse_in_handler;

/// A value only the process's one thread uses.  A note handler can come in at any
/// point, and finds the value in use, or not in the middle of a change: the fences keep
/// the marks of the borrow around it.
pub struct OneThread<T>(RefCell<T>);

// SAFETY: a process has one thread, and a fork gives the child a copy, so
// nothing shares the value.
unsafe impl<T> Sync for OneThread<T> {}

impl<T> OneThread<T> {
    pub const fn new(value: T) -> OneThread<T> {
        OneThread(RefCell::new(value))
    }

    /// Run `f` on the value.  It must not come back here for the same value, and a
    /// note handler that comes here ends the program.
    pub fn with<R>(&self, f: impl FnOnce(&mut T) -> R) -> R {
        refuse_in_handler("cannot print or report");
        self.try_with(f).expect("the value is not in use")
    }

    /// Run `f` on the value, or do nothing when the program ended, or got a note, in
    /// the middle of a change to it.
    pub fn try_with<R>(&self, f: impl FnOnce(&mut T) -> R) -> Option<R> {
        let mut value = self.0.try_borrow_mut().ok()?;
        compiler_fence(Ordering::SeqCst);
        let result = f(&mut value);
        compiler_fence(Ordering::SeqCst);
        Some(result)
    }
}
