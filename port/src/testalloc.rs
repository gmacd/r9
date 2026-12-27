//! The allocator of the host tests: the host's own, which a test can tell to
//! run out with [`with_allocations`].

use core::cell::Cell;
use std::alloc::{GlobalAlloc, Layout, System};

struct Limited;

#[global_allocator]
static ALLOCATOR: Limited = Limited;

std::thread_local! {
    static LEFT: Cell<usize> = const { Cell::new(usize::MAX) };
}

// SAFETY: every block comes from and goes back to the host's allocator.
unsafe impl GlobalAlloc for Limited {
    /// A panic gets the memory it needs to say what went wrong.
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let left = LEFT.get();
        if left == 0 && !std::thread::panicking() {
            return core::ptr::null_mut();
        }
        LEFT.set(left.saturating_sub(1));
        // SAFETY: the caller keeps to the allocator's contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the block came from the host's allocator.
        unsafe { System.dealloc(ptr, layout) }
    }
}

/// Puts the limit back when it drops, so that a panic does too.
struct Restore(usize);

impl Drop for Restore {
    fn drop(&mut self) {
        LEFT.set(self.0);
    }
}

/// Run `f` with memory for no more than `n` allocations by this thread.
pub(crate) fn with_allocations<R>(n: usize, f: impl FnOnce() -> R) -> R {
    let _restore = Restore(LEFT.replace(n));
    f()
}
