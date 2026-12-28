//! The allocator of the tests: the host's own, which a test can tell to run out.

extern crate std;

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

/// Run `f` with memory for no more than `n` allocations by this thread.
pub(crate) fn with_allocations<R>(n: usize, f: impl FnOnce() -> R) -> R {
    let before = LEFT.replace(n);
    let result = f();
    LEFT.set(before);
    result
}
