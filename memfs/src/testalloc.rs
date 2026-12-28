//! The allocator of the tests: the host's own, which counts what each thread has
//! allocated, and which a test can tell to run out.

extern crate std;

use core::cell::Cell;
use std::alloc::{GlobalAlloc, Layout, System};

struct Limited;

#[global_allocator]
static ALLOCATOR: Limited = Limited;

std::thread_local! {
    static LEFT: Cell<usize> = const { Cell::new(usize::MAX) };
    static IN_USE: Cell<isize> = const { Cell::new(0) };
}

// SAFETY: every block comes from and goes back to the host's allocator.
unsafe impl GlobalAlloc for Limited {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let left = LEFT.get();
        if left == 0 && !std::thread::panicking() {
            return core::ptr::null_mut();
        }
        LEFT.set(left.saturating_sub(1));
        IN_USE.set(IN_USE.get() + layout.size() as isize);
        // SAFETY: the caller keeps to the allocator's contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        IN_USE.set(IN_USE.get() - layout.size() as isize);
        // SAFETY: the block came from the host's allocator.
        unsafe { System.dealloc(ptr, layout) }
    }
}

/// The bytes this thread has allocated less those it has freed.
pub(crate) fn in_use() -> isize {
    IN_USE.get()
}

/// Run `f` with memory for no more than `n` allocations by this thread.  One that
/// cannot fail ends the tests then.
pub(crate) fn with_allocations<R>(n: usize, f: impl FnOnce() -> R) -> R {
    let before = LEFT.replace(n);
    let result = f();
    LEFT.set(before);
    result
}
