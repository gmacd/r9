//! The allocator of the host tests: the host's own, which a test can tell to
//! run out with [`with_allocations`] or to fail once with [`without_allocation`],
//! and which counts what each thread has allocated.

use core::cell::Cell;
use std::alloc::{GlobalAlloc, Layout, System};

struct Limited;

#[global_allocator]
static ALLOCATOR: Limited = Limited;

std::thread_local! {
    static LEFT: Cell<usize> = const { Cell::new(usize::MAX) };
    static ONCE: Cell<bool> = const { Cell::new(false) };
    static IN_USE: Cell<isize> = const { Cell::new(0) };
}

// SAFETY: every block comes from and goes back to the host's allocator.
unsafe impl GlobalAlloc for Limited {
    /// A panic gets the memory it needs to say what went wrong.
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let left = LEFT.get();
        if left == 0 && !std::thread::panicking() {
            if ONCE.replace(false) {
                LEFT.set(usize::MAX);
            }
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

/// Puts the limit back when it drops, so that a panic does too.
struct Restore(usize);

impl Drop for Restore {
    fn drop(&mut self) {
        LEFT.set(self.0);
        ONCE.set(false);
    }
}

/// Run `f` with memory for no more than `n` allocations by this thread.
pub(crate) fn with_allocations<R>(n: usize, f: impl FnOnce() -> R) -> R {
    let _restore = Restore(LEFT.replace(n));
    f()
}

/// Run `f` with the allocation of this thread that comes after `n` others
/// failing, and memory for all that follow.
pub(crate) fn without_allocation<R>(n: usize, f: impl FnOnce() -> R) -> R {
    let _restore = Restore(LEFT.replace(n));
    ONCE.set(true);
    f()
}

/// Do as [`without_allocation`] does, and return too whether `f` came to the allocation that
/// fails, for one that may do without it.
pub(crate) fn without_allocation_if_any<R>(n: usize, f: impl FnOnce() -> R) -> (R, bool) {
    without_allocation(n, || {
        let result = f();
        (result, !ONCE.get())
    })
}

/// Run `f` as [`unlimited`] does, and leave what it allocates and frees out of
/// [`in_use`]: for what a fake remembers between calls.
pub(crate) fn aside<R>(f: impl FnOnce() -> R) -> R {
    let before = IN_USE.get();
    let result = unlimited(f);
    IN_USE.set(before);
    result
}

/// Run `f`, a part of the test itself, with all the memory it wants, and leave
/// the limit as it was.
pub(crate) fn unlimited<R>(f: impl FnOnce() -> R) -> R {
    let once = ONCE.replace(false);
    let restore = Restore(LEFT.replace(usize::MAX));
    let result = f();
    drop(restore);
    ONCE.set(once);
    result
}
