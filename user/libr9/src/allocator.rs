//! The global allocator, which lets a program use `alloc`'s `Vec`, `Box` and
//! `String` with no setup: a [`Heap`] over [`sbrk`](crate::sbrk).

use core::alloc::{GlobalAlloc, Layout};
use core::cell::UnsafeCell;
use core::ptr;

use heap::Heap;

use crate::note::refuse_in_handler;

/// What a note handler that comes here is told.
const CANNOT: &str = "cannot allocate or free";

/// The type of [`grow`].
type Grow = fn(usize) -> Option<usize>;

/// The heap of a process, which has one thread.
struct Allocator(UnsafeCell<Heap<Grow>>);

// SAFETY: a process has one thread, so nothing shares the heap.
unsafe impl Sync for Allocator {}

// SAFETY: a process has one thread, and neither the heap nor `grow` allocates,
// so each call has the heap to itself: a fork gives the child a copy, and a note
// handler, which may come in the middle of a call, ends the program here before it
// touches the heap.  The heap gives memory that fits the layout and is in no other
// live allocation, or null, and never panics on a request.
unsafe impl GlobalAlloc for Allocator {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        refuse_in_handler(CANNOT);
        // SAFETY: the call has the heap to itself.
        let heap = unsafe { &mut *self.0.get() };
        heap.alloc(layout).unwrap_or(ptr::null_mut())
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        refuse_in_handler(CANNOT);
        // SAFETY: the call has the heap to itself, and the caller's contract is
        // the heap's.
        unsafe { (*self.0.get()).dealloc(ptr, layout) }
    }

    unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        refuse_in_handler(CANNOT);
        // SAFETY: the call has the heap to itself, and the caller's contract is
        // the heap's.
        unsafe { (*self.0.get()).realloc(ptr, layout, new_size) }.unwrap_or(ptr::null_mut())
    }
}

/// The allocator of every program.
// SAFETY: the bytes `sbrk` gives are new to the process, readable and writable,
// and no Rust object has been in them.  A program leaves the break above them,
// as `sbrk` asks.
#[global_allocator]
static ALLOCATOR: Allocator = Allocator(UnsafeCell::new(unsafe { Heap::new(grow) }));

/// Take `count` more bytes from the kernel, and give the address they start at.
fn grow(count: usize) -> Option<usize> {
    crate::sbrk(isize::try_from(count).ok()?)
}

/// End a program whose `Vec` or `Box` cannot get memory.
#[alloc_error_handler]
fn out_of_memory(_layout: Layout) -> ! {
    crate::exits("out of memory")
}
