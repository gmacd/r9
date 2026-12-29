//! `malloc` and the like, on the program's one heap.  The length is kept before each block.

use alloc::alloc::{alloc, dealloc, realloc as resize};
use core::alloc::Layout;
use core::ptr;

/// What a block is aligned to, and the room before it.
const HEAD: usize = 16;

fn layout(len: usize) -> Option<Layout> {
    Layout::from_size_align(len.checked_add(HEAD)?, HEAD).ok()
}

/// A block of `len` bytes, or null.
#[unsafe(no_mangle)]
pub extern "C" fn malloc(len: usize) -> *mut u8 {
    let Some(layout) = layout(len) else { return ptr::null_mut() };
    // SAFETY: the layout isn't empty.
    let start = unsafe { alloc(layout) };
    if start.is_null() {
        return start;
    }
    // SAFETY: the block has HEAD bytes and `len` more, and is aligned for a usize.
    unsafe {
        start.cast::<usize>().write(len);
        start.add(HEAD)
    }
}

/// A block of `count` times `size` zeros, or null.
#[unsafe(no_mangle)]
pub extern "C" fn calloc(count: usize, size: usize) -> *mut u8 {
    let Some(len) = count.checked_mul(size) else { return ptr::null_mut() };
    let block = malloc(len);
    if !block.is_null() {
        // SAFETY: the block has `len` bytes.
        unsafe { block.write_bytes(0, len) };
    }
    block
}

/// The length of `block`.
///
/// # Safety
///
/// It came from [`malloc`] and is not freed.
unsafe fn len(block: *mut u8) -> usize {
    // SAFETY: `malloc` wrote it there.
    unsafe { block.sub(HEAD).cast::<usize>().read() }
}

/// `block` with `new` bytes, where it is if there is room after it: a program may let a list grow
/// by one entry at a time.  The old block stays as it was when this gives null.
///
/// # Safety
///
/// `block` is null, or came from this library and is not freed.
#[unsafe(no_mangle)]
pub unsafe extern "C" fn realloc(block: *mut u8, new: usize) -> *mut u8 {
    if block.is_null() {
        return malloc(new);
    }
    // SAFETY: `malloc` gave the block with the old layout.  A block that the heap gives has HEAD
    // bytes and `new` more, and is aligned for a usize.
    unsafe {
        let (Some(old), Some(wanted)) = (layout(len(block)), layout(new)) else {
            return ptr::null_mut();
        };
        let start = resize(block.sub(HEAD), old, wanted.size());
        if start.is_null() {
            return start;
        }
        start.cast::<usize>().write(new);
        start.add(HEAD)
    }
}

/// # Safety
///
/// As for [`realloc`].
#[unsafe(no_mangle)]
pub unsafe extern "C" fn free(block: *mut u8) {
    if block.is_null() {
        return;
    }
    // SAFETY: `malloc` gave the block with this layout.
    unsafe {
        if let Some(layout) = layout(len(block)) {
            dealloc(block.sub(HEAD), layout);
        }
    }
}
