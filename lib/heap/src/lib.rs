//! A first-fit heap for a program with one thread, over memory it takes from
//! the kernel in steps of at least [`STEP`] bytes.
//!
//! The heap is a run of blocks that fill it from its start to its end.  A block
//! is a header of [`HEADER`] bytes and then the memory the caller is given.  The
//! header's first word is the size of the whole block, with [`FREE`] set when
//! the block is free.  Blocks start at multiples of [`ALIGN`] and their sizes
//! are multiples of it.  No two free blocks are next to each other.
//!
//! The heap ends in a fence: a live block that is only a header.  Memory that
//! follows on from the heap's turns the fence into the start of a free block,
//! and a new fence goes at the new end.  When the program has moved the break
//! itself, the new memory starts further up, and the old fence grows to span the
//! gap, so the program's memory is never given out.  A program that uses the
//! heap must not lower the break below memory the heap has taken.
//!
//! An allocation aligned to more than [`ALIGN`] lies further into its block, and
//! the word before it holds the address of the block.

#![no_std]
#![forbid(unsafe_op_in_unsafe_fn)]

use core::alloc::Layout;
use core::ptr::{self, with_exposed_provenance, with_exposed_provenance_mut};

/// What block addresses, block sizes and allocations are multiples of.
const ALIGN: usize = 16;

/// The bytes of a block's header, of which the size word is the first.
const HEADER: usize = ALIGN;

/// The size of the smallest block that is not a fence.
const MIN_BLOCK: usize = HEADER + ALIGN;

/// The fewest bytes the heap asks the kernel for at once.
const STEP: usize = 64 * 1024;

/// The bit of a size word that says the block is free.
const FREE: usize = 1;

/// Read the word at `addr`.
///
/// # Safety
///
/// `addr` is the aligned address of a word the heap has written and still owns.
unsafe fn load(addr: usize) -> usize {
    // SAFETY: the caller's contract is the read's.
    unsafe { with_exposed_provenance::<usize>(addr).read() }
}

/// Write `word` at `addr`.
///
/// # Safety
///
/// `addr` is the aligned address of a word in memory the heap owns that is not
/// part of a live allocation.
unsafe fn store(addr: usize, word: usize) {
    // SAFETY: the caller's contract is the write's.
    unsafe { with_exposed_provenance_mut::<usize>(addr).write(word) }
}

/// Round `addr` up to a multiple of `align`, a power of two, or give `None` when
/// there is none.
fn align_up(addr: usize, align: usize) -> Option<usize> {
    addr.checked_next_multiple_of(align)
}

/// The bytes a request for `size` takes up after the header.
fn payload_size(size: usize) -> Option<usize> {
    align_up(size.max(1), ALIGN)
}

/// A block as a walk of the heap finds it.
#[derive(Clone, Copy)]
struct Block {
    at: usize,
    size: usize,
    free: bool,
}

/// The heap, over the memory `grow` gives.  `grow(n)` gives the address of `n`
/// more bytes, or `None` when there are no more.  The heap takes nothing until
/// the first allocation.
pub struct Heap<G> {
    start: usize,
    end: usize,
    /// Where the last memory from `grow` ended, less than [`ALIGN`] past `end`.
    top: usize,
    grow: G,
}

impl<G: FnMut(usize) -> Option<usize>> Heap<G> {
    /// An empty heap over `grow`.
    ///
    /// # Safety
    ///
    /// The bytes `grow` gives are readable and writable, their provenance is
    /// exposed, and nothing else uses them while the heap or an allocation from
    /// it is in use.
    pub const unsafe fn new(grow: G) -> Heap<G> {
        Heap { start: 0, end: 0, top: 0, grow }
    }

    /// The blocks from the heap's start to its end, the fences included.
    fn blocks(&self) -> impl Iterator<Item = Block> {
        let mut next = self.start;
        core::iter::from_fn(move || {
            (next < self.end).then(|| {
                // SAFETY: the blocks fill the heap, so `next` is the start of
                // one, and its first word is its size word.
                let word = unsafe { load(next) };
                let block = Block { at: next, size: word & !FREE, free: word & FREE != 0 };
                debug_assert!(block.size >= HEADER, "the heap is corrupt");
                next += block.size;
                block
            })
        })
    }

    /// The block before the one at `at`, if there is one.
    fn before(&self, at: usize) -> Option<Block> {
        self.blocks().take_while(|block| block.at < at).last()
    }

    /// The block at `at`.
    ///
    /// # Safety
    ///
    /// `at` is the start of a block of this heap.
    unsafe fn block(&self, at: usize) -> Block {
        // SAFETY: the first word of a block is its size word.
        let word = unsafe { load(at) };
        Block { at, size: word & !FREE, free: word & FREE != 0 }
    }

    /// Make a live block of the first `bytes` bytes of the `size` at `at`, and a
    /// free one of the rest joined with a free block after it.  A rest too small
    /// for a block stays in the live one.
    ///
    /// # Safety
    ///
    /// The `size` bytes at `at` are one or more whole blocks of this heap, none
    /// of them the fence and none in use past `bytes`, so a block follows them.
    /// `bytes` is a multiple of [`ALIGN`] from
    /// [`MIN_BLOCK`] to `size`.
    unsafe fn split(&mut self, at: usize, size: usize, bytes: usize) {
        if size - bytes < MIN_BLOCK {
            // SAFETY: `at` is the start of the block this makes.
            unsafe { store(at, size) };
            return;
        }
        // SAFETY: the bytes end before the last fence, so a block follows them.
        let next = unsafe { self.block(at + size) };
        let rest = size - bytes + if next.free { next.size } else { 0 };
        // SAFETY: both are in the bytes given, the second past what is in use.
        unsafe {
            store(at + bytes, rest | FREE);
            store(at, bytes);
        }
    }

    /// Take more memory for a block of `bytes` bytes, or give `None` when there
    /// is none.  It may take one more call when the memory does not follow on
    /// from the heap's.
    fn extend(&mut self, bytes: usize) -> Option<()> {
        let is_first = self.start == 0;
        let fence = self.end.saturating_sub(HEADER);
        let last = self.before(fence).filter(|block| block.free);
        let missing = match last {
            Some(block) => bytes.saturating_sub(block.size),
            None if is_first => bytes.checked_add(2 * HEADER)?,
            None => bytes,
        };
        let count = missing.max(STEP);
        let from = (self.grow)(count)?;
        let top = from.checked_add(count)?;
        let end = top & !(ALIGN - 1);
        let mut at = align_up(from, ALIGN)?;
        if !is_first {
            if from < self.top {
                return None;
            }
            if from == self.top {
                at = last.map_or(fence, |block| block.at);
            } else {
                // SAFETY: the fence is the heap's, and the bytes it now spans
                // are never used through it.
                unsafe { store(fence, at - fence) };
            }
        }
        // SAFETY: the bytes from `at` to `end` are new, the old fence, or the
        // free block before it, and they hold at least a block and a fence.
        unsafe {
            store(at, (end - HEADER - at) | FREE);
            store(end - HEADER, HEADER);
        }
        if is_first {
            self.start = at;
        }
        self.end = end;
        self.top = top;
        Some(())
    }

    /// Memory for `layout`, or `None` when there is not enough.
    pub fn alloc(&mut self, layout: Layout) -> Option<*mut u8> {
        let align = layout.align().max(ALIGN);
        let bytes = payload_size(layout.size())?.checked_add(HEADER + align - ALIGN)?;
        let block = loop {
            let found = self.blocks().find(|block| block.free && block.size >= bytes);
            match found {
                Some(block) => break block,
                None => self.extend(bytes)?,
            }
        };
        // SAFETY: the block is free and has at least `bytes` bytes.
        unsafe { self.split(block.at, block.size, bytes) };
        let addr = align_up(block.at + HEADER, align)?;
        if align > ALIGN {
            // SAFETY: the word is in the block, after its size word and before
            // the allocation.
            unsafe { store(addr - size_of::<usize>(), block.at) };
        }
        Some(with_exposed_provenance_mut(addr))
    }

    /// The block that holds the allocation at `ptr`.
    ///
    /// # Safety
    ///
    /// `ptr` is a live allocation of this heap, made with `layout`'s alignment.
    unsafe fn block_of(&self, ptr: *mut u8, layout: Layout) -> Block {
        let addr = ptr.addr();
        let at = if layout.align() > ALIGN {
            // SAFETY: `alloc` stored the block's address in the word before an
            // allocation with this alignment.
            unsafe { load(addr - size_of::<usize>()) }
        } else {
            addr - HEADER
        };
        // SAFETY: a live allocation is in a block, which starts there.
        unsafe { self.block(at) }
    }

    /// Free the allocation at `ptr`, joining its block with a free one on either
    /// side.
    ///
    /// # Safety
    ///
    /// `ptr` is a live allocation of this heap with this `layout`, and is not
    /// used again.
    pub unsafe fn dealloc(&mut self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the caller's contract is the call's.
        let block = unsafe { self.block_of(ptr, layout) };
        // SAFETY: the last block is a fence, so a block follows this one.
        let next = unsafe { self.block(block.at + block.size) };
        let mut at = block.at;
        let mut size = block.size;
        if next.free {
            size += next.size;
        }
        if let Some(before) = self.before(block.at).filter(|before| before.free) {
            at = before.at;
            size += before.size;
        }
        // SAFETY: `at` is the start of the joined block, which nothing uses.
        unsafe { store(at, size | FREE) };
    }

    /// Resize the allocation at `ptr` to `new_size` bytes, keeping the contents
    /// that fit.  It stays where it is when its block and a free one after it
    /// are big enough, and what is left over is freed.  On `None` the old
    /// allocation is as it was.
    ///
    /// # Safety
    ///
    /// `ptr` is a live allocation of this heap with this `layout`, and is not
    /// used again when this gives a new one.
    pub unsafe fn realloc(
        &mut self,
        ptr: *mut u8,
        layout: Layout,
        new_size: usize,
    ) -> Option<*mut u8> {
        let new_layout = Layout::from_size_align(new_size, layout.align()).ok()?;
        // SAFETY: the caller's contract is the call's.
        let block = unsafe { self.block_of(ptr, layout) };
        let bytes = payload_size(new_size)?.checked_add(ptr.addr() - block.at)?;
        let mut size = block.size;
        if size < bytes {
            // SAFETY: the last block is a fence, so a block follows this one.
            let next = unsafe { self.block(block.at + block.size) };
            if next.free {
                size += next.size;
            }
        }
        if size >= bytes {
            // SAFETY: the bytes are this block, or it and the free one after it,
            // and the resized allocation ends at `bytes`.
            unsafe { self.split(block.at, size, bytes) };
            return Some(ptr);
        }
        let new = self.alloc(new_layout)?;
        // SAFETY: both are live allocations, so they do not overlap, and each
        // has at least the smaller size.  The old one is not used again.
        unsafe {
            ptr::copy_nonoverlapping(ptr, new, layout.size().min(new_size));
            self.dealloc(ptr, layout);
        }
        Some(new)
    }
}

#[cfg(test)]
mod tests;
