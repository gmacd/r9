//! A heap for a program with one thread, over memory it takes from the kernel in
//! steps of at least [`STEP`] bytes.  A call takes no longer when there are more
//! blocks, except before it asks the kernel, when it looks at all free blocks of about
//! the size, and for [`LARGE`] blocks, of which there are few.
//!
//! The heap is a run of blocks that fill it from its start to its end.  A block
//! is a header of [`HEADER`] bytes and then the memory the caller is given.  The
//! header's first word is the size of the whole block, with [`FREE`] set when
//! the block is free, and the second is the size of the block before it, or 0
//! for the first.  Blocks start at multiples of [`ALIGN`] and their sizes
//! are multiples of it.  No two free blocks are next to each other.
//!
//! The free blocks are in lists by size, as [`class`] says, and a map has a bit for
//! each list that isn't empty.  After its header a free block has the address
//! of the next in its list and of the one before, or 0.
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

/// The bytes of a word.
const WORD: usize = size_of::<usize>();

/// Where in a block the second word of its header is.
const BEFORE: usize = WORD;

/// Where in a free block the address of the next one in its list is.
const NEXT: usize = HEADER;

/// Where in a free block the address of the one before in its list is.
const PREVIOUS: usize = HEADER + WORD;

/// Below this many bytes each size has a list of its own.
const SMALL: usize = 512;

/// The number of lists for each doubling from [`SMALL`] to [`LARGE`].
const PARTS: usize = 4;

/// From this many bytes on all sizes are in one list.
const LARGE: usize = 1024 * 1024;

/// The number of lists for sizes below [`SMALL`].
const SMALL_LISTS: usize = (SMALL - MIN_BLOCK) / ALIGN;

/// The number of all lists.
const LISTS: usize = SMALL_LISTS + (LARGE.ilog2() - SMALL.ilog2()) as usize * PARTS + 1;

/// How many blocks of its own list a request looks at before it takes a larger one.
const TRIES: usize = 16;

/// The list for free blocks of `size` bytes.  Those of a later list are all larger.
fn class(size: usize) -> usize {
    if size < SMALL {
        (size - MIN_BLOCK) / ALIGN
    } else if size >= LARGE {
        LISTS - 1
    } else {
        let log = size.ilog2();
        let part = (size >> (log - PARTS.ilog2())) % PARTS;
        SMALL_LISTS + (log - SMALL.ilog2()) as usize * PARTS + part
    }
}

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

/// A block as its header has it.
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
    /// The first block of each list, or 0, and the bits of the lists that have one.
    lists: [usize; LISTS],
    filled: u128,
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
        Heap { start: 0, end: 0, top: 0, lists: [0; LISTS], filled: 0, grow }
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

    /// The block before `at`, if it is free.
    ///
    /// # Safety
    ///
    /// `at` is the start of a block of this heap.
    unsafe fn free_before(&self, at: usize) -> Option<Block> {
        // SAFETY: the second word of a block is the size of the one before.
        let size = unsafe { load(at + BEFORE) };
        // SAFETY: that is where the one before starts, unless there is none.
        (size > 0).then(|| unsafe { self.block(at - size) }).filter(|block| block.free)
    }

    /// Make the `size` bytes at `at` a live block.
    ///
    /// # Safety
    ///
    /// The bytes are memory of this heap that is in no list, and room for the header of a block
    /// follows them.
    unsafe fn set(&mut self, at: usize, size: usize) {
        // SAFETY: both words are in headers, this one's and the next one's.
        unsafe {
            store(at, size);
            store(at + size + BEFORE, size);
        }
    }

    /// Make the `size` bytes at `at` a free block, the first of its list.
    ///
    /// # Safety
    ///
    /// As for [`Heap::set`], and nothing uses the bytes, which are at least [`MIN_BLOCK`].
    unsafe fn link(&mut self, at: usize, size: usize) {
        let list = class(size);
        let next = self.lists[list];
        // SAFETY: the words are in the block, and the first of a list is a free block.
        unsafe {
            self.set(at, size);
            store(at, size | FREE);
            store(at + NEXT, next);
            store(at + PREVIOUS, 0);
            if next != 0 {
                store(next + PREVIOUS, at);
            }
        }
        self.lists[list] = at;
        self.filled |= 1 << list;
    }

    /// Take the free `block` out of its list.
    ///
    /// # Safety
    ///
    /// It is a free block of this heap, and is in its list.
    unsafe fn unlink(&mut self, block: Block) {
        let list = class(block.size);
        // SAFETY: a free block has these words, and what they name are free blocks.
        unsafe {
            let (next, previous) = (load(block.at + NEXT), load(block.at + PREVIOUS));
            if next != 0 {
                store(next + PREVIOUS, previous);
            }
            if previous != 0 {
                store(previous + NEXT, next);
                return;
            }
            self.lists[list] = next;
            if next == 0 {
                self.filled &= !(1 << list);
            }
        }
    }

    /// Make a live block of the first `bytes` bytes of the `size` at `at`, and a
    /// free one of the rest joined with a free block after it.  A rest too small
    /// for a block stays in the live one.
    ///
    /// # Safety
    ///
    /// The `size` bytes at `at` are one or more whole blocks of this heap, none
    /// of them the fence, so a block follows them.  None is in a list, and nothing
    /// uses the bytes past `bytes`, which is a multiple of [`ALIGN`] from
    /// [`MIN_BLOCK`] to `size`.
    unsafe fn split(&mut self, at: usize, size: usize, bytes: usize) {
        let mut rest = size - bytes;
        if rest < MIN_BLOCK {
            // SAFETY: the caller's contract is the call's.
            unsafe { self.set(at, size) };
            return;
        }
        // SAFETY: the bytes end before the last fence, so a block follows them.
        let next = unsafe { self.block(at + size) };
        // SAFETY: both are in the bytes given and a free block after them, the second past what
        // is in use.
        unsafe {
            if next.free {
                self.unlink(next);
                rest += next.size;
            }
            self.link(at + bytes, rest);
            self.set(at, bytes);
        }
    }

    /// Take more memory for a block of `bytes` bytes, or give `None` when there
    /// is none.  It may take one more call when the memory does not follow on
    /// from the heap's.
    fn extend(&mut self, bytes: usize) -> Option<()> {
        let is_first = self.start == 0;
        let fence = self.end.saturating_sub(HEADER);
        // SAFETY: the heap ends in a fence unless it is empty.
        let last = if is_first { None } else { unsafe { self.free_before(fence) } };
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
        if is_first {
            // SAFETY: the bytes are new, and more than a header.
            unsafe { store(at + BEFORE, 0) };
            self.start = at;
        } else if from < self.top {
            return None;
        } else if from == self.top {
            at = fence;
            if let Some(block) = last {
                // SAFETY: it is free and in its list.
                unsafe { self.unlink(block) };
                at = block.at;
            }
        } else {
            // SAFETY: the fence is the heap's, and the bytes it now spans
            // are never used through it.
            unsafe { self.set(fence, at - fence) };
        }
        // SAFETY: the bytes from `at` to `end` are new, the old fence, or the
        // free block before it, and they hold at least a block and a fence.
        unsafe {
            self.link(at, end - HEADER - at);
            store(end - HEADER, HEADER);
        }
        self.end = end;
        self.top = top;
        Some(())
    }

    /// The first of at most `tries` blocks of the list `list` that has `bytes` bytes.
    fn search(&self, list: usize, bytes: usize, tries: usize) -> Option<Block> {
        let mut next = self.lists[list];
        for _ in 0..tries {
            if next == 0 {
                return None;
            }
            // SAFETY: what is in a list is a free block of this heap.
            let block = unsafe { self.block(next) };
            if block.size >= bytes {
                return Some(block);
            }
            // SAFETY: as above, and so it has this word.
            next = unsafe { load(next + NEXT) };
        }
        None
    }

    /// A free block of at least `bytes` bytes: one of the first in the list for that size, or the
    /// first of the next list that has any, or else one that is deeper in the first list.
    fn find(&self, bytes: usize) -> Option<Block> {
        let list = class(bytes);
        let larger = self.filled & (u128::MAX << list << 1);
        self.search(list, bytes, TRIES)
            .or_else(|| {
                (larger != 0).then(|| self.search(larger.trailing_zeros() as usize, bytes, 1))?
            })
            .or_else(|| self.search(list, bytes, usize::MAX))
    }

    /// Memory for `layout`, or `None` when there is not enough.
    pub fn alloc(&mut self, layout: Layout) -> Option<*mut u8> {
        let align = layout.align();
        let extra = if align > ALIGN { align } else { 0 };
        let bytes = payload_size(layout.size())?.checked_add(HEADER + extra)?;
        let block = loop {
            if let Some(block) = self.find(bytes) {
                break block;
            }
            self.extend(bytes)?;
        };
        // SAFETY: the block is free, in its list, and has at least `bytes` bytes.
        unsafe {
            self.unlink(block);
            self.split(block.at, block.size, bytes);
        }
        if align <= ALIGN {
            return Some(with_exposed_provenance_mut(block.at + HEADER));
        }
        let addr = align_up(block.at + HEADER + ALIGN, align)?;
        // SAFETY: the word is in the block, after its header and before the allocation.
        unsafe { store(addr - WORD, block.at) };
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
            unsafe { load(addr - WORD) }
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
        // SAFETY: the block is one of this heap.
        let before = unsafe { self.free_before(block.at) };
        let (mut at, mut size) = (block.at, block.size);
        for neighbour in [before, Some(next).filter(|next| next.free)].into_iter().flatten() {
            // SAFETY: it is free, and so in its list.
            unsafe { self.unlink(neighbour) };
            at = at.min(neighbour.at);
            size += neighbour.size;
        }
        // SAFETY: these are whole blocks that nothing uses, and none is in a list.
        unsafe { self.link(at, size) };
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
            if next.free && size + next.size >= bytes {
                // SAFETY: it is free, and so in its list.
                unsafe { self.unlink(next) };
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
