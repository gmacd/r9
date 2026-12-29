// Copyright 2021  The Hypatia Authors
// All rights reserved
//
// Use of this source code is governed by an MIT-style
// license that can be found in the LICENSE file or at
// https://opensource.org/licenses/MIT.

#![allow(clippy::too_long_first_doc_paragraph)]

use alloc::alloc::Layout;
use core::ptr::NonNull;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::{mem, ptr};

/// The allocator works in terms of an owned region of memory
/// that is represented by a Block, which describes the region
/// in terms of a non-nil pointer and a length.  A Block is an
/// analogue of a mutable slice.
///
/// At some point, it may make sense to replace this with a
/// slice pointer, but too many of the interfaces there are not
/// (yet) stable.
#[derive(Clone, Copy, Debug)]
pub struct Block {
    ptr: NonNull<u8>,
    len: usize,
}

impl Block {
    /// Creates a new block from raw parts.  This is analogous
    /// to `core::slice::from_raw_parts`.
    ///
    /// # Safety
    /// The caller must ensure that the pointer and length given
    /// are appropriate for the construction of a new block.
    pub const unsafe fn new_from_raw_parts(ptr: *mut u8, len: usize) -> Block {
        let ptr = unsafe { NonNull::new_unchecked(ptr) };
        Block { ptr, len }
    }

    /// Splits a block into two sub-blocks.
    pub fn split_at_mut(self, offset: usize) -> Option<(Block, Block)> {
        let len = self.len();
        if offset > len {
            return None;
        }
        let ptr = self.as_ptr();
        let a = unsafe { Block::new_from_raw_parts(ptr, offset) };
        let b = unsafe { Block::new_from_raw_parts(ptr.wrapping_add(offset), len - offset) };
        Some((a, b))
    }

    /// Returns a raw mutable pointer to the beginning of the
    /// owned region.
    pub fn as_ptr(self) -> *mut u8 {
        self.ptr.as_ptr()
    }

    /// Returns the length of the region.
    fn len(self) -> usize {
        self.len
    }
}

/// A Bump Allocator takes ownership a region of memory, called
/// an "arena", represented by a Block, and maintains a cursor
/// into that region.  The cursor denotes the point between
/// allocated and unallocated memory in the arena.
pub struct BumpAlloc {
    arena: Block,
    cursor: AtomicUsize,
}

impl BumpAlloc {
    /// Creates a new bump allocator over the given Block.
    /// Takes ownership of the provided region.
    pub const fn new(arena: Block) -> BumpAlloc {
        BumpAlloc { arena, cursor: AtomicUsize::new(0) }
    }

    /// Allocates the requested number of bytes with the given
    /// alignment.  Returns `None` if the allocation cannot be
    /// satisfied, otherwise returns `Some` of a pair of blocks:
    /// the first contains the prefix before the (aligned) block
    /// and the second is the requested block itself.
    pub fn try_alloc(&self, size: usize, align: usize) -> Option<(Block, Block)> {
        let base = self.arena.as_ptr();
        let mut first = ptr::null_mut();
        let mut adjust = 0;
        self.cursor
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |current| {
                first = base.wrapping_add(current);
                adjust = first.align_offset(align);
                let offset = current.checked_add(adjust)?;
                let next = offset.checked_add(size)?;
                (next <= self.arena.len()).then_some(next)
            })
            .ok()?;
        let prefix = unsafe { Block::new_from_raw_parts(first, adjust) };
        let ptr = first.wrapping_add(adjust);
        let block = unsafe { Block::new_from_raw_parts(ptr, size) };
        Some((prefix, block))
    }
}

// # QuickFit allocator for small objects.
//
// This is an implementation of the QuickFit[Wei88] allocator
// for small objects, suitable for managing small heaps in
// memory constrained environments, such as boot loaders and
// standalone debuggers.
//
// [Wei88] Charles B. Weinstock and William A. Wulf. 1988.
// Quick Fit: An Efficient Algorithm for Heap Storage
// Allocation.  ACM SIGPLAN Notices 23, 10 (Oct. 1988),
// 141-148.  https://doi.org/10.1145/51607.51619

const ALLOC_UNIT_SHIFT: usize = 6;
const ALLOC_UNIT_SIZE: usize = 1 << ALLOC_UNIT_SHIFT;
const MIN_ALLOC_SIZE: usize = ALLOC_UNIT_SIZE;
const MAX_QUICK_SHIFT: usize = 14;
const MAX_QUICK_SIZE: usize = 1 << MAX_QUICK_SHIFT;

const NUM_QLISTS: usize = 14 - ALLOC_UNIT_SHIFT + 1;
const NUM_HASH_BUCKETS: usize = 31; // Prime.

/// A linked block header containing size, alignment, and
/// address information for the block.  This is used both for
/// linking unallocated blocks into one of the free lists and
/// for keeping track of blocks allocated from the `misc` list.
///
/// For irregularly sized allocations, the header keeps track of
/// the block's layout data, its virtual address, and a link
/// pointer.  Such a header is either not in any list, if newly
/// allocated and not yet freed, or always in exactly one of two
/// lists: the free list, or a hash chain of allocated blocks.
/// We do this because we need some way to preserve the
/// allocation size after the initial allocation from the tail,
/// and because misc blocks can be reused in a first-fit manner,
/// we cannot rely on a `Layout` to recover the size of the
/// block, so we must store it somewhere.  By allocating a tag
/// outside of the buffer, which we look up in a hash table as
/// needed, we can maintain this information without adding
/// additional complexity to allocation.
///
/// For blocks on one of the quick lists, the size, address and
/// alignment fields are redundant, but convenient.
///
/// We use the link pointer to point to the next entry in the
/// list in all cases.
#[derive(Debug)]
#[repr(C, align(64))]
struct Header {
    next: Option<NonNull<Header>>,
    addr: NonNull<u8>,
    size: usize,
    align: usize,
}

impl Header {
    /// Returns a new header for a block of the given size and
    /// alignment at the given address.
    fn new(addr: NonNull<u8>, size: usize, align: usize, next: Option<NonNull<Header>>) -> Header {
        Header { next, addr, size, align }
    }
}

/// The QuickFit allocator itself.  The allocator takes
/// ownership of a bump allocator for the tail, and contains a
/// set of lists for the quick blocks, as well as a misc list
/// for unusually sized regions, and a hash table of headers
/// describing current misc allocations.  As mentioned above,
/// these last data are kept outside of the allocations to keep
/// allocation simple.
pub struct QuickFit {
    tail: BumpAlloc,
    qlists: [Option<NonNull<Header>>; NUM_QLISTS],
    misc: Option<NonNull<Header>>,
    allocated_misc: [Option<NonNull<Header>>; NUM_HASH_BUCKETS],
}

// SAFETY: QuickFit holds no thread-local state.  Every pointer in it names
// memory in the arena it allocates from, which outlives the allocator and is
// valid in any thread that holds it, and the rest is plain bookkeeping.  A
// QuickFit is shared only behind a lock, which lets one thread use it at a
// time and orders one holder's writes before the next holder's reads, so
// moving one between threads and sharing it through the lock are safe.
unsafe impl Send for QuickFit {}

impl QuickFit {
    /// Constructs a QuickFit from the given `tail`.
    pub const fn new(tail: BumpAlloc) -> QuickFit {
        let qlists = [None; NUM_QLISTS];
        let misc = None;
        let allocated_misc = [None; NUM_HASH_BUCKETS];
        QuickFit { tail, qlists, misc, allocated_misc }
    }

    /// Allocates a block of memory of the requested size and
    /// alignment.  Returns a pointer to such a block, or nil if
    /// the block cannot be allocated.
    pub fn malloc(&mut self, layout: Layout) -> *mut u8 {
        let (size, align) = Self::adjust(layout);
        let p = self.alloc_quick(size, align);
        p.or_else(|| self.alloc_tail(size, align)).map(|p| p.as_ptr()).unwrap_or(ptr::null_mut())
    }

    /// Adjusts the given layout so that blocks allocated from
    /// one of the quick lists are appropriately sized and
    /// aligned.  Otherwise, returns the original size and
    /// alignment.
    fn adjust(layout: Layout) -> (usize, usize) {
        let size = layout.size();
        let align = layout.align();
        if size > MAX_QUICK_SIZE {
            return (size, align);
        }
        let size = usize::max(MIN_ALLOC_SIZE, size.next_power_of_two());
        let align = usize::max(layout.align(), size);
        (size, align)
    }

    /// Attempts to allocate from an existing list: for requests
    /// that can be satisfied from one of the quick lists, try
    /// and do so; otherwise, attempt an allocation from the
    /// misc list.
    fn alloc_quick(&mut self, size: usize, align: usize) -> Option<NonNull<u8>> {
        if size <= MAX_QUICK_SIZE && align == size {
            let k: usize = size.ilog2() as usize - ALLOC_UNIT_SHIFT;
            let (node, list) = Self::head(self.qlists[k].take());
            self.qlists[k] = list;
            node.map(|header| unsafe { header.as_ref() }.addr)
        } else {
            self.alloc_misc(size, align)
        }
    }

    /// Allocates a block from the misc list.  This is a simple
    /// first-fit allocator.
    fn alloc_misc(&mut self, size: usize, align: usize) -> Option<NonNull<u8>> {
        let (node, list) =
            Self::unlink(self.misc.take(), |node| size <= node.size && align <= node.align);
        self.misc = list;
        node.map(|mut header| {
            let header = unsafe { header.as_mut() };
            let k = Self::hash(header.addr.as_ptr());
            header.next = self.allocated_misc[k].take();
            self.allocated_misc[k] = NonNull::new(header);
            header.addr
        })
    }

    /// Allocates an aligned block of size `size` from `tail`.
    /// If `tail` is not already aligned to the given alignment,
    /// then we try to free blocks larger than or equal in size
    /// to the minimum allocation unit into the quick lists
    /// until it is.
    fn alloc_tail(&mut self, size: usize, align: usize) -> Option<NonNull<u8>> {
        let (prefix, block) = { self.tail.try_alloc(size, align)? };
        self.free_prefix(prefix);
        Some(block.ptr)
    }

    /// Frees a prefix that came from a tail allocation.  This
    /// attempts to store blocks into the quick lists.
    fn free_prefix(&mut self, prefix: Block) {
        let mut prefix = Self::align_prefix(prefix);
        while let Some(rest) = self.try_free_prefix(prefix) {
            prefix = rest;
        }
    }

    /// Aligns the prefix to the minimum allocation size.  A
    /// prefix too short to reach that alignment is returned
    /// empty, as none of it can be freed.
    fn align_prefix(prefix: Block) -> Block {
        let ptr = prefix.as_ptr();
        let len = prefix.len();
        let offset = ptr.align_offset(MIN_ALLOC_SIZE).min(len);
        unsafe { Block::new_from_raw_parts(ptr.wrapping_add(offset), len - offset) }
    }

    /// Tries to free the largest section of the prefix that it
    /// can, returning the remainder if it did so.  Otherwise,
    /// returns None.
    fn try_free_prefix(&mut self, prefix: Block) -> Option<Block> {
        let ptr: *mut u8 = prefix.as_ptr();
        for k in (0..NUM_QLISTS).rev() {
            let size = 1 << (k + ALLOC_UNIT_SHIFT);
            if prefix.len() >= size && ptr.align_offset(size) == 0 {
                let (_, rest) = prefix.split_at_mut(size)?;
                self.free(ptr, Layout::from_size_align(size, size).unwrap());
                return (rest.len() >= MIN_ALLOC_SIZE).then_some(rest);
            }
        }
        None
    }

    /// Attempts to reallocate the given block to a new size.
    ///
    /// This has a small optimization for the most common case,
    /// where a block is being realloc'd to grow as data is
    /// accumulated: it's subtle, but if the original block was
    /// allocated from one of the quick lists, and the new size
    /// can be accommodated by the existing allocation, simply
    /// return the existing block pointer.  Otherwise, allocate
    /// a new block, copy, and free the old block.
    ///
    /// Note that the case of a reduction in size might result
    /// in a new allocation.  This is because we rely on the
    /// accuracy of the `Layout` to find the correct quicklist
    /// to store the block onto on free.  If we reduced below
    /// the size of the current block, we would lose the layout
    /// information and potentially leak memory.  But this is
    /// very uncommon.
    ///
    /// We make no effort to optimize the case of a `realloc` in
    /// a `misc` block, as a) it is relatively uncommon to do so
    /// and b) there may not be a buffer tag for such a block
    /// yet (one isn't allocated until the block is freed), and
    /// the implementation would need to be more complex as a
    /// result.
    ///
    /// # Safety
    /// Must be called with a valid block pointer, layout, and
    /// size.
    pub unsafe fn realloc(&mut self, block: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
        let new_layout = Layout::from_size_align(new_size, layout.align()).expect("layout");
        if block.is_null() {
            return self.malloc(new_layout);
        }
        if Self::adjust(new_layout) == Self::adjust(layout) {
            return block;
        }
        let np = self.malloc(new_layout);
        if !np.is_null() {
            unsafe {
                ptr::copy(block, np, usize::min(layout.size(), new_size));
            }
            self.free(block, layout)
        }
        np
    }

    /// Frees a block of memory characterized by the `layout`
    /// argument.  If the block can be freed to one of the
    /// quick lists, it is; otherwise, it is treated as a misc
    /// block and freed there.
    pub fn free(&mut self, block: *mut u8, layout: Layout) {
        let Some(block) = NonNull::new(block) else {
            return;
        };
        let (size, align) = Self::adjust(layout);
        if size <= MAX_QUICK_SIZE && align == size {
            let k: usize = size.ilog2() as usize - ALLOC_UNIT_SHIFT;
            let header = Header::new(block, size, align, self.qlists[k].take());
            assert_eq!(block.align_offset(mem::align_of::<Header>()), 0);
            let p = block.cast::<Header>();
            unsafe {
                ptr::write(p.as_ptr(), header);
            }
            self.qlists[k] = Some(p);
        } else {
            self.free_misc(block, size, align);
        }
    }

    /// Frees a block to the misc list.  This looks up the given
    /// address in the hash of allocated misc blocks to find its
    /// header.
    ///
    /// If the block header is not found in the hash table, we
    /// assume that the block was allocated from the tail and
    /// this is the first time it's been freed, so we allocate a
    /// header for it and link that into the misc list.
    ///
    /// If we cannot allocate a header in the usual way, we take
    /// it from the block to be freed, which is guaranteed to be
    /// large enough to hold a header, since anything smaller
    /// would have been allocated from one of the quick lists,
    /// and thus freed through that path.
    fn free_misc(&mut self, mut block: NonNull<u8>, mut size: usize, mut align: usize) {
        let mut header = self
            .unlink_allocated_misc(block)
            .or_else(|| {
                let mut hblock = self.malloc(Layout::new::<Header>()).cast::<Header>();
                if hblock.is_null() {
                    let offset = block.align_offset(MIN_ALLOC_SIZE);
                    let carved = block.as_ptr().wrapping_add(offset);
                    let next = carved.wrapping_add(MIN_ALLOC_SIZE);
                    block = unsafe { NonNull::new_unchecked(next) };
                    size -= offset + MIN_ALLOC_SIZE;
                    align = MIN_ALLOC_SIZE;
                    hblock = carved.cast();
                }
                let header = Header::new(block, size, align, None);
                unsafe {
                    ptr::write(hblock, header);
                }
                NonNull::new(hblock)
            })
            .expect("header");
        let header = unsafe { header.as_mut() };
        header.next = self.misc.take();
        self.misc = NonNull::new(header);
    }

    /// Unlinks the header for the given address from the hash
    /// table for allocated misc blocks and returns it, if such
    /// a header exists.  If the block associated with the
    /// address has not been freed yet, it's possible that no
    /// header for it exists yet, in which case we return None.
    fn unlink_allocated_misc(&mut self, block: NonNull<u8>) -> Option<NonNull<Header>> {
        let k = Self::hash(block.as_ptr());
        let list = self.allocated_misc[k].take();
        let (node, list) = Self::unlink(list, |node| node.addr == block);
        self.allocated_misc[k] = list;
        node
    }

    /// Unlinks the first node matching the given predicate from
    /// the list that starts at `head`, if it exists, returning the
    /// node, or None, and the head of the list that is left.
    fn unlink<F>(
        mut head: Option<NonNull<Header>>,
        predicate: F,
    ) -> (Option<NonNull<Header>>, Option<NonNull<Header>>)
    where
        F: Fn(&Header) -> bool,
    {
        let mut prev: Option<NonNull<Header>> = None;
        let mut at = head;
        while let Some(mut node) = at {
            let node = unsafe { node.as_mut() };
            if predicate(node) {
                let next = node.next.take();
                if let Some(mut prev) = prev {
                    let prev = unsafe { prev.as_mut() };
                    prev.next = next;
                } else {
                    head = next;
                }
                return (NonNull::new(node), head);
            }
            prev = NonNull::new(node);
            at = node.next;
        }
        (None, head)
    }

    /// Splits the list into it's first element and tail and
    /// returns both.
    fn head(list: Option<NonNull<Header>>) -> (Option<NonNull<Header>>, Option<NonNull<Header>>) {
        Self::unlink(list, |_| true)
    }

    /// Hashes a pointer value.  This is the bit mixing algorithm
    /// from Murmur3.
    fn hash(ptr: *mut u8) -> usize {
        let mut k = ptr.addr();
        k ^= k >> 33;
        k = k.wrapping_mul(0xff51afd7ed558ccd);
        k ^= k >> 33;
        k = k.wrapping_mul(0xc4ceb9fe1a85ec53);
        (k >> 33) % NUM_HASH_BUCKETS
    }
}

#[allow(clippy::large_unopt_stack_frames)]
pub mod global {
    use super::{Block, BumpAlloc, QuickFit};
    use crate::mcslock::IrqLock;
    use alloc::alloc::{GlobalAlloc, Layout};
    use core::mem;
    use core::sync::atomic::{AtomicUsize, Ordering};

    const GLOBAL_HEAP_SIZE: usize = 4 * 1024 * 1024;

    /// A GlobalHeap is an aligned wrapper around an owned
    /// buffer.
    #[repr(C, align(4096))]
    pub struct GlobalHeap([u8; GLOBAL_HEAP_SIZE]);
    impl GlobalHeap {
        #[allow(clippy::new_without_default)]
        pub const fn new() -> GlobalHeap {
            Self([0u8; GLOBAL_HEAP_SIZE])
        }
    }

    /// GlobalQuickAlloc is a QuickFit over a GlobalHeap, behind an
    /// [`IrqLock`], that implements the [`GlobalAlloc`] trait.  The lock
    /// masks interrupts while it is held, so an allocation from an
    /// interrupt handler is safe, and a second thread or handler waits
    /// for the heap instead of taking it away.  It counts the bytes in use,
    /// so a caller can check that work it ran gave its memory back.
    pub struct GlobalQuickAlloc {
        quick: IrqLock<QuickFit>,
        used: AtomicUsize,
    }

    impl GlobalQuickAlloc {
        /// Builds the global allocator over `heap`.
        ///
        /// # Safety
        /// `heap` must point at a valid `GlobalHeap` of at least
        /// `size_of::<GlobalHeap>()` bytes, aligned to its alignment,
        /// which must outlive the allocator and must not be used
        /// anywhere else.
        pub const unsafe fn new(heap: *mut GlobalHeap) -> Self {
            let block =
                unsafe { Block::new_from_raw_parts(heap.cast(), mem::size_of::<GlobalHeap>()) };
            Self {
                quick: IrqLock::new("global_alloc", QuickFit::new(BumpAlloc::new(block))),
                used: AtomicUsize::new(0),
            }
        }

        /// The bytes allocated and not yet freed, as the callers asked for
        /// them, without the allocator's rounding.
        pub fn used_bytes(&self) -> usize {
            self.used.load(Ordering::Relaxed)
        }

        /// The process-wide allocator, over its own static heap.
        pub fn global() -> &'static Self {
            static ALLOC: GlobalQuickAlloc = unsafe {
                GlobalQuickAlloc::new({
                    static mut HEAP: GlobalHeap = GlobalHeap::new();
                    &raw mut HEAP
                })
            };
            &ALLOC
        }
    }

    unsafe impl GlobalAlloc for GlobalQuickAlloc {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            let ptr = self.quick.with(|quick| quick.malloc(layout));
            if !ptr.is_null() {
                self.used.fetch_add(layout.size(), Ordering::Relaxed);
            }
            ptr
        }
        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            self.quick.with(|quick| quick.free(ptr, layout));
            self.used.fetch_sub(layout.size(), Ordering::Relaxed);
        }
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            let new = self.quick.with(|quick| unsafe { quick.realloc(ptr, layout, new_size) });
            if !new.is_null() {
                self.used.fetch_add(new_size, Ordering::Relaxed);
                self.used.fetch_sub(layout.size(), Ordering::Relaxed);
            }
            new
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::alloc::GlobalAlloc;
    use std::sync::Arc;
    use std::sync::Barrier;
    use std::thread;

    const ARENA_SIZE: usize = 64 * 1024;

    /// A page-aligned arena for a test's allocator.  It lives on the
    /// test's stack, so it must outlive the allocator made from it.
    #[repr(C, align(4096))]
    struct Arena([u8; ARENA_SIZE]);

    impl Arena {
        fn new() -> Arena {
            Arena([0; ARENA_SIZE])
        }

        fn block(&mut self) -> Block {
            unsafe { Block::new_from_raw_parts(self.0.as_mut_ptr(), ARENA_SIZE) }
        }

        fn quickfit(&mut self) -> QuickFit {
            QuickFit::new(BumpAlloc::new(self.block()))
        }
    }

    fn overlaps(a: *mut u8, alen: usize, b: *mut u8, blen: usize) -> bool {
        a.addr() < b.addr() + blen && b.addr() < a.addr() + alen
    }

    #[test]
    fn try_alloc_returns_expected_prefix_and_block() {
        let mut arena = Arena::new();
        let bump = BumpAlloc::new(arena.block());
        let (prefix1, block1) = bump.try_alloc(8, 8).unwrap();
        assert_eq!(block1.len(), 8);
        assert_eq!(block1.as_ptr().align_offset(8), 0);
        assert_eq!(prefix1.len(), 0);

        // The cursor is now offset, so this allocation needs aligning.
        let (prefix2, block2) = bump.try_alloc(20000, 64).unwrap();
        assert_eq!(block2.len(), 20000);
        assert_eq!(block2.as_ptr().align_offset(64), 0);
        assert_eq!(prefix2.as_ptr(), block1.as_ptr().wrapping_add(8));
        assert_eq!(prefix2.len(), 56);
    }

    /// A request whose size overflows the arena's offset arithmetic fails
    /// instead of panicking, and so does one larger than the arena.  The
    /// first small allocation moves the cursor off zero so that the huge
    /// size overflows when it is added to the cursor.  A failed request
    /// leaves the cursor where it was, so a normal one still succeeds
    /// afterwards.
    #[test]
    fn try_alloc_returns_none_when_the_request_overflows() {
        let mut arena = Arena::new();
        let bump = BumpAlloc::new(arena.block());
        assert!(bump.try_alloc(8, 8).is_some());
        assert!(bump.try_alloc(usize::MAX, 8).is_none());
        assert!(bump.try_alloc(ARENA_SIZE, 8).is_none());
        assert!(bump.try_alloc(8, 8).is_some());
    }

    #[test]
    fn a_large_misc_allocation_is_not_aligned_to_its_size() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let small = q.malloc(Layout::from_size_align(64, 64).unwrap());
        let large = q.malloc(Layout::from_size_align(MAX_QUICK_SIZE + 1000, 64).unwrap());
        assert_eq!(large, small.wrapping_add(64));
    }

    #[test]
    fn a_prefix_too_short_to_align_is_dropped() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        // Leave the cursor off a MIN_ALLOC_SIZE boundary.
        let a = q.malloc(Layout::from_size_align(20001, 8).unwrap());
        assert!(!a.is_null());
        // A 7-byte prefix; the next boundary is 31 bytes away.
        let b = q.malloc(Layout::from_size_align(20000, 8).unwrap());
        assert_eq!(b, a.wrapping_add(20008));
    }

    #[test]
    fn a_freed_misc_block_is_reused() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let layout = Layout::from_size_align(20000, 64).unwrap();
        let p = q.malloc(layout);
        assert!(!p.is_null());
        q.free(p, layout);
        assert_eq!(q.malloc(layout), p);
    }

    /// A block found behind another in the misc list is given out once, and the other stays.
    #[test]
    fn a_misc_block_behind_another_is_given_out_once() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let [small, large] = [17_000, 20_000].map(|n| Layout::from_size_align(n, 64).unwrap());
        let (first, second) = (q.malloc(small), q.malloc(large));
        q.free(second, large);
        q.free(first, small);
        assert_eq!(q.malloc(large), second);
        assert_ne!(q.malloc(large), second);
        assert_eq!(q.malloc(small), first);
    }

    /// A request that no block of the misc list has room for leaves them all there.
    #[test]
    fn a_misc_block_too_small_for_a_request_stays() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let [small, large] = [17_000, 20_000].map(|n| Layout::from_size_align(n, 64).unwrap());
        let first = q.malloc(small);
        q.free(first, small);
        assert_ne!(q.malloc(large), first);
        assert_eq!(q.malloc(small), first);
    }

    /// A block freed behind another in its bucket of allocated blocks leaves the other's header
    /// there, so each has its whole size again.
    #[test]
    fn a_misc_block_freed_behind_another_in_its_bucket_keeps_both_whole() {
        const COUNT: usize = NUM_HASH_BUCKETS + 1;
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let [small, large] = [64, 128].map(|n| Layout::from_size_align(n, 256).unwrap());
        for block in [(); COUNT].map(|_| q.malloc(large)) {
            q.free(block, large);
        }
        let blocks = [(); COUNT].map(|_| q.malloc(small));
        let (older, newer) = (0..COUNT)
            .flat_map(|i| (i + 1..COUNT).map(move |j| (blocks[i], blocks[j])))
            .find(|&(a, b)| QuickFit::hash(a) == QuickFit::hash(b))
            .expect("there are more blocks than buckets");
        q.free(older, small);
        q.free(newer, small);
        assert_eq!([q.malloc(large), q.malloc(large)], [newer, older]);
    }

    #[test]
    fn a_misc_block_freed_with_no_room_for_a_header_holds_its_own() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        // Take the whole arena, so the header can't be allocated.
        let layout = Layout::from_size_align(ARENA_SIZE, 64).unwrap();
        let p = q.malloc(layout);
        assert!(!p.is_null());
        q.free(p, layout);
        // The header took the block's first MIN_ALLOC_SIZE bytes.
        let rest = Layout::from_size_align(ARENA_SIZE - MIN_ALLOC_SIZE, 64).unwrap();
        assert_eq!(q.malloc(rest), p.wrapping_add(MIN_ALLOC_SIZE));
    }

    #[test]
    fn realloc_within_a_quick_block_keeps_the_block() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        // 100 bytes comes from the 128-byte quick list.
        let layout = Layout::from_size_align(100, 1).unwrap();
        let p = q.malloc(layout);
        assert!(!p.is_null());
        assert_eq!(unsafe { q.realloc(p, layout, 120) }, p);
    }

    #[test]
    fn realloc_moves_the_contents_to_a_larger_block() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let layout = Layout::from_size_align(100, 1).unwrap();
        let p = q.malloc(layout);
        for i in 0..100 {
            unsafe { p.add(i).write(i as u8) };
        }
        let np = unsafe { q.realloc(p, layout, 1000) };
        assert!(!np.is_null());
        assert_ne!(np, p);
        for i in 0..100 {
            assert_eq!(unsafe { np.add(i).read() }, i as u8);
        }
    }

    #[test]
    fn realloc_of_null_allocates_the_new_size() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let layout = Layout::from_size_align(8, 8).unwrap();
        let p = unsafe { q.realloc(ptr::null_mut(), layout, 1000) };
        assert!(!p.is_null());
        let next = q.malloc(Layout::from_size_align(64, 64).unwrap());
        assert!(!overlaps(p, 1000, next, 64), "a later allocation overlaps the realloc'd block");
    }

    /// The global allocator hands its heap to one caller at a time, so
    /// threads can allocate and free through it at once, and what one
    /// thread writes is what another reads back.
    #[test]
    fn the_global_allocator_works_from_several_threads() {
        const THREADS: usize = 4;
        const ROUNDS: usize = if cfg!(miri) { 4 } else { 64 };
        const HELD: usize = 16;

        let galloc = global::GlobalQuickAlloc::global();
        let barrier = Arc::new(Barrier::new(THREADS));
        thread::scope(|scope| {
            for t in 0..THREADS {
                let barrier = Arc::clone(&barrier);
                scope.spawn(move || {
                    barrier.wait();
                    let layout = Layout::from_size_align(64 + 97 * t, 8).unwrap();
                    for _ in 0..ROUNDS {
                        let mut held: [*mut u8; HELD] = [ptr::null_mut(); HELD];
                        for (i, slot) in held.iter_mut().enumerate() {
                            let p = unsafe { galloc.alloc(layout) };
                            assert!(!p.is_null());
                            unsafe { p.write_bytes((t + i) as u8 + 1, layout.size()) };
                            *slot = p;
                        }
                        for (i, &p) in held.iter().enumerate() {
                            let bytes = unsafe { core::slice::from_raw_parts(p, layout.size()) };
                            assert!(bytes.iter().all(|&b| b == (t + i) as u8 + 1));
                            unsafe { galloc.dealloc(p, layout) };
                        }
                    }
                });
            }
        });
    }
}
