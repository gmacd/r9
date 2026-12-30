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
use core::{ptr, slice};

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

    /// Takes the end of what was allocated back, from the offset `to` on, which nothing may use.
    fn lower(&mut self, to: usize) {
        *self.cursor.get_mut() = to;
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
const MAX_QUICK_SHIFT: usize = 14;
const MAX_QUICK_SIZE: usize = 1 << MAX_QUICK_SHIFT;

const NUM_QLISTS: usize = MAX_QUICK_SHIFT - ALLOC_UNIT_SHIFT + 1;

/// The units that a word of the map has a bit for.
const WORD_UNITS: usize = u64::BITS as usize;

/// What a free block starts with: the next one of its list, and its size.
#[repr(C, align(64))]
struct Header {
    next: Option<NonNull<Header>>,
    size: usize,
}

type List = Option<NonNull<Header>>;

/// The QuickFit allocator itself.  It hands out whole units of 64 bytes of its arena, from the
/// first of these that has room:
///
/// 1. the quick list for the size: small sizes are rounded up to a power of two, to which their
///    blocks are aligned, and each has a list of free blocks;
/// 2. for other requests, a larger free block, the first that fits, whose rest stays free;
/// 3. the tail, which was never used;
/// 4. a larger free block for a small request too;
/// 5. the same again, once all free blocks that touch have been joined, and those at the end given
///    back to the tail.
///
/// A block is always as large as [`adjust`](QuickFit::adjust) makes its layout, so that says what is
/// freed, and nothing is kept for a block in use.  Free blocks up to 16 KiB are in the quick lists,
/// and larger ones in `misc`, which so has few.
///
/// To join takes a look at each free block and each word of the map, a bit for each unit, that is at
/// the start of the arena.  It is not done again before something was freed.
pub struct QuickFit {
    tail: BumpAlloc,
    qlists: [List; NUM_QLISTS],
    misc: List,
    /// Whether nothing was freed since the free blocks were joined.
    is_joined: bool,
}

// SAFETY: QuickFit holds no thread-local state.  Every pointer in it names
// memory in the arena it allocates from, which outlives the allocator and is
// valid in any thread that holds it, and the rest is plain bookkeeping.  A
// QuickFit is shared only behind a lock, which lets one thread use it at a
// time and orders one holder's writes before the next holder's reads, so
// moving one between threads and sharing it through the lock are safe.
unsafe impl Send for QuickFit {}

impl QuickFit {
    /// Constructs a QuickFit that owns `arena`.
    ///
    /// # Safety
    /// `arena` starts at a multiple of 64, can be read and written for as long as the allocator or
    /// a block from it is in use, and nothing else uses it.
    pub const unsafe fn new(arena: Block) -> QuickFit {
        let units = arena.len / ALLOC_UNIT_SIZE;
        let map = (units.div_ceil(WORD_UNITS) * 8).next_multiple_of(ALLOC_UNIT_SIZE);
        let arena = Block { ptr: arena.ptr, len: units * ALLOC_UNIT_SIZE };
        let tail = BumpAlloc { arena, cursor: AtomicUsize::new(map) };
        QuickFit { tail, qlists: [None; NUM_QLISTS], misc: None, is_joined: true }
    }

    /// Allocates a block of memory of the requested size and
    /// alignment.  Returns a pointer to such a block, or nil if
    /// the block cannot be allocated.
    pub fn malloc(&mut self, layout: Layout) -> *mut u8 {
        let (size, align) = Self::adjust(layout);
        let is_quick = size <= MAX_QUICK_SIZE && align == size;
        let block = if is_quick { self.pop(Self::class(size)) } else { self.carve(size, align) };
        block
            .or_else(|| self.alloc_tail(size, align))
            .or_else(|| self.carve(size, align))
            .or_else(|| {
                self.join();
                self.carve(size, align).or_else(|| self.alloc_tail(size, align))
            })
            .map_or(ptr::null_mut(), NonNull::as_ptr)
    }

    /// Frees the block that [`malloc`](QuickFit::malloc) gave for `layout`.
    pub fn free(&mut self, block: *mut u8, layout: Layout) {
        if !block.is_null() {
            let (size, _) = Self::adjust(layout);
            self.release(block, size);
        }
    }

    /// Whether the block for `layout` is one for the size `new_size` too.
    fn is_enough(layout: Layout, new_size: usize) -> bool {
        Layout::from_size_align(new_size, layout.align())
            .is_ok_and(|new| Self::adjust(new) == Self::adjust(layout))
    }

    /// The size and alignment of the block for a layout: a small size is rounded up to a power of
    /// two, to which it is aligned, and any other to whole units.
    fn adjust(layout: Layout) -> (usize, usize) {
        let size = layout.size();
        if size > MAX_QUICK_SIZE {
            let size = size.next_multiple_of(ALLOC_UNIT_SIZE);
            return (size, layout.align().max(ALLOC_UNIT_SIZE));
        }
        let size = size.next_power_of_two().max(ALLOC_UNIT_SIZE);
        (size, layout.align().max(size))
    }

    /// The quick list for blocks of `size`, a power of two.
    fn class(size: usize) -> usize {
        size.ilog2() as usize - ALLOC_UNIT_SHIFT
    }

    /// Takes the first block of a quick list.
    fn pop(&mut self, class: usize) -> Option<NonNull<u8>> {
        let first = self.qlists[class]?;
        // SAFETY: what is in a list is a free block with a header.
        self.qlists[class] = unsafe { first.as_ref() }.next;
        Some(first.cast())
    }

    /// Allocates a part of a free block that may be larger, and frees the rest of that.
    fn carve(&mut self, size: usize, align: usize) -> Option<NonNull<u8>> {
        let least = size.max(align);
        if least <= MAX_QUICK_SIZE {
            for class in Self::class(least)..NUM_QLISTS {
                if let Some(block) = self.pop(class) {
                    let len = ALLOC_UNIT_SIZE << class;
                    self.release(block.as_ptr().wrapping_add(size), len - size);
                    return Some(block);
                }
            }
        }
        let offset = |node: NonNull<Header>| node.cast::<u8>().align_offset(align);
        let mut link = &mut self.misc;
        loop {
            let mut node = (*link)?;
            // SAFETY: what is in a list is a free block with a header, and only this has it.
            let header = unsafe { node.as_mut() };
            let end = offset(node).checked_add(size);
            if let Some(end) = end.filter(|&end| end <= header.size) {
                let (len, start) = (header.size, node.cast::<u8>().as_ptr());
                *link = header.next;
                self.release(start, end - size);
                self.release(start.wrapping_add(end), len - end);
                return NonNull::new(start.wrapping_add(end - size));
            }
            link = &mut header.next;
        }
    }

    /// Allocates from the tail, and frees what is left out to align it.
    fn alloc_tail(&mut self, size: usize, align: usize) -> Option<NonNull<u8>> {
        let (prefix, block) = self.tail.try_alloc(size, align)?;
        self.release(prefix.as_ptr(), prefix.len());
        Some(block.ptr)
    }

    /// Puts `len` bytes at `start`, whole units, into the lists: a large block as it is, and else in
    /// pieces that are aligned to their sizes, each as large as can be.
    fn release(&mut self, mut start: *mut u8, mut len: usize) {
        self.is_joined &= len == 0;
        while len > 0 {
            let is_large = len > MAX_QUICK_SIZE;
            let size =
                if is_large { len } else { 1 << len.ilog2().min(start.addr().trailing_zeros()) };
            let list = if is_large { &mut self.misc } else { &mut self.qlists[Self::class(size)] };
            let node = start.cast::<Header>();
            // SAFETY: the bytes are free, in the arena, and start at a unit, which a header fits.
            unsafe { node.write(Header { next: list.take(), size }) };
            *list = NonNull::new(node);
            start = start.wrapping_add(size);
            len -= size;
        }
    }

    /// Joins the free blocks that touch.
    fn join(&mut self) {
        if self.is_joined {
            return;
        }
        let arena = self.tail.arena;
        let base = arena.as_ptr();
        let units = arena.len() / ALLOC_UNIT_SIZE;
        // SAFETY: the map is at the start of the arena, before all that is allocated.  It is
        // written before it is read.
        let map = unsafe {
            base.write_bytes(0, units.div_ceil(WORD_UNITS) * 8);
            slice::from_raw_parts_mut(base.cast::<u64>(), units.div_ceil(WORD_UNITS))
        };
        for list in self.qlists.iter_mut().chain([&mut self.misc]) {
            let mut next = list.take();
            while let Some(node) = next {
                // SAFETY: what is in a list is a free block with a header.
                let header = unsafe { node.as_ref() };
                let first = (node.addr().get() - base.addr()) / ALLOC_UNIT_SIZE;
                mark(map, first, header.size / ALLOC_UNIT_SIZE);
                next = header.next;
            }
        }
        let used = *self.tail.cursor.get_mut();
        let mut at = 0;
        while let Some(first) = find(map, at, true) {
            let end = find(map, first, false).unwrap_or(units);
            let (start, stop) = (first * ALLOC_UNIT_SIZE, end * ALLOC_UNIT_SIZE);
            if stop == used {
                self.tail.lower(start);
            } else {
                self.release(base.wrapping_add(start), stop - start);
            }
            at = end;
        }
        self.is_joined = true;
    }
}

/// Sets `count` bits of `map` from the bit `first` on.
fn mark(map: &mut [u64], first: usize, count: usize) {
    let (mut at, end) = (first, first + count);
    while at < end {
        let bit = at % WORD_UNITS;
        let len = (WORD_UNITS - bit).min(end - at);
        map[at / WORD_UNITS] |= (u64::MAX >> (WORD_UNITS - len)) << bit;
        at += len;
    }
}

/// The first bit of `map` from `from` on that is set, or that is not.
fn find(map: &[u64], from: usize, is_set: bool) -> Option<usize> {
    let mut skip = u64::MAX << (from % WORD_UNITS);
    for (index, &word) in map.iter().enumerate().skip(from / WORD_UNITS) {
        let wanted = if is_set { word } else { !word } & skip;
        if wanted != 0 {
            return Some(index * WORD_UNITS + wanted.trailing_zeros() as usize);
        }
        skip = u64::MAX;
    }
    None
}

#[allow(clippy::large_unopt_stack_frames)]
pub mod global {
    use super::{Block, QuickFit};
    use crate::mcslock::IrqLock;
    use alloc::alloc::{GlobalAlloc, Layout};
    use core::sync::atomic::{AtomicUsize, Ordering};
    use core::{mem, ptr};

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
                quick: IrqLock::new("global_alloc", unsafe { QuickFit::new(block) }),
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
        /// The bytes are copied without the lock.
        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            if QuickFit::is_enough(layout, new_size) {
                self.used.fetch_add(new_size, Ordering::Relaxed);
                self.used.fetch_sub(layout.size(), Ordering::Relaxed);
                return ptr;
            }
            let Ok(new_layout) = Layout::from_size_align(new_size, layout.align()) else {
                return ptr::null_mut();
            };
            // SAFETY: the new block is another one, both hold the bytes copied, and the old one is
            // the caller's until it is freed here.
            unsafe {
                let new = self.alloc(new_layout);
                if !new.is_null() {
                    ptr::copy_nonoverlapping(ptr, new, layout.size().min(new_size));
                    self.dealloc(ptr, layout);
                }
                new
            }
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
    use std::vec::Vec;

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
            // SAFETY: the arena is aligned to a page, and outlives the allocator.
            unsafe { QuickFit::new(self.block()) }
        }
    }

    /// The bytes of an arena that are not the map's.
    const FREE: usize = ARENA_SIZE - ARENA_SIZE / 512;

    fn layout(size: usize, align: usize) -> Layout {
        Layout::from_size_align(size, align).unwrap()
    }

    /// Allocate until there is no more.
    fn fill(q: &mut QuickFit, layout: Layout) -> Vec<*mut u8> {
        core::iter::from_fn(|| Some(q.malloc(layout)).filter(|block| !block.is_null())).collect()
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
    fn a_large_allocation_is_not_aligned_to_its_size() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let small = q.malloc(layout(64, 64));
        let large = q.malloc(layout(MAX_QUICK_SIZE + 1000, 64));
        assert_eq!(large, small.wrapping_add(64));
    }

    /// A block is whole units, so nothing of what lies between two is lost.
    #[test]
    fn sizes_are_rounded_up_to_units() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let first = q.malloc(layout(20_001, 8));
        assert_eq!(q.malloc(layout(20_000, 8)), first.wrapping_add(20_032));
    }

    #[test]
    fn a_freed_block_is_the_next_of_its_size() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        for layout in [layout(20_000, 64), layout(100, 8)] {
            let (block, _other) = (q.malloc(layout), q.malloc(layout));
            q.free(block, layout);
            assert_eq!(q.malloc(layout), block);
        }
    }

    /// A free block that is larger than what is wanted is split, and its rest is given out too.
    #[test]
    fn a_large_free_block_is_shared_by_smaller_ones() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let first = q.malloc(layout(40_000, 64));
        q.free(first, layout(40_000, 64));
        let a = q.malloc(layout(20_000, 64));
        let b = q.malloc(layout(19_968, 64));
        assert_eq!([a, b], [first, first.wrapping_add(20_032)]);
    }

    /// The arena filled with blocks of one size, all freed, has room for any other, and for a
    /// block of the whole.
    #[test]
    fn memory_freed_in_one_size_serves_another() {
        const SIZES: &[usize] =
            if cfg!(miri) { &[1000, 20_000] } else { &[64, 65, 1000, 16_384, 16_385, 20_000] };
        for (&small, &large) in SIZES.iter().flat_map(|a| SIZES.iter().map(move |b| (a, b))) {
            let mut arena = Arena::new();
            let mut q = arena.quickfit();
            let (small, large) = (layout(small, 8), layout(large, 8));
            let blocks = fill(&mut q, small);
            blocks.iter().for_each(|&block| q.free(block, small));
            let count = fill(&mut q, large).len();
            assert!(count >= 1 && count >= FREE / 2 / large.size(), "{small:?} {large:?}");
        }
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        for block in fill(&mut q, layout(64, 8)) {
            q.free(block, layout(64, 8));
        }
        assert!(!q.malloc(layout(FREE, 64)).is_null());
    }

    /// Blocks in use are never joined with what lies around them.
    #[test]
    fn free_blocks_between_used_ones_are_not_joined() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let blocks = fill(&mut q, layout(64, 8));
        let freed = blocks.iter().filter(|block| block.addr() / 64 % 2 == 0);
        freed.for_each(|&block| q.free(block, layout(64, 8)));
        assert!(q.malloc(layout(65, 8)).is_null());
        assert!(!q.malloc(layout(64, 8)).is_null());
    }

    /// A small request with a large alignment takes no more than its size of a free block.
    #[test]
    fn an_aligned_request_leaves_the_rest_of_a_block() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let all = q.malloc(layout(FREE, 64));
        q.free(all, layout(FREE, 64));
        let count = fill(&mut q, layout(64, 4096)).len();
        assert_eq!(count, ARENA_SIZE / 4096 - 1);
        assert!(!q.malloc(layout(2048, 8)).is_null());
    }

    /// A request that can't be had changes nothing, however often it comes.
    #[test]
    fn a_request_that_is_too_large_fails() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let block = q.malloc(layout(100, 8));
        q.free(block, layout(100, 8));
        for size in [ARENA_SIZE, isize::MAX as usize - 63] {
            assert!(q.malloc(layout(size, 8)).is_null());
        }
        assert!(!q.malloc(layout(FREE, 64)).is_null());
    }

    /// Blocks that come and go at random never overlap, keep what is written to them, and all of
    /// the arena is there at the end.
    #[test]
    fn random_requests_get_memory_of_their_own() {
        const ROUNDS: usize = if cfg!(miri) { 400 } else { 40_000 };
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let mut held: Vec<(*mut u8, Layout, u8)> = Vec::new();
        let mut state = 1_u64;
        let mut random = |below: usize| {
            state = state
                .wrapping_mul(6_364_136_223_846_793_005)
                .wrapping_add(1_442_695_040_888_963_407);
            (state >> 33) as usize % below
        };
        let mut failed = 0;
        for round in 0..ROUNDS {
            if random(100) < 45 && !held.is_empty() {
                let (block, layout, byte) = held.swap_remove(random(held.len()));
                // SAFETY: the block is as large as its layout, and was written.
                let bytes = unsafe { slice::from_raw_parts(block, layout.size()) };
                assert!(bytes.iter().all(|&found| found == byte), "round {round}");
                q.free(block, layout);
                continue;
            }
            let most = [64, 600, 5000, 30_000][random(4)];
            let layout = layout(1 + random(most), 1 << random(14));
            let block = q.malloc(layout);
            if block.is_null() {
                failed += 1;
                continue;
            }
            assert_eq!(block.align_offset(layout.align()), 0);
            for &(other, of, _) in &held {
                assert!(!overlaps(block, layout.size(), other, of.size()), "round {round}");
            }
            // SAFETY: the block is as large as its layout.
            unsafe { block.write_bytes(round as u8, layout.size()) };
            held.push((block, layout, round as u8));
        }
        assert!(failed > 0, "the arena was never full");
        held.drain(..).for_each(|(block, layout, _)| q.free(block, layout));
        assert!(!q.malloc(layout(FREE, 64)).is_null());
    }

    #[test]
    fn a_map_finds_runs_across_its_words() {
        for (first, count) in [(0, 1), (3, 61), (3, 62), (63, 2), (60, 130), (64, 64), (0, 192)] {
            let mut map = [0; 3];
            mark(&mut map, first, count);
            assert_eq!(map.iter().map(|word| word.count_ones()).sum::<u32>() as usize, count);
            assert_eq!(find(&map, 0, true), Some(first));
            let end = Some(first + count).filter(|&end| end < 192);
            assert_eq!(find(&map, first, false), end);
            assert_eq!(end.and_then(|end| find(&map, end, true)), None);
        }
    }

    /// `realloc` keeps the bytes, and a block only where that is the one for the new size, and
    /// gives back what it leaves.
    #[test]
    fn realloc_keeps_the_bytes_and_loses_no_memory() {
        let of_heap = Layout::new::<global::GlobalHeap>();
        // SAFETY: the heap is freed last, and each block is used as large as its layout and freed
        // with that.
        unsafe {
            let heap = std::alloc::alloc_zeroed(of_heap);
            let galloc = global::GlobalQuickAlloc::new(heap.cast());
            let block = galloc.alloc(layout(100, 1));
            (0..100).for_each(|i| block.add(i).write(i as u8));
            assert_eq!(galloc.realloc(block, layout(100, 1), 120), block);
            assert_eq!(galloc.used_bytes(), 120);
            let large = galloc.realloc(block, layout(120, 1), 1000);
            assert_ne!(large, block);
            assert_eq!(galloc.used_bytes(), 1000);
            assert!((0..100).all(|i| large.add(i).read() == i as u8));
            assert_eq!(galloc.alloc(layout(100, 1)), block, "the old block was not freed");
            let small = galloc.realloc(large, layout(1000, 1), 50);
            assert_ne!(small, large, "a smaller block is one of its size");
            assert!((0..50).all(|i| small.add(i).read() == i as u8));
            assert_eq!(galloc.alloc(layout(1000, 1)), large, "the old block was not freed");
            for (block, size) in [(block, 100), (small, 50), (large, 1000)] {
                galloc.dealloc(block, layout(size, 1));
            }
            assert_eq!(galloc.used_bytes(), 0);
            std::alloc::dealloc(heap, of_heap);
        }
    }

    /// Free blocks are joined only when nothing else helps, and not again before one is freed.
    #[test]
    fn blocks_are_joined_only_when_that_can_help() {
        let mut arena = Arena::new();
        let mut q = arena.quickfit();
        let large = q.malloc(layout(20_000, 64));
        let blocks = fill(&mut q, layout(64, 8));
        q.free(large, layout(20_000, 64));
        let pair = (100..).find(|&at| blocks[at].addr() % 128 == 0).unwrap();
        q.free(blocks[pair], layout(64, 8));
        q.free(blocks[pair + 1], layout(64, 8));
        let block = q.malloc(layout(128, 8));
        assert!(overlaps(block, 128, large, 20_000), "two were joined where one could be split");
        assert!(q.malloc(layout(ARENA_SIZE, 8)).is_null());
        assert!(q.is_joined);
        q.free(blocks[0], layout(64, 8));
        assert!(!q.is_joined);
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
