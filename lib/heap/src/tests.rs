//! The heap over a fixed memory that stands in for the kernel's.

extern crate std;

use super::*;
use core::cell::Cell;
use std::alloc::{alloc_zeroed, dealloc};
use std::vec::Vec;

/// The bytes of memory a [`Kernel`] has to give.
const MEMORY: usize = 4 * 1024 * 1024;

/// The layout of a [`Kernel`]'s memory.
const MEMORY_LAYOUT: Layout = match Layout::from_size_align(MEMORY, 4096) {
    Ok(layout) => layout,
    Err(_) => panic!("bad layout"),
};

/// The kernel's side of `sbrk`.
struct Kernel {
    memory: *mut u8,
    used: Cell<usize>,
    calls: Cell<usize>,
    is_refusing: Cell<bool>,
}

impl Kernel {
    /// A kernel whose program has moved the break by `used` bytes already.
    fn new(used: usize) -> Kernel {
        // SAFETY: the layout's size is not zero.
        let memory = unsafe { alloc_zeroed(MEMORY_LAYOUT) };
        assert!(!memory.is_null());
        Kernel { memory, used: Cell::new(used), calls: Cell::new(0), is_refusing: Cell::new(false) }
    }

    /// Move the break up by `count` bytes, and give the address it was at.
    fn sbrk(&self, count: usize) -> Option<usize> {
        let old = self.used.get();
        let new = old.checked_add(count).filter(|&new| new <= MEMORY)?;
        self.used.set(new);
        Some(self.memory.expose_provenance() + old)
    }

    /// What the heap calls for more memory.
    fn grow(&self, count: usize) -> Option<usize> {
        self.calls.set(self.calls.get() + 1);
        if self.is_refusing.get() { None } else { self.sbrk(count) }
    }

    /// An empty heap over this kernel's memory.
    fn heap(&self) -> Heap<impl FnMut(usize) -> Option<usize>> {
        // SAFETY: `sbrk` gives each byte once, and the tests drop the heap and
        // stop using what it gave before the kernel.
        unsafe { Heap::new(|count| self.grow(count)) }
    }
}

impl Drop for Kernel {
    fn drop(&mut self) {
        // SAFETY: the memory was allocated with this layout.
        unsafe { dealloc(self.memory, MEMORY_LAYOUT) }
    }
}

/// The period of the patterns: a prime, so that bytes copied to the wrong place
/// do not match.
const PERIOD: usize = 251;

/// The bytes of a pattern written or checked at once.
const PIECE: usize = 16 * PERIOD;

/// Every allocation's pattern, each from the place its seed gives.
static PATTERN: [u8; PIECE + 256] = {
    let mut bytes = [0; PIECE + 256];
    let mut at = 0;
    while at < bytes.len() {
        bytes[at] = (at % PERIOD) as u8;
        at += 1;
    }
    bytes
};

/// A live allocation filled with a pattern of its own.
struct Held {
    ptr: *mut u8,
    layout: Layout,
    seed: u8,
}

impl Held {
    /// Allocate and fill, checking the alignment.
    fn new<G: FnMut(usize) -> Option<usize>>(
        heap: &mut Heap<G>,
        size: usize,
        align: usize,
        seed: u8,
    ) -> Option<Held> {
        let layout = Layout::from_size_align(size, align).unwrap();
        let held = Held { ptr: heap.alloc(layout)?, layout, seed };
        held.fill();
        Some(held)
    }

    /// The first `count` bytes of the pattern, in pieces with where each goes.
    fn pattern(&self, count: usize) -> impl Iterator<Item = (usize, &'static [u8])> {
        let bytes = &PATTERN[usize::from(self.seed)..][..PIECE];
        (0..count).step_by(PIECE).map(move |at| (at, &bytes[..PIECE.min(count - at)]))
    }

    /// Write the pattern.
    fn fill(&self) {
        assert!(self.ptr.addr().is_multiple_of(self.layout.align().max(ALIGN)), "misaligned");
        for (at, piece) in self.pattern(self.layout.size()) {
            // SAFETY: the piece ends within the live allocation.
            unsafe { ptr::copy_nonoverlapping(piece.as_ptr(), self.ptr.add(at), piece.len()) };
        }
    }

    /// Check that the first `count` bytes hold the pattern.
    fn check_first(&self, count: usize) {
        for (at, piece) in self.pattern(count) {
            // SAFETY: the piece ends within the live allocation, which was
            // filled, and nothing writes to it here.
            let bytes = unsafe { core::slice::from_raw_parts(self.ptr.add(at), piece.len()) };
            assert!(bytes == piece, "{:?} changed", self.ptr);
        }
    }

    /// Check the pattern, and that the allocation starts at or after `from`.
    /// Gives the address it ends at.
    fn check_after(&self, from: usize) -> usize {
        assert!(self.ptr.addr() >= from, "{:?} overlaps the one before", self.ptr);
        self.check_first(self.layout.size());
        self.ptr.addr() + self.layout.size()
    }

    /// Resize, check what was kept and fill again.  Gives whether it worked.
    fn resize<G: FnMut(usize) -> Option<usize>>(
        &mut self,
        heap: &mut Heap<G>,
        size: usize,
    ) -> bool {
        // SAFETY: the allocation is live and has this layout.
        let Some(ptr) = (unsafe { heap.realloc(self.ptr, self.layout, size) }) else {
            return false;
        };
        let kept = size.min(self.layout.size());
        self.ptr = ptr;
        self.layout = Layout::from_size_align(size, self.layout.align()).unwrap();
        self.check_first(kept);
        self.fill();
        true
    }

    /// Check the pattern and free.
    fn free<G: FnMut(usize) -> Option<usize>>(self, heap: &mut Heap<G>) {
        self.check_first(self.layout.size());
        // SAFETY: the allocation is live, has this layout, and ends here.
        unsafe { heap.dealloc(self.ptr, self.layout) }
    }
}

/// Check that aligned blocks fill the heap exactly, that no two free ones are
/// next to each other, and that the last is a fence.
fn check_walk<G: FnMut(usize) -> Option<usize>>(heap: &Heap<G>) {
    let mut at = heap.start;
    let mut was_free = false;
    let mut last = None;
    for block in heap.blocks() {
        assert!(block.at.is_multiple_of(ALIGN) && block.size.is_multiple_of(ALIGN));
        assert_eq!(block.at, at);
        assert!(!(was_free && block.free), "two free neighbours at {at:#x}");
        assert!(!block.free || block.size >= MIN_BLOCK);
        at += block.size;
        was_free = block.free;
        last = Some(block);
    }
    assert_eq!(at, heap.end);
    assert!(last.is_none_or(|block| !block.free && block.size == HEADER), "no fence");
}

/// Check that nothing is allocated: each stretch of memory is one free block and
/// its fence.  Gives the number of stretches.
fn check_empty<G: FnMut(usize) -> Option<usize>>(heap: &Heap<G>) -> usize {
    check_walk(heap);
    let mut count = 0;
    for (index, block) in heap.blocks().enumerate() {
        assert_eq!(block.free, index % 2 == 0, "a block was not freed");
        count += 1;
    }
    count / 2
}

#[test]
fn a_freed_block_is_used_again() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let a = Held::new(&mut heap, 100, 1, 1).unwrap();
    let b = Held::new(&mut heap, 100, 1, 2).unwrap();
    let addr = a.ptr;
    a.free(&mut heap);
    check_walk(&heap);
    let c = Held::new(&mut heap, 50, 1, 3).unwrap();
    let d = Held::new(&mut heap, 10, 1, 4).unwrap();
    assert_eq!(c.ptr, addr);
    assert!(d.ptr < b.ptr, "the rest of the freed block was not used");
    for held in [b, c, d] {
        held.free(&mut heap);
    }
    assert_eq!(check_empty(&heap), 1);
    assert_eq!(kernel.calls.get(), 1);
}

#[test]
fn freed_neighbours_join_in_every_order() {
    for order in [[0, 1, 2], [0, 2, 1], [1, 0, 2], [1, 2, 0], [2, 0, 1], [2, 1, 0]] {
        let kernel = Kernel::new(0);
        let mut heap = kernel.heap();
        let mut held = [1, 2, 3].map(|seed| Held::new(&mut heap, 48, 1, seed));
        let guard = Held::new(&mut heap, 16, 1, 4).unwrap();
        for index in order {
            held[index].take().unwrap().free(&mut heap);
            check_walk(&heap);
        }
        let first = heap.blocks().next().unwrap();
        assert!(first.free && first.size == 3 * (HEADER + 48), "order {order:?}");
        guard.free(&mut heap);
        assert_eq!(check_empty(&heap), 1);
    }
}

#[test]
fn every_alignment_is_kept() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let mut held: Vec<Held> =
        (0..=16).map(|log| Held::new(&mut heap, 37, 1 << log, log).unwrap()).collect();
    check_walk(&heap);
    for one in &mut held {
        assert!(one.resize(&mut heap, 1000));
        assert!(one.resize(&mut heap, 5));
        check_walk(&heap);
    }
    for one in held {
        one.free(&mut heap);
    }
    assert_eq!(check_empty(&heap), 1);
}

#[test]
fn an_ordinary_alignment_takes_no_padding() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let held = [1, 2].map(|seed| Held::new(&mut heap, 16, 16, seed).unwrap());
    assert_eq!(held[1].ptr.addr() - held[0].ptr.addr(), HEADER + 16);
}

#[test]
fn a_block_grows_into_a_free_one_and_leaves_the_rest() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let mut a = Held::new(&mut heap, 16, 1, 1).unwrap();
    let b = Held::new(&mut heap, 1024, 1, 2).unwrap();
    let c = Held::new(&mut heap, 16, 1, 3).unwrap();
    let (a_ptr, b_ptr) = (a.ptr, b.ptr);
    b.free(&mut heap);
    assert!(a.resize(&mut heap, 128));
    check_walk(&heap);
    assert_eq!(a.ptr, a_ptr);
    let d = Held::new(&mut heap, 512, 1, 4).unwrap();
    assert!(d.ptr > b_ptr && d.ptr < c.ptr, "the rest was not given back");
    for held in [a, c, d] {
        held.free(&mut heap);
    }
    assert_eq!(check_empty(&heap), 1);
}

#[test]
fn a_block_with_room_does_not_move() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let mut a = Held::new(&mut heap, 1, 1, 1).unwrap();
    let ptr = a.ptr;
    let b = Held::new(&mut heap, 16, 1, 2).unwrap();
    assert!(a.resize(&mut heap, 16));
    assert_eq!(a.ptr, ptr);
    assert!(a.resize(&mut heap, 17));
    assert_ne!(a.ptr, ptr);
    a.free(&mut heap);
    b.free(&mut heap);
    assert_eq!(check_empty(&heap), 1);
}

#[test]
fn a_shrink_gives_back_the_tail() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let mut a = Held::new(&mut heap, 4096, 1, 1).unwrap();
    let b = Held::new(&mut heap, 1024, 1, 2).unwrap();
    let c = Held::new(&mut heap, 16, 1, 3).unwrap();
    let ptr = a.ptr;
    assert!(a.resize(&mut heap, 2048));
    check_walk(&heap);
    b.free(&mut heap);
    assert!(a.resize(&mut heap, 100));
    check_walk(&heap);
    assert_eq!(a.ptr, ptr);
    let d = Held::new(&mut heap, 4900, 1, 4).unwrap();
    assert!(d.ptr < c.ptr, "the tail did not join the free block after it");
    for held in [a, c, d] {
        held.free(&mut heap);
    }
    assert_eq!(check_empty(&heap), 1);
}

#[test]
fn small_growths_take_little_memory() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let mut held = Vec::new();
    for seed in 0..100 {
        let mut one = Held::new(&mut heap, 64, 1, seed).unwrap();
        assert!(one.resize(&mut heap, 128));
        held.push(one);
    }
    check_walk(&heap);
    assert_eq!(kernel.used.get(), STEP);
    held.into_iter().for_each(|one| one.free(&mut heap));
}

#[test]
fn growth_asks_only_for_what_is_missing() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let a = Held::new(&mut heap, 16, 1, 1).unwrap();
    let b = Held::new(&mut heap, 3 * STEP, 1, 2).unwrap();
    check_walk(&heap);
    assert_eq!(kernel.used.get(), (HEADER + 16) + (HEADER + 3 * STEP) + HEADER);
    a.free(&mut heap);
    b.free(&mut heap);
    assert_eq!(check_empty(&heap), 1);
}

#[test]
fn a_refusal_leaves_the_heap_usable() {
    const SIZE: usize = 40_000;
    for refused in 0..5 {
        let kernel = Kernel::new(0);
        let mut heap = kernel.heap();
        let mut held = Vec::new();
        while kernel.calls.get() < refused {
            held.push(Held::new(&mut heap, SIZE, 1, held.len() as u8).unwrap());
        }
        kernel.is_refusing.set(true);
        while let Some(one) = Held::new(&mut heap, SIZE, 1, held.len() as u8) {
            held.push(one);
        }
        check_walk(&heap);
        if let Some(mut last) = held.pop() {
            assert!(!last.resize(&mut heap, 3 * SIZE));
            last.free(&mut heap);
            held.push(Held::new(&mut heap, SIZE, 1, 100).unwrap());
        }
        kernel.is_refusing.set(false);
        held.push(Held::new(&mut heap, SIZE, 1, 101).unwrap());
        held.into_iter().for_each(|one| one.free(&mut heap));
        assert_eq!(check_empty(&heap), 1);
    }
}

#[test]
fn a_size_too_large_is_refused() {
    let kernel = Kernel::new(0);
    let mut heap = kernel.heap();
    let max = isize::MAX as usize;
    let too_large =
        [(max, 1), (max - 15, 16), (max - 4095, 4096), (1, 1 << 62), (1 << 62, 1 << 62)];
    for (size, align) in too_large {
        assert!(heap.alloc(Layout::from_size_align(size, align).unwrap()).is_none());
    }
    assert_eq!(kernel.used.get(), 0);
    for align in [1, 4096] {
        let mut held = Held::new(&mut heap, 100, align, 1).unwrap();
        for size in [usize::MAX, usize::MAX - 15, usize::MAX - 40, max + 1, max, max - 4095] {
            assert!(!held.resize(&mut heap, size));
            check_walk(&heap);
        }
        held.free(&mut heap);
    }
    assert_eq!(check_empty(&heap), 1);
}

#[test]
fn the_programs_own_sbrk_is_stepped_over() {
    for count in [1, 16, 100, 4096] {
        let kernel = Kernel::new(0);
        let mut heap = kernel.heap();
        let mut held = Vec::from([Held::new(&mut heap, 16, 1, 1).unwrap()]);
        for seed in 2..6 {
            let own = kernel.sbrk(count).unwrap();
            let big = Held::new(&mut heap, 70_000, 1, seed).unwrap();
            let (from, to) = (big.ptr.addr(), big.ptr.addr() + big.layout.size());
            assert!(to <= own || from >= own + count, "the program's memory was given out");
            held.push(big);
            check_walk(&heap);
        }
        held.into_iter().for_each(|one| one.free(&mut heap));
        assert_eq!(check_empty(&heap), 5);
        let used = kernel.used.get();
        Held::new(&mut heap, 70_000, 1, 9).unwrap().free(&mut heap);
        assert_eq!(kernel.used.get(), used, "the freed memory was not used again");
    }
}

#[test]
fn an_unaligned_first_break_loses_nothing() {
    for used in 1..=ALIGN {
        let kernel = Kernel::new(used);
        let mut heap = kernel.heap();
        for _ in 0..100 {
            let held = [1, 2].map(|seed| Held::new(&mut heap, 1000, 1, seed).unwrap());
            check_walk(&heap);
            held.into_iter().for_each(|one| one.free(&mut heap));
        }
        assert_eq!(kernel.used.get(), used + STEP);
        Held::new(&mut heap, 2 * STEP, 1, 3).unwrap().free(&mut heap);
        assert_eq!(check_empty(&heap), 1, "contiguous memory did not join");
    }
}

/// A fixed sequence of numbers that look random.
struct Random(u64);

impl Random {
    /// The next number, below `limit`.
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % limit
    }

    /// True once in `count` times.
    fn one_in(&mut self, count: usize) -> bool {
        self.below(count) == 0
    }
}

/// Check every allocation in `held` by the test's own account of them: that they
/// are aligned, that none overlaps another or the program's memory in `own`, and
/// that each byte is what was written.
fn check_held(held: &mut [Held], own: &[(usize, usize)]) {
    held.sort_unstable_by_key(|one| one.ptr.addr());
    let mut end = 0;
    for one in held.iter() {
        assert!(one.ptr.addr().is_multiple_of(one.layout.align()));
        let start = one.ptr.addr();
        end = one.check_after(end);
        assert!(own.iter().all(|&(from, to)| end <= from || start >= to));
    }
}

#[test]
fn random_calls_keep_every_allocation_whole() {
    let (seeds, steps) = if cfg!(miri) { (1..=2, 100) } else { (1..=20, 2000) };
    for seed in seeds {
        let mut random = Random(0x9e37_79b9_7f4a_7c15 ^ seed);
        let kernel = Kernel::new(random.below(ALIGN));
        let mut heap = kernel.heap();
        let mut held: Vec<Held> = Vec::new();
        let mut own = Vec::new();
        for step in 0..steps {
            kernel.is_refusing.set(random.one_in(4));
            let index = random.below(held.len().max(1));
            match random.below(10) {
                0..4 if held.len() < 40 => {
                    let most = if random.one_in(30) { 20_000 } else { 400 };
                    let logs = if random.one_in(8) { 13 } else { 6 };
                    let size = 1 + random.below(most);
                    let align = 1 << random.below(logs);
                    held.extend(Held::new(&mut heap, size, align, step as u8));
                }
                4..6 if !held.is_empty() => held.swap_remove(index).free(&mut heap),
                6..9 if !held.is_empty() => {
                    let size = 1 + random.below(2 * held[index].layout.size() + 50);
                    held[index].resize(&mut heap, size);
                }
                9 if random.one_in(10) => {
                    let count = 1 + random.below(100);
                    own.extend(kernel.sbrk(count).map(|from| (from, from + count)));
                }
                _ => {}
            }
            check_held(&mut held, &own);
            check_walk(&heap);
        }
        held.into_iter().for_each(|one| one.free(&mut heap));
        check_empty(&heap);
    }
}
