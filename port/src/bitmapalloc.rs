/// bitmapalloc implements a very simple bitmap page allocator.
///
/// Benefits of the current implementation:
///  - Doesn't require any allocations, so can be used without fear while
///    manipulating the page tables.
///
/// Downsides:
///  - Can't be dynamically resized.
use core::fmt;

use crate::{
    mem::{PhysAddr, PhysRange},
    pagealloc::PageAllocError::{self, MisalignedAddr},
};

/// Simple bitmap.  Bear in mind that logically, bit 0 is the rightmost bit,
/// so writing out as bytes will have the bits logically reversed.
struct Bitmap<const SIZE_BYTES: usize> {
    bytes: [u8; SIZE_BYTES],
}

impl<const SIZE_BYTES: usize> Bitmap<SIZE_BYTES> {
    pub const fn new(init_value: u8) -> Self {
        Self { bytes: [init_value; SIZE_BYTES] }
    }

    /// Set bit `i` within the bitmap
    pub fn set(&mut self, i: usize, b: bool) {
        let byte_idx = i / 8;
        let bit_idx = i % 8;
        if b {
            self.bytes[byte_idx] |= 1 << bit_idx;
        } else {
            self.bytes[byte_idx] &= !(1 << bit_idx);
        }
    }

    /// Get bit `i` within the bitmap
    pub fn get(&self, i: usize) -> bool {
        let byte_idx = i / 8;
        let bit_idx = i % 8;
        self.bytes[byte_idx] & (1 << bit_idx) != 0
    }
}

/// The most ranges `free_unused_ranges` will take from each of its iterators
/// before it gives up, leaving the bitmap unchanged.
const MAX_RANGES: usize = 16;

/// Allocator where each page is represented by a single bit.
///   0: free, 1: allocated
///
/// Pages are indexed from `start`, the lowest physical address the allocator
/// tracks, so that no bitmap is spent on the hole below the start of RAM.
/// `end` is used to indicate the extent of the memory.  Anything beyond this
/// will be marked as allocated.  The bitmaps track
/// `NUM_BITMAPS * BITMAP_SIZE_BYTES * 8 * page_size` bytes of memory.
pub struct BitmapPageAlloc<const NUM_BITMAPS: usize, const BITMAP_SIZE_BYTES: usize> {
    bitmaps: [Bitmap<BITMAP_SIZE_BYTES>; NUM_BITMAPS],
    page_size: usize,          // Size of pages represented by single bit
    start: PhysAddr,           // Lower bound of the physical memory tracked
    end: PhysAddr,             // Upper bound of the physical memory tracked
    next_pa_to_scan: PhysAddr, // PhysAddr from which to start scanning for next allocation
}

impl<const NUM_BITMAPS: usize, const BITMAP_SIZE_BYTES: usize>
    BitmapPageAlloc<NUM_BITMAPS, BITMAP_SIZE_BYTES>
{
    pub const fn new_all_allocated(page_size: usize) -> Self {
        let end = PhysAddr::new((NUM_BITMAPS * BITMAP_SIZE_BYTES * 8 * page_size) as u64);
        Self {
            bitmaps: [const { Bitmap::<BITMAP_SIZE_BYTES>::new(0xff) }; NUM_BITMAPS],
            page_size,
            start: PhysAddr::new(0),
            end,
            next_pa_to_scan: PhysAddr::new(0),
        }
    }

    /// Returns number of physical bytes a single bitmap byte can cover.
    const fn bytes_per_bitmap_byte(&self) -> usize {
        8 * self.page_size
    }

    /// Returns number of physical bytes a single bitmap can cover.
    const fn bytes_per_bitmap(&self) -> usize {
        BITMAP_SIZE_BYTES * self.bytes_per_bitmap_byte()
    }

    /// Returns number of physical bytes covered by all bitmaps.
    const fn max_bytes(&self) -> usize {
        NUM_BITMAPS * self.bytes_per_bitmap()
    }

    /// Mark every page the range covers as allocated.
    #[cfg(test)]
    fn mark_allocated(&mut self, range: PhysRange) -> Result<(), PageAllocError> {
        self.mark_range(range, true)
    }

    /// Mark the bits corresponding to the given range as free.
    #[cfg(test)]
    fn mark_free(&mut self, range: PhysRange) -> Result<(), PageAllocError> {
        self.mark_range(range, false)
    }

    /// Mark free every page in `available` that isn't covered by `reserved`
    /// or `used`.  The ranges in `available` describe the memory the
    /// allocator manages; anything outside them stays allocated, as do the
    /// holes between the ranges in `available`.  Only whole pages are freed:
    /// a page shared with a `reserved` or `used` range stays allocated.
    ///
    /// Every range must be page aligned, and the memory in `available` must
    /// fit within the bitmaps.  A misaligned or out-of-bounds range is an
    /// error.  Every range is checked before any page is freed, and the
    /// iterators are buffered as they are checked, so an error leaves the
    /// bitmap unchanged.
    pub fn free_unused_ranges(
        &mut self,
        available: impl Iterator<Item = PhysRange>,
        reserved: impl Iterator<Item = PhysRange>,
        used: impl Iterator<Item = PhysRange>,
    ) -> Result<(), PageAllocError> {
        let mut available_ranges = [None; MAX_RANGES];
        let mut num_available = 0;
        let mut start = PhysAddr::new(u64::MAX);
        let mut end = PhysAddr::new(0);
        for range in available {
            if !Self::is_page_aligned(range, self.page_size) {
                return Err(MisalignedAddr);
            }
            if range.end < range.start {
                return Err(PageAllocError::OutOfBounds);
            }
            if num_available == MAX_RANGES {
                return Err(PageAllocError::OutOfBounds);
            }
            available_ranges[num_available] = Some(range);
            num_available += 1;
            if range.start < start {
                start = range.start;
            }
            if range.end > end {
                end = range.end;
            }
        }
        if num_available == 0 {
            return Err(PageAllocError::OutOfBounds);
        }
        if (end.addr() - start.addr()) > self.max_bytes() as u64 {
            return Err(PageAllocError::OutOfBounds);
        }

        let mut excluded_ranges = [None; MAX_RANGES];
        let mut num_excluded = 0;
        for range in reserved.chain(used) {
            if !Self::is_page_aligned(range, self.page_size) {
                return Err(MisalignedAddr);
            }
            if range.end < range.start {
                return Err(PageAllocError::OutOfBounds);
            }
            if num_excluded == MAX_RANGES {
                return Err(PageAllocError::OutOfBounds);
            }
            excluded_ranges[num_excluded] = Some(range);
            num_excluded += 1;
        }

        for i in 1..num_excluded {
            let mut j = i;
            while j > 0 && excluded_ranges[j - 1].unwrap().start > excluded_ranges[j].unwrap().start
            {
                excluded_ranges.swap(j - 1, j);
                j -= 1;
            }
        }

        self.start = start;
        self.end = end;

        for range in available_ranges.into_iter().flatten() {
            let mut next_start = range.start;
            for excluded in excluded_ranges.iter().flatten() {
                if excluded.end <= next_start || excluded.start >= range.end {
                    continue;
                }
                if excluded.start > next_start {
                    self.mark_range(PhysRange::new(next_start, excluded.start), false)?;
                }
                if excluded.end > next_start {
                    next_start = excluded.end;
                }
            }
            if next_start < range.end {
                self.mark_range(PhysRange::new(next_start, range.end), false)?;
            }
        }

        self.next_pa_to_scan = start; // Just set to the start for simplicity

        Ok(())
    }

    /// The memory that the allocator tracks, holes and all.
    pub fn tracked(&self) -> PhysRange {
        PhysRange::new(self.start, self.end)
    }

    /// Try to allocate the next available page.
    pub fn allocate(&mut self) -> Result<PhysAddr, PageAllocError> {
        let (first_bitmap_idx, first_byte_idx, _) = self.physaddr_as_indices(self.next_pa_to_scan);

        let found_indices = self
            .indices_from(first_bitmap_idx, first_byte_idx)
            .find(|indices| self.byte(indices) != 0xff);

        if let Some(indices) = found_indices {
            // Mark the page as allocated and return the address
            let byte = &mut self.bitmaps[indices.bitmap].bytes[indices.byte];
            let num_leading_ones = byte.trailing_ones() as usize;
            *byte |= 1 << num_leading_ones;

            let pa = self.indices_as_physaddr(indices.bitmap, indices.byte, num_leading_ones);
            self.next_pa_to_scan = pa;
            Ok(pa)
        } else {
            Err(PageAllocError::OutOfSpace)
        }
    }

    /// Allocate `count` pages that follow each other, the lowest that are free,
    /// and return the address of the first, which is a multiple of `align`.  All of
    /// them are below `limit`.
    pub fn allocate_run(
        &mut self,
        count: usize,
        align: u64,
        limit: PhysAddr,
    ) -> Result<PhysAddr, PageAllocError> {
        let end = limit.min(self.end).max(self.start).addr();
        let pages = ((end - self.start.addr()) as usize).min(self.max_bytes()) / self.page_size;
        let pages_per_bitmap = BITMAP_SIZE_BYTES * 8;
        let mut free = 0;
        for page in 0..pages {
            let address = self.start + (page * self.page_size) as u64;
            if self.bitmaps[page / pages_per_bitmap].get(page % pages_per_bitmap)
                || free == 0 && !address.is_multiple_of(align)
            {
                free = 0;
                continue;
            }
            free += 1;
            if free == count {
                let first = self.start + ((page + 1 - count) * self.page_size) as u64;
                self.mark_range(PhysRange::with_pa_len(first, count * self.page_size), true)?;
                return Ok(first);
            }
        }
        Err(PageAllocError::OutOfSpace)
    }

    /// Return the page at `pa` to the free pool.  `pa` must be page aligned,
    /// and it is an error to release a page that isn't allocated, or one
    /// outside the memory the allocator tracks.
    pub fn deallocate(&mut self, pa: PhysAddr) -> Result<(), PageAllocError> {
        if !pa.addr().is_multiple_of(self.page_size as u64) {
            return Err(MisalignedAddr);
        }
        if pa < self.start || pa >= self.end {
            return Err(PageAllocError::OutOfBounds);
        }
        let (bitmap_idx, byte_idx, bit_in_byte_idx) = self.physaddr_as_indices(pa);
        if bitmap_idx >= self.bitmaps.len() {
            return Err(PageAllocError::OutOfBounds);
        }
        let bit = 8 * byte_idx + bit_in_byte_idx;
        if !self.bitmaps[bitmap_idx].get(bit) {
            return Err(PageAllocError::NotAllocated);
        }
        self.bitmaps[bitmap_idx].set(bit, false);
        Ok(())
    }

    /// Return a tuple of (bytes used, total bytes available) based on the page allocator.
    /// Only the pages within the memory tracked by the allocator are counted;
    /// a page counts as used unless it is free in the bitmap.
    pub fn usage_bytes(&self) -> (usize, usize) {
        // We count free because the last bits might be marked partially 'allocated'
        // if the end comes in the middle of a byte in the bitmap.
        let mut free_bytes: usize = 0;
        for indices in self.indices() {
            free_bytes += self.byte(&indices).count_zeros() as usize * self.page_size;
        }
        let total = (self.end.addr() - self.start.addr()) as usize;
        (total - free_bytes, total)
    }

    fn is_page_aligned(range: PhysRange, page_size: usize) -> bool {
        range.start.is_multiple_of(page_size as u64) && range.end.is_multiple_of(page_size as u64)
    }

    /// For the given physaddr, returns a tuple of (the bitmap containing pa,
    /// the index of the byte containing the pa, and the index of the bit within that byte).
    fn physaddr_as_indices(&self, pa: PhysAddr) -> (usize, usize, usize) {
        assert!(pa >= self.start);

        let offset = (pa.addr() - self.start.addr()) as usize;

        // Get the index of the bitmap containing the pa
        let bytes_per_bitmap = self.bytes_per_bitmap();
        let bitmap_idx = offset / bytes_per_bitmap;

        // Get the byte within the bitmap representing the pa
        let pa_offset_into_bitmap = offset % bytes_per_bitmap;
        let bytes_per_bitmap_byte = self.bytes_per_bitmap_byte();
        let byte_idx = pa_offset_into_bitmap / bytes_per_bitmap_byte;

        // Finally get the bit within the byte
        let bit_in_byte_idx =
            (pa_offset_into_bitmap - (byte_idx * bytes_per_bitmap_byte)) / self.page_size;

        (bitmap_idx, byte_idx, bit_in_byte_idx)
    }

    /// Given the bitmap index, byte index within the bitmap, and bit index within the byte,
    /// return the corresponding PhysAddr.
    fn indices_as_physaddr(
        &self,
        bitmap_idx: usize,
        byte_idx: usize,
        bit_in_byte_idx: usize,
    ) -> PhysAddr {
        PhysAddr::new(
            self.start.addr()
                + ((bitmap_idx * self.bytes_per_bitmap())
                    + (byte_idx * self.bytes_per_bitmap_byte())
                    + (bit_in_byte_idx * self.page_size)) as u64,
        )
    }

    fn mark_range(&mut self, range: PhysRange, mark_allocated: bool) -> Result<(), PageAllocError> {
        if !Self::is_page_aligned(range, self.page_size) {
            return Err(MisalignedAddr);
        }
        if range.start < self.start || range.end > self.end || range.end < range.start {
            return Err(PageAllocError::OutOfBounds);
        }

        for pa in (range.start..range.end).step_by(self.page_size) {
            let (bitmap_idx, byte_idx, bit_in_byte_idx) = self.physaddr_as_indices(pa);
            if bitmap_idx >= self.bitmaps.len() {
                return Err(PageAllocError::OutOfBounds);
            }

            let bitmap = &mut self.bitmaps[bitmap_idx];
            bitmap.set(8 * byte_idx + bit_in_byte_idx, mark_allocated);
        }
        Ok(())
    }

    /// Iterate over each of the bytes in turn.  Iterates only over the bytes
    /// covering pages from `start` up to `end`.  If `end` is within one of the
    /// bytes, that byte will be returned.
    fn indices(&self) -> impl Iterator<Item = ByteIndices> + '_ {
        self.indices_from(0, 0)
    }

    /// Iterate over each of the bytes in turn, starting from a particular bitmap
    /// and byte, and looping to iterate across all bytes.  Iterates only over the bytes
    /// covering pages from `start` up to `end`.  If `end` is within one of the
    /// bytes, that byte will be returned.  A start past `end` starts from the first byte.
    fn indices_from(
        &self,
        start_bitmap_idx: usize,
        start_byte_idx: usize,
    ) -> impl Iterator<Item = ByteIndices> + '_ {
        let num_bytes = (self.end.addr() - self.start.addr())
            .div_ceil(self.bytes_per_bitmap_byte() as u64)
            .min((NUM_BITMAPS * BITMAP_SIZE_BYTES) as u64) as usize;
        let start = start_bitmap_idx * BITMAP_SIZE_BYTES + start_byte_idx;
        let start = if start < num_bytes { start } else { 0 };
        (0..num_bytes).map(move |i| {
            let i = (start + i) % num_bytes;
            ByteIndices { bitmap: i / BITMAP_SIZE_BYTES, byte: i % BITMAP_SIZE_BYTES }
        })
    }

    fn byte(&self, indices: &ByteIndices) -> u8 {
        self.bitmaps[indices.bitmap].bytes[indices.byte]
    }

    #[cfg(test)]
    fn bytes(&self) -> Vec<u8> {
        self.indices().map(|idx| self.byte(&idx)).collect::<Vec<u8>>()
    }
}

struct ByteIndices {
    bitmap: usize,
    byte: usize,
}

/// fmt::Debug is useful in small test cases, but would be too verbose for a
/// realistic bitmap.
impl<const NUM_BITMAPS: usize, const BITMAP_SIZE_BYTES: usize> fmt::Debug
    for BitmapPageAlloc<NUM_BITMAPS, BITMAP_SIZE_BYTES>
{
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "0x")?;
        for b in self.indices() {
            write!(f, "{:02x}", self.byte(&b))?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mem::PAGE_SIZE_4K;

    #[test]
    fn bitmappagealloc_mark_allocated_and_free() -> Result<(), PageAllocError> {
        // Create a new allocator and mark it all freed
        // 2 bitmaps, 2 bytes per bitmap, mapped to pages of 4 bytes
        // 32 bits, 128 bytes physical memory
        let mut alloc = BitmapPageAlloc::<2, 2>::new_all_allocated(4);
        alloc.mark_free(PhysRange::with_end(0, alloc.max_bytes() as u64))?;

        // Mark a range as allocated - 10 bits
        alloc.mark_allocated(PhysRange::with_end(4, 44))?;
        assert_eq!(alloc.bytes(), [0xfe, 0x07, 0x00, 0x00]);

        // Free the first two pages again
        alloc.mark_free(PhysRange::with_end(0, 8))?;
        assert_eq!(alloc.bytes(), [0xfc, 0x07, 0x00, 0x00]);
        Ok(())
    }

    #[test]
    fn bitmappagealloc_allocate_until_full() -> Result<(), PageAllocError> {
        // 2 bitmaps, 2 bytes per bitmap, mapped to pages of 4 bytes
        // 32 bits, 128 bytes physical memory
        let mut alloc = BitmapPageAlloc::<2, 2>::new_all_allocated(4);
        alloc.mark_free(PhysRange::with_end(0, 128))?;
        assert_eq!(alloc.usage_bytes(), (0, 128));

        // Mark a range as allocated - 10 bits
        alloc.mark_allocated(PhysRange::with_end(4, 44))?;
        assert_eq!(alloc.usage_bytes(), (40, 128));
        assert_eq!(alloc.bytes(), [0xfe, 0x07, 0x00, 0x00]);

        // Now try to allocate the next 3 free pages
        assert_eq!(alloc.allocate()?, PhysAddr::new(0));
        assert_eq!(alloc.allocate()?, PhysAddr::new(44));
        assert_eq!(alloc.allocate()?, PhysAddr::new(48));

        // Allocate until we run out of pages.  At this point there are 19
        // pages left, so allocate them, and then assert one more fails
        for _ in 0..19 {
            alloc.allocate()?;
        }
        assert_eq!(alloc.bytes(), [0xff, 0xff, 0xff, 0xff]);
        assert_eq!(alloc.allocate().unwrap_err(), PageAllocError::OutOfSpace);
        Ok(())
    }

    #[test]
    fn physaddr_as_indices() {
        let alloc = BitmapPageAlloc::<2, 4096>::new_all_allocated(4096);
        let bytes_per_bitmap = alloc.bytes_per_bitmap() as u64;

        assert_eq!(alloc.physaddr_as_indices(PhysAddr::new(0)), (0, 0, 0));
        assert_eq!(alloc.physaddr_as_indices(PhysAddr::new(4096)), (0, 0, 1));
        assert_eq!(alloc.physaddr_as_indices(PhysAddr::new(8192)), (0, 0, 2));
        assert_eq!(alloc.physaddr_as_indices(PhysAddr::new(4096 * 8)), (0, 1, 0));
        assert_eq!(alloc.physaddr_as_indices(PhysAddr::new(4096 * 9)), (0, 1, 1));
        assert_eq!(alloc.physaddr_as_indices(PhysAddr::new(bytes_per_bitmap)), (1, 0, 0));
        assert_eq!(
            alloc.physaddr_as_indices(PhysAddr::new(bytes_per_bitmap + 4096 * 9)),
            (1, 1, 1)
        );
    }

    #[test]
    fn indices_as_physaddr() {
        let alloc = BitmapPageAlloc::<2, 4096>::new_all_allocated(4096);
        let bytes_per_bitmap = alloc.bytes_per_bitmap() as u64;

        assert_eq!(alloc.indices_as_physaddr(0, 0, 0), PhysAddr::new(0));
        assert_eq!(alloc.indices_as_physaddr(0, 0, 1), PhysAddr::new(4096));
        assert_eq!(alloc.indices_as_physaddr(0, 1, 0), PhysAddr::new(4096 * 8));
        assert_eq!(alloc.indices_as_physaddr(0, 1, 1), PhysAddr::new(4096 * 9));
        assert_eq!(alloc.indices_as_physaddr(1, 0, 0), PhysAddr::new(bytes_per_bitmap));
        assert_eq!(alloc.indices_as_physaddr(1, 1, 1), PhysAddr::new(bytes_per_bitmap + 4096 * 9));
    }

    /// One bitmap of 64 bytes tracks 2 MiB of 4 KiB pages.  RAM starts at
    /// 1 GiB: no bitmap is spent on the hole below it, and the pages are
    /// indexed from the start of RAM.
    #[test]
    fn ram_start_is_tracked() -> Result<(), PageAllocError> {
        let mut alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        let ram = PhysRange::with_end(0x4000_0000, 0x4020_0000);
        alloc.free_unused_ranges([ram].into_iter(), core::iter::empty(), core::iter::empty())?;
        assert_eq!(alloc.usage_bytes(), (0, 0x20_0000));
        assert_eq!(alloc.allocate()?, PhysAddr::new(0x4000_0000));
        assert_eq!(alloc.usage_bytes(), (PAGE_SIZE_4K, 0x20_0000));
        Ok(())
    }

    /// Three bitmaps track 6 MiB: 2 MiB at 0, a 2 MiB hole, and 2 MiB at
    /// 4 MiB.  The hole is tracked but not free, so it counts as used, and
    /// its pages are never handed out.
    #[test]
    fn multiple_ranges_with_hole() -> Result<(), PageAllocError> {
        let mut alloc = BitmapPageAlloc::<3, 64>::new_all_allocated(PAGE_SIZE_4K);
        let low = PhysRange::with_len(0, 0x20_0000);
        let high = PhysRange::with_len(0x40_0000, 0x20_0000);
        alloc.free_unused_ranges(
            [low, high].into_iter(),
            core::iter::empty(),
            core::iter::empty(),
        )?;
        assert_eq!(alloc.usage_bytes(), (0x20_0000, 0x60_0000));

        for _ in 0..512 {
            alloc.allocate()?;
        }
        assert_eq!(alloc.allocate()?, PhysAddr::new(0x40_0000));
        Ok(())
    }

    /// The reserved pages at 0x1_0000..0x2_0000 and the used pages at
    /// 0x8000..0xc000 stay allocated; the rest of RAM is free, and the
    /// allocations walk around both.
    #[test]
    fn excludes_reserved_and_used_ranges() -> Result<(), PageAllocError> {
        let mut alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        let ram = PhysRange::with_len(0, 0x20_0000);
        let reserved = [PhysRange::with_len(0x1_0000, 0x1_0000)];
        let used = [PhysRange::with_len(0x8000, 0x4000)];
        alloc.free_unused_ranges([ram].into_iter(), reserved.into_iter(), used.into_iter())?;

        assert_eq!(alloc.usage_bytes(), (0x1_4000, 0x20_0000));

        for pa in 0..8u64 {
            assert_eq!(alloc.allocate()?, PhysAddr::new(pa * PAGE_SIZE_4K as u64));
        }
        assert_eq!(alloc.allocate()?, PhysAddr::new(0xc000));
        for pa in (0xd000..0x1_0000u64).step_by(PAGE_SIZE_4K) {
            assert_eq!(alloc.allocate()?, PhysAddr::new(pa));
        }
        assert_eq!(alloc.allocate()?, PhysAddr::new(0x2_0000));
        Ok(())
    }

    /// A misaligned start, a misaligned end, and a misaligned range in the
    /// reserved or used iterators are all errors, and the bitmap is
    /// unchanged.
    #[test]
    fn misaligned_ranges_are_errors() {
        let mut alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        let before = alloc.bytes();

        assert_eq!(
            alloc.free_unused_ranges(
                [PhysRange::with_len(0x100, 0x1000)].into_iter(),
                core::iter::empty(),
                core::iter::empty()
            ),
            Err(MisalignedAddr)
        );
        assert_eq!(
            alloc.free_unused_ranges(
                [PhysRange::with_end(0, 0x1100)].into_iter(),
                core::iter::empty(),
                core::iter::empty()
            ),
            Err(MisalignedAddr)
        );
        assert_eq!(
            alloc.free_unused_ranges(
                [PhysRange::with_len(0, 0x2000)].into_iter(),
                [PhysRange::with_len(0x100, 0x1000)].into_iter(),
                core::iter::empty()
            ),
            Err(MisalignedAddr)
        );
        assert_eq!(
            alloc.free_unused_ranges(
                [PhysRange::with_len(0, 0x2000)].into_iter(),
                core::iter::empty(),
                [PhysRange::with_len(0x100, 0x1000)].into_iter()
            ),
            Err(MisalignedAddr)
        );
        assert_eq!(alloc.bytes(), before);
    }

    /// The first range is fine, the second is misaligned: the failure is
    /// found before any page is freed, so the bitmap is unchanged.  A range
    /// beyond the bitmaps is an error too, and so is no memory ranges at
    /// all.
    #[test]
    fn failed_init_leaves_bitmap_unchanged() -> Result<(), PageAllocError> {
        let mut alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        let ram = PhysRange::with_len(0, 0x20_0000);
        alloc.free_unused_ranges([ram].into_iter(), core::iter::empty(), core::iter::empty())?;
        let bytes = alloc.bytes();
        let usage = alloc.usage_bytes();

        let bad = PhysRange::with_len(0x40_0000, 0x20_100);
        assert_eq!(
            alloc.free_unused_ranges(
                [ram, bad].into_iter(),
                core::iter::empty(),
                core::iter::empty()
            ),
            Err(MisalignedAddr)
        );
        assert_eq!(alloc.bytes(), bytes);
        assert_eq!(alloc.usage_bytes(), usage);

        let huge = PhysRange::with_len(0, 0x400_0000);
        assert_eq!(
            alloc.free_unused_ranges([huge].into_iter(), core::iter::empty(), core::iter::empty()),
            Err(PageAllocError::OutOfBounds)
        );
        assert_eq!(alloc.bytes(), bytes);
        assert_eq!(alloc.usage_bytes(), usage);

        assert_eq!(
            alloc.free_unused_ranges([].into_iter(), core::iter::empty(), core::iter::empty()),
            Err(PageAllocError::OutOfBounds)
        );
        Ok(())
    }

    /// A page handed out by `allocate` can be released with `deallocate`,
    /// and the next allocation hands it out again.  Releasing a misaligned
    /// address, a page that isn't allocated, or one outside the memory the
    /// allocator tracks, is an error and leaves the bitmap unchanged.
    #[test]
    fn deallocate_returns_pages_to_the_pool() -> Result<(), PageAllocError> {
        let mut alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        let ram = PhysRange::with_len(0x4000_0000, 0x20_0000);
        alloc.free_unused_ranges([ram].into_iter(), core::iter::empty(), core::iter::empty())?;

        let page = alloc.allocate()?;
        assert_eq!(alloc.deallocate(page), Ok(()));
        assert_eq!(alloc.usage_bytes(), (0, 0x20_0000));
        assert_eq!(alloc.allocate()?, page);
        assert_eq!(alloc.deallocate(page), Ok(()));

        assert_eq!(alloc.deallocate(page), Err(PageAllocError::NotAllocated));
        assert_eq!(
            alloc.deallocate(PhysAddr::new(0x4000_0100)),
            Err(PageAllocError::MisalignedAddr)
        );
        assert_eq!(alloc.deallocate(PhysAddr::new(0x1000)), Err(PageAllocError::OutOfBounds));
        assert_eq!(alloc.deallocate(PhysAddr::new(0x6000_0000)), Err(PageAllocError::OutOfBounds));
        assert_eq!(alloc.usage_bytes(), (0, 0x20_0000));
        Ok(())
    }

    /// A run skips gaps that are too short, crosses from one bitmap to the next,
    /// ends below the limit, and can be released page by page.
    #[test]
    fn a_run_is_free_pages_in_a_row() -> Result<(), PageAllocError> {
        // 32 pages of 4 bytes from 0x100 on, of which 2, 6 and 7 are in use.
        let mut alloc = BitmapPageAlloc::<2, 2>::new_all_allocated(4);
        let ram = PhysRange::with_len(0x100, 128);
        let used = [PhysRange::with_len(0x108, 4), PhysRange::with_len(0x118, 8)];
        alloc.free_unused_ranges([ram].into_iter(), core::iter::empty(), used.into_iter())?;
        let limit = PhysAddr::new(0x180);

        assert_eq!(alloc.allocate_run(3, 4, limit)?, PhysAddr::new(0x10c));
        assert_eq!(alloc.bytes(), [0xfc, 0x00, 0x00, 0x00]);
        assert_eq!(
            alloc.allocate_run(12, 4, PhysAddr::new(0x14f)),
            Err(PageAllocError::OutOfSpace)
        );
        assert_eq!(alloc.allocate_run(12, 4, PhysAddr::new(0x150))?, PhysAddr::new(0x120));
        assert_eq!(alloc.bytes(), [0xfc, 0xff, 0x0f, 0x00]);
        assert_eq!(alloc.allocate_run(13, 4, limit), Err(PageAllocError::OutOfSpace));
        assert_eq!(alloc.allocate_run(1, 4, PhysAddr::new(0x80)), Err(PageAllocError::OutOfSpace));
        assert_eq!(alloc.allocate_run(0, 4, limit), Err(PageAllocError::OutOfSpace));
        assert_eq!(alloc.allocate()?, PhysAddr::new(0x100));

        for page in 0..12 {
            alloc.deallocate(PhysAddr::new(0x120 + 4 * page))?;
        }
        assert_eq!(alloc.allocate_run(24, 4, PhysAddr::new(u64::MAX))?, PhysAddr::new(0x120));
        Ok(())
    }

    /// The addresses are aligned, not the places in the bitmap, and a run that breaks
    /// off starts again at the next multiple.  There are 30 pages of 4 bytes from 0x108
    /// on, of which the one at 0x124 is in use.
    #[test]
    fn a_run_starts_at_a_multiple_of_its_alignment() -> Result<(), PageAllocError> {
        let mut alloc = BitmapPageAlloc::<2, 2>::new_all_allocated(4);
        let ram = PhysRange::with_end(0x108, 0x180);
        let used = PhysRange::with_len(0x124, 4);
        alloc.free_unused_ranges([ram].into_iter(), core::iter::empty(), [used].into_iter())?;
        let limit = PhysAddr::new(u64::MAX);

        assert_eq!(alloc.allocate_run(3, 0x10, limit)?, PhysAddr::new(0x110));
        assert_eq!(alloc.allocate_run(2, 0x20, limit)?, PhysAddr::new(0x140));
        assert_eq!(alloc.allocate_run(1, 0x20, limit)?, PhysAddr::new(0x120));
        assert_eq!(alloc.allocate_run(8, 0x20, limit)?, PhysAddr::new(0x160));
        assert_eq!(alloc.allocate_run(1, 0x20, limit), Err(PageAllocError::OutOfSpace));
        assert_eq!(alloc.allocate_run(1, 4, limit)?, PhysAddr::new(0x108));
        Ok(())
    }

    /// A new allocator has everything allocated: nothing is free, and the
    /// total is the whole extent of the bitmaps.  After freeing a range,
    /// used counts the pages outside it: the pages below the start of RAM
    /// are not part of the total.  Pages in the used range count as used,
    /// and so does every page allocated from the free ones.
    #[test]
    fn usage_bytes_counts_only_pages_in_ram() -> Result<(), PageAllocError> {
        let alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        assert_eq!(alloc.usage_bytes(), (alloc.max_bytes(), alloc.max_bytes()));

        let mut alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        let ram = PhysRange::with_end(0x4000_0000, 0x4010_0000);
        alloc.free_unused_ranges([ram].into_iter(), core::iter::empty(), core::iter::empty())?;
        assert_eq!(alloc.usage_bytes(), (0, 0x10_0000));

        let mut alloc = BitmapPageAlloc::<1, 64>::new_all_allocated(PAGE_SIZE_4K);
        let used = [PhysRange::with_len(0x4008_0000, 0x4000)];
        alloc.free_unused_ranges([ram].into_iter(), core::iter::empty(), used.into_iter())?;
        assert_eq!(alloc.usage_bytes(), (0x4000, 0x10_0000));
        alloc.allocate()?;
        assert_eq!(alloc.usage_bytes(), (0x5000, 0x10_0000));
        Ok(())
    }
}
