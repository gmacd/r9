/// This module acts as an interface between the portable allocator and the
/// arch-specific use of it.
///
/// The page allocator is constructed and finalised in a number of phases:
/// 1. `init_page_allocator` to create a fixed size allocator assuming everything
///    is in use except a small number of statically defined pages available for
///    setting up the initial page tables.
/// 2. `free_unused_ranges` to mark available ranges as the inverse of the
///    physical memory map within the bounds of the available memory.
/// 3. `init_page_counts` to have a count for each page, once memory can be mapped.
///
/// A page that address spaces own may be mapped by several of them.  Each has its share of
/// it, and `free_physpage` gives up one, so that the last frees the page.
use crate::deviceutil;
use port::bitmapalloc::BitmapPageAlloc;
use port::fdt::DeviceTree;
use port::mem::PhysAddr;
use port::mem::PhysRange;
use port::pagealloc::PageAllocError;
use port::pagecount::PageCounts;
use port::{mcslock::IrqLock, mem::PAGE_SIZE_4K, println};

/// The bitmap page allocator: 128 bitmaps of 4 KiB each.  The bitmap costs
/// 512 KiB of static memory and tracks 16 GiB of 4 KiB pages, which is the
/// whole of the Pi 500+'s RAM.
const NUM_BITMAPS: usize = 128;
const BITMAP_SIZE: usize = PAGE_SIZE_4K;

/// The number of bytes of memory the bitmaps track.
const TRACKED_BYTES: usize = NUM_BITMAPS * BITMAP_SIZE * 8 * PAGE_SIZE_4K;

/// The most memory ranges taken from the device tree.  Trees describe only a
/// handful of memory regions; any beyond this are left out.
const MAX_MEMORY_RANGES: usize = 16;

static PAGE_ALLOC: IrqLock<Pages> = IrqLock::new(
    "page_alloc",
    const {
        Pages {
            bitmaps: BitmapPageAlloc::<NUM_BITMAPS, BITMAP_SIZE>::new_all_allocated(PAGE_SIZE_4K),
            counts: None,
        }
    },
);

/// Which pages are allocated, and how many address spaces have each.  One lock is for both,
/// so that the space that gives up its share last is the one that frees the page.
struct Pages {
    bitmaps: BitmapPageAlloc<NUM_BITMAPS, BITMAP_SIZE>,
    counts: Option<PageCounts<'static>>,
}

/// The bitmap allocator has all pages marked as allocated initially.  We'll
/// add some pages (mark free) to allow us to set up the page tables and build
/// a memory map.  Once the memory map has been build, we can mark all the unused
/// space as available.  This allows us to use only one page allocator throughout.
pub fn init_page_allocator(
    dt: &DeviceTree,
    used_ranges: impl Iterator<Item = PhysRange>,
) -> Result<(), PageAllocError> {
    let mut memory = [None; MAX_MEMORY_RANGES];
    let mut num_memory = 0;
    for range in memory_ranges(dt).take(MAX_MEMORY_RANGES) {
        memory[num_memory] = Some(range);
        num_memory += 1;
    }
    if num_memory == 0 {
        panic!("error:pagealloc:free_unused_ranges: can't get memory from dtb\n");
    }

    let left_out = clamp_to_tracked(&mut memory);
    if left_out != 0 {
        println!(
            "r9: warning: {left_out} bytes of memory left out, more than the page allocator can track"
        );
    }

    let reserved = dt.memreserve_ranges().chain(dt.reserved_memory_ranges()).map(whole_pages);

    PAGE_ALLOC.with(|page_alloc| {
        page_alloc.bitmaps.free_unused_ranges(memory.into_iter().flatten(), reserved, used_ranges)
    })
}

/// The whole pages `range` touches.  Firmware can reserve a range of any size,
/// and the page allocator refuses one that isn't page-aligned.
fn whole_pages(range: PhysRange) -> PhysRange {
    range.round(PAGE_SIZE_4K)
}

/// The memory ranges the enabled `memory` nodes describe, in the order the
/// tree lists them.  Nodes marked disabled are left out, as are zero-sized
/// ranges.
fn memory_ranges<'a>(dt: &'a DeviceTree<'a>) -> impl Iterator<Item = PhysRange> + 'a {
    dt.find_device_type("memory")
        .filter(|node| dt.node_is_enabled(node))
        .flat_map(|node| dt.property_translated_reg_iter(node))
        .flat_map(|reg| reg.regblock())
        .map(|reg| PhysRange::from(&reg))
        .filter(|range| range.size() != 0)
}

/// Whether any of `range` is in the memory that the tree gives r9.
pub fn is_memory(dt: &DeviceTree, range: &PhysRange) -> bool {
    memory_ranges(dt).any(|memory| range.start < memory.end && memory.start < range.end)
}

/// The bitmaps track a span of memory from the lowest address upwards.  If
/// the memory ranges span more than the bitmaps can track, keep the ranges
/// from the bottom of memory up to the limit the bitmaps cover, truncate the
/// range that crosses the limit, and drop the ranges beyond it.  Return how
/// many bytes of memory were left out.
fn clamp_to_tracked(memory: &mut [Option<PhysRange>; MAX_MEMORY_RANGES]) -> u64 {
    let mut min_addr = PhysAddr::new(u64::MAX);
    let mut max_addr = PhysAddr::new(0);
    for range in memory.iter().flatten() {
        min_addr = min_addr.min(range.start);
        max_addr = max_addr.max(range.end);
    }
    let limit = min_addr + TRACKED_BYTES as u64;
    if max_addr <= limit {
        return 0;
    }

    let mut left_out = 0u64;
    for slot in memory.iter_mut() {
        if let Some(range) = slot {
            if range.start >= limit {
                left_out += range.size() as u64;
                *slot = None;
            } else if range.end > limit {
                left_out += range.end.addr() - limit.addr();
                range.end = limit;
            }
        }
    }
    left_out
}

/// Try to allocate a physical page.  Note that this is NOT mapped.
pub fn allocate_physpage() -> Result<PhysAddr, PageAllocError> {
    PAGE_ALLOC.with(|page_alloc| page_alloc.bitmaps.allocate())
}

/// Allocate physical pages that follow each other, all below `limit`, with room
/// for `len` bytes, from a multiple of `align` on.  They are NOT mapped, and caches
/// may hold data of theirs.
pub fn allocate_physrange(
    len: usize,
    align: usize,
    limit: PhysAddr,
) -> Result<PhysRange, PageAllocError> {
    let pages = len.div_ceil(PAGE_SIZE_4K);
    let start = PAGE_ALLOC
        .with(|page_alloc| page_alloc.bitmaps.allocate_run(pages, align as u64, limit))?;
    Ok(PhysRange::with_pa_len(start, pages * PAGE_SIZE_4K))
}

/// Make the counts of the spaces that have each page: a byte for each page of the memory
/// the allocator tracks, which is 256 KiB for each GiB.  Panics when there is no room for
/// them.  Until this has run no page can be shared.
pub fn init_page_counts() {
    let memory = PAGE_ALLOC.with(|page_alloc| page_alloc.bitmaps.tracked());
    let len = PageCounts::needed(memory);
    let (counts, _) = deviceutil::alloc_coherent(len).expect("no memory to count pages");
    let counts = core::ptr::with_exposed_provenance_mut::<u8>(counts.start);
    // SAFETY: the memory was just mapped for good with room for `len` bytes, nothing else
    // uses it, and it is written before it is a slice.
    let counts = unsafe {
        counts.write_bytes(0, len);
        core::slice::from_raw_parts_mut(counts, len)
    };
    PAGE_ALLOC.with(|page_alloc| page_alloc.counts = Some(PageCounts::new(memory.start, counts)));
}

/// Have one more address space share the page at `pa`, which the caller's space has, or
/// return false when it can't be counted.  Each of them gives it up with [`free_physpage`].
#[must_use]
pub fn share_physpage(pa: PhysAddr) -> bool {
    PAGE_ALLOC.with(|page_alloc| page_alloc.counts.as_mut().is_some_and(|counts| counts.share(pa)))
}

/// Whether other address spaces share the page at `pa` with the caller's.  When none does,
/// none will before the caller's shares it again.  When some do, they may give it up at any
/// time.
pub fn is_physpage_shared(pa: PhysAddr) -> bool {
    PAGE_ALLOC
        .with(|page_alloc| page_alloc.counts.as_mut().is_some_and(|counts| counts.is_shared(pa)))
}

/// Give up a physical page, which returns to the allocator unless other address spaces
/// share it.  No CPU may still have a translation of the caller's to it.
pub fn free_physpage(pa: PhysAddr) -> Result<(), PageAllocError> {
    PAGE_ALLOC.with(|page_alloc| {
        let is_last = page_alloc.counts.as_mut().is_none_or(|counts| counts.release(pa));
        if is_last { page_alloc.bitmaps.deallocate(pa) } else { Ok(()) }
    })
}

/// Return a tuple of (bytes used, total bytes available) based on the page allocator.
pub fn usage_bytes() -> (usize, usize) {
    PAGE_ALLOC.with(|page_alloc| page_alloc.bitmaps.usage_bytes())
}

#[cfg(test)]
mod tests {
    use super::*;

    static TEST5_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test5.dtb");
    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");

    /// Only the enabled memory nodes give ranges, in the order the tree
    /// lists them, and a zero-sized range is left out.
    #[test]
    fn memory_ranges_skips_disabled_and_empty_nodes() {
        let dt = DeviceTree::new(TEST5_DTB).unwrap();
        let ranges = memory_ranges(&dt).collect::<Vec<PhysRange>>();
        assert_eq!(ranges, vec![PhysRange::with_end(0x1000, 0x2000)]);
    }

    /// The stock Pi 500 tree: one 640 MiB memory range, and a single
    /// 512 KiB reservation at 0.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_pi_500_tree_describes_its_memory_and_reservations() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let ranges = memory_ranges(&dt).collect::<Vec<PhysRange>>();
        assert_eq!(ranges, vec![PhysRange::with_end(0, 0x2800_0000)]);
        let reserved = dt.reserved_memory_ranges().map(whole_pages).collect::<Vec<PhysRange>>();
        assert_eq!(reserved, vec![PhysRange::with_end(0, 0x80000)]);
    }

    /// A reservation of a few bytes covers its page, one across a page
    /// boundary covers both pages, and an empty one stays empty.
    #[test]
    fn whole_pages_covers_what_the_range_touches() {
        let whole = |start, end| whole_pages(PhysRange::with_end(start, end));
        assert_eq!(whole(0x3fd1_6d00, 0x3fd1_6d46), PhysRange::with_end(0x3fd1_6000, 0x3fd1_7000));
        assert_eq!(whole(0x1ff0, 0x2010), PhysRange::with_end(0x1000, 0x3000));
        assert_eq!(whole(0, 0), PhysRange::with_end(0, 0));
    }

    /// 8 GiB of RAM starting at 1 GiB, as QEMU's virt machine with -m 8G
    /// describes it: within the 16 GiB the bitmaps track.
    #[test]
    fn clamp_leaves_memory_that_fits() {
        let mut memory = [None; MAX_MEMORY_RANGES];
        memory[0] = Some(PhysRange::with_end(0x4000_0000, 0x2_4000_0000));
        assert_eq!(clamp_to_tracked(&mut memory), 0);
        assert_eq!(memory[0], Some(PhysRange::with_end(0x4000_0000, 0x2_4000_0000)));
    }

    /// 20 GiB of RAM from 0: the 4 GiB past the 16 GiB limit are left out,
    /// and the range is truncated to the limit.
    #[test]
    fn clamp_truncates_the_range_that_crosses_the_limit() {
        let mut memory = [None; MAX_MEMORY_RANGES];
        memory[0] = Some(PhysRange::with_end(0, 0x5_0000_0000));
        assert_eq!(clamp_to_tracked(&mut memory), 0x1_0000_0000);
        assert_eq!(memory[0], Some(PhysRange::with_end(0, 0x4_0000_0000)));
    }

    /// A range within the limit, a range crossing it, and a range beyond it:
    /// the last is dropped whole, the middle one truncated.
    #[test]
    fn clamp_drops_the_ranges_beyond_the_limit() {
        let mut memory = [None; MAX_MEMORY_RANGES];
        memory[0] = Some(PhysRange::with_end(0, 0x1_0000_0000));
        memory[1] = Some(PhysRange::with_end(0x3_0000_0000, 0x4_2000_0000));
        memory[2] = Some(PhysRange::with_end(0x6_0000_0000, 0x6_1000_0000));
        assert_eq!(clamp_to_tracked(&mut memory), 0x2000_0000 + 0x1000_0000);
        assert_eq!(memory[0], Some(PhysRange::with_end(0, 0x1_0000_0000)));
        assert_eq!(memory[1], Some(PhysRange::with_end(0x3_0000_0000, 0x4_0000_0000)));
        assert_eq!(memory[2], None);
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn firmware_memory_is_not_r9s() {
        let dt = DeviceTree::new(include_bytes!("../lib/bcm2712-rpi-500.dtb")).unwrap();
        let is_memory = |start, len| is_memory(&dt, &PhysRange::with_len(start, len));
        assert!(is_memory(0, 1));
        assert!(is_memory(0x27ff_f000, 0x2000));
        assert!(!is_memory(0x2800_0000, 0x7e_9000));
    }
}
