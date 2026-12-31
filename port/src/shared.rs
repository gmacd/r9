//! Memory that several processes map at once: the pages of a segment of
//! [`devseg`](crate::devseg), the text of a program, or the screen's.
//!
//! The pages belong to a [`Shared`] or a device, and not to the address spaces that map them:
//! a space that is copied leaves them out, and one that is freed leaves them be.
//! Those of a `Shared` are freed with the last reference to it, so whoever maps it
//! keeps a reference until the mapping is gone.

use alloc::sync::Arc;
use alloc::vec::Vec;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::arch::{self, AddrSpace};
use crate::chan::Chan;
use crate::dev::ERR_NOMEM;
use crate::mem::{PAGE_SIZE_4K, PhysRange};
use crate::segment::Perms;

/// The most pages mapped or unmapped in one go, since the machine masks interrupts
/// for as long as that takes.
const STRETCH: usize = 64;

const PAGE: u64 = PAGE_SIZE_4K as u64;

/// Whole pages that processes can map.
pub struct Shared {
    number: SharedId,
    pages: Pages,
}

/// The number of shared memory, which no other ever has.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct SharedId(u64);

static NEXT_NUMBER: AtomicU64 = AtomicU64::new(1);

enum Pages {
    /// The physical address of each page, in order.  They are freed with the `Shared`.
    Own(Vec<u64>),
    /// Memory that stays with its device, one range after the other.
    Device {
        ranges: [Option<PhysRange>; 2],
        /// The file it was attached from, which stays open until nobody maps it.
        _file: Arc<Chan>,
    },
}

impl Shared {
    /// Zeroed pages for `len` bytes, which is more than 0, or [`ERR_NOMEM`].
    pub fn new(len: usize) -> crate::Result<Arc<Shared>> {
        let mut pages = Vec::new();
        pages.try_reserve_exact(len.div_ceil(PAGE_SIZE_4K)).map_err(|_| ERR_NOMEM)?;
        let mut shared = Shared::of(Pages::Own(pages));
        shared.grow(len)?;
        Arc::try_new(shared).map_err(|_| ERR_NOMEM)
    }

    /// Memory of no pages, for [`grow`](Shared::grow).
    pub(crate) fn empty() -> Shared {
        Shared::of(Pages::Own(Vec::new()))
    }

    fn of(pages: Pages) -> Shared {
        Shared { number: SharedId(NEXT_NUMBER.fetch_add(1, Ordering::Relaxed)), pages }
    }

    pub(crate) fn number(&self) -> SharedId {
        self.number
    }

    /// Add zeroed pages until there are enough for `len` bytes, or fail with
    /// [`ERR_NOMEM`] and keep those it has added.
    pub(crate) fn grow(&mut self, len: usize) -> crate::Result<()> {
        let pages = self.own();
        while pages.len() < len.div_ceil(PAGE_SIZE_4K) {
            pages.try_reserve(1).map_err(|_| ERR_NOMEM)?;
            pages.push(arch::page_alloc().ok_or(ERR_NOMEM)?);
        }
        Ok(())
    }

    /// Write `bytes` at `offset`, in pages that are there.  Nobody maps the memory yet, since
    /// it has no other reference.
    pub(crate) fn write(&mut self, offset: usize, bytes: &[u8]) {
        let pages = self.own();
        let mut done = 0;
        while done < bytes.len() {
            let at = offset + done;
            let within = at % PAGE_SIZE_4K;
            let len = (PAGE_SIZE_4K - within).min(bytes.len() - done);
            arch::page_write(pages[at / PAGE_SIZE_4K], within, &bytes[done..done + len]);
            done += len;
        }
    }

    /// Make what has been written instructions, which [`map`](Shared::map) can then map to
    /// execute.
    pub(crate) fn make_text(&mut self) {
        arch::pages_to_text(self.own());
    }

    /// The list of its own pages.  Panics for the memory of a device.
    fn own(&mut self) -> &mut Vec<u64> {
        match &mut self.pages {
            Pages::Own(pages) => pages,
            Pages::Device { .. } => panic!("shared: the memory of a device"),
        }
    }

    /// The memory of a device at `ranges`, which start at pages and stay for good.  It is
    /// mapped uncached.  `file` is kept as long as the memory is.
    pub fn device(ranges: [Option<PhysRange>; 2], file: Arc<Chan>) -> crate::Result<Arc<Shared>> {
        assert!(ranges.iter().flatten().all(|range| range.start.is_multiple_of(PAGE)));
        Arc::try_new(Shared::of(Pages::Device { ranges, _file: file })).map_err(|_| ERR_NOMEM)
    }

    /// Whether it is the memory of a device.
    pub(crate) fn is_device(&self) -> bool {
        matches!(self.pages, Pages::Device { .. })
    }

    /// The number of pages.
    fn count(&self) -> usize {
        match &self.pages {
            Pages::Own(pages) => pages.len(),
            Pages::Device { ranges, .. } => ranges.iter().flatten().map(pages_in).sum(),
        }
    }

    /// The physical address of the page `index`.
    fn page(&self, index: usize) -> u64 {
        match (&self.pages, index) {
            (Pages::Own(pages), index) => pages[index],
            (Pages::Device { ranges: [Some(first), Some(second)], .. }, index)
                if index >= pages_in(first) =>
            {
                second.start.addr() + (index - pages_in(first)) as u64 * PAGE
            }
            (Pages::Device { ranges, .. }, index) => {
                let first = ranges.iter().flatten().next().expect("shared: no such page");
                first.start.addr() + index as u64 * PAGE
            }
        }
    }

    /// The size in bytes, a whole number of pages.
    pub fn size(&self) -> usize {
        self.count() * PAGE_SIZE_4K
    }

    /// Map the pages at `base` in `aspace`, or map none and return false when a page
    /// is mapped there or there is no memory for the tables.  The machine may be left
    /// with `aspace` loaded.
    pub fn map(&self, aspace: AddrSpace, base: usize, perms: Perms) -> bool {
        let is_uncached = self.is_device();
        for start in (0..self.count()).step_by(STRETCH) {
            let mut pages = [0; STRETCH];
            let pages = &mut pages[..STRETCH.min(self.count() - start)];
            for (index, page) in (start..).zip(pages.iter_mut()) {
                *page = self.page(index);
            }
            let va = base + start * PAGE_SIZE_4K;
            if !arch::aspace_share(aspace, va, pages, perms, is_uncached) {
                unmap(aspace, base, va - base);
                return false;
            }
        }
        true
    }

    /// Unmap the pages, which [`map`](Shared::map) mapped at `base` in `aspace`.
    pub fn unmap(&self, aspace: AddrSpace, base: usize) {
        unmap(aspace, base, self.size());
    }
}

/// Unmap the `len` bytes at `base` a stretch at a time.
fn unmap(aspace: AddrSpace, base: usize, len: usize) {
    for offset in (0..len).step_by(STRETCH * PAGE_SIZE_4K) {
        let len = (len - offset).min(STRETCH * PAGE_SIZE_4K);
        let unmapped = arch::aspace_unmap(aspace, base + offset, len);
        assert!(unmapped, "shared: a page was not mapped");
    }
}

/// The pages that hold `range`, which starts at one.
fn pages_in(range: &PhysRange) -> usize {
    range.size().div_ceil(PAGE_SIZE_4K)
}

impl Drop for Shared {
    fn drop(&mut self) {
        if let Pages::Own(pages) = &self.pages {
            pages.iter().for_each(|&page| arch::page_free(page));
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::arch::{aspace_free, aspace_make, test_aspace_number};
    use crate::chan::Qid;
    use crate::testspace;

    /// A device's memory is its ranges, one after the other in whole pages, and its file
    /// is open for as long.
    #[test]
    fn device_memory_is_mapped_in_order() {
        let file = Chan::new(crate::dev::FB, Qid { path: 1, version: 0, ty: 0 }, b"/dev/fb");
        let file = file.expect("there is memory");
        let ranges = [(0x100_0000, 70 * PAGE_SIZE_4K - 5), (0x10_0000, 2 * PAGE_SIZE_4K)];
        let ranges = ranges.map(|(start, len)| Some(PhysRange::with_len(start, len)));
        let memory = Shared::device(ranges, Arc::clone(&file)).expect("there is memory");
        assert_eq!((memory.size(), Arc::strong_count(&file)), (72 * PAGE_SIZE_4K, 2));

        let aspace = aspace_make().expect("a space");
        assert!(memory.map(aspace, 0x40_0000, Perms { write: true, exec: false }));
        let mapped = testspace::pages(test_aspace_number(aspace));
        let mapped: Vec<_> = mapped.iter().map(|(&va, page)| (va, page.shared)).collect();
        let page =
            |i: usize| if i < 70 { 0x100_0000 + i * 4096 } else { 0x10_0000 + (i - 70) * 4096 };
        let expected: Vec<_> =
            (0..72).map(|i| (0x40_0000 + i * 4096, Some(page(i) as u64))).collect();
        assert_eq!(mapped, expected);
        memory.unmap(aspace, 0x40_0000);
        aspace_free(aspace);
        drop(memory);
        assert_eq!(Arc::strong_count(&file), 1);
    }
}
