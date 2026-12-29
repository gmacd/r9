//! How many address spaces map each page of memory that a space owns.
//!
//! A page has a count of the spaces beyond the first, one byte for each page of the
//! memory the page allocator tracks.  So the count of a page that nobody shares is 0,
//! and nothing sets it when a page is allocated.  The bytes belong to the machine, which
//! has as many as its memory needs.

use crate::mem::{PAGE_SIZE_4K, PhysAddr, PhysRange};

/// The counts of the pages from `start` up.
pub struct PageCounts<'a> {
    start: PhysAddr,
    others: &'a mut [u8],
}

impl<'a> PageCounts<'a> {
    /// The number of counts that the pages of `memory` need, which is the bytes they take.
    pub fn needed(memory: PhysRange) -> usize {
        memory.size().div_ceil(PAGE_SIZE_4K)
    }

    /// Counts for the pages from `start` up, one in each byte of `others`, which are 0
    /// for pages that nobody shares.
    pub fn new(start: PhysAddr, others: &'a mut [u8]) -> PageCounts<'a> {
        PageCounts { start, others }
    }

    /// Count one more space for the page at `page`, or change nothing and return false
    /// when the count is at its most or there is none for the page.
    #[must_use]
    pub fn share(&mut self, page: PhysAddr) -> bool {
        let Some(count) = self.count_mut(page) else {
            return false;
        };
        let Some(more) = count.checked_add(1) else {
            return false;
        };
        *count = more;
        true
    }

    /// Count one space less for the page at `page`, and return whether that was the last,
    /// so that the page is to be freed.
    #[must_use]
    pub fn release(&mut self, page: PhysAddr) -> bool {
        match self.count_mut(page) {
            Some(count) if *count > 0 => {
                *count -= 1;
                false
            }
            _ => true,
        }
    }

    /// Whether more than one space maps the page at `page`.
    pub fn is_shared(&mut self, page: PhysAddr) -> bool {
        self.count_mut(page).is_some_and(|count| *count > 0)
    }

    fn count_mut(&mut self, page: PhysAddr) -> Option<&mut u8> {
        let offset = page.addr().checked_sub(self.start.addr())?;
        self.others.get_mut(offset as usize / PAGE_SIZE_4K)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const START: u64 = 0x4000_0000;

    fn page(index: u64) -> PhysAddr {
        PhysAddr::new(START + index * PAGE_SIZE_4K as u64)
    }

    /// The last of the spaces that let go of a page frees it, and its neighbours are
    /// counted apart.
    #[test]
    fn the_last_space_frees_the_page() {
        let mut others = [0; 3];
        let mut counts = PageCounts::new(page(0), &mut others);
        assert!(!counts.is_shared(page(1)));
        assert!(counts.share(page(1)) && counts.share(page(1)));
        assert_eq!([0, 1, 2].map(|i| counts.is_shared(page(i))), [false, true, false]);
        assert!(counts.release(page(0)));
        assert!(!counts.release(page(1)));
        assert!(counts.is_shared(page(1)));
        assert!(!counts.release(page(1)));
        assert!(!counts.is_shared(page(1)));
        assert!(counts.release(page(1)));
        assert!(counts.release(page(1)));
    }

    /// A count at its most refuses one more space and stays as it is: as many releases as
    /// there were spaces free the page, and none before.
    #[test]
    fn a_full_count_refuses_and_does_not_wrap() {
        let mut others = [0; 1];
        let mut counts = PageCounts::new(page(0), &mut others);
        for _ in 0..u8::MAX {
            assert!(counts.share(page(0)));
        }
        assert!(!counts.share(page(0)));
        assert!(counts.is_shared(page(0)));
        for _ in 0..u8::MAX {
            assert!(!counts.release(page(0)));
        }
        assert!(counts.release(page(0)));
    }

    /// A page outside the memory that is counted has no count: it can't be shared, and
    /// whoever has it is the last.
    #[test]
    fn a_page_without_a_count_is_not_shared() {
        let mut others = [0; 2];
        let mut counts = PageCounts::new(page(1), &mut others);
        for outside in [page(0), page(3), PhysAddr::new(0), PhysAddr::new(u64::MAX)] {
            assert!(!counts.share(outside) && !counts.is_shared(outside));
            assert!(counts.release(outside));
        }
        assert!(counts.share(page(2)));
    }

    /// Memory of any size has a count for each page it touches.
    #[test]
    fn every_page_has_a_count() {
        let needed = |len| PageCounts::needed(PhysRange::with_len(START, len));
        assert_eq!([0, 1, 4096, 4097, 1 << 30].map(needed), [0, 1, 1, 2, 1 << 18]);
    }
}
