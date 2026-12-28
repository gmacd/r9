//! Memory that several processes map at once: the pages of a segment of
//! [`devseg`](crate::devseg).
//!
//! The pages belong to a [`Shared`] and not to the address spaces that map them:
//! a space that is copied leaves them out, and one that is freed leaves them be.
//! They are freed with the last reference to the `Shared`, so whoever maps it
//! keeps a reference until the mapping is gone.

use alloc::sync::Arc;
use alloc::vec::Vec;

use crate::arch::{self, AddrSpace};
use crate::dev::ERR_NOMEM;
use crate::mem::PAGE_SIZE_4K;
use crate::segment::Perms;

/// The most pages mapped or unmapped in one go, since the machine masks interrupts
/// for as long as that takes.
const STRETCH: usize = 64;

/// Whole pages, all zero at first.
pub struct Shared {
    /// The physical address of each page, in order.
    pages: Vec<u64>,
}

impl Shared {
    /// Pages for `len` bytes, which is more than 0, or [`ERR_NOMEM`].
    pub fn new(len: usize) -> crate::Result<Arc<Shared>> {
        let count = len.div_ceil(PAGE_SIZE_4K);
        let mut shared = Shared { pages: Vec::new() };
        shared.pages.try_reserve_exact(count).map_err(|_| ERR_NOMEM)?;
        for _ in 0..count {
            shared.pages.push(arch::page_alloc().ok_or(ERR_NOMEM)?);
        }
        Arc::try_new(shared).map_err(|_| ERR_NOMEM)
    }

    /// The size in bytes, a whole number of pages.
    pub fn size(&self) -> usize {
        self.pages.len() * PAGE_SIZE_4K
    }

    /// Map the pages at `base` in `aspace`, or map none and return false when a page
    /// is mapped there or there is no memory for the tables.  The machine may be left
    /// with `aspace` loaded.
    pub fn map(&self, aspace: AddrSpace, base: usize, perms: Perms) -> bool {
        let mut va = base;
        for pages in self.pages.chunks(STRETCH) {
            if !arch::aspace_share(aspace, va, pages, perms) {
                unmap(aspace, base, va - base);
                return false;
            }
            va += pages.len() * PAGE_SIZE_4K;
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

impl Drop for Shared {
    fn drop(&mut self) {
        self.pages.iter().for_each(|&page| arch::page_free(page));
    }
}
