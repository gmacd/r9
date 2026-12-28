//! The user address spaces of the host tests: what the machine maps and writes,
//! kept per thread so that a test can look at a space, count what is left of
//! those it made, and tell the machine to run out of pages.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::vec::Vec;

use crate::mem::PAGE_SIZE_4K;
use crate::segment::{Perms, USTKTOP};
use crate::testalloc::unlimited;

/// A mapped page: what it allows and its bytes, none while they are all zero.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Page {
    pub(crate) perms: Perms,
    bytes: Vec<u8>,
}

/// The pages of one space by address.
pub(crate) type Space = BTreeMap<usize, Page>;

std::thread_local! {
    static SPACES: RefCell<BTreeMap<usize, Space>> = const { RefCell::new(BTreeMap::new()) };
    static FREE_PAGES: Cell<usize> = const { Cell::new(usize::MAX) };
}

/// Run `f` on the space `aspace`, or give `None` when this thread has none.
fn with_space<R>(aspace: usize, f: impl FnOnce(&mut Space) -> R) -> Option<R> {
    unlimited(|| SPACES.with(|spaces| spaces.borrow_mut().get_mut(&aspace).map(f)))
}

/// Remember the new space `aspace`, with the pages `space`.
pub(crate) fn make(aspace: usize, space: Space) {
    unlimited(|| SPACES.with(|spaces| spaces.borrow_mut().insert(aspace, space)));
}

/// Forget `aspace` and give its pages back.
pub(crate) fn free(aspace: usize) {
    let space = unlimited(|| SPACES.with(|spaces| spaces.borrow_mut().remove(&aspace)));
    FREE_PAGES.set(FREE_PAGES.get().saturating_add(space.map_or(0, |space| space.len())));
}

/// The pages of `aspace`.
pub(crate) fn pages(aspace: usize) -> Space {
    with_space(aspace, |space| space.clone()).unwrap_or_default()
}

/// Map the pages of `[base, base + len)` as the machine does: whole pages below
/// the top of user memory, none of them mapped yet, up to the first that fails.
pub(crate) fn map(aspace: usize, base: usize, len: usize, perms: Perms) -> bool {
    if !base.is_multiple_of(PAGE_SIZE_4K) || !len.is_multiple_of(PAGE_SIZE_4K) {
        return false;
    }
    let Some(end) = base.checked_add(len).filter(|&end| end <= USTKTOP) else {
        return false;
    };
    let mapped = with_space(aspace, |space| {
        (base..end).step_by(PAGE_SIZE_4K).all(|va| {
            let left = FREE_PAGES.get();
            if left == 0 || space.contains_key(&va) {
                return false;
            }
            FREE_PAGES.set(left - 1);
            space.insert(va, Page { perms, bytes: Vec::new() });
            true
        })
    });
    mapped.unwrap_or(false)
}

/// Unmap the pages of `[base, base + len)`, up to the first that is not mapped.
pub(crate) fn unmap(aspace: usize, base: usize, len: usize) -> bool {
    let unmapped = with_space(aspace, |space| {
        (base..base + len).step_by(PAGE_SIZE_4K).all(|va| {
            let is_mapped = space.remove(&va).is_some();
            FREE_PAGES.set(FREE_PAGES.get().saturating_add(is_mapped.into()));
            is_mapped
        })
    });
    unmapped.unwrap_or(false)
}

/// Write `src` at `addr`, into pages that are all mapped and, unless `is_text`,
/// writable.  A text fill stays in one page.
pub(crate) fn fill(aspace: usize, addr: usize, src: &[u8], is_text: bool) -> bool {
    let filled = with_space(aspace, |space| {
        let mut done = 0;
        while done < src.len() {
            let offset = (addr + done) % PAGE_SIZE_4K;
            let len = (PAGE_SIZE_4K - offset).min(src.len() - done);
            let Some(page) = space.get_mut(&(addr + done - offset)) else {
                return false;
            };
            if is_text && len < src.len() || !is_text && !page.perms.write {
                return false;
            }
            page.bytes.resize(PAGE_SIZE_4K, 0);
            page.bytes[offset..offset + len].copy_from_slice(&src[done..done + len]);
            done += len;
        }
        true
    });
    filled.unwrap_or(false)
}

/// The `len` bytes at `addr` in `aspace`, which must be mapped.
pub(crate) fn bytes(aspace: usize, addr: usize, len: usize) -> Vec<u8> {
    let read = with_space(aspace, |space| {
        let mut bytes = Vec::with_capacity(len);
        while bytes.len() < len {
            let at = addr + bytes.len();
            let offset = at % PAGE_SIZE_4K;
            let n = (PAGE_SIZE_4K - offset).min(len - bytes.len());
            let page = &space[&(at - offset)];
            match page.bytes.get(offset..offset + n) {
                Some(written) => bytes.extend_from_slice(written),
                None => bytes.resize(bytes.len() + n, 0),
            }
        }
        bytes
    });
    read.expect("the space is this thread's")
}

/// The number of spaces this thread has, and of the pages in them.
pub(crate) fn usage() -> (usize, usize) {
    SPACES.with(|spaces| {
        let spaces = spaces.borrow();
        (spaces.len(), spaces.values().map(|space| space.len()).sum())
    })
}

/// Run `f` with `n` pages free.
pub(crate) fn with_free_pages<R>(n: usize, f: impl FnOnce() -> R) -> R {
    struct Restore(usize);
    impl Drop for Restore {
        fn drop(&mut self) {
            FREE_PAGES.set(self.0);
        }
    }
    let _restore = Restore(FREE_PAGES.replace(n));
    f()
}
