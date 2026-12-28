//! The user address spaces of the host tests: what the machine maps and writes,
//! kept per thread so that a test can look at a space, count what is left of
//! those it made, and tell the machine to run out of either.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::vec::Vec;

use crate::arch::Copied;
use crate::mem::PAGE_SIZE_4K;
use crate::segment::{Perms, USTKTOP, UZERO};
use crate::testalloc::{aside, unlimited};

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
    static FREE_SPACES: Cell<usize> = const { Cell::new(usize::MAX) };
    static FREE_PAGES: Cell<usize> = const { Cell::new(usize::MAX) };
}

/// Run `f` on the space `aspace`, or give `None` when this thread has none.
fn with_space<R>(aspace: usize, f: impl FnOnce(&mut Space) -> R) -> Option<R> {
    SPACES.with(|spaces| spaces.borrow_mut().get_mut(&aspace).map(f))
}

/// Remember the new, empty space `aspace`, unless there are no more to be had.
pub(crate) fn make(aspace: usize) -> bool {
    let left = FREE_SPACES.get();
    if left == 0 {
        return false;
    }
    FREE_SPACES.set(left - 1);
    aside(|| {
        SPACES.with(|spaces| spaces.borrow_mut().insert(aspace, Space::new()));
    });
    true
}

/// Forget `aspace`, which must be one this thread has, and give its pages back.
pub(crate) fn free(aspace: usize) {
    let pages = aside(|| {
        let space = SPACES.with(|spaces| spaces.borrow_mut().remove(&aspace));
        space.unwrap_or_else(|| panic!("free of unknown address space {aspace}")).len()
    });
    FREE_PAGES.set(FREE_PAGES.get().saturating_add(pages));
    FREE_SPACES.set(FREE_SPACES.get().saturating_add(1));
}

/// The pages of `aspace`.
pub(crate) fn pages(aspace: usize) -> Space {
    unlimited(|| with_space(aspace, |space| space.clone()).unwrap_or_default())
}

/// Map the pages of `[base, base + len)` as the machine does: whole pages of
/// user memory, none of them mapped yet, up to the first that fails.
pub(crate) fn map(aspace: usize, base: usize, len: usize, perms: Perms) -> bool {
    if base < UZERO || !base.is_multiple_of(PAGE_SIZE_4K) || !len.is_multiple_of(PAGE_SIZE_4K) {
        return false;
    }
    let Some(end) = base.checked_add(len).filter(|&end| end <= USTKTOP) else {
        return false;
    };
    let map = |space: &mut Space| {
        (base..end).step_by(PAGE_SIZE_4K).all(|va| {
            let left = FREE_PAGES.get();
            if left == 0 || space.contains_key(&va) {
                return false;
            }
            FREE_PAGES.set(left - 1);
            space.insert(va, Page { perms, bytes: Vec::new() });
            true
        })
    };
    aside(|| with_space(aspace, map)).unwrap_or(false)
}

/// The pages one call of [`copy_pages`] copies.
pub(crate) const COPY_PAGES: usize = 32;

/// Copy up to [`COPY_PAGES`] pages of `from`, from `at` up, into `to`, as far as there
/// are free ones.
pub(crate) fn copy_pages(from: usize, to: usize, at: usize) -> Copied {
    aside(|| {
        SPACES.with(|spaces| {
            let mut spaces = spaces.borrow_mut();
            let next: Space = spaces[&from]
                .range(at..)
                .take(COPY_PAGES)
                .map(|(&va, page)| (va, page.clone()))
                .collect();
            let is_last = next.len() < COPY_PAGES;
            let to = spaces.get_mut(&to).expect("the copy is this thread's");
            let mut top = at;
            for (va, page) in next {
                let left = FREE_PAGES.get();
                if left == 0 {
                    return Copied::Failed;
                }
                FREE_PAGES.set(left - 1);
                assert!(to.insert(va, page).is_none(), "a page copied twice");
                top = va + PAGE_SIZE_4K;
            }
            if is_last { Copied::All } else { Copied::To(top) }
        })
    })
}

/// Unmap the pages of `[base, base + len)`, up to the first that is not mapped.
pub(crate) fn unmap(aspace: usize, base: usize, len: usize) -> bool {
    let unmap = |space: &mut Space| {
        (base..base + len).step_by(PAGE_SIZE_4K).all(|va| {
            let is_mapped = space.remove(&va).is_some();
            FREE_PAGES.set(FREE_PAGES.get().saturating_add(is_mapped.into()));
            is_mapped
        })
    };
    aside(|| with_space(aspace, unmap)).unwrap_or(false)
}

/// Write `src` at `addr`, into pages that are all mapped and, unless `is_text`,
/// writable.  A text fill stays in one page.  Nothing below user memory is
/// written, whatever is mapped there.
pub(crate) fn fill(aspace: usize, addr: usize, src: &[u8], is_text: bool) -> bool {
    if addr < UZERO {
        return false;
    }
    let fill = |space: &mut Space| {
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
    };
    aside(|| with_space(aspace, fill)).unwrap_or(false)
}

/// The `len` bytes at `addr` in `aspace`, which must be mapped.
pub(crate) fn bytes(aspace: usize, addr: usize, len: usize) -> Vec<u8> {
    let read = |space: &mut Space| {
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
    };
    unlimited(|| with_space(aspace, read)).expect("the space is this thread's")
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
    let _restore = Restore(&FREE_PAGES, FREE_PAGES.replace(n));
    f()
}

/// Run `f` with `n` address spaces free.
pub(crate) fn with_free_spaces<R>(n: usize, f: impl FnOnce() -> R) -> R {
    let _restore = Restore(&FREE_SPACES, FREE_SPACES.replace(n));
    f()
}

/// Puts a limit back when it drops, so that a panic does too.
struct Restore(&'static std::thread::LocalKey<Cell<usize>>, usize);

impl Drop for Restore {
    fn drop(&mut self) {
        self.0.set(self.1);
    }
}
