//! The user address spaces of the host tests: what the machine maps and writes,
//! kept per thread so that a test can look at a space, count what is left of
//! those it made, and tell the machine to run out of either.
//!
//! The spaces of a fork have the same pages, counted as the machine counts them.  Each
//! has the bytes for itself here, which comes to the same as long as nobody writes a page
//! that is to be copied first, and a write to one fails.

use std::cell::{Cell, RefCell};
use std::collections::BTreeMap;
use std::sync::atomic::{AtomicU64, Ordering};
use std::vec::Vec;

use crate::arch::{Forked, Owned};
use crate::mcslock::IrqLock;
use crate::mem::{PAGE_SIZE_4K, PhysAddr};
use crate::pagecount::PageCounts;
use crate::segment::{Perms, USTKTOP, UZERO};
use crate::testalloc::{aside, unlimited};

/// A mapped page: what it allows and its bytes, none while they are all zero.
#[derive(Clone, PartialEq, Eq, Debug)]
pub(crate) struct Page {
    pub(crate) perms: Perms,
    bytes: Vec<u8>,
    /// The number of the page when it is shared memory, which the space doesn't own.
    pub(crate) shared: Option<u64>,
    /// The number of the page when the space owns it.
    pub(crate) number: usize,
    /// Whether the page is to be copied before it is written.
    pub(crate) copies: bool,
}

impl Page {
    fn new(perms: Perms, shared: Option<u64>, number: usize) -> Page {
        Page { perms, bytes: Vec::new(), shared, number, copies: false }
    }
}

/// A page of shared memory: its bytes, none while they are all zero, and whether they can
/// be executed.
#[derive(Default)]
struct SharedPage {
    bytes: Vec<u8>,
    is_text: bool,
}

/// The pages of one space by address.
pub(crate) type Space = BTreeMap<usize, Page>;

std::thread_local! {
    static SPACES: RefCell<BTreeMap<usize, Space>> = const { RefCell::new(BTreeMap::new()) };
    static FREE_SPACES: Cell<usize> = const { Cell::new(usize::MAX) };
    static FREE_PAGES: Cell<usize> = const { Cell::new(usize::MAX) };
    static SHARED: RefCell<BTreeMap<u64, SharedPage>> = const { RefCell::new(BTreeMap::new()) };
    /// The tables each space has for shared memory: a page for each stretch.
    static TABLES: RefCell<BTreeMap<usize, usize>> = const { RefCell::new(BTreeMap::new()) };
    static NEXT_SHARED: Cell<u64> = Cell::new(THREADS.fetch_add(1, Ordering::Relaxed) << 32);
    static OWNED: RefCell<OwnedPages> = const { RefCell::new(OwnedPages::new()) };
}

/// The threads that have had shared memory: its pages have numbers that no two threads have.
static THREADS: AtomicU64 = AtomicU64::new(0);

/// Stands for the lock of the machine's page allocator, which nobody can take who holds a leaf.
static ALLOCATOR: IrqLock<()> = IrqLock::new("test pages", ());

/// The pages that spaces own, by number.
struct OwnedPages {
    /// The counts of [`PageCounts`].
    others: Vec<u8>,
    free: Vec<usize>,
}

impl OwnedPages {
    const fn new() -> OwnedPages {
        OwnedPages { others: Vec::new(), free: Vec::new() }
    }

    fn counts(&mut self) -> PageCounts<'_> {
        PageCounts::new(PhysAddr::new(0), &mut self.others)
    }
}

/// The address of the page `number`.
fn address(number: usize) -> PhysAddr {
    PhysAddr::new((number * PAGE_SIZE_4K) as u64)
}

/// Take a page for a space to own.
fn take_page() -> Option<usize> {
    FREE_PAGES.set(FREE_PAGES.get().checked_sub(1)?);
    Some(OWNED.with_borrow_mut(|owned| {
        owned.free.pop().unwrap_or_else(|| {
            owned.others.push(0);
            owned.others.len() - 1
        })
    }))
}

/// Have one space less own `page`, and free it when that was the last.
fn release_page(page: &Page) {
    let is_last = |owned: &mut OwnedPages| {
        let is_last = owned.counts().release(address(page.number));
        if is_last {
            assert!(!owned.free.contains(&page.number), "a page was freed twice");
            owned.free.push(page.number);
        }
        is_last
    };
    if page.shared.is_none() && OWNED.with_borrow_mut(is_last) {
        FREE_PAGES.set(FREE_PAGES.get().saturating_add(1));
    }
}

/// The number of pages that spaces own.
pub(crate) fn owned_pages() -> usize {
    OWNED.with_borrow(|owned| owned.others.len() - owned.free.len())
}

/// Set the count of other spaces that have the page `number` to `others`, and return what
/// it was.
pub(crate) fn set_others(number: usize, others: u8) -> u8 {
    OWNED.with_borrow_mut(|owned| std::mem::replace(&mut owned.others[number], others))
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
        let space = space.unwrap_or_else(|| panic!("free of unknown address space {aspace}"));
        let tables = TABLES.with(|tables| tables.borrow_mut().remove(&aspace)).unwrap_or(0);
        space.values().for_each(release_page);
        tables
    });
    FREE_PAGES.set(FREE_PAGES.get().saturating_add(pages));
    FREE_SPACES.set(FREE_SPACES.get().saturating_add(1));
}

/// The pages of `aspace`.
pub(crate) fn pages(aspace: usize) -> Space {
    unlimited(|| {
        let mut space = with_space(aspace, |space| space.clone()).unwrap_or_default();
        SHARED.with_borrow(|shared| {
            for page in space.values_mut() {
                if let Some(memory) = page.shared.and_then(|number| shared.get(&number)) {
                    page.bytes.clone_from(&memory.bytes);
                }
            }
        });
        space
    })
}

/// A page of shared memory.
pub(crate) fn page_alloc() -> Option<u64> {
    let left = FREE_PAGES.get().checked_sub(1)?;
    ALLOCATOR.with(|()| ());
    FREE_PAGES.set(left);
    let page = NEXT_SHARED.replace(NEXT_SHARED.get() + 1);
    aside(|| SHARED.with(|shared| shared.borrow_mut().insert(page, SharedPage::default())));
    Some(page)
}

/// Free a page of shared memory, which must be there and in no space.  One of a thread that
/// has ended, whose test left it in a process, went with that.  Nothing is checked while a
/// failed test unwinds, since a second panic would end the tests of every thread.
pub(crate) fn page_free(page: u64) {
    if page >> 32 != NEXT_SHARED.get() >> 32 {
        return;
    }
    if std::thread::panicking() {
        return;
    }
    ALLOCATOR.with(|()| ());
    assert_eq!(mappings(page), 0, "a shared page was freed while it was mapped");
    let was_there = aside(|| SHARED.with(|shared| shared.borrow_mut().remove(&page).is_some()));
    assert!(was_there, "a shared page was freed twice");
    FREE_PAGES.set(FREE_PAGES.get().saturating_add(1));
}

/// Write `src` at `offset` in the shared page `page`, which must be there and in no space.
pub(crate) fn page_write(page: u64, offset: usize, src: &[u8]) {
    assert_eq!(mappings(page), 0, "a shared page was written while it was mapped");
    aside(|| {
        SHARED.with_borrow_mut(|shared| {
            let memory = shared.get_mut(&page).expect("the page is there");
            memory.is_text = false;
            memory.bytes.resize(PAGE_SIZE_4K, 0);
            memory.bytes[offset..offset + src.len()].copy_from_slice(src);
        });
    });
}

/// Have the shared `pages` be ready to execute.
pub(crate) fn pages_to_text(pages: &[u64]) {
    SHARED.with_borrow_mut(|shared| {
        for page in pages {
            shared.get_mut(page).expect("the page is there").is_text = true;
        }
    });
}

/// How many times this thread's spaces map the shared page `page`.
fn mappings(page: u64) -> usize {
    let is_it = |mapped: &&Page| mapped.shared == Some(page);
    SPACES.with(|spaces| spaces.borrow().values().flat_map(|s| s.values()).filter(is_it).count())
}

/// The number of pages of shared memory there are.
pub(crate) fn shared_pages() -> usize {
    SHARED.with(|shared| shared.borrow().len())
}

/// Map `pages` of shared memory from `base` up, or none when one is mapped there.  It
/// takes a page, as a table does on the machine.  Only the memory of a device is
/// uncached.
pub(crate) fn share(
    aspace: usize,
    base: usize,
    pages: &[u64],
    perms: Perms,
    is_uncached: bool,
) -> bool {
    let share = |space: &mut Space| {
        let at = |i: usize| base + i * PAGE_SIZE_4K;
        if perms.write && perms.exec
            || FREE_PAGES.get() == 0
            || (0..pages.len()).any(|i| space.contains_key(&at(i)))
        {
            return false;
        }
        for (i, &page) in pages.iter().enumerate() {
            let is_text = SHARED.with_borrow(|shared| shared.get(&page).map(|page| page.is_text));
            assert!(is_uncached || is_text.is_some(), "a freed page");
            assert!(!perms.exec || is_text == Some(true), "a page that is not ready to execute");
            space.insert(at(i), Page::new(perms, Some(page), 0));
        }
        FREE_PAGES.set(FREE_PAGES.get() - 1);
        TABLES.with(|tables| *tables.borrow_mut().entry(aspace).or_default() += 1);
        true
    };
    aside(|| with_space(aspace, share)).unwrap_or(false)
}

/// Map the pages of `[base, base + len)` as the machine does: whole pages of
/// user memory that don't execute, none of them mapped yet, up to the first that fails.
pub(crate) fn map(aspace: usize, base: usize, len: usize, perms: Perms) -> bool {
    let is_whole = base.is_multiple_of(PAGE_SIZE_4K) && len.is_multiple_of(PAGE_SIZE_4K);
    if base < UZERO || !is_whole || perms.exec {
        return false;
    }
    let Some(end) = base.checked_add(len).filter(|&end| end <= USTKTOP) else {
        return false;
    };
    let map = |space: &mut Space| {
        (base..end).step_by(PAGE_SIZE_4K).all(|va| {
            if space.contains_key(&va) {
                return false;
            }
            let Some(number) = take_page() else {
                return false;
            };
            space.insert(va, Page::new(perms, None, number));
            true
        })
    };
    aside(|| with_space(aspace, map)).unwrap_or(false)
}

/// The pages one call of [`fork_pages`] takes.
pub(crate) const FORK_PAGES: usize = 64;

/// The addresses that one table of the machine maps.
const TABLE_LEN: usize = 512 * PAGE_SIZE_4K;

/// Map up to [`FORK_PAGES`] pages of `from`, from `at` up, in `to` too, each to be copied
/// when one of the two writes it.  A page is taken for each table that `to` needs, as
/// on the machine, which counts all the pages before it maps the first.  Shared memory is
/// left out, as the space doesn't own it, and so is text.
pub(crate) fn fork_pages(from: usize, to: usize, at: usize) -> Forked {
    aside(|| {
        SPACES.with_borrow_mut(|spaces| {
            let next: Vec<usize> = spaces[&from]
                .range(at..)
                .filter(|(_, page)| page.shared.is_none() && !page.perms.exec)
                .take(FORK_PAGES)
                .map(|(&va, _)| va)
                .collect();
            let mut taken = Vec::new();
            for &va in &next {
                let page = spaces.get_mut(&from).and_then(|space| space.get_mut(&va));
                let page = page.expect("it was just there");
                if !OWNED.with_borrow_mut(|owned| owned.counts().share(address(page.number))) {
                    break;
                }
                page.copies = page.perms.write;
                taken.push((va, page.clone()));
            }
            let is_counted = taken.len() == next.len();
            let to_space = spaces.get_mut(&to).expect("the new space is this thread's");
            let mut is_mapped = is_counted;
            for (va, page) in taken {
                let table = va - va % TABLE_LEN;
                let has_table = to_space.range(table..table + TABLE_LEN).next().is_some();
                if is_mapped && !has_table {
                    is_mapped = take_table(to);
                }
                if is_mapped {
                    assert!(to_space.insert(va, page).is_none(), "a page mapped twice");
                } else {
                    release_page(&page);
                }
            }
            match next.last() {
                _ if !is_mapped => Forked::Failed,
                Some(&last) if next.len() == FORK_PAGES => Forked::To(last + PAGE_SIZE_4K),
                _ => Forked::All,
            }
        })
    })
}

/// Take a page for a table of `aspace`, which goes when the space does.
fn take_table(aspace: usize) -> bool {
    let Some(left) = FREE_PAGES.get().checked_sub(1) else {
        return false;
    };
    FREE_PAGES.set(left);
    TABLES.with_borrow_mut(|tables| *tables.entry(aspace).or_default() += 1);
    true
}

/// Have the page at `addr` be written by `aspace`, as the machine does.  Memory of the
/// test itself, which no space maps, is written as it is.
pub(crate) fn own_page(aspace: usize, addr: usize) -> Owned {
    let own = |space: &mut Space| {
        let Some(page) = space.get_mut(&(addr - addr % PAGE_SIZE_4K)) else {
            return Owned::Yes;
        };
        if !page.perms.write {
            return Owned::NotWritable;
        }
        if page.copies && OWNED.with_borrow_mut(|o| o.counts().is_shared(address(page.number))) {
            let Some(number) = take_page() else {
                return Owned::NoMemory;
            };
            release_page(page);
            page.number = number;
        }
        page.copies = false;
        Owned::Yes
    };
    aside(|| with_space(aspace, own)).unwrap_or(Owned::Yes)
}

/// Write `src` at `addr`, all in one page, which becomes the space's own first, text too, as on the
/// machine.
pub(crate) fn write(aspace: usize, addr: usize, src: &[u8]) -> Owned {
    let offset = addr % PAGE_SIZE_4K;
    assert!(offset + src.len() <= PAGE_SIZE_4K, "a write over the end of a page");
    let Some(old) = pages(aspace).remove(&(addr - offset)) else {
        return Owned::NotWritable;
    };
    let is_new = old.perms.exec && old.shared.is_some();
    let owned = if old.perms.exec { Owned::Yes } else { own_page(aspace, addr) };
    if owned != Owned::Yes {
        return owned;
    }
    let write = |bytes: &mut Vec<u8>| {
        bytes.resize(PAGE_SIZE_4K, 0);
        bytes[offset..offset + src.len()].copy_from_slice(src);
    };
    let change = |space: &mut Space| {
        let page = space.get_mut(&(addr - offset)).expect("it was just there");
        if is_new {
            let Some(number) = take_page() else {
                return Owned::NoMemory;
            };
            (page.shared, page.number, page.bytes) = (None, number, old.bytes);
        }
        match page.shared {
            Some(number) => SHARED.with_borrow_mut(|shared| {
                write(&mut shared.get_mut(&number).expect("the page is there").bytes);
            }),
            None => write(&mut page.bytes),
        }
        Owned::Yes
    };
    aside(|| with_space(aspace, change)).unwrap_or(Owned::NotWritable)
}

/// Unmap the pages of `[base, base + len)`, up to the first that is not mapped.
pub(crate) fn unmap(aspace: usize, base: usize, len: usize) -> bool {
    let unmap = |space: &mut Space| {
        (base..base + len).step_by(PAGE_SIZE_4K).all(|va| {
            let page = space.remove(&va);
            page.iter().for_each(release_page);
            page.is_some()
        })
    };
    aside(|| with_space(aspace, unmap)).unwrap_or(false)
}

/// Write `src` at `addr`, into pages that are all mapped, writable and the space's own.
/// Nothing below user memory is written, whatever is mapped there.
pub(crate) fn fill(aspace: usize, addr: usize, src: &[u8]) -> bool {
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
            if !page.perms.write || page.copies {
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

/// Copy what `aspace` has at `addr` into `dst`, or give `false` when a page of it is not mapped.
pub(crate) fn read(aspace: usize, addr: usize, dst: &mut [u8]) -> bool {
    let pages = pages(aspace);
    dst.iter_mut().zip(addr..).all(|(byte, at)| {
        let page = pages.get(&(at - at % PAGE_SIZE_4K));
        page.map(|page| *byte = page.bytes.get(at % PAGE_SIZE_4K).copied().unwrap_or(0)).is_some()
    })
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
            let mut take = |from: &[u8]| match from.get(offset..offset + n) {
                Some(written) => bytes.extend_from_slice(written),
                None => bytes.resize(bytes.len() + n, 0),
            };
            match page.shared {
                Some(number) => SHARED.with_borrow(|shared| {
                    take(shared.get(&number).map_or(&[][..], |memory| &memory.bytes));
                }),
                None => take(&page.bytes),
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
