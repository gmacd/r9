//! The machine interface for user address spaces: the `arch_aspace_*`
//! functions that [`port::arch`] calls, over one root page table per space
//! allocated from the page allocator.
//!
//! A space is a slot in a fixed array of root tables; the handle the
//! portable code carries is the slot number plus one, so it is never the
//! machine's "no space" value.  The machine owns the root table and every
//! page mapped in the space, but for those that [`arch_aspace_share`] mapped.
//!
//! The spaces that forks make of each other own pages together, and the page allocator
//! counts how many have each.  A leaf entry of a page that a space owns is one of two:
//! - Writable: no other space has the page.
//! - Copy on write, and read-only: others may have it.  [`arch_own_page`] makes it writable
//!   before the first write, by the program or by the kernel, with a copy of the page if
//!   others have it.
//!
//! Text is never a space's own.  [`arch_page_write`] writes it in pages that no space maps,
//! [`arch_pages_to_text`] has every CPU see it as instructions, and only then does
//! [`arch_aspace_share`] map it.  Only a debugger's write gives a space a page of text that is its
//! own, a copy of the one that it had.  A fork leaves that out, as all text.
//!
//! Several processes may have one space, on several CPUs.  So the entries are read and changed with
//! the lock that [`with_entries`] takes, but for two spaces that nobody else has: the new one of a
//! fork, and one that is freed.  While a page is copied for a write its entry is invalid for a
//! moment, and a neighbour's access faults then.  Whoever has such a fault takes the lock and looks
//! again, by [`arch_own_page`] or [`arch_is_user_page`].  Others read a space through
//! [`arch_aspace_copy_out`] and write it through [`arch_aspace_write`].  Only a
//! space that has a page can add another to its count, so a page that no other has stays so
//! as long as the lock is held.
//!
//! A user root table is reachable only while it is loaded into TTBR0: the
//! tables below it are walked recursively through its own recursive entry,
//! and a freshly allocated page is mapped nowhere else.  Every function here
//! that touches a space loads its table into TTBR0 first, which also
//! re-enables the TTBR0 walks; after freeing, the walks are disabled again
//! so no freed table stays loaded.  They all mask interrupts themselves
//! for as long as they hold a user root loaded for walking, and restore the
//! state they found, a bounded number of pages at a time where they map, unmap, fork or
//! free, so no caller is preempted partway through and resumed
//! under another space's table.  [`arch_aspace_switch`] masks them too, so
//! the table loaded and the record of it change together.
//!
//! The module also keeps track of which user root table each CPU has loaded in its TTBR0,
//! or that it has none: disabling the TTBR0 walks leaves the translations they cached in the
//! TLB, and a kernel process must not inherit the previous process's user pages.  So the TLB is
//! flushed whenever a root that was loaded gives way, to another or to none, and only then.
//! That is this CPU's TLB alone, since no other walks a table because this one did.
//! A function changes only what its own CPU has loaded, so before a space is freed no other
//! may have it loaded: each CPU unloads it after the switch away from its process, and
//! [`port::proc::uproc_loaded`] before the process it makes can run elsewhere.

use core::arch::asm;
use core::sync::atomic::{AtomicU64, Ordering};

use crate::{
    pagealloc,
    vm::{self, VmTrait},
};
use port::{
    arch::{
        AddrSpace, Forked, Owned, aspace_fork_pages, aspace_free, aspace_make, aspace_map, cpu_id,
        user_copy_in, user_copy_out,
    },
    lock::IrqLock,
    mach::MAX_CPUS,
    mem::{PAGE_SIZE_4K, PhysAddr},
};

/// The number of user address spaces the machine keeps: one for each process
/// and one more that it is building, since any number of processes may fork or
/// exec at once.
const MAX_AS: usize = 2 * port::proc::NPROC;

/// The root table of each space, by slot; `None` is a free slot.  The lock
/// masks interrupts while held, so two space operations cannot interleave.
static AS_ROOTS: IrqLock<[Option<PhysAddr>; MAX_AS]> =
    IrqLock::new("as_roots", [const { None }; MAX_AS]);

/// The value [`LOADED_USER_ROOTS`] holds when no user root table is loaded:
/// no physical page has this address.
const NO_USER_ROOT: u64 = u64::MAX;

/// The physical address of the user root table loaded in each CPU's TTBR0, or
/// [`NO_USER_ROOT`] when none is loaded and its TTBR0 walks are disabled.  Only
/// [`change_root`] changes it.
static LOADED_USER_ROOTS: Roots = no_roots();

/// The locks for the entries of the spaces.  A space has one by the page of its root table, so two
/// may have the same, and then wait for each other for nothing.  So nobody takes two.
static ENTRIES: [IrqLock<()>; MAX_AS] = [const { IrqLock::new("entries", ()) }; MAX_AS];

/// Run `f` with the space that has the root table `root` loaded, which is loaded after that too,
/// while nobody else changes its entries, and with interrupts masked.  `f` takes no lock but the page
/// allocator's.
fn with_entries<R>(root: PhysAddr, f: impl FnOnce() -> R) -> R {
    let page = root.addr() as usize / PAGE_SIZE_4K;
    ENTRIES[page % MAX_AS].with(|()| {
        load_root(root);
        f()
    })
}

/// [`with_entries`] for the space that this CPU has loaded, or `None` when it has none.
fn with_loaded_entries<R>(f: impl FnOnce() -> R) -> Option<R> {
    let status = port::arch::splhi();
    let root = LOADED_USER_ROOTS[cpu_id()].load(Ordering::Relaxed);
    let result = (root != NO_USER_ROOT).then(|| with_entries(PhysAddr::new(root), f));
    port::arch::splx(status);
    result
}

/// [`with_entries`], and then load what was loaded before.
fn with_entries_aside<R>(root: PhysAddr, f: impl FnOnce() -> R) -> R {
    let status = port::arch::splhi();
    let before = LOADED_USER_ROOTS[cpu_id()].load(Ordering::Relaxed);
    let result = with_entries(root, || {
        let result = f();
        change_root(&Ttbr0, &LOADED_USER_ROOTS, before);
        result
    });
    port::arch::splx(status);
    result
}

/// A root for each CPU, by number.
type Roots = [AtomicU64; MAX_CPUS];

const fn no_roots() -> Roots {
    [const { AtomicU64::new(NO_USER_ROOT) }; MAX_CPUS]
}

/// Make the page at `text`, instructions just written there or zeroed, reach the point of
/// unification, where instruction fetches see it once the instruction caches have been
/// invalidated.  `text` is the mapping it was written through, not the one it runs at.
///
/// # Safety
/// The page must be mapped readable, and interrupts masked for as long as it is.  Masked
/// interrupts also keep the barrier on the CPU that cleaned the lines.
unsafe fn clean_text(text: *const u8) {
    let cache_type: usize;
    // SAFETY: CTR_EL0 is readable and reading it has no side effects.
    unsafe {
        asm!("mrs {}, ctr_el0", out(reg) cache_type, options(nomem, nostack, preserves_flags))
    };
    let line = 4 << (cache_type >> 16 & 0xf);
    let start = text as usize;
    for addr in (start..start + PAGE_SIZE_4K).step_by(line) {
        // SAFETY: the line holds bytes the caller says are mapped, and the
        // operation changes no data that a load can see.
        unsafe { asm!("dc cvau, {}", in(reg) addr, options(nostack, preserves_flags)) };
    }
    // SAFETY: a barrier has no other effect.
    unsafe { asm!("dsb ish", options(nostack, preserves_flags)) };
}

/// What [`change_root`] does to this CPU's TTBR0 walks and its TLB.
trait Walks {
    /// Load `root` and let it be walked.
    fn enable(&self, root: PhysAddr);
    /// Keep TTBR0 from being walked.
    fn disable(&self);
    fn flush(&self);
}

struct Ttbr0;

impl Walks for Ttbr0 {
    fn enable(&self, root: PhysAddr) {
        vm::load_user_root(root);
    }

    fn disable(&self) {
        vm::disable_ttbr0_walks();
    }

    fn flush(&self) {
        vm::invalidate_all_tlb_entries();
    }
}

/// Have this CPU walk the user root table at `root`, or none for [`NO_USER_ROOT`], and record
/// it in `roots`.  Interrupts must be masked, so that this is all of one CPU and no switch comes in
/// between.
///
/// The TLB never has translations of two spaces, which it could not tell apart: the walks of
/// the old one are disabled, and all it left is flushed, before the new one can be walked.
/// If that is loaded already, there is nothing to do, since whoever changes an entry of a
/// loaded space invalidates it.
fn change_root(walks: &impl Walks, roots: &Roots, root: u64) {
    debug_assert!(!port::arch::islo());
    let loaded = &roots[cpu_id()];
    let old = loaded.load(Ordering::Relaxed);
    if root == old {
        return;
    }
    if old != NO_USER_ROOT {
        walks.disable();
        walks.flush();
    }
    if root != NO_USER_ROOT {
        walks.enable(PhysAddr::new(root));
    }
    loaded.store(root, Ordering::Relaxed);
}

/// Have this CPU walk the user root table at `pa`, as [`change_root`] says.
fn load_root(pa: PhysAddr) {
    change_root(&Ttbr0, &LOADED_USER_ROOTS, pa.addr());
}

/// Have this CPU walk no user root table, as [`change_root`] says.
fn unload_root() {
    change_root(&Ttbr0, &LOADED_USER_ROOTS, NO_USER_ROOT);
}

/// The handle naming slot `idx`, which is never the machine's "no space"
/// value.
const fn handle(idx: usize) -> usize {
    idx + 1
}

/// The slot a handle names, or `None` when the handle names no space.
const fn slot_of(aspace: usize) -> Option<usize> {
    if aspace == 0 || aspace > MAX_AS { None } else { Some(aspace - 1) }
}

/// Make an empty user address space: a fresh root table from the page
/// allocator, cleared with its recursive entry written, held in a free slot.
/// Returns the handle, or [`port::arch::NO_AS`] when the machine has no page
/// or no slot left.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_make() -> usize {
    let mut found = None;
    AS_ROOTS.with(|roots| {
        for (idx, slot) in roots.iter_mut().enumerate() {
            if slot.is_none() {
                let root_pa = match pagealloc::allocate_physpage() {
                    Ok(pa) => pa,
                    Err(_) => return,
                };
                vm::init_user_root_table(root_pa);
                *slot = Some(root_pa);
                found = Some(handle(idx));
                return;
            }
        }
    });
    found.unwrap_or(port::arch::NO_AS)
}

/// The leaf entry a user page gets for `perms`: readable and writable or
/// read-only, and executable by EL0 only when `perms` allows it.  The callers have
/// refused permissions both to write and to execute.
fn user_entry(perms: port::segment::Perms) -> vm::Entry {
    let mut entry = if perms.write { vm::Entry::rw_user_data() } else { vm::Entry::ro_user_data() };
    if perms.exec {
        entry = entry.with_uxn(false);
    }
    entry
}

/// Map zeroed pages for `[base, base + len)` in the space, with `perms`,
/// refusing permissions to execute, which only [`arch_aspace_share`] gives, and a `base`
/// or `len` that is not a multiple of [`port::mem::PAGE_SIZE_4K`], so the
/// mapped pages lie in the range itself.  The whole range must lie from
/// [`port::segment::UZERO`] up to [`port::segment::USTKTOP`], above which the
/// top root table index owns the addresses.  Returns
/// whether every page was mapped; a page already mapped makes the call fail,
/// leaving the pages mapped before it in place.  Interrupts are masked for [`STRETCH_PAGES`] pages
/// at a time.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_map(
    aspace: usize,
    base: usize,
    len: usize,
    perms: port::segment::Perms,
) -> bool {
    if perms.exec {
        return false;
    }
    if !base.is_multiple_of(PAGE_SIZE_4K) || !len.is_multiple_of(PAGE_SIZE_4K) {
        return false;
    }
    let Some(idx) = slot_of(aspace) else {
        return false;
    };
    let Some(root_pa) = AS_ROOTS.with(|roots| roots[idx]) else {
        return false;
    };
    let Some(end) = base.checked_add(len) else {
        return false;
    };
    if base < port::segment::UZERO || end > port::segment::USTKTOP {
        return false;
    }

    let vmtrait = vm::VmTraitImpl {};
    let entry = user_entry(perms);
    let map = |va| {
        let Ok(page_pa) = pagealloc::allocate_physpage() else {
            return false;
        };
        vmtrait.clear_unmapped_page(page_pa);
        let leaf = entry.with_phys_addr(page_pa).with_page_or_table(true);
        let is_mapped = map_user_leaf(va, leaf, &vmtrait);
        if !is_mapped {
            pagealloc::free_physpage(page_pa).ok();
        }
        is_mapped
    };
    in_stretches(root_pa, base, end, |mut pages| pages.all(map))
}

/// Unmap the pages of `[base, base + len)` from the space: each leaf entry
/// is made invalid and its TLB entry invalidated in the order the
/// architecture requires, and then the page is given up, which returns it to the allocator
/// when no other space has it.  A page of shared memory is not the space's to give up.
/// Returns `false` when the handle names no space, when `base` or `len` is
/// not a multiple of [`port::mem::PAGE_SIZE_4K`], or when an entry on the
/// walk to a page is missing or is not a table: the pages unmapped before
/// the failure stay unmapped, as [`arch_aspace_map`] leaves the pages mapped
/// before its failure.  Interrupts are masked for a stretch at a time, as
/// [`arch_aspace_map`] masks them.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_unmap(aspace: usize, base: usize, len: usize) -> bool {
    let Some(idx) = slot_of(aspace) else {
        return false;
    };
    let Some(root_pa) = AS_ROOTS.with(|roots| roots[idx]) else {
        return false;
    };
    if !base.is_multiple_of(PAGE_SIZE_4K) || !len.is_multiple_of(PAGE_SIZE_4K) {
        return false;
    }
    let Some(end) = base.checked_add(len) else {
        return false;
    };
    if base < port::segment::UZERO || end > port::segment::USTKTOP {
        return false;
    }

    in_stretches(root_pa, base, end, unmap_pages)
}

/// The most pages that are mapped or unmapped while others wait for the entries.
const STRETCH_PAGES: usize = 64;

/// The address of each page of a range.
type Pages = core::iter::StepBy<core::ops::Range<usize>>;

/// Run `f` with [`with_entries`] for [`STRETCH_PAGES`] pages at a time of `[base, end)`, until it
/// gives `false`.  Interrupts are as the caller had them in between.
fn in_stretches(root: PhysAddr, base: usize, end: usize, f: impl Fn(Pages) -> bool) -> bool {
    const LEN: usize = STRETCH_PAGES * PAGE_SIZE_4K;
    (base..end).step_by(LEN).all(|from| {
        let pages = (from..end.min(from + LEN)).step_by(PAGE_SIZE_4K);
        with_entries(root, || f(pages))
    })
}

/// Unmap `pages` from the loaded space, as [`arch_aspace_unmap`] says.
fn unmap_pages(mut pages: Pages) -> bool {
    let vmtrait = vm::VmTraitImpl {};
    pages.all(|va| {
        let slot = user_leaf_entry_slot(va).filter(|slot| slot.valid() && slot.page_or_table());
        let Some(slot) = slot else {
            return false;
        };
        let entry = *slot;
        vmtrait.clear_entry(slot, va);
        if !entry.shared() {
            pagealloc::free_physpage(entry.phys_addr()).ok();
        }
        true
    })
}

/// Allocate a zeroed page that no space maps, and return its physical address, or
/// [`port::arch::NO_PAGE`] when there is none.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_page_alloc() -> u64 {
    let Ok(page) = pagealloc::allocate_physpage() else {
        return port::arch::NO_PAGE;
    };
    vm::VmTraitImpl {}.clear_unmapped_page(page);
    page.addr()
}

/// Return a page [`arch_page_alloc`] gave to the allocator.  One that is free already
/// was freed by a space that only shared it, which must not go on.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_page_free(page: u64) {
    let freed = pagealloc::free_physpage(PhysAddr::new(page));
    freed.expect("aspace: a shared page was already free");
}

/// Write `len` bytes from the kernel's `src` at `offset` in the page at `page` through a temporary
/// mapping.  No space maps the page, or it is text that one space has for itself, no process of
/// which has a CPU.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_page_write(page: u64, offset: usize, src: *const u8, len: usize) {
    vm::with_tmp_page(PhysAddr::new(page), |page| {
        // SAFETY: the temporary mapping maps the page read-write for the length of the
        // call, the caller's bytes fit in it from the offset on, and no reference to it exists.
        unsafe { core::ptr::copy_nonoverlapping(src, page.add(offset), len) };
    });
}

/// Have every CPU see what was written in the `count` pages whose physical addresses are at
/// `pages` as instructions, by the sequence of the Arm ARM (DDI 0487, B2.2.5 and B2.7.4.2):
/// `dc cvau` for each line and `dsb ish`, as [`clean_text`] does for a page, then `ic ialluis`
/// and `dsb ish`.  The invalidation is of everything, since one by address through another
/// mapping does not reach a cache indexed by virtual address (D8.18.2), and it is complete on
/// every CPU when this returns.  The `isb` that each CPU needs before it runs the text is the
/// return to user mode, which no program can run without.  Interrupts are masked a page at a
/// time.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_pages_to_text(pages: *const u64, count: usize) {
    // SAFETY: the caller's slice names these pages for the length of the call.
    let pages = unsafe { core::slice::from_raw_parts(pages, count) };
    for &page in pages {
        // SAFETY: the page is mapped for the length of the call, which masks interrupts.
        vm::with_tmp_page(PhysAddr::new(page), |page| unsafe { clean_text(page) });
    }
    let status = port::arch::splhi();
    // SAFETY: dropping what the instruction caches hold only makes later fetches read memory
    // again.
    unsafe { asm!("ic ialluis", "dsb ish", options(nostack, preserves_flags)) };
    port::arch::splx(status);
}

/// Map the `count` pages whose physical addresses are at `pages`, from `base` up in
/// the space, with `perms`, and mark them as shared, so that the space never frees or
/// copies them.  A device's memory is uncached, as the kernel maps it.  Pages to execute are
/// refused when they can be written too, and [`arch_pages_to_text`] has seen to them.
/// Fails, with none of them mapped, as [`arch_aspace_map`] does.
/// Interrupts are masked for as long as it takes.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_share(
    aspace: usize,
    base: usize,
    pages: *const u64,
    count: usize,
    perms: port::segment::Perms,
    is_uncached: bool,
) -> bool {
    let Some(root_pa) = slot_of(aspace).and_then(|idx| AS_ROOTS.with(|roots| roots[idx])) else {
        return false;
    };
    let end = count.checked_mul(PAGE_SIZE_4K).and_then(|len| base.checked_add(len));
    let is_user =
        base >= port::segment::UZERO && end.is_some_and(|end| end <= port::segment::USTKTOP);
    if !is_user || !base.is_multiple_of(PAGE_SIZE_4K) || perms.write && perms.exec {
        return false;
    }
    // SAFETY: the caller's slice names these pages for the length of the call.
    let pages = unsafe { core::slice::from_raw_parts(pages, count) };
    let mut entry = user_entry(perms).with_shared(true).with_page_or_table(true);
    if is_uncached {
        entry = entry.with_mair_index(vm::Mair::Uncached);
    }

    let vmtrait = vm::VmTraitImpl {};
    let map = |(va, page): (usize, &u64)| {
        map_user_leaf(va, entry.with_phys_addr(PhysAddr::new(*page)), &vmtrait)
    };
    with_entries(root_pa, || {
        let places = (base..).step_by(PAGE_SIZE_4K).zip(pages);
        let mapped = places.take_while(|page| map(*page)).count();
        if mapped < count {
            unmap_pages((base..base + mapped * PAGE_SIZE_4K).step_by(PAGE_SIZE_4K));
        }
        mapped == count
    })
}

/// Walk the user table loaded in TTBR0 to the level-3 entry for `va`, and
/// return the entry's slot, whether it holds a page or not.  Returns `None`
/// when an entry on the way is missing or is a valid entry that is not a
/// table.
fn user_leaf_entry_slot(va: usize) -> Option<&'static mut vm::Entry> {
    let mut level = vm::Level::Level0;
    loop {
        // SAFETY: the caller has loaded the space's root table into TTBR0, so
        // this recursive address translates to the table at `level` on the
        // walk to `va`, through the root's own recursive entry.
        let table = unsafe { &mut *(user_table_va(va, level) as *mut vm::Table) };
        let index = vm::va_index(va, level);
        let entry = table.entries[index];
        let Some(next) = level.next() else {
            return Some(&mut table.entries[index]);
        };
        if !entry.valid() || !entry.is_table(level) {
            return None;
        }
        level = next;
    }
}

/// Walk the user table loaded in TTBR0 to the level-3 entry for `va`,
/// creating the intermediate tables on the way, and write the page descriptor
/// `leaf` there.  Returns `false` when a step on the way is a valid entry
/// that is not a table, when the leaf is already mapped, or when the page
/// allocator has none left.
fn map_user_leaf(va: usize, leaf: vm::Entry, vmtrait: &vm::VmTraitImpl) -> bool {
    let mut level = vm::Level::Level0;
    loop {
        // SAFETY: the caller has loaded the space's root table into TTBR0, so
        // this recursive address translates to the table at `level` on the
        // walk to `va`, through the root's own recursive entry.
        let table = unsafe { &mut *(user_table_va(va, level) as *mut vm::Table) };
        let index = vm::va_index(va, level);
        let entry = table.entries[index];
        let Some(next) = level.next() else {
            if entry.valid() {
                return false;
            }
            vmtrait.write_entry(&mut table.entries[index], leaf);
            return true;
        };
        if !entry.valid() {
            let new_pa = match pagealloc::allocate_physpage() {
                Ok(pa) => pa,
                Err(_) => return false,
            };
            vmtrait.clear_unmapped_page(new_pa);
            vmtrait.write_entry(&mut table.entries[index], vm::Entry::table(new_pa));
        } else if !entry.is_table(level) {
            return false;
        }
        level = next;
    }
}

/// Copy `len` bytes from `src` into the space at the user address `addr`, or
/// `false` when the range is not mapped in the space or any page of it is
/// mapped read-only, as those of a space that has forked are.  The bytes are written through
/// the user mapping, so the space's table is loaded first.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_copy_in(
    aspace: usize,
    addr: usize,
    src: *const u8,
    len: usize,
) -> bool {
    let Some(idx) = slot_of(aspace) else {
        return false;
    };
    let Some(root_pa) = AS_ROOTS.with(|roots| roots[idx]) else {
        return false;
    };
    let Some(end) = addr.checked_add(len) else {
        return false;
    };
    if addr < port::segment::UZERO || end > port::segment::USTKTOP {
        return false;
    }

    with_entries(root_pa, || {
        let mut offset = 0;
        while offset < len {
            let page_va = addr + offset;
            let is_writable =
                |leaf: vm::Entry| matches!(leaf.access_permission(), vm::AccessPermission::AllRw);
            if !user_leaf_entry(page_va).is_some_and(is_writable) {
                return false;
            }
            let chunk = (PAGE_SIZE_4K - page_va % PAGE_SIZE_4K).min(len - offset);
            // SAFETY: the leaf found above maps `page_va` read-write in the space
            // loaded in TTBR0, and nobody changes the entries or loads another before the copy
            // is done.
            unsafe {
                core::ptr::copy_nonoverlapping(src.add(offset), page_va as *mut u8, chunk);
            }
            offset += chunk;
        }
        true
    })
}

/// Copy `len` bytes at the user address `addr` of the space to `dst`, or give `false` when the
/// range is not mapped there or is a device's.  They are read through the user mapping, so the
/// space is loaded for that, and then what was loaded before is again.  Interrupts are masked for
/// as long as it takes, and the bytes are what the program itself could read, one after another: a
/// neighbour may write them meanwhile.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_copy_out(
    aspace: usize,
    addr: usize,
    dst: *mut u8,
    len: usize,
) -> bool {
    let Some(root_pa) = slot_of(aspace).and_then(|idx| AS_ROOTS.with(|roots| roots[idx])) else {
        return false;
    };
    let end = addr.checked_add(len);
    if addr < port::segment::UZERO || end.is_none_or(|end| end > port::segment::USTKTOP) {
        return false;
    }

    with_entries_aside(root_pa, || {
        let mut offset = 0;
        while offset < len && user_leaf_entry(addr + offset).is_some_and(is_cached) {
            let from = addr + offset;
            let chunk = (PAGE_SIZE_4K - from % PAGE_SIZE_4K).min(len - offset);
            // SAFETY: the caller's `dst` has room for `len` bytes.
            let to = unsafe { core::slice::from_raw_parts_mut(dst.add(offset), chunk) };
            let copied = user_copy_in(from, to);
            offset += copied.done;
            if copied.done < chunk {
                break;
            }
        }
        offset >= len
    })
}

/// Write `len` bytes from the kernel's `src` at the user address `addr` of the space, all in one
/// page, which becomes the space's own first, text too, but for shared memory.  A device's is
/// refused.  What was loaded
/// before is again at the end, and interrupts are masked for as long as it takes.  Text is made
/// ready to execute again.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_write(
    aspace: usize,
    addr: usize,
    src: *const u8,
    len: usize,
) -> Owned {
    let Some(root_pa) = slot_of(aspace).and_then(|idx| AS_ROOTS.with(|roots| roots[idx])) else {
        return Owned::NotWritable;
    };
    let offset = addr % PAGE_SIZE_4K;
    let is_user = (port::segment::UZERO..port::segment::USTKTOP).contains(&addr);
    if !is_user || len > PAGE_SIZE_4K - offset {
        return Owned::NotWritable;
    }

    with_entries_aside(root_pa, || {
        let va = addr - offset;
        if user_leaf_entry(va).is_some_and(|leaf| !leaf.uxn()) {
            // SAFETY: the caller's `src` has `len` bytes, which fit in the page.
            return unsafe { write_text(va, offset, src, len) };
        }
        if !user_leaf_entry(va).is_some_and(is_cached) {
            return Owned::NotWritable;
        }
        let owned = own_page(va);
        if owned != Owned::Yes {
            return owned;
        }
        // SAFETY: the caller's `src` has `len` bytes.
        let copied = user_copy_out(addr, unsafe { core::slice::from_raw_parts(src, len) });
        if copied.done == len { Owned::Yes } else { Owned::NotWritable }
    })
}

/// The most pages one call of [`arch_aspace_fork_pages`] shares.  With [`FORK_ENTRIES`] it
/// bounds the call's time with interrupts masked: for each page a count, two entries and a TLB
/// invalidation, and at most the tables above it to make, the entries looked at, and
/// two changes of the root table.
const FORK_PAGES: usize = 64;

/// The most table entries one call of [`arch_aspace_fork_pages`] looks at, eight tables'
/// worth.  A space that was large keeps its empty tables, 512 of them for 1 GiB.
const FORK_ENTRIES: usize = 8 * 512;

/// The most pages [`arch_aspace_free`] frees in one stretch with interrupts masked.
const FREE_PAGES: usize = 64;

/// Map the next pages of the space `from`, from the address `at` up, in the space `to`
/// too, at most [`FORK_PAGES`] of them and as far as [`FORK_ENTRIES`] go.  Interrupts are
/// masked for as long as it takes, and `from`, the caller's own space, is the one loaded at
/// the end.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_fork_pages(from: usize, to: usize, at: usize) -> Forked {
    let root_of = |aspace| slot_of(aspace).and_then(|idx| AS_ROOTS.with(|roots| roots[idx]));
    let (Some(from), Some(to)) = (root_of(from), root_of(to)) else {
        return Forked::Failed;
    };
    let status = port::arch::splhi();
    let forked = fork_pages(from, to, at);
    load_root(from);
    port::arch::splx(status);
    forked
}

/// Do what [`arch_aspace_fork_pages`] says for the spaces with the root tables `from`
/// and `to`.  A space's tables are reached only while it is loaded, so the pages are counted
/// for `to` and lose their write permission with the first loaded, and are then mapped with
/// the second.  By then no CPU can write them any more through a translation it had.
/// The share of a page that does not get into `to` is given up here, and the entry in `from`
/// stays copy on write, which its next write ends without a copy.
///
/// Only the first part needs the lock for the entries of `from`.  A page that is written after it
/// is copied first, as its count says, and `to` is a space that nobody else knows yet.
fn fork_pages(from: PhysAddr, to: PhysAddr, at: usize) -> Forked {
    let mut pages = [(0, vm::Entry::empty()); FORK_PAGES];
    let (count, forked) = with_entries(from, || count_pages(&mut pages, at));
    let pages = &pages[..count];

    let mut mapped = 0;
    if forked != Forked::Failed {
        load_root(to);
        let vmtrait = vm::VmTraitImpl {};
        let map = |&&(va, entry): &&(usize, vm::Entry)| map_user_leaf(va, entry, &vmtrait);
        mapped = pages.iter().take_while(map).count();
    }
    for (_, entry) in &pages[mapped..] {
        pagealloc::free_physpage(entry.phys_addr()).ok();
    }
    if mapped < count { Forked::Failed } else { forked }
}

/// Count the next pages of the loaded space, from the address `at` up, once more, and take their
/// write permission.  Returns how many are in `pages` now, and where to go on.
fn count_pages(pages: &mut [(usize, vm::Entry); FORK_PAGES], at: usize) -> (usize, Forked) {
    let mut count = 0;
    let mut left = FORK_ENTRIES;
    let mut forked = Forked::To(at);
    while let Forked::To(next) = forked
        && count < FORK_PAGES
        && left > 0
    {
        forked = match next_user_leaf(next, &mut left) {
            Ok(Leaf::NotYet(va)) => Forked::To(va),
            Ok(Leaf::Page(va, slot)) if pagealloc::share_physpage(slot.phys_addr()) => {
                let entry = slot.for_many();
                vm::change_permission(slot, entry);
                pages[count] = (va, entry);
                count += 1;
                Forked::To(va + PAGE_SIZE_4K)
            }
            Ok(Leaf::None) => Forked::All,
            Ok(Leaf::Page(..)) | Err(()) => Forked::Failed,
        };
    }
    vm::invalidate_user_pages(pages[..count].iter().map(|&(va, _)| va));
    (count, forked)
}

/// Have the page that holds the user address `addr` be written by the running process,
/// whose space is loaded, as the module says.  Interrupts are masked for as long as it
/// takes to copy a page.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_own_page(addr: usize) -> Owned {
    if !(port::segment::UZERO..port::segment::USTKTOP).contains(&addr) {
        return Owned::NotWritable;
    }
    if can_write(addr) {
        return Owned::Yes;
    }
    let page = addr & !(PAGE_SIZE_4K - 1);
    with_loaded_entries(|| own_page(page)).unwrap_or(Owned::NotWritable)
}

/// Whether a program with the loaded space can write at `addr` now, as the CPU itself translates
/// it (Arm ARM DDI 0487, AT S1E0W and PAR_EL1).  This needs no lock, as it says no more than
/// [`arch_own_page`] does with it: a neighbour may fork right after either.
fn can_write(addr: usize) -> bool {
    let status = port::arch::splhi();
    let result: u64;
    // SAFETY: this translates an address and has no access to it, and with interrupts masked
    // nobody else on this CPU writes the result in between.
    unsafe {
        asm!("at s1e0w, {addr}", "isb", "mrs {result}, par_el1", addr = in(reg) addr,
            result = out(reg) result, options(nostack, preserves_flags));
    }
    port::arch::splx(status);
    result & 1 == 0
}

/// Whether the space that is loaded maps a page at the user address `addr` now.  All are readable.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_is_user_page(addr: usize) -> bool {
    (port::segment::UZERO..port::segment::USTKTOP).contains(&addr)
        && with_loaded_entries(|| user_leaf_entry(addr).is_some()) == Some(true)
}

/// Do what [`arch_own_page`] says for the page at `va`.
///
/// The new page takes the place of the old by break-before-make, since the output address
/// changes and the new entry is writable (Arm ARM DDI 0487 N.a, D8.17.2, R_WHZWS and
/// R_DDMVT): the entry is made invalid, and once no CPU has a
/// translation from it any more the new one is written.  The copy is made before that, while
/// the old page can still be read here, and the barrier that the invalid entry needs makes
/// the copy visible before the new entry is.  The old page is given up last, when nothing of
/// this space leads to it.
fn own_page(va: usize) -> Owned {
    let Some(slot) = user_leaf_entry_slot(va) else {
        return Owned::NotWritable;
    };
    let entry = *slot;
    if !entry.valid() || !entry.page_or_table() {
        return Owned::NotWritable;
    }
    if matches!(entry.access_permission(), vm::AccessPermission::AllRw) {
        return Owned::Yes;
    }
    if !entry.copy_on_write() {
        return Owned::NotWritable;
    }
    let page = entry.phys_addr();
    if !pagealloc::is_physpage_shared(page) {
        vm::change_permission(slot, entry.for_one());
        vm::invalidate_user_pages(core::iter::once(va));
        return Owned::Yes;
    }
    let Some(copy) = copy_page(va) else {
        return Owned::NoMemory;
    };
    let vmtrait = vm::VmTraitImpl {};
    vmtrait.clear_entry(slot, va);
    vmtrait.write_entry(slot, entry.for_one().with_phys_addr(copy));
    pagealloc::free_physpage(page).ok();
    Owned::Yes
}

/// Write `len` bytes from `src` at `offset` in the page of text at `va` of the loaded space, which
/// is the space's own first, with a copy when it is shared.  It stays read-only.  A copy is mapped
/// only when it is ready to execute, since a neighbour may run in it right after.
///
/// # Safety
///
/// `src` has `len` bytes, which fit in the page from `offset` on.
unsafe fn write_text(va: usize, offset: usize, src: *const u8, len: usize) -> Owned {
    let Some(slot) = user_leaf_entry_slot(va) else {
        return Owned::NotWritable;
    };
    let entry = *slot;
    let copy = if entry.shared() { copy_page(va) } else { Some(entry.phys_addr()) };
    let Some(page) = copy else {
        return Owned::NoMemory;
    };
    // SAFETY: the page is the space's own or a copy that nobody else knows, and the caller's bytes
    // fit in it.  The second pointer is to one page's address.
    unsafe {
        arch_page_write(page.addr(), offset, src, len);
        arch_pages_to_text(&page.addr(), 1);
    }
    if entry.shared() {
        let vmtrait = vm::VmTraitImpl {};
        vmtrait.clear_entry(slot, va);
        vmtrait.write_entry(slot, entry.with_shared(false).with_phys_addr(page));
    }
    Owned::Yes
}

/// Check that nothing is left of the translation of the page at `va` of `space` once that is
/// unmapped and another mapped in its place: with the space loaded all along, a
/// read finds the zeros of the new page, not what the old one held.
fn selftest_unmap(space: AddrSpace, va: usize) {
    let perms = port::segment::Perms::of(port::segment::Kind::Data);
    let status = port::arch::splhi();
    port::arch::aspace_switch(space);
    // SAFETY: interrupts are masked, so the space stays loaded, and it has the page at `va`,
    // which nothing else uses, at each access.
    let (old, new) = unsafe {
        let old = (va as *const u8).read_volatile();
        let mapped = port::arch::aspace_unmap(space, va, PAGE_SIZE_4K)
            && aspace_map(space, va, PAGE_SIZE_4K, perms);
        assert!(mapped, "fork: self-test failed: cannot replace a page");
        (old, (va as *const u8).read_volatile())
    };
    port::arch::aspace_kernel();
    port::arch::splx(status);
    assert!(old != 0 && new == 0, "fork: self-test failed: {new} in a new page, {old} in the old");
}

/// Check the copies of user memory with the first two pages of `space`, from `va` up: that each
/// length moves its bytes and no others, and that a page that is unmapped, or not to be written yet,
/// or the kernel's, ends a copy where it starts, whichever access of a step comes to it first.  The pages are as they were after it, but the second
/// is a new one.
fn selftest_user_copy(space: AddrSpace, va: usize) {
    use port::arch::Copied;
    const LEN: usize = 205;
    let next = va + PAGE_SIZE_4K;
    let status = port::arch::splhi();
    port::arch::aspace_switch(space);
    let source: [u8; LEN] = core::array::from_fn(|i| i as u8 + 1);
    let mut kept = [0; 2 * LEN];
    let all = |done| Copied { done, fault: 0 };
    let is_all = |copied: Copied, len| Copied { fault: 0, ..copied } == all(len);
    assert!(is_all(user_copy_in(next - LEN, &mut kept), 2 * LEN));
    for len in 0..=LEN {
        let at = next - len / 2;
        let mut read = [0; LEN + 1];
        assert!(is_all(user_copy_out(at - 1, &[0; LEN + 2][..len + 2]), len + 2));
        assert!(is_all(user_copy_out(at, &source[..len]), len));
        assert!(is_all(user_copy_in(at, &mut read[..len]), len));
        assert!(read[..len] == source[..len] && read[len] == 0, "copy: self-test failed: {len}");
        let mut around = [1; 2];
        assert!(is_all(user_copy_in(at - 1, &mut around[..1]), 1));
        assert!(is_all(user_copy_in(at + len, &mut around[1..]), 1));
        assert!(around == [0; 2], "copy: self-test failed: more than {len} bytes written");
    }
    assert!(is_all(user_copy_out(next - LEN, &kept), 2 * LEN));

    let ends_at = |copied: Copied, before: usize, fault: usize| {
        let is_right =
            copied.fault == fault && (before.saturating_sub(63)..=before).contains(&copied.done);
        assert!(is_right, "copy: self-test failed: {copied:?}, not {before} bytes to {fault:#x}");
    };
    let mut buf = [0; LEN];
    let own = selftest_kernel_bytes();
    for len in [1, 8, LEN] {
        ends_at(user_copy_in(own, &mut buf[..len]), 0, own);
        ends_at(user_copy_out(own, &source[..len]), 0, own);
    }
    let slot = user_leaf_entry_slot(next).expect("copy: self-test failed: no page");
    let entry = *slot;
    vm::change_permission(slot, entry.for_many());
    vm::invalidate_user_pages(core::iter::once(next));
    for before in 0..LEN {
        ends_at(user_copy_out(next - before, &source), before, next);
    }
    assert!(is_all(user_copy_in(next, &mut buf), LEN), "copy: self-test failed: a read");
    let unmapped = port::arch::aspace_unmap(space, next, PAGE_SIZE_4K);
    assert!(unmapped, "copy: self-test failed: cannot unmap a page");
    for before in 0..LEN {
        ends_at(user_copy_in(next - before, &mut buf), before, next);
        ends_at(user_copy_out(next - before, &source), before, next);
    }
    let perms = port::segment::Perms::of(port::segment::Kind::Data);
    let mapped = aspace_map(space, next, PAGE_SIZE_4K, perms);
    assert!(mapped && is_all(user_copy_out(next - LEN, &kept), 2 * LEN));
    port::arch::aspace_kernel();
    port::arch::splx(status);
}

/// The address of memory that the kernel may read and write, and no program.
fn selftest_kernel_bytes() -> usize {
    static BYTES: [AtomicU64; 32] = [const { AtomicU64::new(0) }; 32];
    BYTES[0].as_ptr().addr()
}

/// Check that the first page of `space`, at `va`, and the start of the next can be read while no
/// space is loaded and while another is, which has nothing there and is loaded still after that,
/// and that a range that isn't all mapped can't.
fn selftest_copy_out(space: AddrSpace, va: usize) {
    let other = aspace_make().expect("fork: self-test failed: no address space");
    let mut bytes = [0; 16];
    let status = port::arch::splhi();
    let is_loaded = |root| LOADED_USER_ROOTS[cpu_id()].load(Ordering::Relaxed) == root;
    port::arch::aspace_kernel();
    let at = va + PAGE_SIZE_4K - bytes.len() + 1;
    let is_read = port::arch::aspace_copy_out(space, at, &mut bytes);
    assert!(is_read && bytes[15] == 1, "fork: self-test failed: {bytes:?} read");
    assert!(is_loaded(NO_USER_ROOT), "fork: self-test failed: a read left a space loaded");

    port::arch::aspace_switch(other);
    let root = LOADED_USER_ROOTS[cpu_id()].load(Ordering::Relaxed);
    let is_read = port::arch::aspace_copy_out(space, va, &mut bytes);
    assert!(is_read && bytes[0] == 1, "fork: self-test failed: {bytes:?} read");
    assert!(is_loaded(root), "fork: self-test failed: a read left another space loaded");
    let is_read = port::arch::aspace_copy_out(other, va, &mut bytes);
    assert!(!is_read, "fork: self-test failed: a page was read that is not there");
    port::arch::splx(status);
    selftest_device(other, va);
    aspace_free(other);
}

/// Check that shared memory at `va` in `space`, which has nothing there, can be read and written
/// from outside, and that the page after it can't, which is mapped as a device's memory is.
fn selftest_device(space: AddrSpace, va: usize) {
    use port::arch::{aspace_copy_out, aspace_share, aspace_unmap, aspace_write};
    let next = va + PAGE_SIZE_4K;
    let page = port::arch::page_alloc().expect("fork: self-test failed: no page");
    let perms = port::segment::Perms::of(port::segment::Kind::Data);
    let is_mapped = aspace_share(space, va, &[page], perms, false)
        && aspace_share(space, next, &[page], perms, true);
    assert!(is_mapped, "fork: self-test failed: cannot map shared memory");

    let mut bytes = [0; 2];
    let is_written = aspace_write(space, next - 2, &[5, 6]) == Owned::Yes;
    let is_read = aspace_copy_out(space, next - 2, &mut bytes);
    assert!(is_written && is_read && bytes == [5, 6], "fork: self-test failed: {bytes:?} shared");
    for at in [next - 1, next] {
        let is_read = aspace_copy_out(space, at, &mut bytes);
        assert!(!is_read, "fork: self-test failed: a device was read from {at:#x}");
    }
    let is_written = aspace_write(space, next, &[7]) == Owned::Yes;
    assert!(!is_written, "fork: self-test failed: a device was written");

    let is_unmapped = aspace_unmap(space, va, 2 * PAGE_SIZE_4K);
    assert!(is_unmapped, "fork: self-test failed: cannot unmap shared memory");
    port::arch::page_free(page);
}

/// The self-test of the pages that forks leave in several spaces.  Two forks fail part way:
/// one at a page that is in as many spaces as can be counted, and one at a page that the
/// child has mapped already.  Each time the parent then takes every page over, which it can
/// only when the fork gave back all it counted.  After a fork that does not fail, the first
/// to write a page gets a copy and the last takes the page over.  Then a page is
/// [copied](selftest_user_copy) as the calls of a program do, [read](selftest_copy_out) from
/// outside, which a [device's](selftest_device) can't be, and [replaced](selftest_unmap).  At the
/// end all memory is back.  Then it prints `fork: self-test ok`.
///
/// A handful of pages is all it needs, whatever memory the machine has.
pub fn selftest() {
    const BASE: usize = port::segment::UZERO;
    const PAGES: usize = 3;
    const LAST: usize = PAGES - 1;
    let used = pagealloc::usage_bytes().0;
    let perms = port::segment::Perms::of(port::segment::Kind::Data);
    let make = || aspace_make().expect("fork: self-test failed: no address space");
    let map = |space, page: usize, count: usize| {
        let mapped = aspace_map(space, BASE + page * PAGE_SIZE_4K, count * PAGE_SIZE_4K, perms);
        assert!(mapped, "fork: self-test failed: cannot map its pages");
    };
    let parent = make();
    map(parent, 0, PAGES);
    let pages: [PhysAddr; PAGES] = core::array::from_fn(|page| selftest_write(parent, page, 1).0);
    let taken_over = |after: &str| {
        for (page, &pa) in pages.iter().enumerate() {
            let (now, old) = selftest_write(parent, page, 1);
            assert!(now == pa, "fork: self-test failed: page {page} was copied after {after}");
            assert!(old == 1, "fork: self-test failed: page {page} has {old} after {after}");
        }
    };

    let others =
        (0..=usize::from(u8::MAX)).take_while(|_| pagealloc::share_physpage(pages[LAST])).count();
    let child = make();
    let forked = aspace_fork_pages(parent, child, 0);
    assert!(forked == Forked::Failed, "fork: self-test failed: {forked:?} with a full count");
    aspace_free(child);
    for _ in 0..others {
        pagealloc::free_physpage(pages[LAST]).expect("fork: self-test failed: a lost page");
    }
    taken_over("a full count");

    let child = make();
    map(child, 1, 1);
    let forked = aspace_fork_pages(parent, child, 0);
    assert!(forked == Forked::Failed, "fork: self-test failed: {forked:?} over a mapped page");
    aspace_free(child);
    taken_over("a failed map");

    let child = make();
    let mut forked = Forked::To(0);
    while let Forked::To(next) = forked {
        forked = aspace_fork_pages(parent, child, next);
    }
    assert!(forked == Forked::All, "fork: self-test failed: {forked:?}");
    let (copy, old) = selftest_write(child, 0, 2);
    assert!(copy != pages[0] && old == 1, "fork: self-test failed: a child has no copy");
    let (own, old) = selftest_write(parent, 0, 3);
    assert!(own == pages[0] && old == 1, "fork: self-test failed: the last did not take over");
    let (again, old) = selftest_write(child, 0, 2);
    assert!(again == copy && old == 2, "fork: self-test failed: a child sees its parent");
    aspace_free(child);
    selftest_write(parent, 0, 1);
    taken_over("a child ended");
    selftest_user_copy(parent, BASE);
    selftest_copy_out(parent, BASE);
    selftest_unmap(parent, BASE);
    aspace_free(parent);

    let left = pagealloc::usage_bytes().0;
    assert!(left == used, "fork: self-test failed: {left:#x} bytes used, not {used:#x}");
    port::println!("fork: self-test ok");
}

/// The self-test of text, which several spaces map and none owns.  A text of two pages, the
/// second of which is only partly from the file, is mapped in two spaces: both have the
/// bytes at the same pages, for user mode to execute and not to write, and a fork leaves them
/// out.  The pages outlast the spaces and go with the last hold.  Where one of its
/// pages is taken, none is mapped.  A page to write and execute is refused, and so is one of
/// a space's own to execute.  At the end all memory is back.  Then it prints
/// `text: self-test ok`.
pub fn text_selftest() {
    use port::elf::{Load, PF_X};
    use port::proc::text::Hold;
    use port::segment::{Kind, Perms};

    const BASE: usize = port::segment::UZERO;
    const LEN: usize = PAGE_SIZE_4K + 8;
    let used = pagealloc::usage_bytes().0;
    let make = || aspace_make().expect("text: self-test failed: no address space");
    let load =
        Load { vaddr: BASE, mem_size: 2 * PAGE_SIZE_4K, offset: 0, file_size: LEN, flags: PF_X };
    let read = |byte: u8| {
        let hold = Hold::read(&Repeated(byte), None, &[load], &mut [0; 100]);
        hold.unwrap_or_else(|err| panic!("text: self-test failed: {err}"))
    };
    let hold = read(1);
    let spaces = [make(), make()];
    for space in spaces {
        assert!(hold.map(space), "text: self-test failed: it is not mapped");
        assert!(!hold.map(space), "text: self-test failed: it is mapped twice");
    }
    let pages = spaces.map(|space| selftest_text(space, 1, LEN));
    assert!(pages[0] == pages[1], "text: self-test failed: two spaces have a text each");

    let child = make();
    let forked = aspace_fork_pages(spaces[0], child, 0);
    assert!(forked == Forked::All, "text: self-test failed: {forked:?}");
    assert!(hold.map(child), "text: self-test failed: a fork took the text");
    for space in [child, spaces[0]] {
        aspace_free(space);
    }
    let other = read(2);
    assert!(selftest_text(spaces[1], 1, LEN) == pages[1], "text: self-test failed: it moved");
    drop(other);

    let mut perms = Perms::of(Kind::Text);
    let at = BASE + 4 * PAGE_SIZE_4K;
    let is_own = aspace_map(spaces[1], at, PAGE_SIZE_4K, perms);
    perms.write = true;
    let page = [pages[1][0].addr()];
    let is_writable = port::arch::aspace_share(spaces[1], at, &page, perms, false);
    assert!(!is_own && !is_writable, "text: self-test failed: a page to write and execute");
    aspace_free(spaces[1]);

    let space = make();
    let data = Perms::of(Kind::Data);
    let is_taken = aspace_map(space, BASE + PAGE_SIZE_4K, PAGE_SIZE_4K, data);
    assert!(is_taken && !hold.map(space), "text: self-test failed: it is mapped over a page");
    let is_free = aspace_map(space, BASE, PAGE_SIZE_4K, data);
    assert!(is_free, "text: self-test failed: a part of it stays mapped");
    aspace_free(space);
    drop(hold);

    let left = pagealloc::usage_bytes().0;
    assert!(left == used, "text: self-test failed: {left:#x} bytes used, not {used:#x}");
    port::println!("text: self-test ok");
}

/// A file without an end that holds one byte, over and over.
struct Repeated(u8);

impl port::proc::Image for Repeated {
    fn read_at(&self, _offset: u64, buf: &mut [u8]) -> port::Result<usize> {
        buf.fill(self.0);
        Ok(buf.len())
    }
}

/// Check that `space` maps two pages of text with `len` bytes of `byte` and then zeroes, which
/// user mode can execute and nobody can write, and return the pages.
fn selftest_text(space: AddrSpace, byte: u8, len: usize) -> [PhysAddr; 2] {
    let base = port::segment::UZERO;
    let status = port::arch::splhi();
    port::arch::aspace_switch(space);
    let pages = [0, 1].map(|page| {
        let va = base + page * PAGE_SIZE_4K;
        let leaf = user_leaf_entry(va).expect("text: self-test failed: a page is gone");
        let mapped = vm::Entry::ro_user_data().with_uxn(false).with_page_or_table(true);
        let is_text = leaf.with_phys_addr(PhysAddr::new(0)) == mapped.with_shared(true);
        assert!(is_text, "text: self-test failed: page {page} is mapped as {leaf:?}");
        leaf.phys_addr()
    });
    // SAFETY: both pages are mapped readable in the space, which stays loaded while interrupts
    // are masked, and nobody writes them.
    let bytes = unsafe { core::slice::from_raw_parts(base as *const u8, 2 * PAGE_SIZE_4K) };
    let is_right = bytes.iter().enumerate().all(|(at, &b)| b == if at < len { byte } else { 0 });
    port::arch::splx(status);
    assert!(is_right, "text: self-test failed: wrong bytes");
    pages
}

/// Write `byte` in a page of the self-test, the one numbered `page`, as the process of
/// `space` would, and return the page that has it then and the byte that was there.
fn selftest_write(space: AddrSpace, page: usize, byte: u8) -> (PhysAddr, u8) {
    let va = port::segment::UZERO + page * PAGE_SIZE_4K;
    let status = port::arch::splhi();
    port::arch::aspace_switch(space);
    let owned = port::arch::own_page(va);
    assert!(owned == Owned::Yes, "fork: self-test failed: page {page} is {owned:?}");
    let leaf = user_leaf_entry(va).expect("fork: self-test failed: a page is gone");
    // SAFETY: the page is mapped writable in the space, which stays loaded while interrupts
    // are masked, and nothing refers to it.
    let old = unsafe { (va as *mut u8).replace(byte) };
    port::arch::splx(status);
    (leaf.phys_addr(), old)
}

/// What [`next_user_leaf`] finds.
enum Leaf {
    /// A page, by its address and the slot of its leaf entry.
    Page(usize, &'static mut vm::Entry),
    /// No page below this address, where the search goes on.
    NotYet(usize),
    /// No page.
    None,
}

/// Find the first page at or above `va`, the address of a page, that the user table
/// loaded in TTBR0 maps and the space owns, which shared memory is not, and which is not text,
/// looking at no more than `left` entries, which this counts down.  Fails for an entry that no user
/// space this machine built holds.
fn next_user_leaf(mut va: usize, left: &mut usize) -> Result<Leaf, ()> {
    let mut level = vm::Level::Level0;
    while va < port::segment::USTKTOP {
        if *left == 0 {
            return Ok(Leaf::NotYet(va));
        }
        *left -= 1;
        // SAFETY: the caller has loaded the space's root table into TTBR0, and
        // every entry above `level` on the walk to `va` is a table, so this
        // recursive address translates to the table at `level`.
        let table = unsafe { &mut *(user_table_va(va, level) as *mut vm::Table) };
        let slot = &mut table.entries[vm::va_index(va, level)];
        let entry = *slot;
        let is_left_out = level.next().is_none() && (entry.shared() || !entry.uxn());
        match level.next() {
            _ if !entry.valid() || is_left_out => {
                va = (va | ((1 << level_shift(level)) - 1)) + 1;
                if vm::va_index(va, level) == 0 {
                    level = vm::Level::Level0;
                }
            }
            Some(next) if entry.is_table(level) => level = next,
            None if entry.page_or_table() => return Ok(Leaf::Page(va, slot)),
            _ => return Err(()),
        }
    }
    Ok(Leaf::None)
}

/// A new page with the bytes of the one the user table loaded in TTBR0 maps at `va`, or `None`
/// when there is none to be had.
fn copy_page(va: usize) -> Option<PhysAddr> {
    let pa = pagealloc::allocate_physpage().ok()?;
    vm::with_tmp_page(pa, |page| {
        // SAFETY: the page at `va` is mapped readable in the loaded space, and is
        // not null, since no page is mapped below UZERO, and the temporary mapping
        // maps the new page for the length of the call.
        unsafe {
            core::ptr::copy_nonoverlapping(va as *const u8, page, PAGE_SIZE_4K);
        }
    });
    Some(pa)
}

/// Whether the page of `entry` is memory, and not that of a device, which a read might change.
fn is_cached(entry: vm::Entry) -> bool {
    matches!(entry.mair_index(), vm::Mair::Normal)
}

/// The level-3 entry for the user address `va` in the table loaded in TTBR0,
/// or `None` when an entry on the way is missing or is not a table, or the
/// leaf is missing or is not a page.
fn user_leaf_entry(va: usize) -> Option<vm::Entry> {
    let mut level = vm::Level::Level0;
    loop {
        // SAFETY: the caller has loaded the space's root table into TTBR0, so
        // this recursive address translates to the table at `level` on the
        // walk to `va`, through the root's own recursive entry.
        let table = unsafe { &mut *(user_table_va(va, level) as *mut vm::Table) };
        let index = vm::va_index(va, level);
        let entry = table.entries[index];
        let Some(next) = level.next() else {
            return if entry.valid() && entry.page_or_table() { Some(entry) } else { None };
        };
        if !entry.valid() || !entry.is_table(level) {
            return None;
        }
        level = next;
    }
}

/// Free the space with every page and table it owns, but for the pages that other spaces
/// have too: walk the user half, giving up each leaf page and each intermediate table page — clearing and
/// invalidating each entry as it goes — then the root table itself.  Panics when
/// `aspace` names no space, as [`arch_aspace_switch`] does, rather than free nothing in
/// silence.
///
/// This goes in stretches of [`FREE_PAGES`] pages with interrupts masked, and what the
/// caller found is restored in between.  The entries of the freed pages are cleared, so
/// the next stretch passes over them.  At the end of each the root is unloaded, and another
/// process may run then and load its own.
///
/// A table page is freed after that.  Until the flush this CPU may still walk through it to a
/// recursive address, which clearing its entry does not invalidate, and another CPU that had
/// the page could write what such a walk takes for entries.  The one flush serves all the
/// tables of a stretch.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_free(aspace: usize) {
    let Some(root_pa) = slot_of(aspace).and_then(|idx| AS_ROOTS.with(|roots| roots[idx].take()))
    else {
        panic!("aspace: free of unknown address space {aspace}");
    };

    let mut is_empty = false;
    while !is_empty {
        let status = port::arch::splhi();
        load_root(root_pa);
        let mut stretch = Stretch::new();
        is_empty = free_user_subtree(0, vm::Level::Level0, &vm::VmTraitImpl {}, &mut stretch);
        unload_root();
        for &table in &stretch.tables[..stretch.table_count] {
            pagealloc::free_physpage(table).ok();
        }
        if is_empty {
            pagealloc::free_physpage(root_pa).ok();
        }
        port::arch::splx(status);
    }
}

/// Switch to `aspace`, as [`change_root`] says, so user addresses translate through it from
/// here on.  Panics when `aspace` names
/// no space, rather than leave the previous one loaded.  Interrupts are
/// masked across the load and the record of it: a switch to a kernel process
/// between the two would find no user root recorded and skip its flush.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_switch(aspace: usize) {
    let Some(root_pa) = slot_of(aspace).and_then(|idx| AS_ROOTS.with(|roots| roots[idx])) else {
        panic!("aspace: switch to unknown address space {aspace}");
    };
    let status = port::arch::splhi();
    load_root(root_pa);
    port::arch::splx(status);
}

/// Switch the machine to the kernel's address-space state: disable the TTBR0
/// walks, so a user address faults wherever it is read or written, whatever
/// TTBR0 holds.  A kernel process has no address space of its own: kernel
/// addresses translate through the one shared kernel table.  Disabling the
/// walks rather than leaving the last process's table loaded means a kernel
/// process that touches a low user address faults at the access, instead of
/// silently reading or writing the previous process's user pages.
/// Disabling the walks alone would leave the translations the walks had
/// cached in the TLB, so this flushes the TLB too when a user root was
/// loaded, after the walks are disabled, in the order the architecture
/// requires; when no user root was loaded there is nothing stale to flush,
/// so a kernel-to-kernel switch pays no flush.  Interrupts must be masked.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_kernel() {
    unload_root();
}

/// What one stretch of [`arch_aspace_free`] may still do, and what it has left to free.
struct Stretch {
    /// How many more pages it may take from the space.
    left: usize,
    /// The table pages that no entry leads to any more.
    tables: [PhysAddr; FREE_PAGES],
    table_count: usize,
}

impl Stretch {
    fn new() -> Stretch {
        Stretch { left: FREE_PAGES, tables: [PhysAddr::new(0); FREE_PAGES], table_count: 0 }
    }
}

/// Free what the table at `level` on the walk to `va` holds below it, as far as `stretch`
/// goes, and return whether that was all: each leaf entry
/// is cleared and its page given up, which frees it unless other spaces have it, and each
/// table page is cleared from its parent once its own subtree is, and left to the caller to
/// free.  A leaf page can be freed at once: only its own address leads to it, and no CPU has
/// a translation of that when the entry has been cleared.  Shared memory
/// is only unmapped.  The recursive entry at the top index of the root table is
/// skipped: it belongs to the root and points at the root, not at a page this walk
/// owns.
fn free_user_subtree(
    va: usize,
    level: vm::Level,
    vmtrait: &vm::VmTraitImpl,
    stretch: &mut Stretch,
) -> bool {
    // SAFETY: the caller has loaded the space's root table into TTBR0, so
    // this recursive address translates to the table at `level` on the walk
    // to `va`, through the root's own recursive entry.
    let table = unsafe { &mut *(user_table_va(va, level) as *mut vm::Table) };
    for (index, entry_slot) in table.entries.iter_mut().enumerate() {
        if level == vm::Level::Level0 && index == 511 {
            continue;
        }
        let entry = *entry_slot;
        if !entry.valid() {
            continue;
        }
        let child_va = va | (index << level_shift(level));
        let below = level.next().filter(|_| entry.is_table(level));
        if let Some(next) = below
            && !free_user_subtree(child_va, next, vmtrait, stretch)
        {
            return false;
        }
        if stretch.left == 0 {
            return false;
        }
        stretch.left -= 1;
        vmtrait.clear_entry(entry_slot, child_va);
        if below.is_some() {
            stretch.tables[stretch.table_count] = entry.phys_addr();
            stretch.table_count += 1;
        } else if !entry.shared() {
            pagealloc::free_physpage(entry.phys_addr()).ok();
        }
    }
    true
}

/// The shift that places a level-`level` index in a virtual address.
const fn level_shift(level: vm::Level) -> u32 {
    match level {
        vm::Level::Level0 => 39,
        vm::Level::Level1 => 30,
        vm::Level::Level2 => 21,
        vm::Level::Level3 => 12,
    }
}

/// The recursive virtual address of the table at `level` on the walk to
/// `va`, for the user table loaded in TTBR0.  Only valid while that table is
/// the one loaded: the address walks through the root's own recursive entry.
fn user_table_va(va: usize, level: vm::Level) -> usize {
    vm::recursive_table_addr(vm::RootPageTableType::User, va, level)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::trap::set_test_cpu_id;
    use std::{cell::RefCell, format, string::String};

    /// Writes down what is done to the walks and the TLB.
    struct Recorder(RefCell<String>);

    impl Walks for Recorder {
        fn enable(&self, root: PhysAddr) {
            self.0.borrow_mut().push_str(&format!("walk {:x}.", root.addr()));
        }

        fn disable(&self) {
            self.0.borrow_mut().push_str("off.");
        }

        fn flush(&self) {
            self.0.borrow_mut().push_str("flush.");
        }
    }

    /// What the CPU `cpu` does to have `root` loaded.
    fn change_on(roots: &Roots, cpu: usize, root: u64) -> String {
        let status = port::arch::splhi();
        set_test_cpu_id(cpu);
        let walks = Recorder(RefCell::new(String::new()));
        change_root(&walks, roots, root);
        port::arch::splx(status);
        walks.0.into_inner()
    }

    /// A root that gives way is no longer walked, and then flushed, before the next one is
    /// walked.  Nothing else costs a flush.
    #[test]
    fn a_root_that_gives_way_is_flushed() {
        let roots = no_roots();
        assert_eq!(change_on(&roots, 0, NO_USER_ROOT), "");
        assert_eq!(change_on(&roots, 0, 0x1000), "walk 1000.");
        assert_eq!(change_on(&roots, 0, 0x1000), "");
        assert_eq!(change_on(&roots, 0, 0x2000), "off.flush.walk 2000.");
        assert_eq!(change_on(&roots, 0, NO_USER_ROOT), "off.flush.");
        assert_eq!(change_on(&roots, 0, NO_USER_ROOT), "");
        assert_eq!(change_on(&roots, 0, 0x2000), "walk 2000.");
        assert_eq!(change_on(&roots, 0, NO_USER_ROOT), "off.flush.");
    }

    /// Each CPU knows of the root that it has loaded itself, whatever the others load or
    /// unload meanwhile.
    #[test]
    fn each_cpu_has_its_own_root() {
        let roots = no_roots();
        for cpu in 1..MAX_CPUS {
            assert_eq!(
                change_on(&roots, cpu, 0x1000),
                "walk 1000.",
                "cpu {cpu} has another's root"
            );
        }
        assert_eq!(change_on(&roots, 1, NO_USER_ROOT), "off.flush.");
        for cpu in 2..MAX_CPUS {
            assert_eq!(change_on(&roots, cpu, 0x1000), "", "cpu {cpu} lost its root");
            assert_eq!(change_on(&roots, cpu, NO_USER_ROOT), "off.flush.");
        }
    }
}
