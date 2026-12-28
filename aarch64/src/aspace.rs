//! The machine interface for user address spaces: the `arch_aspace_*`
//! functions that [`port::arch`] calls, over one root page table per space
//! allocated from the page allocator.
//!
//! A space is a slot in a fixed array of root tables; the handle the
//! portable code carries is the slot number plus one, so it is never the
//! machine's "no space" value.  The machine owns the root table and every
//! page mapped in the space, but for those that [`arch_aspace_share`] mapped.
//!
//! A user root table is reachable only while it is loaded into TTBR0: the
//! tables below it are walked recursively through its own recursive entry,
//! and a freshly allocated page is mapped nowhere else.  Every function here
//! that touches a space loads its table into TTBR0 first, which also
//! re-enables the TTBR0 walks; after freeing, the walks are disabled again
//! so no freed table stays loaded.  [`arch_aspace_map`], [`arch_aspace_unmap`],
//! [`arch_aspace_copy_in`] and [`arch_aspace_free`] mask interrupts themselves
//! for as long as they hold a user root loaded for walking, and restore the
//! state they found, so no caller is preempted partway through and resumed
//! under another space's table.  [`arch_aspace_switch`] masks them too, so
//! the table loaded and the record of it change together.
//! [`arch_aspace_fill_text`] still takes its masking from the caller.
//!
//! The module also keeps track of which user root table is loaded in TTBR0,
//! or that none is: switching to the kernel's address-space state flushes
//! the TLB only when a user root was loaded, because disabling the TTBR0
//! walks leaves the translations they cached in the TLB, and a kernel
//! process must not inherit the previous process's user pages.

use core::arch::asm;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

use crate::{
    pagealloc,
    vm::{self, VmTrait},
};
use port::{
    mcslock::IrqLock,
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

/// The value [`LOADED_USER_ROOT`] holds when no user root table is loaded:
/// no physical page has this address.
const NO_USER_ROOT: u64 = u64::MAX;

/// The physical address of the user root table loaded in TTBR0, or
/// [`NO_USER_ROOT`] when none is loaded.  Every call that loads a user root
/// records it here, and [`arch_aspace_kernel`] flushes the TLB only when it
/// clears a loaded user root, so a kernel-to-kernel switch pays no flush.
/// One CPU runs the kernel and every call that touches this runs with
/// interrupts masked, so nothing races on it; the atomic keeps the access
/// sound without `unsafe`.
static LOADED_USER_ROOT: AtomicU64 = AtomicU64::new(NO_USER_ROOT);

/// Whether instructions have been written since the instruction caches were last
/// invalidated.  Set and cleared with interrupts masked, as
/// [`LOADED_USER_ROOT`] is.
static TEXT_WRITTEN: AtomicBool = AtomicBool::new(false);

/// Make the `len` bytes at `text`, instructions just written there or zeroed,
/// reach the point of unification, where instruction fetches see them, and note
/// that the instruction caches are out of date.  `text` is the mapping they were
/// written through, not the one they run at.  With [`invalidate_stale_text`]
/// this is the sequence of the Arm ARM (DDI 0487, B2.2.5 and B2.7.4.2): `dc
/// cvau` for each line, `dsb ish`, `ic ialluis`, `dsb ish`, `isb`.  The
/// invalidation is of everything, since one by address through another mapping
/// does not reach a cache indexed by virtual address (D8.18.2).
///
/// # Safety
/// The bytes must be mapped readable, with interrupts masked for as long as
/// they are.
unsafe fn clean_text(text: *const u8, len: usize) {
    let cache_type: usize;
    // SAFETY: CTR_EL0 is readable and reading it has no side effects.
    unsafe {
        asm!("mrs {}, ctr_el0", out(reg) cache_type, options(nomem, nostack, preserves_flags))
    };
    let line = 4 << (cache_type >> 16 & 0xf);
    let start = text as usize;
    for addr in (start & !(line - 1)..start + len).step_by(line) {
        // SAFETY: the line holds bytes the caller says are mapped, and the
        // operation changes no data that a load can see.
        unsafe { asm!("dc cvau, {}", in(reg) addr, options(nostack, preserves_flags)) };
    }
    // SAFETY: a barrier has no other effect.
    unsafe { asm!("dsb ish", options(nostack, preserves_flags)) };
    TEXT_WRITTEN.store(true, Ordering::Relaxed);
}

/// Invalidate the instruction caches if [`clean_text`] has run since the last
/// time.  Every way to user mode in a new space or a new image passes
/// [`arch_aspace_switch`], which calls this, so an exec or a fork pays for one
/// invalidation however many pages it wrote.  Interrupts are masked.
fn invalidate_stale_text() {
    if TEXT_WRITTEN.swap(false, Ordering::Relaxed) {
        // SAFETY: dropping what the instruction caches hold only makes later
        // fetches read memory again.
        unsafe {
            asm!("ic ialluis", "dsb ish", "isb", options(nostack, preserves_flags));
        }
    }
}

/// Record that the user root table at `pa` is loaded in TTBR0.
fn record_loaded_root(pa: PhysAddr) {
    LOADED_USER_ROOT.store(pa.addr(), Ordering::Relaxed);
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
/// read-only, executable by EL0 only when `perms` allows it, and never both
/// writable and executable, so text is not writable and executable
/// together; [`arch_aspace_map`] refuses such permissions before calling.
fn user_entry(perms: port::segment::Perms) -> vm::Entry {
    let mut entry = if perms.write { vm::Entry::rw_user_data() } else { vm::Entry::ro_user_data() };
    if perms.exec {
        entry = entry.with_uxn(false);
    }
    entry
}

/// Map zeroed pages for `[base, base + len)` in the space, with `perms`,
/// refusing permissions that are both writable and executable, and a `base`
/// or `len` that is not a multiple of [`port::mem::PAGE_SIZE_4K`], so the
/// mapped pages lie in the range itself.  The whole range must lie from
/// [`port::segment::UZERO`] up to [`port::segment::USTKTOP`], above which the
/// top root table index owns the addresses.  Returns
/// whether every page was mapped; a page already mapped makes the call fail,
/// leaving the pages mapped before it in place.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_map(
    aspace: usize,
    base: usize,
    len: usize,
    perms: port::segment::Perms,
) -> bool {
    if perms.write && perms.exec {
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

    let status = port::arch::splhi();
    vm::load_user_root(root_pa);
    record_loaded_root(root_pa);
    let vmtrait = vm::VmTraitImpl {};
    let entry = user_entry(perms);
    let mut va = base;
    let mut mapped = true;
    while mapped && va < end {
        let page_pa = match pagealloc::allocate_physpage() {
            Ok(pa) => pa,
            Err(_) => {
                mapped = false;
                break;
            }
        };
        vmtrait.clear_unmapped_page(page_pa);
        if perms.exec {
            // SAFETY: the page is mapped for the length of the call, which
            // masks interrupts.
            vm::with_tmp_page(page_pa, |page| unsafe { clean_text(page, PAGE_SIZE_4K) });
        }
        if !map_user_leaf(va, entry.with_phys_addr(page_pa).with_page_or_table(true), &vmtrait) {
            pagealloc::free_physpage(page_pa).ok();
            mapped = false;
            break;
        }
        va += PAGE_SIZE_4K;
    }
    port::arch::splx(status);
    mapped
}

/// Unmap the pages of `[base, base + len)` from the space: each leaf entry
/// is made invalid and its TLB entry invalidated in the order the
/// architecture requires, and the page is returned to the allocator unless it
/// is shared.
/// Returns `false` when the handle names no space, when `base` or `len` is
/// not a multiple of [`port::mem::PAGE_SIZE_4K`], or when an entry on the
/// walk to a page is missing or is not a table: the pages unmapped before
/// the failure stay unmapped, as [`arch_aspace_map`] leaves the pages mapped
/// before its failure.  Interrupts are masked across the walk, as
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

    let status = port::arch::splhi();
    vm::load_user_root(root_pa);
    record_loaded_root(root_pa);
    let vmtrait = vm::VmTraitImpl {};
    let mut va = base;
    let mut unmapped = true;
    while unmapped && va < end {
        let Some(slot) = user_leaf_entry_slot(va) else {
            unmapped = false;
            break;
        };
        let entry = *slot;
        if !entry.valid() || !entry.page_or_table() {
            unmapped = false;
            break;
        }
        vmtrait.clear_entry(slot, va);
        if !entry.shared() {
            pagealloc::free_physpage(entry.phys_addr()).ok();
        }
        va += PAGE_SIZE_4K;
    }
    port::arch::splx(status);
    unmapped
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

/// Map the `count` pages whose physical addresses are at `pages`, from `base` up in
/// the space, with `perms`, and mark them as shared, so that the space never frees or
/// copies them.  A device's memory is uncached, as the kernel maps it.  Fails, with none of them mapped, as [`arch_aspace_map`] does.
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
    if !is_user || !base.is_multiple_of(PAGE_SIZE_4K) || perms.exec {
        return false;
    }
    // SAFETY: the caller's slice names these pages for the length of the call.
    let pages = unsafe { core::slice::from_raw_parts(pages, count) };
    let mut entry = user_entry(perms).with_shared(true).with_page_or_table(true);
    if is_uncached {
        entry = entry.with_mair_index(vm::Mair::Uncached);
    }

    let status = port::arch::splhi();
    vm::load_user_root(root_pa);
    record_loaded_root(root_pa);
    let vmtrait = vm::VmTraitImpl {};
    let map = |(va, page): (usize, &u64)| {
        map_user_leaf(va, entry.with_phys_addr(PhysAddr::new(*page)), &vmtrait)
    };
    let mapped = (base..).step_by(PAGE_SIZE_4K).zip(pages).take_while(|page| map(*page)).count();
    if mapped < count {
        // SAFETY: the handle names a space, and these pages were just mapped in it.
        unsafe { arch_aspace_unmap(aspace, base, mapped * PAGE_SIZE_4K) };
    }
    port::arch::splx(status);
    mapped == count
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
/// mapped read-only.  The bytes are written through the user mapping, so the
/// space's table is loaded first.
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

    let status = port::arch::splhi();
    vm::load_user_root(root_pa);
    record_loaded_root(root_pa);
    let mut offset = 0;
    let mut copied = true;
    while copied && offset < len {
        let page_va = addr + offset;
        let Some(leaf) = user_leaf_entry(page_va) else {
            copied = false;
            break;
        };
        if !matches!(leaf.access_permission(), vm::AccessPermission::AllRw) {
            copied = false;
            break;
        }
        let within = PAGE_SIZE_4K - (page_va & (PAGE_SIZE_4K - 1));
        let chunk = within.min(len - offset);
        // SAFETY: the leaf found above maps `page_va` read-write in the space
        // loaded in TTBR0, and this call masks interrupts across the copy, so
        // the mapping cannot change while these bytes are written.
        unsafe {
            core::ptr::copy_nonoverlapping(src.add(offset), page_va as *mut u8, chunk);
        }
        offset += chunk;
    }
    port::arch::splx(status);
    copied
}

/// Write `len` bytes from the kernel's `src` at the user address `addr` in
/// the space, for filling a text segment with the instructions a user
/// process will run: a text page is read-only at every privilege level, so
/// the bytes go in through a temporary writable mapping at TMP_PAGE_VA
/// rather than the space's own, and the page's translation is left
/// untouched.  The instruction caches learn of them as [`clean_text`] says.
/// Returns `false` when the handle names no space, when `addr` is not
/// mapped in the space as a page, or when the bytes do not fit in the page
/// from `addr` on.  The space's table is loaded into TTBR0 for the
/// walk and stays loaded, as [`arch_aspace_copy_in`] leaves it.  Interrupts
/// must be masked across the call, as the scheduler and the boot self-test
/// mask them.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_fill_text(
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

    vm::load_user_root(root_pa);
    record_loaded_root(root_pa);
    let Some(leaf) = user_leaf_entry(addr) else {
        return false;
    };
    let offset = addr & (PAGE_SIZE_4K - 1);
    if addr < port::segment::UZERO || len > PAGE_SIZE_4K - offset {
        return false;
    }

    vm::with_tmp_page(leaf.phys_addr(), |page| {
        // SAFETY: the temporary mapping maps the page read-write for the
        // length of the call, and the bytes fit in the page from `addr`'s
        // offset on, so they name memory this function may write.
        unsafe {
            core::ptr::copy_nonoverlapping(src, page.add(offset), len);
            clean_text(page.add(offset), len);
        }
    });

    true
}

/// The most leaf pages an address-space copy records.  The 2 MiB user stack
/// takes 512 of them, so a process whose text, data and `brk` memory come to
/// more than another 2 MiB runs but cannot fork.  The records
/// live in a static, not on the stack: the kernel stack is 16 KiB and a record array of that size would not fit.  One CPU runs the
/// kernel, the copy runs with interrupts masked, and [`arch_aspace_copy`]
/// never nests, so the static is sound.
const COPY_RECORDS_MAX: usize = 1024;

/// One leaf page of an address-space copy being made: the user address,
/// the source's leaf entry, and the new page the source's bytes were
/// copied into.
#[derive(Clone, Copy)]
struct CopyRecord {
    va: usize,
    entry: vm::Entry,
    new_pa: PhysAddr,
}

impl CopyRecord {
    const EMPTY: CopyRecord =
        CopyRecord { va: 0, entry: vm::Entry::empty(), new_pa: PhysAddr::new(0) };
}

/// The pages an address-space copy has recorded, by slot.  The copy walks
/// the source with its root loaded, allocating and copying one page at a
/// time, and records each so the new space can map it once its root is
/// loaded; a copy that fails frees the records it has made.
static COPY_RECORDS: IrqLock<[CopyRecord; COPY_RECORDS_MAX]> =
    IrqLock::new("copy_records", [const { CopyRecord::EMPTY }; COPY_RECORDS_MAX]);

/// Copy the space `aspace` into a new space: the new space holds the same
/// pages mapped with the same permissions and the bytes copied, so a child
/// of [`port::proc::rfork`] runs on the copy.  The copy runs in two passes
/// with the two roots loaded in turn: the first walks the source, giving
/// every leaf page a fresh page with its bytes copied in and recording the
/// three, and the second maps the records into the new space, creating the
/// intermediate tables on the way.  Any failure — no page, no slot, no
/// record left, or an entry that is not what a user space holds — frees
/// every page and table made so far and returns [`port::arch::NO_AS`]; the
/// caller's own space is the one loaded when this returns, as the copy
/// loads the source's root and leaves it.  Interrupts are masked across
/// the copy, so no caller is preempted partway through and resumed under
/// another space's table.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_copy(aspace: usize) -> usize {
    let Some(idx) = slot_of(aspace) else {
        return port::arch::NO_AS;
    };
    let Some(src_root) = AS_ROOTS.with(|roots| roots[idx]) else {
        return port::arch::NO_AS;
    };
    // SAFETY: the machine makes the new space itself, and the handle names a
    // slot it has filled.
    let new_handle = unsafe { arch_aspace_make() };
    if new_handle == port::arch::NO_AS {
        return port::arch::NO_AS;
    }
    COPY_RECORDS.with(|records| copy_space(src_root, new_handle, records))
}

/// Copy the space rooted at `src_root` into the new space `new_handle`,
/// recording each copied page in `records`: with the source's root loaded,
/// walk its user table and give every leaf page a fresh page with its
/// bytes copied in; then with the new space's root loaded, map each
/// recorded page at its address with the source's entry and the new page's
/// physical address.  On success the source's root is loaded again, as the
/// caller resumes under its own space, and `new_handle` comes back; on any
/// failure every page the copy made is freed — the unmapped ones directly,
/// the space's mapped ones and tables with its root — the source's root is
/// loaded again, and [`port::arch::NO_AS`] comes back.  The record that
/// failed to map is among the unmapped ones freed directly, as
/// `mapped_count` counts only the records the space holds.  Interrupts are
/// masked across the copy, as [`arch_aspace_copy`]'s lock holds them.
fn copy_space(
    src_root: PhysAddr,
    new_handle: usize,
    records: &mut [CopyRecord; COPY_RECORDS_MAX],
) -> usize {
    let Some(new_idx) = slot_of(new_handle) else {
        return port::arch::NO_AS;
    };
    let Some(new_root) = AS_ROOTS.with(|roots| roots[new_idx]) else {
        return port::arch::NO_AS;
    };

    vm::load_user_root(src_root);
    record_loaded_root(src_root);
    let mut count = 0;
    let walked = copy_user_subtree(0, vm::Level::Level0, records, &mut count);

    let mut mapped_count = 0;
    let ok = match walked {
        Ok(()) => {
            vm::load_user_root(new_root);
            record_loaded_root(new_root);
            let vmtrait = vm::VmTraitImpl {};
            while mapped_count < count {
                let record = records[mapped_count];
                let leaf = record.entry.with_phys_addr(record.new_pa);
                if !map_user_leaf(record.va, leaf, &vmtrait) {
                    break;
                }
                mapped_count += 1;
            }
            mapped_count == count
        }
        Err(()) => false,
    };

    if ok {
        vm::load_user_root(src_root);
        record_loaded_root(src_root);
        return new_handle;
    }

    for record in &records[mapped_count..count] {
        pagealloc::free_physpage(record.new_pa).ok();
    }
    // SAFETY: the handle names the space this function just made, and the
    // machine owns it.
    unsafe { arch_aspace_free(new_handle) };
    vm::load_user_root(src_root);
    record_loaded_root(src_root);
    port::arch::NO_AS
}

/// Record every leaf page of the user table loaded in TTBR0 at `level` on
/// the walk to `va`: each leaf page gets a fresh page from the page
/// allocator with the leaf's bytes copied in through the temporary mapping,
/// and the address, the source's entry, and the new page are recorded.  The
/// root's own recursive entry is skipped, as [`free_user_subtree`] skips
/// it: it belongs to the root and points at the root, not at a page of the
/// space.  Returns `Err(())` when the page allocator or the records are
/// exhausted, or when an entry on the way is neither a table nor, at the
/// last level, a page, which a user space this machine built never holds.
fn copy_user_subtree(
    va: usize,
    level: vm::Level,
    records: &mut [CopyRecord],
    count: &mut usize,
) -> Result<(), ()> {
    // SAFETY: the caller has loaded the source's root table into TTBR0, so
    // this recursive address translates to the table at `level` on the walk
    // to `va`, through the root's own recursive entry.
    let table = unsafe { &mut *(user_table_va(va, level) as *mut vm::Table) };
    for (index, entry_slot) in table.entries.iter().enumerate() {
        if level == vm::Level::Level0 && index == 511 {
            continue;
        }
        let entry = *entry_slot;
        if !entry.valid() {
            continue;
        }
        let child_va = va | (index << level_shift(level));
        match (level.next(), entry) {
            (Some(next), entry) if entry.is_table(level) => {
                copy_user_subtree(child_va, next, records, count)?;
            }
            (None, entry) if entry.shared() => {}
            (None, entry) if entry.page_or_table() => {
                if *count >= records.len() {
                    return Err(());
                }
                let new_pa = match pagealloc::allocate_physpage() {
                    Ok(pa) => pa,
                    Err(_) => return Err(()),
                };
                vm::with_tmp_page(new_pa, |page| {
                    // SAFETY: the source's root is loaded, so `child_va` is the
                    // leaf page being copied, readable and not null, since no
                    // page is mapped below UZERO, and the temporary mapping
                    // maps the fresh page for the length of the call.
                    unsafe {
                        core::ptr::copy_nonoverlapping(child_va as *const u8, page, PAGE_SIZE_4K);
                        if !entry.uxn() {
                            clean_text(page, PAGE_SIZE_4K);
                        }
                    }
                });
                records[*count] = CopyRecord { va: child_va, entry, new_pa };
                *count += 1;
            }
            (_, _) => return Err(()),
        }
    }
    Ok(())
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

/// Free the space with every page and table it owns: walk the user half,
/// returning each leaf page and each intermediate table page — clearing and
/// invalidating each entry as it goes — then the root table itself, then
/// disable the TTBR0 walks so the freed table is not left loaded, flush the
/// TLB so no translation of the freed pages survives — the walk left the
/// recursive addresses it used and the pages it freed cached in the TLB, and
/// those translations point at tables now freed — and record that no user
/// root is loaded.  Panics when `aspace` names no space, as
/// [`arch_aspace_switch`] does, rather than free nothing in silence.
/// Interrupts are masked across the walk and the flush, so no caller is
/// preempted partway through.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_free(aspace: usize) {
    let Some(root_pa) = slot_of(aspace).and_then(|idx| {
        AS_ROOTS.with(|roots| {
            let root = roots[idx];
            roots[idx] = None;
            root
        })
    }) else {
        panic!("aspace: free of unknown address space {aspace}");
    };

    let status = port::arch::splhi();
    vm::load_user_root(root_pa);
    record_loaded_root(root_pa);
    let vmtrait = vm::VmTraitImpl {};
    free_user_subtree(0, vm::Level::Level0, &vmtrait);
    pagealloc::free_physpage(root_pa).ok();
    vm::disable_ttbr0_walks();
    vm::invalidate_all_tlb_entries();
    LOADED_USER_ROOT.store(NO_USER_ROOT, Ordering::Relaxed);
    port::arch::splx(status);
}

/// Switch to `aspace`: load its root table into TTBR0, let TTBR0 be walked
/// again, and flush the TLB, so user addresses translate through it from here
/// on.  The flush invalidates the whole address space, a superset of the
/// non-global entries the Arm ARM names for a table switch, and it follows the
/// TTBR0 write in the order the Arm ARM requires.  Panics when `aspace` names
/// no space, rather than leave the previous one loaded.  Interrupts are
/// masked across the load and the record of it: a switch to a kernel process
/// between the two would find no user root recorded and skip its flush.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_switch(aspace: usize) {
    let Some(root_pa) = slot_of(aspace).and_then(|idx| AS_ROOTS.with(|roots| roots[idx])) else {
        panic!("aspace: switch to unknown address space {aspace}");
    };
    let status = port::arch::splhi();
    vm::load_user_root(root_pa);
    record_loaded_root(root_pa);
    invalidate_stale_text();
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
/// so a kernel-to-kernel switch pays no flush.
#[unsafe(no_mangle)]
pub unsafe extern "Rust" fn arch_aspace_kernel() {
    vm::disable_ttbr0_walks();
    if LOADED_USER_ROOT.load(Ordering::Relaxed) != NO_USER_ROOT {
        vm::invalidate_all_tlb_entries();
    }
    LOADED_USER_ROOT.store(NO_USER_ROOT, Ordering::Relaxed);
}

/// Free everything the table at `level` on the walk to `va` holds below it:
/// each leaf page is cleared and returned to the allocator, and each table
/// page is cleared from its parent and freed once its own subtree is, so the
/// allocator sees every page and table the space owned.  The recursive entry
/// at the top index of the root table is skipped: it belongs to the root and
/// points at the root, not at a page this walk owns.
fn free_user_subtree(va: usize, level: vm::Level, vmtrait: &vm::VmTraitImpl) {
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
        match level.next() {
            Some(next) if entry.is_table(level) => {
                free_user_subtree(child_va, next, vmtrait);
                vmtrait.clear_entry(entry_slot, child_va);
                pagealloc::free_physpage(entry.phys_addr()).ok();
            }
            _ => {
                let page_pa = entry.phys_addr();
                vmtrait.clear_entry(entry_slot, child_va);
                if !entry.shared() {
                    pagealloc::free_physpage(page_pa).ok();
                }
            }
        }
    }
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
