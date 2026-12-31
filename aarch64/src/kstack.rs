//! Kernel stacks: 16 KiB of stack in a 32 KiB slot aligned to 32 KiB.  The
//! lower 16 KiB of the slot, the guard, is never mapped, so an overflow
//! faults at once; the upper 16 KiB is the stack, so bit 14 of any address
//! in a stack is 1 and 0 in the guard below it, which the exception entry
//! code in `trap` tests to detect an overflow.

use core::arch::naked_asm;

use crate::{pagealloc, param::KSTACK_VA, vm};
use port::{
    Result,
    lock::IrqLock,
    mem::{PAGE_SIZE_4K, PhysAddr, PhysRange, VirtRange},
};

/// A slot is 32 KiB: the 16 KiB guard below, then the 16 KiB stack.
pub const SLOT_SIZE: usize = 32 * 1024;

/// The stack half of a slot, and so the size of a stack.
const STACK_SIZE: usize = 16 * 1024;

/// The number of 4 KiB pages a stack is mapped with.
const PAGES: usize = STACK_SIZE / PAGE_SIZE_4K;

/// The number of slots the free list tracks.  The virtual region is much
/// larger, so the number of slots can grow without moving the region.
const NUM_SLOTS: usize = port::proc::NPROC;

/// The virtual address of slot `idx` of the region, 32 KiB-aligned.
const fn slot_va(idx: usize) -> usize {
    KSTACK_VA + idx * SLOT_SIZE
}

/// The virtual address of the bottom of the stack half of slot `idx`.
const fn stack_va(idx: usize) -> usize {
    slot_va(idx) + STACK_SIZE
}

/// The sentinel for no slot: the end of the free list, and the mark of the
/// exhausted region.
const NO_SLOT: usize = usize::MAX;

/// The slot allocator state: `next` is the index of the next slot never
/// handed out, and the free list is a chain of indices led by `free_head`,
/// with the slot after `i` in the list at `free_next[i]`, ending at
/// `NO_SLOT`.
struct Slots {
    next: usize,
    free_head: usize,
    free_next: [usize; NUM_SLOTS],
}

/// The slots behind an interrupt-masking lock, so taking and returning a
/// slot is safe from an interrupt handler and correct for more than one CPU.
static SLOTS: IrqLock<Slots> = IrqLock::new(
    "kstack_slots",
    Slots { next: 0, free_head: NO_SLOT, free_next: [NO_SLOT; NUM_SLOTS] },
);

/// Reserve the next slot, reusing one from the free list when there is one,
/// and return its index.
fn reserve_slot() -> Result<usize> {
    SLOTS.with(|slots| {
        if slots.free_head != NO_SLOT {
            let idx = slots.free_head;
            slots.free_head = slots.free_next[idx];
            return Ok(idx);
        }
        if slots.next >= NUM_SLOTS {
            return Err("kstack: out of slots");
        }
        let idx = slots.next;
        slots.next += 1;
        Ok(idx)
    })
}

/// Return the slot at `idx` to the free list for reuse.
fn release_slot(idx: usize) {
    debug_assert!(idx < NUM_SLOTS);
    SLOTS.with(|slots| {
        slots.free_next[idx] = slots.free_head;
        slots.free_head = idx;
    });
}

/// An allocated kernel stack: the upper 16 KiB of one 32 KiB slot, mapped
/// read-write and non-executable with 4 KiB pages.  The guard below it is
/// left unmapped.
#[derive(Clone, Copy)]
pub struct KStack {
    idx: usize,
    pages: [PhysAddr; PAGES],
}

impl KStack {
    /// The initial stack pointer: the top of the stack.
    pub fn top(&self) -> usize {
        slot_va(self.idx) + SLOT_SIZE
    }

    /// Unmap the stack's pages and free them, and return the slot to the free
    /// list.  Nothing may run on the stack once `free` is called.
    pub fn free(&mut self) {
        vm::with_kernel_pagetable(|table| {
            table
                .unmap_range(
                    &vm::VmTraitImpl {},
                    VirtRange::with_len(stack_va(self.idx), STACK_SIZE),
                    vm::PageSize::Page4K,
                    vm::RootPageTableType::Kernel,
                    |_| {},
                )
                .ok()
        });
        for &pa in &self.pages {
            pagealloc::free_physpage(pa).ok();
        }
        release_slot(self.idx);
    }
}

/// The pages of a stack, each from `allocate`, or `None` when one is not to be had, and
/// then those before it go back through `free`.
fn stack_pages(
    mut allocate: impl FnMut() -> Option<PhysAddr>,
    free: impl FnMut(PhysAddr),
) -> Option<[PhysAddr; PAGES]> {
    let mut pages = [PhysAddr::new(0); PAGES];
    for i in 0..PAGES {
        match allocate() {
            Some(pa) => pages[i] = pa,
            None => {
                pages[..i].iter().copied().for_each(free);
                return None;
            }
        }
    }
    Some(pages)
}

/// The slots whose stacks one table maps.
const SLOTS_OF_A_TABLE: usize = vm::PageSize::Page2M.size() / SLOT_SIZE;

/// Make the page tables of all slots, which stay for good, so that no later stack needs one and what
/// is allocated for a process is all given back with it.
pub fn make_tables() {
    let page = pagealloc::allocate_physpage().expect("kstack: no page for a table");
    let is_made = vm::with_kernel_pagetable(|table| {
        (0..NUM_SLOTS).step_by(SLOTS_OF_A_TABLE).all(|idx| {
            let map = table.map_phys_range(
                &mut vm::PhysPageAllocator {},
                &vm::VmTraitImpl {},
                PhysRange::with_pa_len(page, PAGE_SIZE_4K),
                vm::VaMapping::Addr(stack_va(idx)),
                vm::Entry::rw_kernel_data(),
                vm::PageSize::Page4K,
                vm::RootPageTableType::Kernel,
            );
            let unmap = table.unmap_range(
                &vm::VmTraitImpl {},
                VirtRange::with_len(stack_va(idx), PAGE_SIZE_4K),
                vm::PageSize::Page4K,
                vm::RootPageTableType::Kernel,
                |_| {},
            );
            map.is_ok() && unmap.is_ok()
        })
    });
    assert!(is_made, "kstack: no table");
    pagealloc::free_physpage(page).expect("kstack: the page is free");
}

/// Allocate a kernel stack: reserve the next slot of the region, allocate
/// four physical pages, and map them 4 KiB read-write and non-executable
/// over the stack half of the slot, with the kernel page table.  The stack
/// lives until [`KStack::free`] returns its slot and pages.
pub fn alloc() -> Result<KStack> {
    let idx = reserve_slot()?;

    let allocate = || pagealloc::allocate_physpage().ok();
    let free = |pa| drop(pagealloc::free_physpage(pa));
    let Some(pages) = stack_pages(allocate, free) else {
        release_slot(idx);
        return Err("kstack: out of memory");
    };

    let mapped = vm::with_kernel_pagetable(|table| {
        for (i, &pa) in pages.iter().enumerate() {
            let va = stack_va(idx) + i * PAGE_SIZE_4K;
            let mapped = table.map_phys_range(
                &mut vm::PhysPageAllocator {},
                &vm::VmTraitImpl {},
                PhysRange::with_pa_len(pa, PAGE_SIZE_4K),
                vm::VaMapping::Addr(va),
                vm::Entry::rw_kernel_data(),
                vm::PageSize::Page4K,
                vm::RootPageTableType::Kernel,
            );
            if mapped.is_err() {
                table
                    .unmap_range(
                        &vm::VmTraitImpl {},
                        VirtRange::with_len(stack_va(idx), STACK_SIZE),
                        vm::PageSize::Page4K,
                        vm::RootPageTableType::Kernel,
                        |_| {},
                    )
                    .ok();
                return false;
            }
        }
        true
    });

    if !mapped {
        for pa in pages {
            pagealloc::free_physpage(pa).ok();
        }
        release_slot(idx);
        return Err("kstack: failed to map");
    }

    Ok(KStack { idx, pages })
}

/// The stacks allocated by [`alloc_slot`], by slot number, so
/// [`free_slot`] can unmap and free their pages.  The boot stack of
/// [`alloc`] is not here: it is never freed and never handed to the
/// scheduler.
static STACKS: IrqLock<[Option<KStack>; NUM_SLOTS]> =
    IrqLock::new("kstack_stacks", [None; NUM_SLOTS]);

/// Allocate a kernel stack and register it under its slot number, and
/// return the number, the handle [`port::proc`] carries.
pub fn alloc_slot() -> Result<usize> {
    let stack = alloc()?;
    let idx = stack.idx;
    STACKS.with(|stacks| stacks[idx] = Some(stack));
    Ok(idx)
}

/// Unmap and free the stack allocated for slot `idx` by [`alloc_slot`]
/// and free its slot for reuse.  Nothing may run on the stack once this
/// returns.  Panics when the slot was not allocated.
pub fn free_slot(idx: usize) {
    let mut stack =
        STACKS.with(|stacks| stacks[idx].take()).expect("kstack: slot was not allocated");
    stack.free();
}

/// The initial stack pointer of slot `idx`, which [`alloc_slot`] must have
/// allocated.
pub fn slot_top(idx: usize) -> usize {
    debug_assert!(idx < NUM_SLOTS);
    slot_va(idx) + SLOT_SIZE
}

/// The top of the slot that contains `sp`: slots tile the region in 32 KiB
/// tiles, so the top of the slot holding `sp` is the tile boundary above
/// it.  `sp` must be an address in a slot's stack half — bit 14 set —
/// which is what the exception entry test guarantees of any SP a trap can
/// be taken on.
pub fn slot_top_at(sp: usize) -> usize {
    debug_assert!(sp >= KSTACK_VA, "sp {sp:#x} is below the kernel stack region");
    (sp & !(SLOT_SIZE - 1)) + SLOT_SIZE
}

/// Whether `address` is in the stack half of a slot, be it one of the region, that of the stack the
/// boot starts on, or one for a panic.  The page need not be mapped.
#[cfg(not(test))]
pub fn is_in_stack(address: usize) -> bool {
    unsafe extern "C" {
        static boot_stack: [u8; SLOT_SIZE];
    }
    let boot = (&raw const boot_stack).addr();
    let slots =
        [slot_va(0)..slot_va(NUM_SLOTS), boot..boot + SLOT_SIZE, crate::trap::emergency_stacks()];
    address & STACK_SIZE != 0 && slots.iter().any(|slots| slots.contains(&address))
}

/// Set SP to `stack_top` and call `f`, which never returns, with `arg` in
/// x0.  The old stack is left behind and `stack_top` belongs to `f` for as
/// long as it runs.  The arguments arrive in the ABI registers: x0
/// `stack_top`, x1 `arg` and x2 `f`.
///
/// # Safety
/// `stack_top` must be the top of a mapped, writable stack at least as large
/// as `f` uses, and `f` must not return.
#[unsafe(naked)]
pub unsafe extern "C" fn enter(stack_top: usize, _arg: usize, _f: extern "C" fn(usize) -> !) -> ! {
    naked_asm!("mov sp, x0", "mov x0, x1", "br x2",);
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Bit 14 of an address in a stack is set, and clear in the guard below
    /// it.
    const STACK_BIT: usize = 1 << 14;

    /// A stack that finds only some of its pages gives back each of those once.
    #[test]
    fn a_stack_without_memory_keeps_no_page() {
        for left in 0..=PAGES {
            let mut free: std::vec::Vec<u64> = (1..=left as u64).collect();
            let all = free.clone();
            let free = core::cell::RefCell::new(&mut free);
            let allocate = || free.borrow_mut().pop().map(PhysAddr::new);
            let pages = stack_pages(allocate, |pa| free.borrow_mut().push(pa.addr()));
            assert_eq!(pages.is_some(), left == PAGES);
            if pages.is_none() {
                free.borrow_mut().sort();
                assert_eq!(**free.borrow(), all);
            }
        }
    }

    /// Slots tile the region, each 32 KiB-aligned, with the stack in the
    /// upper half and the guard in the lower half.
    #[test]
    fn slots_tile_the_region() {
        assert_eq!(slot_va(0), KSTACK_VA);
        assert_eq!(slot_va(1), KSTACK_VA + SLOT_SIZE);
        for idx in 0..NUM_SLOTS {
            let slot = slot_va(idx);
            assert!(slot.is_multiple_of(SLOT_SIZE));
            assert_eq!(stack_va(idx), slot + STACK_SIZE);
            assert_eq!(slot + SLOT_SIZE, stack_va(idx) + STACK_SIZE);
        }
        const { assert!(NUM_SLOTS * SLOT_SIZE <= 0x2000_0000) };
    }

    /// Bit 14 is set at every address of the stack half of a slot and clear
    /// at every address of the guard below it, which is what the exception
    /// entry code tests.
    #[test]
    fn bit_14_separates_stack_from_guard() {
        for idx in 0..NUM_SLOTS {
            let slot = slot_va(idx);
            for va in (slot..slot + SLOT_SIZE).step_by(PAGE_SIZE_4K) {
                if va < stack_va(idx) {
                    assert_eq!(va & STACK_BIT, 0, "guard address {va:#x}");
                } else {
                    assert_eq!(va & STACK_BIT, STACK_BIT, "stack address {va:#x}");
                }
            }
        }
    }

    /// Every address of a slot's stack half has that slot's top as the tile
    /// boundary above it, which is what the first entry to a program resets
    /// the kernel stack to.
    #[test]
    fn slot_top_at_finds_the_slot_top() {
        for idx in 0..NUM_SLOTS {
            for sp in (stack_va(idx)..slot_va(idx) + SLOT_SIZE).step_by(PAGE_SIZE_4K) {
                assert_eq!(slot_top_at(sp), slot_top(idx));
            }
        }
    }

    /// The region sits above the early console's page and below the device VA
    /// range `vm::reserve_device_va` hands out, which starts at
    /// KZERO + 0x1000_0000_0000.
    #[test]
    fn region_claims_nothing_else() {
        const { assert!(KSTACK_VA > crate::param::EARLY_CONSOLE_VA + PAGE_SIZE_4K) };
        assert!(slot_va(NUM_SLOTS - 1) + SLOT_SIZE <= crate::param::KZERO + 0x1000_0000_0000);
    }
}
