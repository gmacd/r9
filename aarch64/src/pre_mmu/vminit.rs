use core::arch::asm;

use aarch64_cpu::registers::*;
use port::{
    fdt::DeviceTree,
    mem::{PhysAddr, PhysRange},
    pagealloc::PageAllocError,
};

use crate::{
    kmem::{
        boottext_physrange, earlyvm_pages_physrange, rodata_physrange, rwdata_physrange,
        text_physrange,
    },
    param::KZERO,
    pre_mmu::util::{fatal, putstr, putu64h},
    vm::{
        AccessPermission, Entry, IdentityVmTrait, Mair, PageAllocator, PageSize, PageTableError,
        PhysPage4K, RootPageTable, RootPageTableType, Shareable, Table, VaMapping,
        invalidate_all_tlb_entries,
    },
};

#[unsafe(no_mangle)]
pub extern "C" fn init_vm(dtb_pa: u64) {
    // Parse the DTB before we set up memory so we can correctly map it
    let dt = match unsafe { DeviceTree::from_usize(dtb_pa as usize) } {
        Ok(dt) => dt,
        Err(_) => fatal("error:vminit:init_vm: failed to parse device tree\n"),
    };
    let dtb_physrange = PhysRange::with_pa_len(PhysAddr::new(dtb_pa), dt.size());

    putstr("\nvminit:init_vm: calling init_kernel_page_tables\n");

    // TODO leave the first page unmapped to catch null pointer dereferences in unsafe code
    let custom_map = {
        // The DTB range might not end on a page boundary, so round up.
        let dtb_page_size = PageSize::Page4K;
        let dtb_physrange = dtb_physrange.round(dtb_page_size.size());

        let text_physrange = boottext_physrange().span_with(text_physrange());
        let ro_data_physrange = rodata_physrange();
        let data_physrange = rwdata_physrange();

        let mut map = [
            ("DTB", dtb_physrange, Entry::ro_kernel_data(), dtb_page_size),
            ("Kernel Text", text_physrange, Entry::ro_kernel_text(), PageSize::Page2M),
            ("Kernel RO Data", ro_data_physrange, Entry::ro_kernel_data(), PageSize::Page2M),
            ("Kernel Data", data_physrange, Entry::rw_kernel_data(), PageSize::Page2M),
        ];
        map.sort_by_key(|a| a.1.start);
        map
    };

    let mut physpage_allocator = EarlyPageAllocator::new();

    let (root_page_table_pa, root_page_table) =
        if let Ok(page_pa) = physpage_allocator.alloc_physpage() {
            (page_pa, unsafe { &mut *(page_pa.0 as *mut RootPageTable) })
        } else {
            fatal("error:vminit:init_vm: failed to alloc root_kernelpt4\n");
        };
    root_page_table.entries[511] = Entry::table(root_page_table_pa);

    let vmtrait_impl = IdentityVmTrait;

    for (name, range, flags, page_size) in custom_map.iter() {
        putstr(name);
        putstr(" ");
        putu64h(range.start.addr());
        putstr("..");
        putu64h(range.end.addr());
        putstr(" -> ");

        match root_page_table.map_phys_range(
            &mut physpage_allocator,
            &vmtrait_impl,
            *range,
            VaMapping::Offset(KZERO),
            *flags,
            *page_size,
            RootPageTableType::Kernel,
        ) {
            Ok(mapped_virtrange) => {
                putu64h(mapped_virtrange.start as u64);
                putstr("..");
                putu64h(mapped_virtrange.end as u64);
                putstr("\n");
            }
            Err(err) => {
                putstr("error:vminit:init_vm: map_phys_range failed: ");
                putpagetableerror(err);
                fatal("\n");
            }
        };
    }

    if let Err(err) =
        root_page_table.make_temp_mapping_tables(&mut physpage_allocator, &vmtrait_impl)
    {
        putstr("error:vminit:init_vm: make_temp_mapping_tables: ");
        putpagetableerror(err);
        fatal("\n");
    }

    // Early page tables for identity mapping the kernel physical addresses.
    // Once we've jumped to the higher half, this will no longer be used.

    let (physicalpt3_pa, physicalpt3) = if let Ok(page_pa) = physpage_allocator.alloc_physpage() {
        (page_pa, unsafe { &mut *(page_pa.0 as *mut Table) })
    } else {
        fatal("error:vminit:init_vm: failed to alloc physicalpt3\n");
    };
    //.quad	(0*2*GiB)
    // + (PT_BLOCK|PT_AF|PT_AP_KERNEL_RW|PT_ISH|PT_UXN|PT_MAIR_NORMAL)	// [0] (for kernel)
    physicalpt3.entries[0] = Entry::empty()
        .with_phys_addr(PhysAddr::new(0))
        .with_valid(true)
        .with_page_or_table(false)
        .with_accessed(true)
        .with_access_permission(AccessPermission::PrivRw)
        .with_shareable(Shareable::Inner)
        .with_uxn(true)
        .with_mair_index(Mair::Normal);

    let (physicalpt4_pa, physicalpt4) = if let Ok(page_pa) = physpage_allocator.alloc_physpage() {
        (page_pa, unsafe { &mut *(page_pa.0 as *mut RootPageTable) })
    } else {
        fatal("error:vminit:init_vm: failed to alloc physicalpt4\n");
    };
    //.quad	(physicalpt3)
    // + (PT_AF|PT_PAGE)	// [0] (for kernel)
    physicalpt4.entries[0] =
        Entry::empty().with_phys_addr(physicalpt3_pa).with_valid(true).with_page_or_table(true);

    // Set up root tables for lower (ttbr0_el1) and higher (ttbr1_el1)
    // addresses.  kernelpt4 is the root of the page hierarchy for addresses
    // of the form 0xffff800000000000 (KZERO and above), while physicalpt4
    // handles 0x0000000000000000 until KZERO.  Although what we really
    // want is to move to virtual higher half addresses, we need to have
    // ttbr0_el1 identity mapped during the transition until the PC is also
    // in the higher half.  This is because the PC is still in the lower
    // half immediately after the MMU is enabled.  Once we enter rust-land,
    // we can define a new set of tables.

    putstr("vminit:init_vm: switching\n");

    TTBR1_EL1.set(root_page_table_pa.addr());
    TTBR0_EL1.set(physicalpt4_pa.addr());

    TCR_EL1.write(
        TCR_EL1::IPS::Bits_44
            + TCR_EL1::TG1::KiB_4
            + TCR_EL1::SH1::Inner
            + TCR_EL1::ORGN1::WriteBack_ReadAlloc_WriteAlloc_Cacheable
            + TCR_EL1::IRGN1::WriteBack_ReadAlloc_WriteAlloc_Cacheable
            + TCR_EL1::T1SZ.val(16)
            + TCR_EL1::TG0::KiB_4
            + TCR_EL1::SH0::Inner
            + TCR_EL1::ORGN0::WriteBack_ReadAlloc_WriteAlloc_Cacheable
            + TCR_EL1::IRGN0::WriteBack_ReadAlloc_WriteAlloc_Cacheable
            + TCR_EL1::T0SZ.val(16),
    );

    // Preset memory attributes.  This register stores 8 8-bit presets that are
    // referenced by index in the page table entries:
    //  [0] 0xff - Normal
    //  [1] 0x00 - Device (Non-gathering, non-reordering, no early write acknowledgement (most restrictive))
    MAIR_EL1.set(0x00ff);

    unsafe { asm!("isb", options(nostack, preserves_flags)) };
    invalidate_all_tlb_entries();

    putstr("vminit:init_vm: complete\n");
}

/// Print a PageTableError.  println! can't be used before the MMU is on.
fn putpagetableerror(err: PageTableError) {
    match err {
        PageTableError::AllocationFailed(page_alloc_error) => {
            putstr("allocation failed: ");
            putpageallocerror(page_alloc_error);
        }
        PageTableError::AlreadyMapped(va, entry) => {
            putstr("already mapped. va: ");
            putu64h(va as u64);
            putstr(" entry: ");
            putu64h(entry.0);
        }
        PageTableError::EntryIsNotTable(va, entry) => {
            putstr("entry is not a table. va: ");
            putu64h(va as u64);
            putstr(" entry: ");
            putu64h(entry.0);
        }
        PageTableError::PhysRangeIsZero => putstr("range is empty"),
        PageTableError::MappingReservedIndex(va) => {
            putstr("va uses a reserved index: ");
            putu64h(va as u64);
        }
        PageTableError::PhysRangeIsNotOnPageBoundary(phys_range, page_size) => {
            putstr("range not aligned to page size. range: ");
            putu64h(phys_range.start.0);
            putstr("..");
            putu64h(phys_range.end.0);
            putstr(" size: ");
            putu64h(page_size.size() as u64);
        }
        PageTableError::TableNotActive(root_page_table_type) => {
            putstr("table not active. type: ");
            putstr(match root_page_table_type {
                RootPageTableType::User => "user",
                RootPageTableType::Kernel => "kernel",
            });
        }
    }
}

/// Print a PageAllocError.  println! can't be used before the MMU is on.
fn putpageallocerror(err: PageAllocError) {
    match err {
        PageAllocError::OutOfBounds => putstr("out of bounds"),
        PageAllocError::MisalignedAddr => putstr("misaligned address"),
        PageAllocError::OutOfSpace => putstr("out of space"),
        PageAllocError::NotAllocated => putstr("not allocated"),
        PageAllocError::UnableToMap => putstr("unable to map"),
    }
}

struct EarlyPageAllocator {
    pages_pa: *mut PhysPage4K,
    num_pages: usize,
    next_page_idx: usize,
}

impl EarlyPageAllocator {
    fn new() -> Self {
        let earlyvm_pages_physrange = earlyvm_pages_physrange();
        let pages_start = earlyvm_pages_physrange.start.addr();
        let pages_pa = pages_start as *mut PhysPage4K;
        let num_pages = earlyvm_pages_physrange.size() / core::mem::size_of::<PhysPage4K>();

        for i in 0..num_pages {
            unsafe { (*pages_pa.add(i)).clear() };
        }

        Self { pages_pa, num_pages, next_page_idx: 0 }
    }
}

impl PageAllocator for EarlyPageAllocator {
    fn alloc_physpage(&mut self) -> Result<PhysAddr, PageAllocError> {
        if self.next_page_idx < self.num_pages {
            let next_page = unsafe { self.pages_pa.add(self.next_page_idx) };
            self.next_page_idx += 1;
            let pa = PhysAddr::new(next_page as u64);
            Ok(pa)
        } else {
            putstr("error:vminit:alloc_physpage:Out of space");
            Err(PageAllocError::OutOfSpace)
        }
    }
}
