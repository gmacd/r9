use core::arch::asm;

use aarch64_cpu::registers::*;
use port::{
    fdt::DeviceTree,
    mem::{PAGE_SIZE_4K, PhysAddr, PhysRange},
    pagealloc::PageAllocError,
};

use crate::{
    kmem::{
        boottext_physrange, earlyvm_pages_physrange, load_offset, rodata_physrange,
        rwdata_physrange, text_physrange,
    },
    param::{EARLY_CONSOLE_VA, KZERO},
    pre_mmu::util::{EarlyUart, early_uart, fatal, putstr, putu64h},
    vm::{
        Entry, IdentityVmTrait, PageAllocator, PageSize, PageTableError, PhysPage4K, RootPageTable,
        RootPageTableType, VaMapping, invalidate_all_tlb_entries,
    },
};

/// Set up the kernel page tables and the identity map of the boot text.  The
/// kernel image and the device tree are mapped at KZERO plus the physical
/// address minus the load offset, so the image stays at its link-time virtual
/// addresses on every machine.
#[unsafe(no_mangle)]
pub extern "C" fn init_vm(dtb_pa: u64) {
    // Parse the DTB before we set up memory so we can correctly map it
    let dt = match unsafe { DeviceTree::from_usize(dtb_pa as usize) } {
        Ok(dt) => dt,
        Err(_) => fatal("error:vminit:init_vm: failed to parse device tree\n"),
    };
    let dtb_physrange = PhysRange::with_pa_len(PhysAddr::new(dtb_pa), dt.size());

    putstr("\nvminit:init_vm: calling init_kernel_page_tables\n");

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
            VaMapping::Offset(KZERO - load_offset()),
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

    // The early console's registers, as device memory at a fixed kernel
    // virtual address, so the console keeps working once the MMU is on.  The
    // UART's register block may start partway into its page, so map the whole
    // page and let the console add the offset.  It shares the table pages the
    // mappings above already made where it can.
    let (early_uart_kind, uart_base) = early_uart();
    if early_uart_kind != EarlyUart::None {
        let uart_page_pa = PhysAddr::new(uart_base as u64).round_down2(PAGE_SIZE_4K as u64);
        let uart_physrange = PhysRange::with_pa_len(uart_page_pa, PAGE_SIZE_4K);
        match root_page_table.map_phys_range(
            &mut physpage_allocator,
            &vmtrait_impl,
            uart_physrange,
            VaMapping::Addr(EARLY_CONSOLE_VA),
            Entry::rw_device(),
            PageSize::Page4K,
            RootPageTableType::Kernel,
        ) {
            Ok(_) => {}
            Err(err) => {
                putstr("error:vminit:init_vm: early console map failed: ");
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

    // Identity map of the boot text, at its real physical address, read-only
    // and executable: the instructions between enabling the MMU and the jump
    // to the higher half are still fetched through TTBR0.  Once the jump is
    // done, l.S disables TTBR0 walks until the user page table is installed.
    let (identity_root_pa, identity_root) = if let Ok(page_pa) = physpage_allocator.alloc_physpage()
    {
        (page_pa, unsafe { &mut *(page_pa.0 as *mut RootPageTable) })
    } else {
        fatal("error:vminit:init_vm: failed to alloc identity_root\n");
    };

    match identity_root.map_phys_range(
        &mut physpage_allocator,
        &vmtrait_impl,
        boottext_physrange().round(PageSize::Page2M.size()),
        VaMapping::Offset(0),
        Entry::ro_kernel_text(),
        PageSize::Page2M,
        RootPageTableType::User,
    ) {
        Ok(_) => {}
        Err(err) => {
            putstr("error:vminit:init_vm: identity map failed: ");
            putpagetableerror(err);
            fatal("\n");
        }
    };

    // Set up root tables for lower (ttbr0_el1) and higher (ttbr1_el1)
    // addresses.  The kernel table is the root of the page hierarchy for
    // addresses of the form 0xffff800000000000 (KZERO and above), while the
    // identity table handles 0x0000000000000000 until KZERO.  Although what
    // we really want is to move to virtual higher half addresses, we need to
    // have ttbr0_el1 mapping the boot text during the transition until the PC
    // is also in the higher half.  This is because the PC is still in the
    // lower half immediately after the MMU is enabled.

    putstr("vminit:init_vm: switching\n");

    TTBR1_EL1.set(root_page_table_pa.addr());
    TTBR0_EL1.set(identity_root_pa.addr());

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
    //  [2] 0x44 - Normal, uncached
    MAIR_EL1.set(0x4400ff);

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
