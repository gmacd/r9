#![allow(non_upper_case_globals)]

/// Recursive page table implementation for aarch64.
/// Note that currently there are a lot of assumptions that we're dealing with
/// 4KiB tables here, although it supports various sizes of pages.
use crate::{
    kmem::{from_ptr_to_physaddr_offset_from_kzero, physaddr_as_ptr_mut_offset_from_kzero},
    pagealloc,
    param::KZERO,
    trap::{splhi, splx},
};
use bitstruct::bitstruct;
use core::{arch::asm, fmt, ptr, sync::atomic::Ordering};
use core::{ptr::write_volatile, sync::atomic::AtomicUsize};
use num_enum::{FromPrimitive, IntoPrimitive};
use port::{
    maths::round_up2_usize,
    mem::{PAGE_SIZE_1G, PAGE_SIZE_2M, PAGE_SIZE_4K, PhysAddr, PhysRange, VirtRange},
    pagealloc::PageAllocError,
};

//static mut KERNEL_PAGETABLE: RootPageTable = RootPageTable::empty();
static mut USER_PAGETABLE: RootPageTable = RootPageTable::empty();

/// Kernel virtual address at which a physical page is temporarily mapped so
/// that it can be cleared.  The page tables for this address are created
/// before the MMU is enabled, so mapping a page here never allocates.
const TMP_PAGE_VA: usize = 0xffff_ff00_0000_1000;

pub fn kernel_pagetable() -> &'static mut RootPageTable {
    root_page_table(RootPageTableType::Kernel)
}

pub fn user_pagetable() -> &'static mut RootPageTable {
    unsafe { &mut *ptr::addr_of_mut!(USER_PAGETABLE) }
}

#[allow(dead_code)]
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum PageSize {
    Page4K,
    Page2M,
    Page1G,
}

impl PageSize {
    pub const fn size(&self) -> usize {
        match self {
            PageSize::Page4K => PAGE_SIZE_4K,
            PageSize::Page2M => PAGE_SIZE_2M,
            PageSize::Page1G => PAGE_SIZE_1G,
        }
    }
}

#[repr(C, align(4096))]
pub struct PhysPage4K([u8; PAGE_SIZE_4K]);

impl PhysPage4K {
    pub fn clear(&mut self) {
        self.0.fill(0);
    }
}

#[repr(C, align(4096))]
pub struct VirtPage4K(pub [u8; PAGE_SIZE_4K]);

impl VirtPage4K {}

#[derive(Debug, IntoPrimitive, FromPrimitive)]
#[repr(u8)]
pub enum Mair {
    #[num_enum(default)]
    Normal = 0,
    Device = 1,
}

#[derive(Debug, IntoPrimitive, FromPrimitive)]
#[repr(u8)]
pub enum AccessPermission {
    #[num_enum(default)]
    PrivRw = 0,
    AllRw = 1,
    PrivRo = 2,
    AllRo = 3,
}

#[derive(Debug, IntoPrimitive, FromPrimitive)]
#[repr(u8)]
pub enum Shareable {
    #[num_enum(default)]
    Non = 0, // Non-shareable (single core)
    Unpredictable = 1, // Unpredictable!
    Outer = 2,         // Outer shareable (shared across CPUs, GPU)
    Inner = 3,         // Inner shareable (shared across CPUs)
}

bitstruct! {
    /// AArch64 supports various granule and page sizes.  We assume 48-bit
    /// addresses.  This is documented in the 'Translation table descriptor
    /// formats' section of the Arm Architecture Reference Manual.
    /// The virtual address translation breakdown is documented in the 'Translation
    /// Process' secrtion of the Arm Architecture Reference Manual.
    #[derive(Copy, Clone, Default, PartialEq)]
    #[repr(transparent)]
    pub struct Entry(pub u64) {
        pub valid: bool = 0;
        pub page_or_table: bool = 1;
        pub mair_index: Mair = 2..5;
        pub non_secure: bool = 5;
        pub access_permission: AccessPermission = 6..8;
        pub shareable: Shareable = 8..10;
        pub accessed: bool = 10; // Was accessed by code
        pub addr: u64 = 12..48;
        pub pxn: bool = 53; // Privileged eXecute Never
        pub uxn: bool = 54; // Unprivileged eXecute Never
    }
}

impl Entry {
    pub const fn empty() -> Entry {
        Entry(0)
    }

    pub fn rw_kernel_data() -> Self {
        Entry(0)
            .with_access_permission(AccessPermission::PrivRw)
            .with_shareable(Shareable::Inner)
            .with_accessed(true)
            .with_uxn(true)
            .with_pxn(true)
            .with_mair_index(Mair::Normal)
            .with_valid(true)
    }

    pub fn ro_kernel_data() -> Self {
        Entry(0)
            .with_access_permission(AccessPermission::PrivRo)
            .with_shareable(Shareable::Inner)
            .with_accessed(true)
            .with_uxn(true)
            .with_pxn(true)
            .with_mair_index(Mair::Normal)
            .with_valid(true)
    }

    pub fn ro_kernel_text() -> Self {
        Entry(0)
            .with_access_permission(AccessPermission::PrivRo)
            .with_shareable(Shareable::Inner)
            .with_accessed(true)
            .with_uxn(true)
            .with_pxn(false)
            .with_mair_index(Mair::Normal)
            .with_valid(true)
    }

    pub fn rw_device() -> Self {
        Entry(0)
            .with_access_permission(AccessPermission::PrivRw)
            .with_shareable(Shareable::Inner)
            .with_accessed(true)
            .with_uxn(true)
            .with_pxn(true)
            .with_mair_index(Mair::Device)
            .with_valid(true)
    }

    /// Entry pointing to next level table at pa
    pub fn table(pa: PhysAddr) -> Self {
        Entry::rw_kernel_data().with_phys_addr(pa).with_page_or_table(true)
    }

    pub const fn with_phys_addr(self, pa: PhysAddr) -> Self {
        Entry(self.0).with_addr(pa.addr() >> 12)
    }

    pub fn phys_addr(self) -> PhysAddr {
        PhysAddr::new(self.addr() << 12)
    }

    pub fn is_table(self, level: Level) -> bool {
        self.page_or_table() && level != Level::Level3
    }
}

impl fmt::Debug for Entry {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Entry: {:#x} ", self.addr() << 12)?;
        if self.valid() {
            write!(f, " Valid")?;
        } else {
            write!(f, " Invalid")?;
        }
        if self.page_or_table() {
            write!(f, " Page/Table")?;
        } else {
            write!(f, " Block")?;
        }
        write!(f, " {:?}", self.mair_index())?;
        if self.non_secure() {
            write!(f, " NonSecure")?;
        } else {
            write!(f, " Secure")?;
        }
        write!(f, " {:?} {:?}", self.access_permission(), self.shareable())?;
        if self.accessed() {
            write!(f, " Accessed")?;
        }
        if self.pxn() {
            write!(f, " PXN")?;
        }
        if self.uxn() {
            write!(f, " UXN")?;
        }
        Ok(())
    }
}

/// Levels start at the lowest number (most significant) and increase from
/// there.  Four levels would support (for example) 4kiB granules with 4KiB
/// pages using Level0 - Level3, while three would support 2MiB pages with the
/// same size granules, using only Level0 - Level2.
#[derive(Debug, Clone, Copy, PartialEq)]
pub enum Level {
    Level0,
    Level1,
    Level2,
    Level3,
}

impl Level {
    /// Returns the next level to translate
    pub fn next(&self) -> Option<Level> {
        match self {
            Level::Level0 => Some(Level::Level1),
            Level::Level1 => Some(Level::Level2),
            Level::Level2 => Some(Level::Level3),
            Level::Level3 => None,
        }
    }

    pub fn depth(&self) -> usize {
        match self {
            Level::Level0 => 0,
            Level::Level1 => 1,
            Level::Level2 => 2,
            Level::Level3 => 3,
        }
    }
}

pub fn va_index(va: usize, level: Level) -> usize {
    match level {
        Level::Level0 => (va >> 39) & 0x1ff,
        Level::Level1 => (va >> 30) & 0x1ff,
        Level::Level2 => (va >> 21) & 0x1ff,
        Level::Level3 => (va >> 12) & 0x1ff,
    }
}

/// Return the virtual address for the page table at level `level` for the
/// given virtual address, assuming the use of recursive page tables.
fn recursive_table_addr(pgtype: RootPageTableType, va: usize, level: Level) -> usize {
    let indices_mask = 0x0000_ffff_ffff_f000;
    let indices = va & indices_mask;
    let shift = match level {
        Level::Level0 => 36,
        Level::Level1 => 27,
        Level::Level2 => 18,
        Level::Level3 => 9,
    };
    let recursive_indices = match level {
        Level::Level0 => (511 << 39) | (511 << 30) | (511 << 21) | (511 << 12),
        Level::Level1 => (511 << 39) | (511 << 30) | (511 << 21),
        Level::Level2 => (511 << 39) | (511 << 30),
        Level::Level3 => 511 << 39,
    };
    let msbits = match pgtype {
        RootPageTableType::Kernel => 0xffff_0000_0000_0000,
        RootPageTableType::User => 0x0000_0000_0000_0000,
    };
    msbits | recursive_indices | ((indices >> shift) & indices_mask)
}

#[derive(Debug, PartialEq)]
pub enum PageTableError {
    AllocationFailed(PageAllocError),
    AlreadyMapped(usize, Entry),
    EntryIsNotTable(usize, Entry),
    PhysRangeIsZero,
    PhysRangeIsNotOnPageBoundary(PhysRange, PageSize),
    MappingReservedIndex(usize),
    TableNotActive(RootPageTableType),
}

impl From<PageAllocError> for PageTableError {
    fn from(err: PageAllocError) -> PageTableError {
        PageTableError::AllocationFailed(err)
    }
}

#[repr(C, align(4096))]
pub struct Table {
    pub entries: [Entry; 512],
}

impl Table {
    /// Return a mutable entry from the table based on the virtual address and
    /// the level.  (It uses the level to extract the index from the correct
    /// part of the virtual address).
    pub fn entry_mut(&mut self, level: Level, va: usize) -> Result<&mut Entry, PageTableError> {
        let idx = va_index(va, level);
        Ok(&mut self.entries[idx])
    }

    /// Return the next table in the walk.  If it doesn't exist, create it.
    fn next_mut<A: PageAllocator, B: VmTrait>(
        &mut self,
        page_allocator: &mut A,
        vmtrait_impl: &B,
        pgtype: RootPageTableType,
        level: Level,
        va: usize,
    ) -> Result<&mut Table, PageTableError> {
        // Try to get a valid page table entry.
        let index = va_index(va, level);
        let mut entry = self.entries[index];

        if entry.valid() {
            if !entry.is_table(level) {
                return Err(PageTableError::EntryIsNotTable(va, entry));
            }

            // Return the address of the next table
            let next_level = level.next().unwrap();
            return Ok(unsafe {
                &mut *vmtrait_impl.resolve_entry_mut(entry, pgtype, va, next_level)
            });
        }

        // Create a new page table, clearing it before it becomes visible to
        // table walkers via the entry in the parent table.
        let page_pa = page_allocator.alloc_physpage()?;
        vmtrait_impl.clear_unmapped_page(page_pa);
        entry = Entry::table(page_pa);
        vmtrait_impl.write_entry(&mut self.entries[index], entry);

        let next_level = level.next().unwrap();
        Ok(unsafe { &mut *vmtrait_impl.resolve_entry_mut(entry, pgtype, va, next_level) })
    }
}

impl fmt::Debug for Table {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{:x}", (self as *const Self).addr())
    }
}

pub enum VaMapping {
    Addr(usize),   // Map to exact virtual address
    Offset(usize), // Map to offset of physical address
}

impl VaMapping {
    pub fn map(&self, pa: PhysAddr) -> usize {
        match self {
            Self::Addr(va) => *va,
            Self::Offset(offset) => (pa.addr() as usize).wrapping_add(*offset),
        }
    }
}

pub type RootPageTable = Table;

impl RootPageTable {
    pub const fn empty() -> RootPageTable {
        RootPageTable { entries: [Entry::empty(); 512] }
    }

    /// Ensure there's a mapping from va to entry, creating any intermediate
    /// page tables that don't already exist.
    /// - self must be the active pgtype root, or TableNotActive will be returned.
    /// - If a mapping already exists, return AlreadyMapped error.
    /// - root_page_table should be a direct va - not a recursive va.
    fn map_to<A: PageAllocator, B: VmTrait>(
        &mut self,
        page_allocator: &mut A,
        vmtrait_impl: &B,
        entry: Entry,
        va: usize,
        page_size: PageSize,
        pgtype: RootPageTableType,
    ) -> Result<(), PageTableError> {
        if !vmtrait_impl.is_table_active(self, pgtype) {
            return Err(PageTableError::TableNotActive(pgtype));
        }

        // The last root entry (511) is the recursive entry.  Walking through it would
        // lead back to the root table, so nothing can be mapped there.
        // In the kernel table, entry 510 is used for temp mappings, so that's not for
        // general use.
        let l0idx = va_index(va, Level::Level0);
        if l0idx == 511 || (l0idx == 510 && pgtype == RootPageTableType::Kernel) {
            return Err(PageTableError::MappingReservedIndex(va));
        }

        let dest_entry = match page_size {
            PageSize::Page4K => self
                .next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level0, va)
                .and_then(|t1| t1.next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level1, va))
                .and_then(|t2| t2.next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level2, va))
                .and_then(|t3| t3.entry_mut(Level::Level3, va)),
            PageSize::Page2M => self
                .next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level0, va)
                .and_then(|t1| t1.next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level1, va))
                .and_then(|t2| t2.entry_mut(Level::Level2, va)),
            PageSize::Page1G => self
                .next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level0, va)
                .and_then(|t1| t1.entry_mut(Level::Level1, va)),
        }?;

        if dest_entry.valid() {
            return Err(PageTableError::AlreadyMapped(va, *dest_entry));
        }

        // Entries at level 3 (where the page size is 4K) should have the page flag set.
        // Larger page sizes set this to false.
        let entry = entry.with_page_or_table(page_size == PageSize::Page4K);
        vmtrait_impl.write_entry(dest_entry, entry);

        Ok(())
    }

    /// Create page tables needed to safely map pages temporarily
    pub fn make_temp_mapping_tables<A: PageAllocator, B: VmTrait>(
        &mut self,
        page_allocator: &mut A,
        vmtrait_impl: &B,
    ) -> Result<(), PageTableError> {
        let va = TMP_PAGE_VA;
        let pgtype = RootPageTableType::Kernel;
        self.next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level0, va)
            .and_then(|t1| t1.next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level1, va))
            .and_then(|t2| t2.next_mut(page_allocator, vmtrait_impl, pgtype, Level::Level2, va))
            .map(|_| ())
    }

    /// Map the physical range using the requested page size.
    /// This aligns on page size boundaries, and rounds the requested range so
    /// that both the alignment requirements are met and the requested range are
    /// covered.
    /// TODO Assuming some of these requests are dynamic, but should not fail,
    /// we should fall back to the smaller page sizes if the requested size fails.
    pub fn map_phys_range<A: PageAllocator, B: VmTrait>(
        &mut self,
        page_allocator: &mut A,
        vmtrait_impl: &B,
        range: PhysRange,
        va_mapping: VaMapping,
        entry: Entry,
        page_size: PageSize,
        pgtype: RootPageTableType,
    ) -> Result<VirtRange, PageTableError> {
        if !range.start.is_multiple_of(page_size.size() as u64)
            || !range.end.is_multiple_of(page_size.size() as u64)
        {
            return Err(PageTableError::PhysRangeIsNotOnPageBoundary(range, page_size));
        }

        let mut startva = None;
        let mut endva = 0;
        let mut currva = 0;
        for pa in range.step_by_rounded(page_size.size()) {
            if startva.is_none() {
                currva = va_mapping.map(pa);
                startva = Some(currva);
            } else {
                currva += page_size.size();
            }
            endva = currva + page_size.size();
            self.map_to(
                page_allocator,
                vmtrait_impl,
                entry.with_phys_addr(pa),
                currva,
                page_size,
                pgtype,
            )?;
        }
        let mapped_virtrange = startva.map(|startva| VirtRange::new(startva, endva));
        mapped_virtrange.ok_or(PageTableError::PhysRangeIsZero)
    }
}

// TODO this needs to be a real virtual address allocator...
static next_free_device_va: AtomicUsize = AtomicUsize::new(KZERO + 0x100000000000);

/// Reserve the device virtual-address range of `size` bytes, rounded up to
/// `page_size`, and return a mapping at an address aligned to `page_size`, so
/// that mappings placed at consecutive reservations never overlap.  Panics if
/// the reservation overflows the device VA space.
pub fn reserve_device_va(size: usize, page_size: PageSize) -> VaMapping {
    let reserved = round_up2_usize(size, page_size.size());
    let mut current = next_free_device_va.load(Ordering::Relaxed);
    loop {
        let start = round_up2_usize(current, page_size.size());
        let end = start.checked_add(reserved).expect("device VA space exhausted");
        match next_free_device_va.compare_exchange(
            current,
            end,
            Ordering::Relaxed,
            Ordering::Relaxed,
        ) {
            Ok(_) => return VaMapping::Addr(start),
            Err(observed) => current = observed,
        }
    }
}

/// Reserve the device virtual-address range for `range` and map it there with
/// `page_size` pages.  The reservation covers the whole range, so consecutive
/// device mappings never overlap.
pub fn map_device_range<A: PageAllocator, B: VmTrait>(
    page_table: &mut RootPageTable,
    page_allocator: &mut A,
    vmtrait_impl: &B,
    range: PhysRange,
    page_size: PageSize,
    pgtype: RootPageTableType,
) -> Result<VirtRange, PageTableError> {
    page_table.map_phys_range(
        page_allocator,
        vmtrait_impl,
        range,
        reserve_device_va(range.size(), page_size),
        Entry::rw_device(),
        page_size,
        pgtype,
    )
}

/// Return the root user or kernel level page table
pub fn root_page_table(pgtype: RootPageTableType) -> &'static mut RootPageTable {
    let page_table_pa = match pgtype {
        RootPageTableType::User => ttbr0_el1(),
        RootPageTableType::Kernel => ttbr1_el1(),
    };
    unsafe { &mut *physaddr_as_ptr_mut_offset_from_kzero::<RootPageTable>(page_table_pa) }
}

pub unsafe fn init_user_page_tables() {
    unsafe { init_empty_root_page_table(user_pagetable()) };
}

/// Given an empty, statically allocated page table.  We need to write a
/// recursive entry in the last entry.  To do this, we need to know the physical
/// address, but all we have is the virtual address
unsafe fn init_empty_root_page_table(root_page_table: &mut RootPageTable) {
    unsafe {
        let entry = Entry::table(from_ptr_to_physaddr_offset_from_kzero(root_page_table));
        write_volatile(&mut root_page_table.entries[511], entry);
    }
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum RootPageTableType {
    User,
    Kernel,
}

/// Return the root user-level page table physical address
fn ttbr0_el1() -> PhysAddr {
    let addr: u64;
    unsafe { asm!("mrs {value}, ttbr0_el1", value = out(reg) addr) };
    PhysAddr::new(addr)
}

/// Return the root kernel page table physical address
fn ttbr1_el1() -> PhysAddr {
    let addr: u64;
    unsafe { asm!("mrs {value}, ttbr1_el1", value = out(reg) addr) };
    PhysAddr::new(addr)
}

pub unsafe fn switch(page_table: &RootPageTable, pgtype: RootPageTableType) {
    let pt_phys = from_ptr_to_physaddr_offset_from_kzero(page_table).addr();
    match pgtype {
        RootPageTableType::User => unsafe { switch_ttbr0(pt_phys) },
        RootPageTableType::Kernel => unsafe { switch_ttbr1(pt_phys) },
    }
    invalidate_all_tlb_entries();
}

unsafe fn switch_ttbr0(pt_phys: u64) {
    unsafe {
        asm!(
            "dsb ishst",
            "msr ttbr0_el1, {pt_phys}",
            "isb",
            pt_phys = in(reg) pt_phys,
            options(nostack, preserves_flags)
        )
    };
}

unsafe fn switch_ttbr1(pt_phys: u64) {
    unsafe {
        asm!(
            "dsb ishst",
            "msr ttbr1_el1, {pt_phys}",
            "isb",
            pt_phys = in(reg) pt_phys,
            options(nostack, preserves_flags)
        )
    };
}

pub fn invalidate_all_tlb_entries() {
    unsafe {
        asm!("dsb ishst", "tlbi vmalle1is", "dsb ish", "isb", options(nostack, preserves_flags))
    };
}

pub trait PageAllocator {
    fn alloc_physpage(&mut self) -> Result<PhysAddr, PageAllocError>;
}

#[derive(Clone, Copy)]
pub struct PhysPageAllocator {}

impl PageAllocator for PhysPageAllocator {
    fn alloc_physpage(&mut self) -> Result<PhysAddr, PageAllocError> {
        pagealloc::allocate_physpage()
    }
}

/// I guess we need a better name.  This is to wrap all things that would break if run in a
/// test, or if run before we have the MMU set up.
pub trait VmTrait {
    fn write_entry(&self, dest_entry: &mut Entry, entry: Entry);

    /// Clear a physical page that isn't mapped anywhere yet.
    fn clear_unmapped_page(&self, pa: PhysAddr);

    /// Resolve the next table from an entry.  In the kernel, this uses recursive
    /// page table addressing.  In pre-mmu or test code, it uses the physical address directly
    /// from the entry (which would be a valid virtual address in these environments).
    fn resolve_entry_mut(
        &self,
        entry: Entry,
        pgtype: RootPageTableType,
        va: usize,
        level: Level,
    ) -> *mut Table;

    fn is_table_active(&self, table: &Table, pgtype: RootPageTableType) -> bool;
}

#[derive(Clone, Copy)]
pub struct VmTraitImpl {}

impl VmTrait for VmTraitImpl {
    fn write_entry(&self, dest_entry: &mut Entry, entry: Entry) {
        debug_assert!(!dest_entry.valid());
        unsafe {
            write_volatile(dest_entry, entry);

            // Since the entry was previously invalid, no TLB holds it.
            // To publish it we:
            // - Make the store visible to table walkers
            // - Discard previous faults on this address
            asm!("dsb ishst", "isb", options(nostack, preserves_flags))
        };
    }

    /// Map the page at TMP_PAGE_VA for long enough to clear it.  Interrupts
    /// are masked so that nothing else on this CPU can use TMP_PAGE_VA.
    fn clear_unmapped_page(&self, pa: PhysAddr) {
        let va = TMP_PAGE_VA;
        let table =
            recursive_table_addr(RootPageTableType::Kernel, va, Level::Level3) as *mut Table;
        // At level 3, entry will refer to a page.
        let entry = Entry::rw_kernel_data().with_phys_addr(pa).with_page_or_table(true);

        let status = splhi();
        unsafe {
            let tmp_entry = &mut (*table).entries[va_index(va, Level::Level3)];
            self.write_entry(tmp_entry, entry);
            (*(va as *mut PhysPage4K)).clear();
            write_volatile(tmp_entry, Entry::empty());
            asm!(
                "dsb nshst",
                "tlbi vale1, {page}",
                "dsb nsh",
                "isb",
                page = in(reg) (va >> 12) & 0xfff_ffff_ffff,
                options(nostack, preserves_flags)
            );
        }
        splx(status);
    }

    fn resolve_entry_mut(
        &self,
        _entry: Entry,
        pgtype: RootPageTableType,
        va: usize,
        level: Level,
    ) -> *mut Table {
        recursive_table_addr(pgtype, va, level) as *mut Table
    }

    fn is_table_active(&self, table: &Table, pgtype: RootPageTableType) -> bool {
        let ttbr = match pgtype {
            RootPageTableType::User => ttbr0_el1(),
            RootPageTableType::Kernel => ttbr1_el1(),
        };
        let table_pa = from_ptr_to_physaddr_offset_from_kzero(table);
        table_pa == ttbr
    }
}

/// VmTrait implementation for use in pre-MMU VM and in tests
#[derive(Default)]
pub struct IdentityVmTrait;

impl VmTrait for IdentityVmTrait {
    fn write_entry(&self, dest_entry: &mut Entry, entry: Entry) {
        debug_assert!(!dest_entry.valid());
        *dest_entry = entry;
    }

    fn clear_unmapped_page(&self, pa: PhysAddr) {
        // Address is actually a valid virtual address
        unsafe { (*(pa.addr() as *mut PhysPage4K)).clear() };
    }

    fn resolve_entry_mut(
        &self,
        entry: Entry,
        _pgtype: RootPageTableType,
        _va: usize,
        _level: Level,
    ) -> *mut Table {
        // Address is actually a valid virtual address
        entry.phys_addr().addr() as *mut Table
    }

    fn is_table_active(&self, _: &Table, _: RootPageTableType) -> bool {
        true // Every table is accessible by its physical address
    }
}

#[cfg(test)]
mod tests {
    use crate::vmdebug::va_indices;

    use super::*;

    #[test]
    fn can_break_down_va() {
        assert_eq!(va_indices(0xffff8000049fd000), (256, 0, 36, 509));
    }

    #[test]
    fn test_to_use_for_debugging_vaddrs() {
        // assert_eq!(va_indices(0xffffffffffe00000), (256, 0, 36, 509));
        // assert_eq!(va_indices(0xfffffffffff00000), (256, 0, 36, 509));
        // assert_eq!(va_indices(0xffffffffe0000000), (256, 0, 36, 509));
        // assert_eq!(va_indices(0x1000), (0, 0, 0, 1));
    }

    #[test]
    fn test_recursive_table_addr() {
        assert_eq!(va_indices(0xffff800008000000), (256, 0, 64, 0));
        assert_eq!(
            va_indices(recursive_table_addr(
                RootPageTableType::Kernel,
                0xffff800008000000,
                Level::Level0
            )),
            (511, 511, 511, 511)
        );
        assert_eq!(
            va_indices(recursive_table_addr(
                RootPageTableType::Kernel,
                0xffff800008000000,
                Level::Level1
            )),
            (511, 511, 511, 256)
        );
        assert_eq!(
            va_indices(recursive_table_addr(
                RootPageTableType::Kernel,
                0xffff800008000000,
                Level::Level2
            )),
            (511, 511, 256, 0)
        );
        assert_eq!(
            va_indices(recursive_table_addr(
                RootPageTableType::Kernel,
                0xffff800008000000,
                Level::Level3
            )),
            (511, 256, 0, 64)
        );
        assert_eq!(
            va_indices(recursive_table_addr(
                RootPageTableType::Kernel,
                0xffff800008000000,
                Level::Level3
            )),
            (511, 256, 0, 64)
        );
    }

    // Holds a raw pointer to its pages rather than a reference: any use of a
    // reference to them would invalidate the pointers already handed out.
    struct TestPageAllocator {
        free_pages: *mut PhysPage4K,
        num_pages: usize,
        next_page_idx: usize,
    }

    impl TestPageAllocator {
        fn new(free_pages: &mut [PhysPage4K]) -> Self {
            Self {
                free_pages: free_pages.as_mut_ptr(),
                num_pages: free_pages.len(),
                next_page_idx: 0,
            }
        }
    }

    impl PageAllocator for TestPageAllocator {
        fn alloc_physpage(&mut self) -> Result<PhysAddr, PageAllocError> {
            if self.next_page_idx < self.num_pages {
                let next_page = unsafe { self.free_pages.add(self.next_page_idx) };
                self.next_page_idx += 1;
                Ok(PhysAddr::new(next_page as u64))
            } else {
                Err(PageAllocError::OutOfSpace)
            }
        }
    }

    #[test]
    fn map_phys_range_test() {
        let mut table = RootPageTable::empty();
        let mut free_pages = [const { PhysPage4K([0; PAGE_SIZE_4K]) }; 4];
        let mut test_page_allocator = TestPageAllocator::new(&mut free_pages);
        let test_vmtrait_impl = IdentityVmTrait;

        let mapped_virtrange = table
            .map_phys_range(
                &mut test_page_allocator,
                &test_vmtrait_impl,
                PhysRange::with_end(4096, 8 * 4096),
                VaMapping::Offset(KZERO),
                Entry::rw_kernel_data(),
                PageSize::Page4K,
                RootPageTableType::Kernel,
            )
            .expect("error:init:mapping failed");

        assert_eq!(mapped_virtrange, VirtRange::new(KZERO + 4096, KZERO + 8 * 4096));
    }

    #[test]
    fn map_to_fails_cleanly_when_out_of_pages() {
        let mut table = RootPageTable::empty();
        let mut test_page_allocator = TestPageAllocator::new(&mut []);
        let test_vmtrait_impl = IdentityVmTrait;

        let result = table.map_to(
            &mut test_page_allocator,
            &test_vmtrait_impl,
            Entry::rw_kernel_data(),
            KZERO,
            PageSize::Page4K,
            RootPageTableType::Kernel,
        );

        assert_eq!(result, Err(PageTableError::AllocationFailed(PageAllocError::OutOfSpace)));
        assert!(table.entries.iter().all(|e| *e == Entry::empty()));
    }

    #[test]
    fn map_to_rejects_reserved_indices() {
        let mut table = RootPageTable::empty();
        let mut test_page_allocator = TestPageAllocator::new(&mut []);
        let test_vmtrait_impl = IdentityVmTrait;

        // Map the temp mapping index
        let result = table.map_to(
            &mut test_page_allocator,
            &test_vmtrait_impl,
            Entry::rw_kernel_data(),
            TMP_PAGE_VA,
            PageSize::Page4K,
            RootPageTableType::Kernel,
        );

        assert_eq!(result, Err(PageTableError::MappingReservedIndex(TMP_PAGE_VA)));
        assert!(table.entries.iter().all(|e| *e == Entry::empty()));

        // Map the recursive index
        let result = table.map_to(
            &mut test_page_allocator,
            &test_vmtrait_impl,
            Entry::rw_kernel_data(),
            0xffff_ff80_0000_0000,
            PageSize::Page4K,
            RootPageTableType::Kernel,
        );

        assert_eq!(result, Err(PageTableError::MappingReservedIndex(0xffff_ff80_0000_0000)));
        assert!(table.entries.iter().all(|e| *e == Entry::empty()));
    }

    #[test]
    fn map_to_already_mapped_should_error() {
        let mut table = RootPageTable::empty();
        let mut free_pages = [const { PhysPage4K([0; PAGE_SIZE_4K]) }; 4];
        let mut test_page_allocator = TestPageAllocator::new(&mut free_pages);
        let test_vmtrait_impl = IdentityVmTrait;

        let mapped_virtrange = table
            .map_phys_range(
                &mut test_page_allocator,
                &test_vmtrait_impl,
                PhysRange::with_end(4096, 8 * 4096),
                VaMapping::Offset(KZERO),
                Entry::rw_kernel_data(),
                PageSize::Page4K,
                RootPageTableType::Kernel,
            )
            .expect("error:init:mapping failed");

        assert_eq!(mapped_virtrange, VirtRange::new(KZERO + 4096, KZERO + 8 * 4096));

        let result = table.map_phys_range(
            &mut test_page_allocator,
            &test_vmtrait_impl,
            PhysRange::with_end(4096, 8 * 4096),
            VaMapping::Offset(KZERO),
            Entry::rw_kernel_data(),
            PageSize::Page4K,
            RootPageTableType::Kernel,
        );

        let expected_entry =
            Entry::rw_kernel_data().with_phys_addr(PhysAddr::new(4096)).with_page_or_table(true);
        assert_eq!(
            result,
            Err(PageTableError::AlreadyMapped(mapped_virtrange.start, expected_entry))
        );
    }

    #[test]
    fn device_va_mappings_never_overlap() {
        let mut table = RootPageTable::empty();
        let mut free_pages = [const { PhysPage4K([0; PAGE_SIZE_4K]) }; 16];
        let mut test_page_allocator = TestPageAllocator::new(&mut free_pages);
        let test_vmtrait_impl = IdentityVmTrait;

        let mut map = |range: PhysRange, page_size: PageSize| {
            map_device_range(
                &mut table,
                &mut test_page_allocator,
                &test_vmtrait_impl,
                range,
                page_size,
                RootPageTableType::Kernel,
            )
            .expect("device mapping failed")
        };

        let four_page = map(PhysRange::with_len(0x3f00_0000, 4 * PAGE_SIZE_4K), PageSize::Page4K);
        let two_meg = map(PhysRange::with_len(0x4000_0000, PAGE_SIZE_2M), PageSize::Page2M);
        let one_page = map(PhysRange::with_len(0x3f00_1000, PAGE_SIZE_4K), PageSize::Page4K);

        assert!(four_page.end <= two_meg.start);
        assert!(two_meg.end <= one_page.start);
        assert!(two_meg.start.is_multiple_of(PAGE_SIZE_2M));
    }
}
