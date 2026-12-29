#![allow(non_upper_case_globals)]

/// Recursive page table implementation for aarch64.
/// Note that currently there are a lot of assumptions that we're dealing with
/// 4KiB tables here, although it supports various sizes of pages.
use crate::{
    kmem::{from_ptr_to_physaddr_offset_from_kzero, physaddr_as_ptr_mut_offset_from_kzero},
    pagealloc,
    param::KZERO,
};
use bitstruct::bitstruct;
use core::{arch::asm, fmt, sync::atomic::Ordering};
use core::{ptr::write_volatile, sync::atomic::AtomicUsize};
use num_enum::{FromPrimitive, IntoPrimitive};
use port::{
    arch::{cpu_id, islo, splhi, splx},
    mach::MAX_CPUS,
    maths::round_up2_usize,
    mcslock::IrqLock,
    mem::{PAGE_SIZE_1G, PAGE_SIZE_2M, PAGE_SIZE_4K, PhysAddr, PhysRange, VirtRange},
    pagealloc::PageAllocError,
};

/// Serialises operations on the kernel page table.  It masks interrupts
/// while held, so an interrupt handler cannot start a map operation that
/// interleaves with one already running.
static KERNEL_PAGETABLE: IrqLock<()> = IrqLock::new("kernel_pagetable", ());

/// The kernel virtual address at which CPU 0 temporarily maps a physical page, for
/// [`with_tmp_page`].  That of each other CPU is a page above that of the one before.  The
/// page tables for these addresses are created before the MMU is enabled, so mapping a page
/// there never allocates.
///
/// Each CPU invalidates only its own TLB after it.  Another may have the translation from a
/// speculative walk (Arm ARM DDI 0487 N.a, D8.16) and keep it, but no program there uses the
/// address, so it can only read the page by speculation, which reports no fault (D8.17.2) and
/// writes nothing.  Its cache is coherent with every cached use of the page.  A page to use
/// uncached (B2.11) must be allocated before other CPUs run.
const TMP_PAGE_VA: usize = 0xffff_ff00_0000_1000;

/// The temporary page of the CPU `cpu`.
const fn tmp_page_va(cpu: usize) -> usize {
    TMP_PAGE_VA + cpu * PAGE_SIZE_4K
}

const _: () = assert!(TMP_PAGE_VA >> 21 == tmp_page_va(MAX_CPUS - 1) >> 21, "one level 3 table");

/// This CPU's temporary page, and its entry in `table`, the level 3 table for all of them.
/// Interrupts must be masked for as long as either is used.
fn tmp_page_and_slot(table: *mut Table) -> (usize, *mut Entry) {
    debug_assert!(!islo());
    let va = tmp_page_va(cpu_id());
    (va, table.cast::<Entry>().wrapping_add(va_index(va, Level::Level3)))
}

/// Run `f` with the kernel root page table, with the table locked and
/// interrupts masked, so that two map operations cannot interleave.  The
/// kernel root lives inside the kernel image, so it is reached at KZERO plus
/// its physical address.
pub fn with_kernel_pagetable<R>(f: impl FnOnce(&mut RootPageTable) -> R) -> R {
    KERNEL_PAGETABLE.with(|_| {
        let page_table_pa = ttbr1_el1();
        // SAFETY: the lock keeps the table stable for the duration of `f`,
        // and the kernel root is mapped at KZERO plus its physical address.
        let table =
            unsafe { &mut *physaddr_as_ptr_mut_offset_from_kzero::<RootPageTable>(page_table_pa) };
        f(table)
    })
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

#[derive(Debug, IntoPrimitive, FromPrimitive)]
#[repr(u8)]
pub enum Mair {
    #[num_enum(default)]
    Normal = 0,
    Device = 1,
    /// Memory that isn't cached.  The CPU may merge and reorder writes to it.
    Uncached = 2,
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
        /// Not Global: the translation belongs to one address space rather
        /// than being shared by all of them.  Bits [11:10] of a table
        /// descriptor are ignored, so only user leaf entries set it.
        pub ng: bool = 11;
        pub addr: u64 = 12..48;
        pub pxn: bool = 53; // Privileged eXecute Never
        pub uxn: bool = 54; // Unprivileged eXecute Never
        /// The page is shared memory, which the address space doesn't own.  The
        /// hardware ignores bits [58:55].
        pub shared: bool = 55;
        /// The page is to be copied before it is written, since other address spaces
        /// may have it too.  The access permission says read-only then, and the space
        /// owns the page together with those others.
        pub copy_on_write: bool = 56;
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

    /// Memory that a device reads without looking in the caches.
    pub fn rw_uncached() -> Self {
        Self::rw_device().with_mair_index(Mair::Uncached)
    }

    /// A leaf entry for a user page EL0 can read and write: non-global and
    /// marked accessed, since the hardware does not set the access flag, and
    /// executable by neither EL0 nor EL1.
    pub fn rw_user_data() -> Self {
        Entry(0)
            .with_access_permission(AccessPermission::AllRw)
            .with_shareable(Shareable::Inner)
            .with_accessed(true)
            .with_ng(true)
            .with_uxn(true)
            .with_pxn(true)
            .with_mair_index(Mair::Normal)
            .with_valid(true)
    }

    /// A leaf entry for a user page EL0 can read but not write: non-global
    /// and marked accessed, since the hardware does not set the access flag,
    /// and executable by neither EL0 nor EL1; a text segment clears UXN to
    /// make the page executable.
    pub fn ro_user_data() -> Self {
        Entry(0)
            .with_access_permission(AccessPermission::AllRo)
            .with_shareable(Shareable::Inner)
            .with_accessed(true)
            .with_ng(true)
            .with_uxn(true)
            .with_pxn(true)
            .with_mair_index(Mair::Normal)
            .with_valid(true)
    }

    /// This leaf entry of a page that a space owns, as it is in each space that has the
    /// page from now on: nobody writes to it.
    pub fn for_many(self) -> Self {
        match self.access_permission() {
            AccessPermission::AllRw => {
                self.with_access_permission(AccessPermission::AllRo).with_copy_on_write(true)
            }
            _ => self,
        }
    }

    /// This leaf entry, which is copy on write, as it is once the page is the space's alone.
    pub fn for_one(self) -> Self {
        debug_assert!(self.copy_on_write());
        self.with_access_permission(AccessPermission::AllRw).with_copy_on_write(false)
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
/// given virtual address, assuming the use of recursive page tables.  For a
/// user table this is only valid while that table is the one loaded in
/// TTBR0, since the walk goes through its recursive entry.
pub fn recursive_table_addr(pgtype: RootPageTableType, va: usize, level: Level) -> usize {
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
    #[cfg(test)]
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
        // In the kernel table, entry 510 is used for every CPU's temp mapping, so that's not for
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

    /// Create page tables needed to safely map pages temporarily.  Those for the first of
    /// the addresses are for them all.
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
    /// If mapping fails partway through, the pages this call mapped before the
    /// failure are unmapped before the error is returned; the physical pages
    /// are the caller's and are not touched.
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
            if let Err(err) = self.map_to(
                page_allocator,
                vmtrait_impl,
                entry.with_phys_addr(pa),
                currva,
                page_size,
                pgtype,
            ) {
                if let Some(start) = startva
                    && let Err(rollback_err) = self.unmap_range(
                        vmtrait_impl,
                        VirtRange::new(start, currva),
                        page_size,
                        pgtype,
                        |_| {},
                    )
                {
                    return Err(rollback_err);
                }
                return Err(err);
            }
        }
        let mapped_virtrange = startva.map(|startva| VirtRange::new(startva, endva));
        mapped_virtrange.ok_or(PageTableError::PhysRangeIsZero)
    }

    /// Unmap the virtual `range` mapped with `page_size` pages: clear every
    /// leaf entry it covers, and invalidate the TLB entries for the virtual
    /// addresses cleared.  Each physical page uncovered is passed to
    /// `on_page`, which keeps it or frees it as it chooses.  Intermediate
    /// tables are left in place.  Virtual addresses with nothing mapped are
    /// left alone.  `page_size` must match the page size the range was mapped
    /// with.  The whole range is processed even when a walk fails: the first
    /// error is remembered and returned after the loop, and every page
    /// uncovered on the way is still passed to `on_page`.
    pub fn unmap_range<B: VmTrait>(
        &mut self,
        vmtrait_impl: &B,
        range: VirtRange,
        page_size: PageSize,
        pgtype: RootPageTableType,
        mut on_page: impl FnMut(PhysAddr),
    ) -> Result<(), PageTableError> {
        if !vmtrait_impl.is_table_active(self, pgtype) {
            return Err(PageTableError::TableNotActive(pgtype));
        }

        let leaf_level = match page_size {
            PageSize::Page4K => Level::Level3,
            PageSize::Page2M => Level::Level2,
            PageSize::Page1G => Level::Level1,
        };

        let mut va = range.start;
        let mut first_err: Option<PageTableError> = None;
        while va < range.end {
            let l0idx = va_index(va, Level::Level0);
            if l0idx == 511 || (l0idx == 510 && pgtype == RootPageTableType::Kernel) {
                if first_err.is_none() {
                    first_err = Some(PageTableError::MappingReservedIndex(va));
                }
            } else {
                match self.leaf_entry_mut(vmtrait_impl, va, leaf_level, pgtype) {
                    Ok(Some(entry)) => {
                        if entry.valid() {
                            let pa = entry.phys_addr();
                            vmtrait_impl.clear_entry(entry, va);
                            on_page(pa);
                        }
                    }
                    Ok(None) => {}
                    Err(err) => {
                        if first_err.is_none() {
                            first_err = Some(err);
                        }
                    }
                }
            }
            va += page_size.size();
        }
        if let Some(err) = first_err {
            return Err(err);
        }
        Ok(())
    }

    /// Find the leaf entry covering `va` at `leaf_level`, creating nothing.
    /// Returns `Ok(None)` when an entry on the way is invalid, meaning
    /// nothing is mapped below it.
    fn leaf_entry_mut<B: VmTrait>(
        &mut self,
        vmtrait_impl: &B,
        va: usize,
        leaf_level: Level,
        pgtype: RootPageTableType,
    ) -> Result<Option<&mut Entry>, PageTableError> {
        let mut table: *mut Table = self;
        let mut level = Level::Level0;
        loop {
            if level == leaf_level {
                return Ok(Some(unsafe { &mut (*table).entries[va_index(va, level)] }));
            }
            let entry = unsafe { (*table).entries[va_index(va, level)] };
            if !entry.valid() {
                return Ok(None);
            }
            if !entry.is_table(level) {
                return Err(PageTableError::EntryIsNotTable(va, entry));
            }
            let next_level = level.next().unwrap();
            table = vmtrait_impl.resolve_entry_mut(entry, pgtype, va, next_level);
            level = next_level;
        }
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
/// `page_size` pages, each like `entry`.  The reservation covers the whole range, so consecutive
/// device mappings never overlap.
pub fn map_device_range<A: PageAllocator, B: VmTrait>(
    page_table: &mut RootPageTable,
    page_allocator: &mut A,
    vmtrait_impl: &B,
    range: PhysRange,
    entry: Entry,
    page_size: PageSize,
    pgtype: RootPageTableType,
) -> Result<VirtRange, PageTableError> {
    page_table.map_phys_range(
        page_allocator,
        vmtrait_impl,
        range,
        reserve_device_va(range.size(), page_size),
        entry,
        page_size,
        pgtype,
    )
}

#[derive(Debug, Clone, Copy, PartialEq)]
pub enum RootPageTableType {
    User,
    Kernel,
}

/// The address field of a TTBR: the ASID (bits 63:48) and CnP (bit 0) are
/// not part of the base address.
const TTBR_ADDR_MASK: u64 = 0x0000_ffff_ffff_f000;

/// Return the root user-level page table physical address
fn ttbr0_el1() -> PhysAddr {
    let addr: u64;
    unsafe { asm!("mrs {value}, ttbr0_el1", value = out(reg) addr) };
    PhysAddr::new(addr & TTBR_ADDR_MASK)
}

/// Return the root kernel page table physical address
fn ttbr1_el1() -> PhysAddr {
    let addr: u64;
    unsafe { asm!("mrs {value}, ttbr1_el1", value = out(reg) addr) };
    PhysAddr::new(addr & TTBR_ADDR_MASK)
}

/// Load TTBR0 and let it be walked again: boot sets TCR_EL1.EPD0 once the
/// identity map has served the jump to the higher half.  `pa` is that of a user root table.
///
/// The walks must be disabled and the TLB must have no user translation.  The first `isb`
/// keeps the old TTBR0, whose table may be freed by now, from being walked: nothing else
/// orders writes to two registers (Arm ARM DDI 0487 N.a, D24.1.2).
pub fn load_user_root(pa: PhysAddr) {
    // SAFETY: a user root table maps no kernel address.
    unsafe {
        asm!(
            "dsb ishst",
            "msr ttbr0_el1, {pt_phys}",
            "isb",
            "mrs {tcr}, tcr_el1",
            "bic {tcr}, {tcr}, #0x80",
            "msr tcr_el1, {tcr}",
            "isb",
            pt_phys = in(reg) pa.addr(),
            tcr = lateout(reg) _,
            options(nostack, preserves_flags)
        )
    };
}

/// Disable TTBR0 walks: user addresses fault wherever they are read or
/// written, whatever TTBR0 holds.  This is the address-space state a kernel
/// process runs in.
pub fn disable_ttbr0_walks() {
    unsafe {
        asm!(
            "mrs {tcr}, tcr_el1",
            "orr {tcr}, {tcr}, #0x80",
            "msr tcr_el1, {tcr}",
            "isb",
            tcr = lateout(reg) _,
            options(nostack, preserves_flags)
        )
    };
}

/// Initialise a freshly allocated root table page for a user address space:
/// clear it, and write its recursive entry, so that once the table is loaded
/// into TTBR0 the walker can reach the table through itself.  The page is not
/// mapped anywhere else yet, so this reaches it as [`with_tmp_page`] does.
pub fn init_user_root_table(pa: PhysAddr) {
    with_tmp_page(pa, |page| {
        // SAFETY: the page is mapped writable for the length of the call, and nothing else
        // uses it.
        let entries = unsafe {
            page.write_bytes(0, PAGE_SIZE_4K);
            &mut (*page.cast::<Table>()).entries
        };
        VmTraitImpl {}.write_entry(&mut entries[511], Entry::table(pa));
    });
}

/// Map the page at `pa` read-write at this CPU's temporary page for long enough to run
/// `f` on the mapped page, then unmap it again, for a page that nothing else
/// maps, or that no mapping lets the kernel write.  Interrupts are masked, so that the call
/// stays on this CPU and nothing else there can use the address meanwhile.
///
/// If the page is to be a table, whoever called this stores the entry that leads to it next,
/// and the walkers of every CPU must find in it what `f` wrote.  So the first barrier is for
/// them all: a walker sees a write for sure only after a `dsb` of its shareability domain
/// (Arm ARM DDI 0487 N.a, D8.2.6, R_SPVBD).
///
/// The invalidation is complete at the `isb`, before the address can be mapped again.  An
/// invalid entry is never in a TLB, so the new one needs none before it (D8.16 and D8.17.9).
pub fn with_tmp_page<R>(pa: PhysAddr, f: impl FnOnce(*mut u8) -> R) -> R {
    let table = recursive_table_addr(RootPageTableType::Kernel, TMP_PAGE_VA, Level::Level3);
    let entry = Entry::rw_kernel_data().with_phys_addr(pa).with_page_or_table(true);

    let status = splhi();
    let (va, slot) = tmp_page_and_slot(table as *mut Table);
    // SAFETY: the slot is this CPU's in the table that boot made for it, and with interrupts
    // masked nothing else uses it or the address.
    let result = unsafe {
        VmTraitImpl {}.write_entry(&mut *slot, entry);
        let result = f(va as *mut u8);
        write_volatile(slot, Entry::empty());
        asm!(
            "dsb ishst",
            "tlbi vale1, {page}",
            "dsb nsh",
            "isb",
            page = in(reg) (va >> 12) & 0xfff_ffff_ffff,
            options(nostack, preserves_flags)
        );
        result
    };
    splx(status);
    result
}

/// Change the access permission in the valid user leaf entry at `slot` to that of `entry`,
/// which names the same page.  [`invalidate_user_pages`] must follow, and until it has
/// returned any CPU may use either permission.  The entry need not be made invalid in
/// between: the changes that need break-before-make are of the memory type, the Shareability,
/// the Cacheability, the output address or the block size, or to a global entry that may
/// overlap others, and a change of the permission is not among them (Arm ARM DDI 0487 N.a,
/// D8.17.2, R_WHZWS).
pub fn change_permission(slot: &mut Entry, entry: Entry) {
    debug_assert!(slot.valid() && slot.phys_addr() == entry.phys_addr());
    // SAFETY: the slot is a reference, and a store of 64 bits is seen whole by the walkers.
    unsafe { write_volatile(slot, entry) };
}

/// Have no CPU use what it knew of the user `pages`, given by address, before their entries
/// were changed: `dsb ishst`, so that the walkers see the entries, `tlbi vae1is` for each
/// page, `dsb ish`, which waits until every CPU has done with the old translations, and `isb`.
pub fn invalidate_user_pages(pages: impl Iterator<Item = usize>) {
    // SAFETY: barriers and TLB invalidations only make the next accesses walk the tables.
    unsafe {
        asm!("dsb ishst", options(nostack, preserves_flags));
        for va in pages {
            asm!(
                "tlbi vae1is, {va}",
                va = in(reg) (va >> 12) & 0xfff_ffff_ffff,
                options(nostack, preserves_flags)
            );
        }
        asm!("dsb ish", "isb", options(nostack, preserves_flags));
    }
}

/// Have this CPU forget every translation, after the writes of entries before this one.  The
/// others keep theirs, for a CPU that changes only which table it walks itself.  A DSB for
/// this CPU alone completes that (Arm ARM DDI 0487 N.a, B2.6.9).
pub fn invalidate_all_tlb_entries() {
    // SAFETY: what is forgotten is read from the tables again.
    unsafe {
        asm!("dsb ishst", "tlbi vmalle1", "dsb nsh", "isb", options(nostack, preserves_flags))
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

    /// Make `dest_entry` invalid and invalidate the TLB entries that could
    /// hold a translation for `va`, in the order the architecture requires:
    /// store the entry, `dsb ishst`, `tlbi vae1is` for `va`, `dsb ish`,
    /// `isb`.
    fn clear_entry(&self, dest_entry: &mut Entry, va: usize);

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

    fn clear_entry(&self, dest_entry: &mut Entry, va: usize) {
        debug_assert!(dest_entry.valid());
        unsafe {
            write_volatile(dest_entry, Entry::empty());
            asm!(
                "dsb ishst",
                "tlbi vae1is, {va}",
                "dsb ish",
                "isb",
                va = in(reg) (va >> 12) & 0xfff_ffff_ffff,
                options(nostack, preserves_flags)
            );
        }
    }

    fn clear_unmapped_page(&self, pa: PhysAddr) {
        // SAFETY: the page is mapped writable for the length of the call.
        with_tmp_page(pa, |page| unsafe { page.write_bytes(0, PAGE_SIZE_4K) });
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

    fn clear_entry(&self, dest_entry: &mut Entry, _va: usize) {
        debug_assert!(dest_entry.valid());
        *dest_entry = Entry::empty();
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

    /// A page that can be written is read-only and copy on write in a space that shares it,
    /// a page that can't is the same, and nothing else in the entry changes either way.
    #[test]
    fn a_shared_page_is_not_written() {
        let pa = PhysAddr::new(0x1234_5000);
        let data = Entry::rw_user_data().with_phys_addr(pa).with_page_or_table(true);
        let many = data.for_many();
        assert!(matches!(many.access_permission(), AccessPermission::AllRo));
        assert!(many.copy_on_write() && !many.shared());
        assert_eq!(many.0 ^ data.0, 1 << 56 | 1 << 7);
        assert_eq!(many.for_many(), many);
        assert_eq!(many.for_one(), data);

        let text = Entry::ro_user_data().with_uxn(false).with_phys_addr(pa);
        assert_eq!(text.for_many(), text);
        assert!(!text.copy_on_write());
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

    /// The temporary page of no CPU can be mapped or unmapped as other addresses are, and boot
    /// makes the tables that lead to all of them.
    #[test]
    fn the_temporary_pages_are_reserved_and_have_their_tables() {
        let mut table = RootPageTable::empty();
        let mut free_pages = [const { PhysPage4K([0; PAGE_SIZE_4K]) }; 3];
        let mut pages = TestPageAllocator::new(&mut free_pages);
        table.make_temp_mapping_tables(&mut pages, &IdentityVmTrait).expect("three tables");
        for va in (0..MAX_CPUS).map(tmp_page_va) {
            let entry = Entry::rw_kernel_data();
            let kernel = RootPageTableType::Kernel;
            let mapped =
                table.map_to(&mut pages, &IdentityVmTrait, entry, va, PageSize::Page4K, kernel);
            assert_eq!(mapped, Err(PageTableError::MappingReservedIndex(va)));
            let range = VirtRange::with_len(va, PAGE_SIZE_4K);
            let unmapped =
                table.unmap_range(&IdentityVmTrait, range, PageSize::Page4K, kernel, |_| {});
            assert_eq!(unmapped, Err(PageTableError::MappingReservedIndex(va)));
            let leaf = table.leaf_entry_mut(&IdentityVmTrait, va, Level::Level3, kernel);
            assert_eq!(leaf, Ok(Some(&mut Entry::empty())));
        }
    }

    /// Every CPU has a page mapped at its temporary page at once, and each reaches its own.
    #[test]
    fn each_cpu_has_its_own_temporary_page() {
        let status = splhi();
        let mut table = Table { entries: [Entry::empty(); 512] };
        let entry = |cpu| Entry::rw_kernel_data().with_phys_addr(PhysAddr::new((cpu as u64) << 12));
        let on = |cpu, table: &mut Table| {
            crate::trap::set_test_cpu_id(cpu);
            tmp_page_and_slot(table)
        };
        for cpu in 0..MAX_CPUS {
            let (_, slot) = on(cpu, &mut table);
            // SAFETY: the slot is one of the table's entries.
            IdentityVmTrait.write_entry(unsafe { &mut *slot }, entry(cpu));
        }
        for cpu in 0..MAX_CPUS {
            let (va, _) = on(cpu, &mut table);
            assert_eq!(table.entries[va_index(va, Level::Level3)], entry(cpu));
        }
        splx(status);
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
    fn unmap_range_clears_leaf_entries_and_returns_pages() {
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

        let mut unmapped = [PhysAddr::new(0); 7];
        let mut count = 0;
        table
            .unmap_range(
                &test_vmtrait_impl,
                mapped_virtrange,
                PageSize::Page4K,
                RootPageTableType::Kernel,
                |pa| {
                    unmapped[count] = pa;
                    count += 1;
                },
            )
            .expect("unmap failed");

        assert_eq!(count, 7);
        assert_eq!(
            unmapped,
            [
                PhysAddr::new(4096),
                PhysAddr::new(8192),
                PhysAddr::new(12288),
                PhysAddr::new(16384),
                PhysAddr::new(20480),
                PhysAddr::new(24576),
                PhysAddr::new(28672),
            ]
        );

        for i in 0..7 {
            let va = mapped_virtrange.start + i * PAGE_SIZE_4K;
            let entry = table
                .leaf_entry_mut(&test_vmtrait_impl, va, Level::Level3, RootPageTableType::Kernel)
                .expect("walk failed")
                .expect("leaf entry is gone");
            assert!(!entry.valid());
        }

        let remapped = table
            .map_phys_range(
                &mut test_page_allocator,
                &test_vmtrait_impl,
                PhysRange::with_end(4096, 8 * 4096),
                VaMapping::Offset(KZERO),
                Entry::rw_kernel_data(),
                PageSize::Page4K,
                RootPageTableType::Kernel,
            )
            .expect("remapping after unmap failed");
        assert_eq!(remapped, mapped_virtrange);
    }

    #[test]
    fn unmap_range_rejects_reserved_indices() {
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

        let result = table.unmap_range(
            &test_vmtrait_impl,
            VirtRange::with_len(TMP_PAGE_VA, PAGE_SIZE_4K),
            PageSize::Page4K,
            RootPageTableType::Kernel,
            |_| {},
        );
        assert_eq!(result, Err(PageTableError::MappingReservedIndex(TMP_PAGE_VA)));

        let result = table.unmap_range(
            &test_vmtrait_impl,
            VirtRange::with_len(0xffff_ff80_0000_0000, PAGE_SIZE_4K),
            PageSize::Page4K,
            RootPageTableType::Kernel,
            |_| {},
        );
        assert_eq!(result, Err(PageTableError::MappingReservedIndex(0xffff_ff80_0000_0000)));

        let entry = table
            .leaf_entry_mut(
                &test_vmtrait_impl,
                mapped_virtrange.start,
                Level::Level3,
                RootPageTableType::Kernel,
            )
            .expect("walk failed")
            .expect("leaf entry is gone");
        assert!(entry.valid());
    }

    #[test]
    fn map_phys_range_unmaps_what_it_mapped_when_it_fails() {
        let mut table = RootPageTable::empty();
        let test_vmtrait_impl = IdentityVmTrait;

        let mut free_pages = [const { PhysPage4K([0; PAGE_SIZE_4K]) }; 4];
        let mut test_page_allocator = TestPageAllocator::new(&mut free_pages);

        let range = PhysRange::with_len(0, 3 * PAGE_SIZE_2M);
        let result = table.map_phys_range(
            &mut test_page_allocator,
            &test_vmtrait_impl,
            range,
            VaMapping::Offset(KZERO),
            Entry::rw_kernel_data(),
            PageSize::Page4K,
            RootPageTableType::Kernel,
        );
        assert_eq!(result, Err(PageTableError::AllocationFailed(PageAllocError::OutOfSpace)));

        for i in (0..2 * PAGE_SIZE_2M).step_by(PAGE_SIZE_4K) {
            let entry = table
                .leaf_entry_mut(
                    &test_vmtrait_impl,
                    KZERO + i,
                    Level::Level3,
                    RootPageTableType::Kernel,
                )
                .expect("walk failed")
                .expect("leaf entry is gone");
            assert!(!entry.valid());
        }
        assert!(
            table
                .leaf_entry_mut(
                    &test_vmtrait_impl,
                    KZERO + 2 * PAGE_SIZE_2M,
                    Level::Level3,
                    RootPageTableType::Kernel,
                )
                .expect("walk failed")
                .is_none()
        );

        let mut free_pages = [const { PhysPage4K([0; PAGE_SIZE_4K]) }; 16];
        let mut test_page_allocator = TestPageAllocator::new(&mut free_pages);
        let mapped = table
            .map_phys_range(
                &mut test_page_allocator,
                &test_vmtrait_impl,
                range,
                VaMapping::Offset(KZERO),
                Entry::rw_kernel_data(),
                PageSize::Page4K,
                RootPageTableType::Kernel,
            )
            .expect("mapping after cleanup failed");
        assert_eq!(mapped, VirtRange::new(KZERO, KZERO + 3 * PAGE_SIZE_2M));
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
                Entry::rw_device(),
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
