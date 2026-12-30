use core::arch::asm;
use core::fmt;

use port::Result;
use port::mem::{PAGE_SIZE_4K, PhysAddr, PhysRange, VirtRange};

use crate::io::Mmio;
use crate::vm::{PhysPageAllocator, VmTraitImpl};
use crate::{pagealloc, vm};

#[cfg(not(test))]
use port::println;

/// Access to one block of device registers.  Drivers take this rather than
/// [`Mmio`] where the tests have one that acts as the hardware does.
///
/// Accesses to one block arrive in program order.  A write may still be on its
/// way when the next instruction runs, so nothing orders it before an access to
/// another block: that takes [`Registers::write32_and_wait`].
///
/// Those of two CPUs arrive in order when a lock, or the switch of a process, orders them: device
/// memory here is never gathered, and then what is ordered before arrives before (Arm ARM DDI
/// 0487 N.a, B2.4.2.1).
pub trait Registers: Sized {
    fn read32(&self, offset: usize) -> u32;
    fn write32(&self, offset: usize, value: u32);

    /// Map other registers, at `range`.
    fn map(&self, range: PhysRange) -> Result<Self>;

    /// Write a register that can be read back, and wait until the write has
    /// arrived.  The read can't overtake the write, or any before it to this
    /// block, and the barrier completes the read before any later access.
    /// Returns what was read.
    fn write32_and_wait(&self, offset: usize, value: u32) -> u32 {
        self.write32(offset, value);
        let value = self.read32(offset);
        complete_accesses();
        value
    }
}

impl Registers for Mmio {
    fn read32(&self, offset: usize) -> u32 {
        Mmio::read32(self, offset)
    }

    fn write32(&self, offset: usize, value: u32) {
        Mmio::write32(self, offset, value)
    }

    fn map(&self, range: PhysRange) -> Result<Self> {
        map_device_register(range, vm::PageSize::Page4K)
    }
}

/// Wait until the memory accesses before this one are complete.  A read is
/// complete when it has its value, but a write to a device may be complete
/// before it arrives.  Miri runs no assembly, so there a fence stands in.
pub fn complete_accesses() {
    // SAFETY: a barrier only orders memory accesses.
    #[cfg(not(miri))]
    unsafe {
        asm!("dsb sy", options(nostack, preserves_flags))
    };
    #[cfg(miri)]
    core::sync::atomic::fence(core::sync::atomic::Ordering::SeqCst);
}

/// Whether an SError waits to be taken, once the accesses before this are complete.
/// A device's bus error is one, and the kernel runs with SErrors masked.
pub fn serror_is_pending() -> bool {
    const ISR_EL1_A: u64 = 1 << 8;
    complete_accesses();
    let status: u64;
    // SAFETY: reading ISR_EL1 has no side effects, and the barrier only orders
    // instructions.
    unsafe { asm!("isb", "mrs {}, isr_el1", out(reg) status, options(nostack, preserves_flags)) };
    status & ISR_EL1_A != 0
}

/// Takes each line that is to be printed.
pub type Print<'a> = dyn FnMut(fmt::Arguments<'_>) + 'a;

/// Prints a line when a bus error is first seen.  It stays pending until something
/// takes it, so a later one can't be told from it.
pub struct BusErrors<'a> {
    is_pending: &'a dyn Fn() -> bool,
    seen: bool,
}

impl<'a> BusErrors<'a> {
    /// `is_pending` is [`serror_is_pending`].
    pub fn new(is_pending: &'a dyn Fn() -> bool) -> Self {
        Self { is_pending, seen: false }
    }

    pub fn check(&mut self, when: fmt::Arguments<'_>, print: &mut Print<'_>) {
        if !self.seen && (self.is_pending)() {
            self.seen = true;
            print(format_args!("a bus error (serror) is pending {when}"));
        }
    }
}

/// Map a device register to device memory.  The returned `Mmio` is based on
/// the requested range, so register offsets are relative to `physrange`, not
/// to the page-rounded mapped range.
/// TODO Maybe make this a macro and wrap the error reporting?
pub fn map_device_register(physrange: PhysRange, page_size: vm::PageSize) -> Result<Mmio> {
    let page_physrange = physrange.round(page_size.size());

    let mut physpage_allocator = PhysPageAllocator {};
    let vmtrait_impl = VmTraitImpl {};

    let result = vm::with_kernel_pagetable(|page_table| {
        vm::map_device_range(
            page_table,
            &mut physpage_allocator,
            &vmtrait_impl,
            page_physrange,
            vm::Entry::rw_device(),
            page_size,
            vm::RootPageTableType::Kernel,
        )
    });

    match result {
        Ok(virtrange) => {
            let offset = virtrange.start - page_physrange.start.addr() as usize;
            Ok(unsafe { Mmio::new(VirtRange::from_physrange(physrange, offset)) })
        }
        Err(err) => {
            println!("error:deviceutil:map_device_register:{page_physrange} {err:?}");
            Err("failed to map device register")
        }
    }
}

/// Write what the caches hold of `range` to memory, and drop it from them.  This
/// works by physical address, however `range` is mapped.
pub fn clean_and_invalidate(range: VirtRange) {
    let cache_type: usize;
    // SAFETY: CTR_EL0 is readable and reading it has no side effects.
    unsafe {
        asm!("mrs {}, ctr_el0", out(reg) cache_type, options(nomem, nostack, preserves_flags))
    };
    let line = 4 << (cache_type >> 16 & 0xf);
    for addr in (range.start & !(line - 1)..range.end).step_by(line) {
        // SAFETY: the operation changes no data that a load can see.
        unsafe { asm!("dc civac, {}", in(reg) addr, options(nostack, preserves_flags)) };
    }
    complete_accesses();
}

/// Map memory that a device reads by itself, such as a framebuffer.  `range`
/// must start at a page.  If it was mapped in another way before,
/// [`clean_and_invalidate`] must come before the first access.
pub fn map_uncached(range: PhysRange) -> Result<VirtRange> {
    if !range.start.is_multiple_of(vm::PageSize::Page4K.size() as u64) {
        return Err("memory to map uncached is not page-aligned");
    }
    let pages = range.round(vm::PageSize::Page4K.size());
    let mapped = vm::with_kernel_pagetable(|page_table| {
        vm::map_device_range(
            page_table,
            &mut PhysPageAllocator {},
            &VmTraitImpl {},
            pages,
            vm::Entry::rw_uncached(),
            vm::PageSize::Page4K,
            vm::RootPageTableType::Kernel,
        )
    });
    mapped.map_err(|err| {
        println!("error:deviceutil:map_uncached:{pages} {err:?}");
        "failed to map uncached memory"
    })
}

/// Allocate `len` bytes of contiguous memory, or somewhat more, for a device that reads
/// and writes memory past the caches.  They start at a multiple of `align`, end below
/// `limit`, and are zeroed.
pub fn alloc_uncached(len: usize, align: usize, limit: PhysAddr) -> Result<(VirtRange, PhysRange)> {
    let pages = pagealloc::allocate_physrange(len, align, limit)
        .map_err(|_| "there is not enough memory in one piece")?;
    let range = map_uncached(pages).inspect_err(|_| free_pages(pages))?;
    clean_and_invalidate(range);
    let start = core::ptr::with_exposed_provenance_mut::<u8>(range.start);
    // SAFETY: the pages were just mapped here for writing, and nothing else uses them.
    unsafe { core::ptr::write_bytes(start, 0, range.size()) };
    complete_accesses();
    Ok((range, pages))
}

/// Unmap and free what [`alloc_uncached`] returned.
///
/// # Safety
/// Neither the kernel nor the device may use the memory any more.
pub unsafe fn free_uncached(range: VirtRange, pages: PhysRange) {
    let unmapped = vm::with_kernel_pagetable(|page_table| {
        page_table.unmap_range(
            &VmTraitImpl {},
            range,
            vm::PageSize::Page4K,
            vm::RootPageTableType::Kernel,
            |_| {},
        )
    });
    match unmapped {
        Ok(()) => free_pages(pages),
        Err(err) => println!("error:deviceutil:free_uncached:{pages} stays allocated: {err:?}"),
    }
}

fn free_pages(pages: PhysRange) {
    for page in pages.step_by_rounded(PAGE_SIZE_4K) {
        if let Err(err) = pagealloc::free_physpage(page) {
            println!("error:deviceutil:free_pages:{pages} {err:?}");
        }
    }
}

/// Allocate `len` bytes of contiguous memory and map them for good, for a device that
/// reads and writes memory through the caches.  They are not zeroed.
pub fn alloc_coherent(len: usize) -> Result<(VirtRange, PhysRange)> {
    const ANYWHERE: PhysAddr = PhysAddr::new(u64::MAX);
    let pages = pagealloc::allocate_physrange(len, PAGE_SIZE_4K, ANYWHERE).map_err(|err| {
        println!("error:deviceutil:alloc_coherent:{err:?}");
        "failed to allocate coherent memory"
    })?;
    let mapped = vm::with_kernel_pagetable(|page_table| {
        vm::map_device_range(
            page_table,
            &mut PhysPageAllocator {},
            &VmTraitImpl {},
            pages,
            vm::Entry::rw_kernel_data(),
            vm::PageSize::Page4K,
            vm::RootPageTableType::Kernel,
        )
    });
    let range = mapped.map_err(|err| {
        println!("error:deviceutil:alloc_coherent:{pages} {err:?}");
        "failed to map coherent memory"
    })?;
    Ok((range, pages))
}

/// Map a buffer to device memory
/// TODO Maybe make this a macro and wrap the error reporting?
pub fn alloc_device_page(page_size: vm::PageSize) -> Result<(VirtRange, PhysRange)> {
    let page_pa = match pagealloc::allocate_physpage() {
        Ok(page_pa) => page_pa,
        Err(err) => {
            println!("error:deviceutil:alloc_device_page:{err:?}");
            return Err("failed to allocate device page");
        }
    };
    let page_physrange = PhysRange::with_pa_len(page_pa, page_size.size());

    let mut physpage_allocator = PhysPageAllocator {};
    let vmtrait_impl = VmTraitImpl {};

    let result = vm::with_kernel_pagetable(|page_table| {
        vm::map_device_range(
            page_table,
            &mut physpage_allocator,
            &vmtrait_impl,
            page_physrange,
            vm::Entry::rw_device(),
            page_size,
            vm::RootPageTableType::Kernel,
        )
    });

    match result {
        Ok(virtrange) => Ok((virtrange, page_physrange)),
        Err(err) => {
            if let Err(free_err) = pagealloc::free_physpage(page_pa) {
                println!("error:deviceutil:alloc_device_page:free {free_err:?}");
            }
            println!("error:deviceutil:alloc_device_page:{page_physrange} {err:?}");
            Err("failed to map device buffer")
        }
    }
}
