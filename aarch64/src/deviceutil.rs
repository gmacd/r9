use core::arch::asm;

use port::Result;
use port::mem::{PhysRange, VirtRange};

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
/// before it arrives.
pub fn complete_accesses() {
    // SAFETY: a barrier only orders memory accesses.
    unsafe { asm!("dsb sy", options(nostack, preserves_flags)) };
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

/// Map memory that a device reads by itself, such as a framebuffer.  `range`
/// must start at a page, and must not be mapped in another way.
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
