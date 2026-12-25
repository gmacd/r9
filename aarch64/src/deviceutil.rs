use port::Result;
use port::mem::{PhysRange, VirtRange};

use crate::io::Mmio;
use crate::vm::{PhysPageAllocator, VmTraitImpl};
use crate::{pagealloc, vm};

#[cfg(not(test))]
use port::println;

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
