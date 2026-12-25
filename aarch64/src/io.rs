use core::ptr::{read_volatile, write_volatile};
use port::mem::VirtRange;

#[allow(dead_code)]
pub enum GpioPull {
    Off = 0,
    Down,
    Up,
}

/// Delay for count cycles
#[allow(dead_code)]
pub fn delay(count: u32) {
    for _ in 0..count {
        core::hint::spin_loop();
    }
}

/// A handle to one mapped device register region.  Only device mapping can
/// create one.
#[derive(Clone, Copy)]
pub struct Mmio {
    range: VirtRange,
}

impl Mmio {
    /// # Safety
    ///
    /// `range` must be a region of device memory mapped for register access.
    /// Offsets passed to `read32` and `write32` must be 4-byte aligned.
    pub unsafe fn new(range: VirtRange) -> Self {
        Self { range }
    }

    /// Read the 32-bit value at `offset`.
    /// Panics unless the whole access is inside the region.
    pub fn read32(&self, offset: usize) -> u32 {
        let addr = self.access_addr(offset);
        unsafe { read_volatile(addr as *const u32) }
    }

    /// Write `val` at `offset`.
    /// Panics unless the whole access is inside the region.
    pub fn write32(&self, offset: usize, val: u32) {
        let addr = self.access_addr(offset);
        unsafe { write_volatile(addr as *mut u32, val) }
    }

    fn access_addr(&self, offset: usize) -> usize {
        assert!(
            offset.checked_add(4).is_some_and(|end| end <= self.range.size()),
            "offset outside bounds"
        );
        assert!(offset.is_multiple_of(4), "offset not 4-byte aligned");
        self.range.start + offset
    }
}
