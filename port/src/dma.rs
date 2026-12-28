//! What a driver here is given of a device that does DMA: its registers, and the memory
//! that the two share.

use core::ptr;

use crate::mem::{PhysAddr, VirtRange};

/// The registers of one device, which are read and written 32 bits at a time.
pub trait Registers {
    fn read32(&self, offset: usize) -> u32;
    fn write32(&self, offset: usize, value: u32);

    /// Order every access before this, to memory or to a register, before every one
    /// after it, as the device sees them.
    fn barrier(&self);
}

/// Memory that the kernel shares with one device: mapped for good, contiguous, and
/// coherent with the device.
pub struct Shared {
    range: VirtRange,
    physical: PhysAddr,
}

/// A number the memory holds, little-endian.
pub(crate) trait Number: Copy {
    fn swap(self) -> Self;
}

macro_rules! number {
    ($($number:ty),*) => {
        $(impl Number for $number {
            fn swap(self) -> Self {
                self.to_le()
            }
        })*
    };
}
number!(u8, u16, u32, u64);

impl Shared {
    /// The memory at `range`, which is at `physical` for the device.
    ///
    /// # Safety
    /// The whole range must be mapped to read and write, page-aligned, until the last use
    /// of the block, and only the block and the device may use it.
    pub unsafe fn new(range: VirtRange, physical: PhysAddr) -> Shared {
        Shared { range, physical }
    }

    /// The bytes of the block.
    pub(crate) fn size(&self) -> usize {
        self.range.size()
    }

    /// Where the device finds the byte at `offset`.
    pub(crate) fn address(&self, offset: usize) -> u64 {
        self.physical.addr() + offset as u64
    }

    /// The address of the `len` bytes at `offset`, which must be in the block.
    fn at(&self, offset: usize, len: usize) -> usize {
        assert!(
            offset.checked_add(len).is_some_and(|end| end <= self.range.size()),
            "virtio: outside the shared memory"
        );
        self.range.start + offset
    }

    /// Read a number.  The caller orders the access.
    pub(crate) fn read<T: Number>(&self, offset: usize) -> T {
        let at = ptr::with_exposed_provenance::<T>(self.at(offset, size_of::<T>()));
        // SAFETY: the bytes are in the block, which `new` says is mapped, and any bytes are
        // a number.  The device may write them meanwhile, so the access is volatile.
        // `read_volatile` checks the alignment in a debug build.
        unsafe { ptr::read_volatile(at) }.swap()
    }

    /// Write a number.  The caller orders the access.
    pub(crate) fn write<T: Number>(&self, offset: usize, value: T) {
        let at = ptr::with_exposed_provenance_mut::<T>(self.at(offset, size_of::<T>()));
        // SAFETY: as for `read`.
        unsafe { ptr::write_volatile(at, value.swap()) };
    }

    /// Fill `bytes` from `offset`, where nothing writes now.
    pub(crate) fn copy_out(&self, offset: usize, bytes: &mut [u8]) {
        let from = ptr::with_exposed_provenance::<u8>(self.at(offset, bytes.len()));
        // SAFETY: the bytes are in the block, which nothing outside this type has a
        // reference to, so the two do not overlap.
        unsafe { ptr::copy_nonoverlapping(from, bytes.as_mut_ptr(), bytes.len()) };
    }

    /// Put `bytes` at `offset`, which nothing else uses now.
    pub(crate) fn copy_in(&self, offset: usize, bytes: &[u8]) {
        let to = ptr::with_exposed_provenance_mut::<u8>(self.at(offset, bytes.len()));
        // SAFETY: as for `copy_out`.
        unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), to, bytes.len()) };
    }

    /// Zero the whole block.
    pub(crate) fn clear(&self) {
        let at = ptr::with_exposed_provenance_mut::<u8>(self.at(0, self.range.size()));
        // SAFETY: as for `copy_out`.
        unsafe { ptr::write_bytes(at, 0, self.range.size()) };
    }
}
