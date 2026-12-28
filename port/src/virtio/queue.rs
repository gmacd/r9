//! The split virtqueue (VIRTIO 2.7), the only queue of a device that has one, and the
//! memory a driver shares with its device.
//!
//! The three parts of the queue are at the start of the [`Shared`] block, for
//! [`SIZE_MAX`] entries whatever the size in use: the descriptor table at 0, the
//! available ring at [`AVAILABLE`] and the used ring at [`USED`].  They end before
//! [`QUEUE_LEN`].
//!
//! The device runs at the same time, on another CPU as it were, so the order of the
//! accesses counts:
//!
//! - the descriptors, the buffers and the ring's entry, then the available index
//!   (2.7.13.3.1);
//! - that index, then the look at whether the device wants to be notified (2.7.13.4.1);
//! - the used index, then the used ring's entry and the buffers (2.7.8.2 has the device
//!   write them in the other order).

use core::ptr;

use super::{
    QUEUE_DESC, QUEUE_DEVICE, QUEUE_DRIVER, QUEUE_NOTIFY, QUEUE_NUM, QUEUE_NUM_MAX, QUEUE_READY,
    QUEUE_SEL, Registers,
};
use crate::mem::{PhysAddr, VirtRange};

/// The most entries a queue here has.
pub(super) const SIZE_MAX: usize = 32;

/// The bytes of a descriptor (2.7.5) and of an entry of the used ring (2.7.8).
const DESCRIPTOR_LEN: usize = 16;
const USED_ENTRY_LEN: usize = 8;

/// Where the two rings are in the block.
const AVAILABLE: usize = SIZE_MAX * DESCRIPTOR_LEN;
const USED: usize = 2 * AVAILABLE;

/// The bytes of the block that the queue takes.
pub(super) const QUEUE_LEN: usize = 4 * AVAILABLE;
const _: () = assert!(USED + RING + USED_ENTRY_LEN * SIZE_MAX + 2 <= QUEUE_LEN);

/// Where a ring's index and entries are in it, after its flags.
const INDEX: usize = 2;
const RING: usize = 4;

/// The flags of a descriptor (2.7.5): another follows, and the device writes the buffer.
const NEXT: u16 = 1;
const WRITE: u16 = 2;

/// The flag in the used ring of a device that needs no notification (2.7.10).
const NO_NOTIFY: u16 = 1;

/// Memory that the kernel shares with one device: mapped for good, contiguous, and
/// coherent with the device.
pub struct Shared {
    range: VirtRange,
    physical: PhysAddr,
}

/// A number the memory holds, little-endian.
pub(super) trait Number: Copy {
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

    /// Where the device finds the byte at `offset`.
    pub(super) fn address(&self, offset: usize) -> u64 {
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
    pub(super) fn read<T: Number>(&self, offset: usize) -> T {
        let at = ptr::with_exposed_provenance::<T>(self.at(offset, size_of::<T>()));
        // SAFETY: the bytes are in the block, which `new` says is mapped, and any bytes are
        // a number.  The device may write them meanwhile, so the access is volatile.
        // `read_volatile` checks the alignment in a debug build.
        unsafe { ptr::read_volatile(at) }.swap()
    }

    /// Write a number.  The caller orders the access.
    pub(super) fn write<T: Number>(&self, offset: usize, value: T) {
        let at = ptr::with_exposed_provenance_mut::<T>(self.at(offset, size_of::<T>()));
        // SAFETY: as for `read`.
        unsafe { ptr::write_volatile(at, value.swap()) };
    }

    /// Fill `bytes` from `offset`, where nothing writes now.
    pub(super) fn copy_out(&self, offset: usize, bytes: &mut [u8]) {
        let from = ptr::with_exposed_provenance::<u8>(self.at(offset, bytes.len()));
        // SAFETY: the bytes are in the block, which nothing outside this type has a
        // reference to, so the two do not overlap.
        unsafe { ptr::copy_nonoverlapping(from, bytes.as_mut_ptr(), bytes.len()) };
    }

    /// Put `bytes` at `offset`, which nothing else uses now.
    pub(super) fn copy_in(&self, offset: usize, bytes: &[u8]) {
        let to = ptr::with_exposed_provenance_mut::<u8>(self.at(offset, bytes.len()));
        // SAFETY: as for `copy_out`.
        unsafe { ptr::copy_nonoverlapping(bytes.as_ptr(), to, bytes.len()) };
    }

    /// Zero the whole block.
    fn clear(&self) {
        let at = ptr::with_exposed_provenance_mut::<u8>(self.at(0, self.range.size()));
        // SAFETY: as for `copy_out`.
        unsafe { ptr::write_bytes(at, 0, self.range.size()) };
    }
}

/// One buffer of a request: `len` bytes at `offset` in the shared memory, which the
/// device writes or reads.
pub(super) struct Buffer {
    pub offset: usize,
    pub len: usize,
    pub is_written: bool,
}

/// A chain that the device has used: its first descriptor, and how many bytes the device
/// wrote to its buffers.
#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) struct Used {
    pub head: u32,
    pub len: u32,
}

/// How far the driver is in the two rings.  The indexes run through every `u16` and wrap.
pub(super) struct Queue {
    pub(super) size: u16,
    pub(super) available: u16,
    pub(super) used: u16,
}

impl Queue {
    /// Set up queue 0 of the device (4.2.3.2), with [`SIZE_MAX`] entries or as many as the
    /// device takes, and at least `least`.  `allocate` makes the memory, once nothing else
    /// can fail.
    pub(super) fn set_up(
        regs: &impl Registers,
        least: usize,
        allocate: impl FnOnce() -> crate::Result<Shared>,
    ) -> crate::Result<(Queue, Shared)> {
        regs.write32(QUEUE_SEL, 0);
        if regs.read32(QUEUE_READY) != 0 {
            return Err("the device's queue is in use");
        }
        let most = (regs.read32(QUEUE_NUM_MAX) as usize).min(SIZE_MAX);
        let size = most.checked_ilog2().map_or(0, |log| 1 << log);
        if size < least {
            return Err("the device's queue is too short");
        }
        let memory = allocate()?;
        memory.clear();
        regs.write32(QUEUE_NUM, size as u32);
        for (register, offset) in [(QUEUE_DESC, 0), (QUEUE_DRIVER, AVAILABLE), (QUEUE_DEVICE, USED)]
        {
            let address = memory.address(offset);
            regs.write32(register, address as u32);
            regs.write32(register + 4, (address >> 32) as u32);
        }
        regs.barrier();
        regs.write32(QUEUE_READY, 1);
        Ok((Queue { size: size as u16, available: 0, used: 0 }, memory))
    }

    /// Offer the device the chain that starts at the descriptor `head`.
    pub(super) fn offer(&mut self, regs: &impl Registers, memory: &Shared, head: u16) {
        let entry = usize::from(self.available % self.size);
        memory.write(AVAILABLE + RING + size_of::<u16>() * entry, head);
        regs.barrier();
        self.available = self.available.wrapping_add(1);
        memory.write(AVAILABLE + INDEX, self.available);
    }

    /// The next chain that the device has used, if there is one.  Fails when the device's
    /// index is ahead by more than the ring holds.
    pub(super) fn take_used(
        &mut self,
        regs: &impl Registers,
        memory: &Shared,
    ) -> crate::Result<Option<Used>> {
        let ahead = memory.read::<u16>(USED + INDEX).wrapping_sub(self.used);
        if ahead == 0 {
            return Ok(None);
        }
        if ahead > self.size {
            return Err("the device's used index is out of range");
        }
        regs.barrier();
        let entry = USED + RING + USED_ENTRY_LEN * usize::from(self.used % self.size);
        self.used = self.used.wrapping_add(1);
        Ok(Some(Used { head: memory.read(entry), len: memory.read(entry + 4) }))
    }
}

/// Write the chain of `buffers` in the descriptors from `head` on, which the device does not
/// have.  Those it writes come last (2.7.4.2).
pub(super) fn describe(memory: &Shared, head: u16, buffers: &[Buffer]) {
    debug_assert!(buffers.is_sorted_by_key(|buffer| buffer.is_written));
    for (n, buffer) in (head..).zip(buffers) {
        let at = DESCRIPTOR_LEN * usize::from(n);
        let is_last = usize::from(n - head) + 1 == buffers.len();
        let write = if buffer.is_written { WRITE } else { 0 };
        let (next, more) = if is_last { (0, 0) } else { (n + 1, NEXT) };
        memory.write(at, memory.address(buffer.offset));
        memory.write(at + 8, buffer.len as u32);
        memory.write(at + 12, write | more);
        memory.write(at + 14, next);
    }
}

/// Tell the device of the chains offered, unless it needs no telling (4.2.3.3).
pub(super) fn notify(regs: &impl Registers, memory: &Shared) {
    regs.barrier();
    if memory.read::<u16>(USED) & NO_NOTIFY == 0 {
        regs.write32(QUEUE_NOTIFY, 0);
    }
}
