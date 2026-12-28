//! The GICv2m frame, which turns messages into GIC interrupts: a device writes the
//! ID of a shared interrupt to the frame's one register for that, and the GIC sees
//! an edge.  The frame says which interrupts are its own.
//!
//! The registers are in appendix I of the Arm Base System Architecture, DEN0094B.

use core::sync::atomic::{AtomicUsize, Ordering};

use port::Result;
use port::mem::PhysRange;
use port::pci::MsixEntry;

use crate::deviceutil::Registers;
use crate::gic::FIRST_SPI;

pub const COMPATIBLE: &str = "arm,gic-v2m-frame";

/// The properties by which a tree overrides the interrupts in MSI_TYPER.
pub const OVERRIDES: [&str; 2] = ["arm,msi-base-spi", "arm,msi-num-spis"];

/// The bytes of registers a frame has.
pub const REGISTERS_LEN: usize = 0x1000;

/// The first interrupt's ID in bits 25:16, and the count in 9:0.
const MSI_TYPER: usize = 0x008;

/// Raises the interrupt whose ID is written.
const MSI_SETSPI_NS: usize = 0x040;

/// The end of the IDs a shared interrupt can have.
const END_SPI: usize = 1020;

/// The first interrupt of a frame and their number, given its MSI_TYPER.
fn decode_type(value: u32) -> Result<(usize, usize)> {
    let (first, count) = ((value >> 16 & 0x3ff) as usize, (value & 0x3ff) as usize);
    if count == 0 {
        return Err("the v2m frame has no interrupts");
    }
    if first < FIRST_SPI || first + count > END_SPI {
        return Err("the v2m frame's interrupts aren't shared ones");
    }
    Ok((first, count))
}

/// A frame, whose interrupts are given out one after another and never taken back.
pub struct Frame<R> {
    regs: R,

    /// The address that devices write to.
    address: u64,

    first: usize,
    count: usize,
    given: AtomicUsize,
}

impl<R: Registers> Frame<R> {
    /// The frame at `range`, where `regs` are.  Devices must see it at the same
    /// address as the CPU.
    pub fn new(regs: R, range: PhysRange) -> Result<Self> {
        let (first, count) = decode_type(regs.read32(MSI_TYPER))?;
        let address = range.start.addr() + MSI_SETSPI_NS as u64;
        Ok(Self { regs, address, first, count, given: AtomicUsize::new(0) })
    }

    /// The ID of an interrupt that nothing has yet.
    pub fn take(&self) -> Result<usize> {
        self.given
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |n| (n < self.count).then_some(n + 1))
            .map(|n| self.first + n)
            .map_err(|_| "the v2m frame has no interrupt left")
    }

    /// The message that raises the interrupt `intid`.
    pub fn message(&self, intid: usize) -> MsixEntry {
        MsixEntry { address: self.address, data: intid as u32 }
    }

    /// Do what a device does that sends `message`, an error if it isn't for this
    /// frame.
    pub fn send(&self, message: MsixEntry) -> Result<()> {
        if message.address != self.address {
            return Err("the message is not for the v2m frame");
        }
        self.regs.write32(MSI_SETSPI_NS, message.data);
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;

    struct FakeFrame(u32, RefCell<Vec<(usize, u32)>>);

    impl Registers for FakeFrame {
        fn read32(&self, offset: usize) -> u32 {
            assert_eq!(offset, 0x008);
            self.0
        }

        fn write32(&self, offset: usize, value: u32) {
            self.1.borrow_mut().push((offset, value));
        }

        fn map(&self, _range: PhysRange) -> Result<Self> {
            Err("nothing to map")
        }
    }

    fn frame(typer: u32) -> Result<Frame<FakeFrame>> {
        let range = PhysRange::with_len(0x802_0000, REGISTERS_LEN);
        Frame::new(FakeFrame(typer, RefCell::default()), range)
    }

    #[test]
    fn the_type_gives_the_interrupts() {
        assert_eq!(decode_type(0x0050_0040), Ok((80, 64)));
        assert_eq!(decode_type(0xfc50_fc40), Ok((80, 64)));
        assert_eq!(decode_type(0x03fb_0001), Ok((1019, 1)));
        for bad in [0, 0x0050_0000, 0x001f_0001, 0x03fb_0002, 0x0020_03dd, !0] {
            assert!(decode_type(bad).is_err(), "{bad:#x}");
        }
        assert_eq!(decode_type(0x0020_03dc), Ok((32, 988)));
    }

    #[test]
    fn each_interrupt_is_given_once() {
        let frame = frame(0x0050_0002).unwrap();
        assert_eq!([frame.take(), frame.take()], [Ok(80), Ok(81)]);
        assert!(frame.take().is_err());
        assert!(frame.take().is_err());
    }

    #[test]
    fn a_message_is_the_id_written_to_the_frame() {
        let frame = frame(0x0050_0040).unwrap();
        let message = frame.message(81);
        assert_eq!(message, MsixEntry { address: 0x802_0040, data: 81 });
        assert_eq!(frame.send(message), Ok(()));
        assert!(frame.send(MsixEntry { address: 0x802_0044, data: 81 }).is_err());
        assert_eq!(*frame.regs.1.borrow(), [(0x040, 81)]);
    }
}
