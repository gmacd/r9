//! A PCI function as any machine sees it.  Each machine supplies the access to
//! config space, and what the registers there mean is the same for all.
//!
//! The registers are those of the PCI Express Base Specification.  What they
//! hold comes from the device and isn't trusted.

use crate::Result;

/// The bytes of config space a function has.
const CONFIG_LEN: usize = 0x1000;

/// Vendor ID in bits 15:0, device ID in 31:16.
const ID: usize = 0x00;

/// Command in bits 15:0, status in 31:16.
const COMMAND_STATUS: usize = 0x04;

/// Status bit 4: the function has a capability list.
const STATUS_CAPABILITIES: u32 = 1 << (16 + 4);

/// Header type in bits 22:16.
const HEADER: usize = 0x0c;
const HEADER_TYPE: u32 = 0x7f << 16;

const BAR0: usize = 0x10;

/// The offset of the first capability, in bits 7:0.
const CAPABILITIES: usize = 0x34;

/// Capabilities lie from here to 0x100, and each takes at least a word.
const FIRST_CAPABILITY: usize = 0x40;
const MAX_CAPABILITIES: usize = (0x100 - FIRST_CAPABILITY) / 4;

/// What a read gives when no function answers it.
const NO_VENDOR: u16 = 0xffff;

/// The number of BARs in the config space of a function that is not a bridge.
pub const NUM_BARS: usize = 6;

/// The MSI-X capability's ID.
pub const CAP_MSIX: u8 = 0x11;

/// The IDs that say what a function is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Id {
    pub vendor: u16,
    pub device: u16,
}

/// Access to one function's config space.
pub trait ConfigSpace {
    /// Read the 32-bit register at `reg`, an error unless [`check_register`]
    /// passes it.  This takes `&mut self` because a machine may have to select
    /// the function in a register of its own first.
    fn read32(&mut self, reg: usize) -> Result<u32>;

    /// The function's vendor and device ID, or an error if none answers.
    fn id(&mut self) -> Result<Id> {
        let id = self.read32(ID)?;
        let (vendor, device) = (id as u16, (id >> 16) as u16);
        if vendor == NO_VENDOR { Err("no pci function answers") } else { Ok(Id { vendor, device }) }
    }

    /// The command register.
    fn command(&mut self) -> Result<u16> {
        Ok(self.read32(COMMAND_STATUS)? as u16)
    }

    /// The BARs as they stand, or an error if the function is a bridge, which
    /// has other registers there.
    fn bars(&mut self) -> Result<[u32; NUM_BARS]> {
        if self.read32(HEADER)? & HEADER_TYPE != 0 {
            return Err("pci function is not a plain device");
        }
        let mut bars = [0; NUM_BARS];
        for (n, bar) in bars.iter_mut().enumerate() {
            *bar = self.read32(BAR0 + 4 * n)?;
        }
        Ok(bars)
    }

    /// The register the capability `id` starts at, or `None` if the function
    /// doesn't have it.  A list that loops or leaves its place ends the search.
    fn capability(&mut self, id: u8) -> Result<Option<usize>> {
        if self.read32(COMMAND_STATUS)? & STATUS_CAPABILITIES == 0 {
            return Ok(None);
        }
        let mut next = self.read32(CAPABILITIES)?;
        for _ in 0..MAX_CAPABILITIES {
            let reg = (next & 0xfc) as usize;
            if reg < FIRST_CAPABILITY {
                break;
            }
            let header = self.read32(reg)?;
            if header as u8 == id {
                return Ok(Some(reg));
            }
            next = header >> 8;
        }
        Ok(None)
    }
}

/// Check that `reg` is an aligned 32-bit register in config space.
pub fn check_register(reg: usize) -> Result<()> {
    if reg < CONFIG_LEN && reg.is_multiple_of(4) {
        Ok(())
    } else {
        Err("no such pci config register")
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    struct Memory([u32; CONFIG_LEN / 4]);

    impl Memory {
        fn new(registers: &[(usize, u32)]) -> Self {
            let mut words = [0; CONFIG_LEN / 4];
            for (reg, value) in registers {
                words[reg / 4] = *value;
            }
            Self(words)
        }
    }

    impl ConfigSpace for Memory {
        fn read32(&mut self, reg: usize) -> Result<u32> {
            check_register(reg)?;
            Ok(self.0[reg / 4])
        }
    }

    #[test]
    fn registers_are_aligned_and_in_range() {
        assert!(check_register(0).is_ok());
        assert!(check_register(0xffc).is_ok());
        for reg in [1, 2, 0xffe, 0x1000, usize::MAX & !3] {
            assert!(check_register(reg).is_err(), "{reg:#x}");
        }
    }

    #[test]
    fn id_and_command_are_split() {
        let mut function = Memory::new(&[(0, 0x0001_1de4), (4, 0x0010_0006)]);
        assert_eq!(function.id(), Ok(Id { vendor: 0x1de4, device: 1 }));
        assert_eq!(function.command(), Ok(6));
        assert!(Memory::new(&[(0, !0)]).id().is_err());
    }

    #[test]
    fn bars_are_read_in_order_and_not_from_a_bridge() {
        let bars = [0x10, 0x20, 0x30, 0x40, 0x50, 0x60];
        let mut registers: Vec<_> =
            bars.iter().enumerate().map(|(n, bar)| (0x10 + 4 * n, *bar)).collect();
        registers.push((0x0c, 0x0080_0010));
        assert_eq!(Memory::new(&registers).bars(), Ok(bars));
        registers.push((0x0c, 0x0001_0000));
        assert!(Memory::new(&registers).bars().is_err());
    }

    #[test]
    fn a_capability_is_found_by_its_id() {
        let list = [(0x34, 0x40), (0x40, 0x0000_6001), (0x60, 0x0000_fc10), (0xfc, 0x0000_0011)];
        let mut registers = list.to_vec();
        assert_eq!(Memory::new(&registers).capability(CAP_MSIX), Ok(None));
        registers.push((4, 0x0010_0000));
        let mut function = Memory::new(&registers);
        assert_eq!(function.capability(CAP_MSIX), Ok(Some(0xfc)));
        assert_eq!(function.capability(0x10), Ok(Some(0x60)));
        assert_eq!(function.capability(0x01), Ok(Some(0x40)));
        assert_eq!(function.capability(0x05), Ok(None));
    }

    #[test]
    fn a_broken_capability_list_ends_the_search() {
        for list in [
            &[(0x34, 0x40), (0x40, 0x0000_4001)][..],
            &[(0x34, 0x40), (0x40, 0x0000_5001), (0x50, 0x0000_4005)],
            &[(0x34, 0x04), (0x04, 0x0010_0011)],
            &[(0x34, 0x40), (0x40, 0x0000_3c01), (0x3c, 0x11)],
            &[(0x34, 0xff), (0xfc, !0)],
        ] {
            let mut registers = vec![(4, 0x0010_0000)];
            registers.extend_from_slice(list);
            assert_eq!(Memory::new(&registers).capability(CAP_MSIX), Ok(None), "{list:x?}");
        }
    }
}
