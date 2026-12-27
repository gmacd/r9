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

/// Command bit 1: a device answers at its memory BARs, and a bridge forwards
/// memory accesses to the bus below it.
pub const COMMAND_MEMORY: u16 = 1 << 1;

/// Command bit 2: a device starts accesses of its own, which are DMA and
/// message interrupts, and a bridge forwards those from below it.
pub const COMMAND_MASTER: u16 = 1 << 2;

/// Status bit 4: the function has a capability list.
const STATUS_CAPABILITIES: u32 = 1 << (16 + 4);

/// Header type in bits 22:16.
const HEADER: usize = 0x0c;
const HEADER_TYPE: u32 = 0x7f << 16;

const BAR0: usize = 0x10;

/// BAR bits 2:0 are 0 for memory with a 32-bit address, and bit 3 says whether
/// it can be prefetched.
const BAR_KIND: u32 = 0b111;
const BAR_FLAGS: u32 = 0xf;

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

    /// Write the 32-bit register at `reg`, under the same conditions.
    fn write32(&mut self, reg: usize, value: u32) -> Result<()>;

    /// The function's vendor and device ID, or an error if none answers.
    fn id(&mut self) -> Result<Id> {
        let id = self.read32(ID)?;
        let (vendor, device) = (id as u16, (id >> 16) as u16);
        if vendor == NO_VENDOR { Err("no pci function answers") } else { Ok(Id { vendor, device }) }
    }

    /// Turn the command bits `off` off and the bits `on` on.  The status
    /// register beside them is written as 0, which leaves it alone.  Reading
    /// the bits back shows that the function has taken the write, so what
    /// depends on it can follow.
    fn change_command(&mut self, off: u16, on: u16) -> Result<()> {
        let command = self.read32(COMMAND_STATUS)? as u16 & !off | on;
        self.write32(COMMAND_STATUS, u32::from(command))?;
        if self.read32(COMMAND_STATUS)? as u16 & (off | on) == on {
            Ok(())
        } else {
            Err("the pci command register didn't take a write")
        }
    }

    /// The sizes of the memory BARs, `None` where there is no BAR.  An error if
    /// the function is a bridge, which has other registers there, or has a BAR
    /// that isn't 32-bit memory.
    ///
    /// A BAR gives its size after all ones are written to it, and is put back
    /// after that.  [`COMMAND_MEMORY`] must be off, or the function would answer
    /// at the wrong addresses meanwhile.
    fn bar_sizes(&mut self) -> Result<[Option<u32>; NUM_BARS]> {
        if self.read32(HEADER)? & HEADER_TYPE != 0 {
            return Err("pci function is not a plain device");
        }
        let mut sizes = [None; NUM_BARS];
        for (n, size) in sizes.iter_mut().enumerate() {
            let reg = BAR0 + 4 * n;
            let before = self.read32(reg)?;
            self.write32(reg, !0)?;
            let ones = self.read32(reg)?;
            self.write32(reg, before)?;
            *size = bar_size(ones)?;
        }
        Ok(sizes)
    }

    /// Put memory BAR `n` at the PCI address `address`, a multiple of its size.
    /// [`COMMAND_MEMORY`] must be off.
    fn place_bar(&mut self, n: usize, address: u32) -> Result<()> {
        if n >= NUM_BARS {
            return Err("no such pci bar");
        }
        let reg = BAR0 + 4 * n;
        self.write32(reg, address)?;
        if self.read32(reg)? & !BAR_FLAGS == address {
            Ok(())
        } else {
            Err("a pci bar didn't take its address")
        }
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

/// The size of a memory BAR that reads `ones` after all ones are written to it,
/// or `None` if there is no BAR.
fn bar_size(ones: u32) -> Result<Option<u32>> {
    if ones == 0 {
        return Ok(None);
    }
    if ones & BAR_KIND != 0 {
        return Err("a pci bar is not 32-bit memory");
    }
    let size = (ones & !BAR_FLAGS).wrapping_neg();
    if size.is_power_of_two() { Ok(Some(size)) } else { Err("a pci bar has no valid size") }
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

        fn write32(&mut self, reg: usize, value: u32) -> Result<()> {
            check_register(reg)?;
            self.0[reg / 4] = value;
            Ok(())
        }
    }

    /// A function whose BARs keep only the bits in `masks`, plus `flags`, and
    /// whose command register keeps only `command`.
    struct Device {
        memory: Memory,
        masks: [u32; NUM_BARS],
        flags: [u32; NUM_BARS],
        command: u32,
        writes: Vec<(usize, u32)>,
    }

    impl Device {
        fn new(registers: &[(usize, u32)], masks: [u32; NUM_BARS]) -> Self {
            let memory = Memory::new(registers);
            Self { memory, masks, flags: [0; NUM_BARS], command: 0xffff, writes: vec![] }
        }
    }

    impl ConfigSpace for Device {
        fn read32(&mut self, reg: usize) -> Result<u32> {
            self.memory.read32(reg)
        }

        fn write32(&mut self, reg: usize, value: u32) -> Result<()> {
            self.writes.push((reg, value));
            let kept = match reg {
                0x04 => value & self.command,
                0x10..0x28 => value & self.masks[(reg - 0x10) / 4] | self.flags[(reg - 0x10) / 4],
                _ => value,
            };
            self.memory.write32(reg, kept)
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
    fn the_id_is_split() {
        let mut function = Memory::new(&[(0, 0x0001_1de4)]);
        assert_eq!(function.id(), Ok(Id { vendor: 0x1de4, device: 1 }));
        assert!(Memory::new(&[(0, !0)]).id().is_err());
    }

    #[test]
    fn changing_the_command_keeps_other_bits_and_leaves_the_status() {
        let mut function = Device::new(&[(4, 0xf010_0106)], [0; NUM_BARS]);
        assert_eq!(function.change_command(COMMAND_MEMORY | COMMAND_MASTER, 0), Ok(()));
        assert_eq!(function.change_command(COMMAND_MASTER, COMMAND_MEMORY), Ok(()));
        assert_eq!(function.writes, [(4, 0x100), (4, 0x102)]);
        function.command = 0;
        assert!(function.change_command(0, COMMAND_MEMORY).is_err());
    }

    #[test]
    fn bar_sizes_are_found_and_the_bars_put_back() {
        let before = [(0x10, 0x8041_0000), (0x14, 0x8000_0000), (0x18, 0x8040_0000)];
        let masks = [0xffff_c000, 0xffc0_0000, 0xffff_0000, 0, 0, 0x8000_0000];
        let mut function = Device::new(&before, masks);
        let sizes = [Some(0x4000), Some(0x40_0000), Some(0x1_0000), None, None, Some(1 << 31)];
        assert_eq!(function.bar_sizes(), Ok(sizes));
        for (reg, value) in before {
            assert_eq!(function.read32(reg), Ok(value));
        }
        assert_eq!(function.writes[..4], [(0x10, !0), before[0], (0x14, !0), before[1]]);
        assert_eq!(function.writes.len(), 2 * NUM_BARS);
    }

    #[test]
    fn only_32_bit_memory_bars_of_a_plain_device_have_a_size() {
        assert_eq!(bar_size(0xffff_fff8), Ok(Some(16)));
        for ones in [!0, 0xffff_ff01, 0xffff_0004, 0x0000_0008, 0xff0f_0000, 0x000f_0000] {
            assert!(bar_size(ones).is_err(), "{ones:#x}");
        }
        let mut bridge = Device::new(&[(0x0c, 0x0001_0000)], [!0xfff; NUM_BARS]);
        assert!(bridge.bar_sizes().is_err());
        assert!(bridge.writes.is_empty());
    }

    #[test]
    fn a_bar_must_take_its_address() {
        let mut function = Device::new(&[], [0xffff_0000; NUM_BARS]);
        function.flags[2] = 8;
        assert_eq!(function.place_bar(2, 0x40_0000), Ok(()));
        assert_eq!(function.writes, [(0x18, 0x40_0000)]);
        assert!(function.place_bar(2, 0x40_1000).is_err());
        assert!(function.place_bar(NUM_BARS, 0).is_err());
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
