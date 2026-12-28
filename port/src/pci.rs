//! A PCI function as any machine sees it.  Each machine supplies the access to
//! config space, and what the registers there mean is the same for all.
//!
//! The registers are those of the PCI Express Base Specification.  What they
//! hold comes from the device and isn't trusted.

use crate::Result;

/// The bytes of config space a function has.
pub const CONFIG_LEN: usize = 0x1000;

/// Vendor ID in bits 15:0, device ID in 31:16.
const ID: usize = 0x00;

/// Command in bits 15:0, status in 31:16.
const COMMAND_STATUS: usize = 0x04;

/// Command bit 0: a device answers at its I/O BARs.
pub const COMMAND_IO: u16 = 1 << 0;

/// Command bit 1: a device answers at its memory BARs, and a bridge forwards
/// memory accesses to the bus below it.
pub const COMMAND_MEMORY: u16 = 1 << 1;

/// Command bit 2: a device starts accesses of its own, which are DMA and
/// message interrupts, and a bridge forwards those from below it.
pub const COMMAND_MASTER: u16 = 1 << 2;

/// Status bit 4: the function has a capability list.
const STATUS_CAPABILITIES: u32 = 1 << (16 + 4);

/// Class code in bits 31:8, revision in 7:0.
const CLASS_REVISION: usize = 0x08;

/// Header type in bits 22:16.  Bit 23 says that the device has more functions
/// than its function 0.
const HEADER: usize = 0x0c;
const HEADER_TYPE: u32 = 0x7f << 16;
const HEADER_MULTI_FUNCTION: u32 = 1 << 23;

const BAR0: usize = 0x10;

/// BAR bit 0 is set for I/O, whose bit 1 is reserved.  For memory, bits 2:1 are
/// the width of the address, and bit 3 says whether it can be prefetched.
const BAR_IO: u32 = 1 << 0;
const BAR_IO_RESERVED: u32 = 1 << 1;
const BAR_WIDTH: u32 = 0b11 << 1;
const BAR_WIDTH_32: u32 = 0b00 << 1;
const BAR_WIDTH_64: u32 = 0b10 << 1;
const BAR_FLAGS: u32 = 0xf;

/// The offset of the first capability, in bits 7:0.
const CAPABILITIES: usize = 0x34;

/// Capabilities lie from here to 0x100, and each takes at least a word.
const FIRST_CAPABILITY: usize = 0x40;
const MAX_CAPABILITIES: usize = (0x100 - FIRST_CAPABILITY) / 4;

/// What a read gives when no function answers it.
const NO_VENDOR: u16 = 0xffff;

/// The vendor a read of the ID gives while the function asks for a retry, which
/// it may do for a time after its reset.
const RETRY_VENDOR: u16 = 0x0001;

/// The number of BARs in the config space of a function that is not a bridge.
pub const NUM_BARS: usize = 6;

/// The MSI-X capability's ID.
const CAP_MSIX: u8 = 0x11;

/// The MSI-X capability's first word: the table's size less one in bits 26:16,
/// a mask for every vector in bit 30, and the enable in bit 31.
const MSIX_MASK_ALL: u32 = 1 << 30;
const MSIX_ENABLE: u32 = 1 << 31;

/// The size of an MSI-X table entry.
const MSIX_ENTRY_LEN: usize = 16;

/// The IDs that say what a function is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Id {
    pub vendor: u16,
    pub device: u16,
}

/// A function's MSI-X capability: message interrupts, one to a table entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Msix {
    /// The register the capability starts at.
    pub reg: usize,
    pub vectors: usize,
    pub enabled: bool,
    /// The BAR the table is in, and its offset there.
    pub table_bar: usize,
    pub table_offset: u32,
}

impl Msix {
    fn decode(reg: usize, control: u32, table: u32) -> Self {
        Self {
            reg,
            vectors: (control >> 16 & 0x7ff) as usize + 1,
            enabled: control & MSIX_ENABLE != 0,
            table_bar: (table & 0b111) as usize,
            table_offset: table & !0b111,
        }
    }

    pub fn table_len(&self) -> usize {
        self.vectors * MSIX_ENTRY_LEN
    }
}

/// An entry of an MSI-X table, whose words are the address, low part first, the
/// data, and a word whose bit 0 masks the vector.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct MsixEntry {
    pub address: u64,
    pub data: u32,
}

impl MsixEntry {
    pub const MASKED: u32 = 1;

    /// Where in the table vector `n`'s words are.
    pub fn registers(n: usize) -> [usize; 4] {
        [0, 4, 8, 12].map(|word| n * MSIX_ENTRY_LEN + word)
    }

    /// The first three words of the entry.
    pub fn message(&self) -> [u32; 3] {
        [self.address as u32, (self.address >> 32) as u32, self.data]
    }
}

/// What a BAR is for, and its size in bytes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BarKind {
    /// I/O, whose size isn't asked for.
    Io,
    Memory32(u32),
    /// Memory whose address takes the next BAR's register too.
    Memory64(u64),
}

impl BarKind {
    /// Decode what a BAR reads after all ones are written to it, or `None` if
    /// there is no BAR.  `high` gives the same for the register after it.
    fn decode(ones: u32, high: impl FnOnce() -> Result<u32>) -> Result<Option<Self>> {
        if ones == 0 {
            return Ok(None);
        }
        if ones & BAR_IO != 0 {
            let valid = ones & BAR_IO_RESERVED == 0;
            return if valid { Ok(Some(Self::Io)) } else { Err("a pci bar is of no known kind") };
        }
        let low = ones & !BAR_FLAGS;
        let kind = match ones & BAR_WIDTH {
            BAR_WIDTH_32 => Self::Memory32(low.wrapping_neg()),
            BAR_WIDTH_64 => {
                Self::Memory64((u64::from(high()?) << 32 | u64::from(low)).wrapping_neg())
            }
            _ => return Err("a pci bar is of no known kind"),
        };
        let valid = match kind {
            Self::Io => true,
            Self::Memory32(size) => size.is_power_of_two(),
            Self::Memory64(size) => size.is_power_of_two(),
        };
        if valid { Ok(Some(kind)) } else { Err("a pci bar has no valid size") }
    }
}

/// Addresses on a PCI bus that nothing answers at yet, given out from the
/// lowest up.
#[derive(Clone, Copy, Debug)]
pub struct Window {
    next: u64,
    end: u64,
}

impl Window {
    pub fn new(start: u64, len: u64) -> Result<Self> {
        let end = start.checked_add(len).ok_or("a pci window is too long")?;
        Ok(Self { next: start, end })
    }

    /// Take `size` bytes, a power of two, at a multiple of `size`, as a BAR has
    /// to be.  An error takes nothing.
    pub fn take(&mut self, size: u64) -> Result<u64> {
        if !size.is_power_of_two() {
            return Err("a pci bar has no valid size");
        }
        let start = self.next.checked_next_multiple_of(size);
        let place = start.and_then(|start| Some((start, start.checked_add(size)?)));
        let (start, end) =
            place.filter(|(_, end)| *end <= self.end).ok_or("no room for a pci bar")?;
        self.next = end;
        Ok(start)
    }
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

    /// Whether a function answers, which one that was reset may not do yet.
    fn answers(&mut self) -> Result<bool> {
        Ok(!matches!(self.read32(ID)? as u16, NO_VENDOR | RETRY_VENDOR))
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

    /// The class code: class, subclass and programming interface, a byte each.
    fn class(&mut self) -> Result<u32> {
        Ok(self.read32(CLASS_REVISION)? >> 8)
    }

    /// Whether the device whose function 0 this is may have others.
    fn has_more_functions(&mut self) -> Result<bool> {
        Ok(self.read32(HEADER)? & HEADER_MULTI_FUNCTION != 0)
    }

    /// The BARs, `None` where there is none, and for the second register of a
    /// [`BarKind::Memory64`].  An error if the function is a bridge, which has
    /// other registers there, or if a BAR makes no sense.
    ///
    /// A BAR gives its size after all ones are written to it, and is put back
    /// after that.  [`COMMAND_MEMORY`] must be off, and [`COMMAND_IO`] if the
    /// function has I/O BARs, or it would answer at the wrong addresses meanwhile.
    fn bars(&mut self) -> Result<[Option<BarKind>; NUM_BARS]> {
        if self.read32(HEADER)? & HEADER_TYPE != 0 {
            return Err("pci function is not a plain device");
        }
        let mut bars = [None; NUM_BARS];
        let mut n = 0;
        while n < NUM_BARS {
            let ones = self.probe_bar(n)?;
            bars[n] = BarKind::decode(ones, || self.probe_bar(n + 1))?;
            n += if let Some(BarKind::Memory64(_)) = bars[n] { 2 } else { 1 };
        }
        Ok(bars)
    }

    /// What the register of BAR `n` reads after all ones are written to it.
    fn probe_bar(&mut self, n: usize) -> Result<u32> {
        if n >= NUM_BARS {
            return Err("no such pci bar");
        }
        let reg = BAR0 + 4 * n;
        let before = self.read32(reg)?;
        self.write32(reg, !0)?;
        let ones = self.read32(reg)?;
        self.write32(reg, before)?;
        Ok(ones)
    }

    /// The sizes of the BARs, `None` where there is none, for a function that may
    /// only have 32-bit memory BARs.  Otherwise as [`ConfigSpace::bars`].
    fn bar_sizes(&mut self) -> Result<[Option<u32>; NUM_BARS]> {
        let mut sizes = [None; NUM_BARS];
        for (size, bar) in sizes.iter_mut().zip(self.bars()?) {
            *size = match bar {
                None => None,
                Some(BarKind::Memory32(size)) => Some(size),
                Some(_) => return Err("a pci bar is not 32-bit memory"),
            };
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

    /// As [`ConfigSpace::place_bar`], for a [`BarKind::Memory64`].
    fn place_wide_bar(&mut self, n: usize, address: u64) -> Result<()> {
        if n + 1 >= NUM_BARS {
            return Err("no such pci bar");
        }
        self.place_bar(n, address as u32)?;
        let (reg, high) = (BAR0 + 4 * (n + 1), (address >> 32) as u32);
        self.write32(reg, high)?;
        if self.read32(reg)? == high { Ok(()) } else { Err("a pci bar didn't take its address") }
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

    /// The function's MSI-X capability, or `None` if it has none.
    fn msix(&mut self) -> Result<Option<Msix>> {
        let Some(reg) = self.capability(CAP_MSIX)? else {
            return Ok(None);
        };
        Ok(Some(Msix::decode(reg, self.read32(reg)?, self.read32(reg + 4)?)))
    }

    /// Turn MSI-X on or off as a whole.  Each vector's own mask still applies
    /// when it is on.
    fn set_msix(&mut self, msix: &Msix, on: bool) -> Result<()> {
        let wanted = if on { MSIX_ENABLE } else { 0 };
        let both = MSIX_ENABLE | MSIX_MASK_ALL;
        let control = self.read32(msix.reg)?;
        if control & both == wanted {
            return Ok(());
        }
        self.write32(msix.reg, control & !both | wanted)?;
        if self.read32(msix.reg)? & both == wanted {
            Ok(())
        } else {
            Err("the msi-x capability didn't take a write")
        }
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

    fn decode(low: u32, high: u32) -> Result<Option<BarKind>> {
        BarKind::decode(low, || Ok(high))
    }

    #[test]
    fn bars_are_decoded_by_kind() {
        assert_eq!(decode(0, !0), Ok(None));
        assert_eq!(decode(0xffff_fff8, 0), Ok(Some(BarKind::Memory32(16))));
        assert_eq!(decode(0xffff_c004, !0), Ok(Some(BarKind::Memory64(0x4000))));
        assert_eq!(decode(0x0000_000c, 0xffff_fffe), Ok(Some(BarKind::Memory64(1 << 33))));
        assert_eq!(decode(0xffff_ff01, 0), Ok(Some(BarKind::Io)));
        for (low, high) in [
            (!0, !0),
            (0x0000_0008, 0),
            (0xff0f_0000, 0),
            (0x000f_0000, 0),
            (0xffff_0002, 0),
            (0xffff_0006, !0),
            (0xffff_0004, 0),
            (0x0000_0004, 0),
            (0xffff_0004, 0xffff_fffe),
        ] {
            assert!(decode(low, high).is_err(), "{low:#x} {high:#x}");
        }
    }

    #[test]
    fn only_32_bit_memory_bars_of_a_plain_device_have_a_size() {
        for flag in [1, 4] {
            let mut function = Device::new(&[], [0xffff_0000, !0, 0, 0, 0, 0]);
            function.flags[0] = flag;
            assert!(function.bar_sizes().is_err(), "{flag}");
        }
        let mut bridge = Device::new(&[(0x0c, 0x0001_0000)], [!0xfff; NUM_BARS]);
        assert!(bridge.bar_sizes().is_err());
        assert!(bridge.writes.is_empty());
    }

    #[test]
    fn a_wide_bar_takes_two_registers() {
        let mut function = Device::new(&[(0x1c, 7)], [!0xff, 0xffff_c000, !0, 0, !0xfff, 0]);
        function.flags = [1, 4, 0, 0, 0, 0];
        let expected = [
            Some(BarKind::Io),
            Some(BarKind::Memory64(0x4000)),
            None,
            None,
            Some(BarKind::Memory32(0x1000)),
            None,
        ];
        assert_eq!(function.bars(), Ok(expected));

        function.writes.clear();
        assert_eq!(function.place_wide_bar(1, 0x80_1000_4000), Ok(()));
        assert_eq!(function.writes, [(0x14, 0x1000_4000), (0x18, 0x80)]);
        assert!(function.place_wide_bar(1, 0x80_1000_2000).is_err());
        function.masks[2] = 0;
        assert!(function.place_wide_bar(1, 0x80_1000_4000).is_err());
        assert!(function.place_wide_bar(5, 0).is_err());

        let mut last = Device::new(&[], [0, 0, 0, 0, 0, !0xf]);
        last.flags[5] = 4;
        assert!(last.bars().is_err());
    }

    #[test]
    fn a_window_gives_aligned_places_that_do_not_overlap() {
        let mut window = Window::new(0x1000_0010, 0x1_0000).unwrap();
        assert_eq!(window.take(0x10), Ok(0x1000_0010));
        assert_eq!(window.take(0x4000), Ok(0x1000_4000));
        assert_eq!(window.take(0x1000), Ok(0x1000_8000));
        assert_eq!(window.take(0x1000), Ok(0x1000_9000));
        assert!(window.take(0x1_0000).is_err());
        assert!(window.take(0x8000).is_err());
        assert_eq!(window.take(0x4000), Ok(0x1000_c000));
        assert_eq!(window.take(0x10), Ok(0x1001_0000));
        assert!(window.take(1).is_err());
        assert!(window.take(0).is_err());
        assert!(window.take(3).is_err());
    }

    #[test]
    fn a_window_at_the_end_of_the_addresses_does_not_wrap() {
        assert!(Window::new(u64::MAX, 2).is_err());
        let mut window = Window::new(u64::MAX - 0xfff, 0xfff).unwrap();
        assert!(window.take(0x1000).is_err());
        assert!(window.take(1 << 63).is_err());
        assert_eq!(window.take(0x800), Ok(u64::MAX - 0xfff));
    }

    #[test]
    fn the_class_and_more_functions_are_read() {
        let mut function = Memory::new(&[(0x08, 0x0c03_3001), (0x0c, 0x0080_0000)]);
        assert_eq!(function.class(), Ok(0x0c_0330));
        assert_eq!(function.has_more_functions(), Ok(true));
        assert_eq!(Memory::new(&[(0x0c, 0x007f_0000)]).has_more_functions(), Ok(false));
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
    fn msix_is_decoded_and_turned_on_and_off() {
        let list = [(4, 0x0010_0000), (0x34, 0xb0), (0xb0, 0x403c_0011), (0xb4, 0x2003)];
        let mut function = Device::new(&list, [0; NUM_BARS]);
        let msix = function.msix().unwrap().unwrap();
        let expected =
            Msix { reg: 0xb0, vectors: 61, enabled: false, table_bar: 3, table_offset: 0x2000 };
        assert_eq!(msix, expected);
        assert_eq!(msix.table_len(), 976);

        assert_eq!(function.set_msix(&msix, true), Ok(()));
        assert!(function.msix().unwrap().unwrap().enabled);
        assert_eq!(function.set_msix(&msix, true), Ok(()));
        assert_eq!(function.set_msix(&msix, false), Ok(()));
        assert_eq!(function.writes, [(0xb0, 0x803c_0011), (0xb0, 0x003c_0011)]);
        assert_eq!(Device::new(&[], [0; NUM_BARS]).msix(), Ok(None));
    }

    #[test]
    fn msix_entries_are_four_words() {
        assert_eq!(MsixEntry::registers(0), [0, 4, 8, 12]);
        assert_eq!(MsixEntry::registers(25), [0x190, 0x194, 0x198, 0x19c]);
        let entry = MsixEntry { address: 0xff_ffff_f000, data: 25 };
        assert_eq!(entry.message(), [0xffff_f000, 0xff, 25]);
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
