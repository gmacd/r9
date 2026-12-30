//! The BCM2712's PCIe root complex, and the Pi 5 family's RP1 chip below it.
//!
//! [`init`] resets the root complex, brings the link up, and puts RP1 where the
//! device tree says it is.  It does so whatever the firmware left: a root complex
//! still held in reset, or a link that works.
//!
//! Broadcom publishes no manual.  The registers are described in
//! `spike/hardware/bcm2712-pcie.md`.

use core::array;
use core::iter::successors;

use port::Result;
use port::devpci;
use port::fdt::{BusRange, BusSpace, DeviceTree, Node, Range, RangeMapping};
use port::mem::{PAGE_SIZE_4K, PhysAddr, PhysRange};
use port::once::Once;
use port::pci::{COMMAND_MASTER, COMMAND_MEMORY, ConfigSpace, Id, Msix, NUM_BARS, check_register};
#[cfg(not(test))]
use port::println;

use crate::deviceutil::{Registers, complete_accesses, map_device_register};
use crate::io::Mmio;
use crate::timer::{self, Wait};
use crate::vm;

const COMPATIBLE: &str = "brcm,bcm2712-pcie";

/// A device that is only in RP1.
const RP1_PART: &str = "raspberrypi,rp1-gpio";

/// RP1's shared SRAM, among the devices in RP1.
const RP1_SRAM: &str = "mmio-sram";

/// The root port's bus numbers: primary in bits 7:0, secondary in 15:8,
/// subordinate in 23:16.
const ROOT_BUS_NUMBERS: usize = 0x18;
const ROOT_BUS_NUMBERS_MASK: u32 = 0xff_ffff;

/// The memory the root port passes down: the first MiB in bits 15:4, and the
/// last in 31:20.
const ROOT_MEMORY_RANGE: usize = 0x20;

/// The root port's link status, in the top half: speed in bits 19:16, width in
/// 25:20.
const ROOT_LINK: usize = 0xac + 0x10;

/// The root port's link control 2: the speed to aim for in bits 3:0.  The top
/// half is status, where a 1 written clears a bit.
const ROOT_LINK_CONTROL_2: usize = 0xac + 0x30;
const ROOT_LINK_CONTROL_2_SPEED: u32 = 0xf;
const ROOT_LINK_CONTROL_2_STATUS: u32 = 0xffff << 16;

/// Bits 3:2 are the byte order of inbound window 2, where 0 is little-endian.
const INBOUND_BYTE_ORDER: usize = 0x0188;
const INBOUND_BYTE_ORDER_WINDOW_2: u32 = 0b11 << 2;

/// The root port's class code, in bits 23:0, and the code of a PCI bridge.
const CLASS_CODE: usize = 0x043c;
const CLASS_CODE_MASK: u32 = 0xff_ffff;
const CLASS_CODE_BRIDGE: u32 = 0x06_0400;

/// What the root port offers for the link: the top speed in bits 3:0, the width
/// in 8:4, and in bit 10 the power saving state L0s.
const LINK_CAPABILITY: usize = 0x04dc;
const LINK_CAPABILITY_SPEED: u32 = 0xf;
const LINK_CAPABILITY_WIDTH: u32 = 0x1f << 4;
const LINK_CAPABILITY_L0S: u32 = 1 << 10;

/// Bit 3 is set when the width in LINK_CAPABILITY is changed.
const LINK_WIDTH: usize = 0x1804;
const LINK_WIDTH_CHANGED: u32 = 1 << 3;

/// The PHY's registers are behind these two.  The address has the register in
/// bits 15:0 and the port, which is 0, in 19:16.  Bit 31 of the data starts a
/// write, and clears when it is done.
const PHY_ADDRESS: usize = 0x1100;
const PHY_WRITE: usize = 0x1104;
const PHY_WRITE_START: u32 = 1 << 31;

/// The PHY's registers and their values for the board's 54 MHz crystal.
const PHY_CLOCK: [(u32, u32); 8] = [
    (0x1f, 0x1600),
    (0x16, 0x50b9),
    (0x17, 0xbda1),
    (0x18, 0x0094),
    (0x19, 0x97b4),
    (0x1b, 0x5030),
    (0x1c, 0x5030),
    (0x1e, 0x0007),
];

/// The period of the power management clock, in bits 7:0, and its value for
/// 54 MHz.
const CLOCK_PERIOD: usize = 0x184c;
const CLOCK_PERIOD_MASK: u32 = 0xff;
const CLOCK_PERIOD_54_MHZ: u32 = 0x12;

/// MISC_CTRL: bit 7 has reads completed on 64-byte boundaries, bit 10 in pieces
/// sized by the maximum payload, bit 12 lets the device's accesses in, and bit
/// 13 has a failed config read give all ones, not a fault.  Bits 21:20 are the
/// burst size, where 2 is 512 bytes, and 31:27 the size code of the memory
/// behind inbound window 2.
const MISC_CTRL: usize = 0x4008;
const MISC_CTRL_ON: u32 = 1 << 7 | 1 << 10 | 1 << 12 | 1 << 13;
const MISC_CTRL_BURST: u32 = 0b11 << 20;
const MISC_CTRL_BURST_512: u32 = 2 << 20;
const MISC_CTRL_MEMORY_SHIFT: u32 = 27;
const MISC_CTRL_MEMORY: u32 = 0x1f << MISC_CTRL_MEMORY_SHIFT;

/// PCIE_CTRL: bit 2 is PERST#, which holds the device in reset while it is 0.
const PCIE_CTRL: usize = 0x4064;
const PCIE_CTRL_PERST_N: u32 = 1 << 2;

/// PCIE_STATUS: bit 5 is data link active and bit 4 PHY link up.
const PCIE_STATUS: usize = 0x4068;
const PCIE_STATUS_UP: u32 = 0b11 << 4;

/// HARD_DEBUG: bit 27 powers the SerDes down.  Bits 1 and 21 choose what CLKREQ#
/// does, where 0 in both keeps the reference clock on.
const HARD_DEBUG: usize = 0x4304;
const HARD_DEBUG_SERDES_OFF: u32 = 1 << 27;
const HARD_DEBUG_CLKREQ: u32 = 1 << 1 | 1 << 21;

/// The device's config space, once CONFIG_INDEX selects the device.
const CONFIG_DATA: usize = 0x8000;
const CONFIG_INDEX: usize = 0x9000;

/// The registers this driver uses end after CONFIG_INDEX.
const REGS_LEN: usize = CONFIG_INDEX + 4;

/// The one device is device 0, function 0 of this bus.
const DEVICE_BUS: u8 = 1;
const DEVICE_INDEX: u32 = (DEVICE_BUS as u32) << 20;

/// RP1's `dma-ranges` has three.  Any after these are left out.
const DMA_RANGES: usize = 4;

const OUTBOUND_WINDOWS: usize = 4;
const INBOUND_WINDOWS: usize = 10;

/// Outbound windows are placed and sized in units of 1 MiB.
const MIB_SHIFT: u32 = 20;
const MIB: u64 = 1 << MIB_SHIFT;

/// The CPU addresses an outbound window can hold end here.
const OUTBOUND_CPU_END: u64 = 1 << 40;

/// 32-bit PCI addresses end here.
const PCI_32_END: u64 = 1 << 32;

const RP1: Id = Id { vendor: 0x1de4, device: 0x0001 };

/// The reset controllers, as the device tree names them.
const RESCAL_COMPATIBLE: &str = "brcm,bcm7216-pcie-sata-rescal";
const BRIDGE_RESET_COMPATIBLE: &str = "brcm,brcmstb-reset";

/// The rescal reset: bit 0 starts it, and bit 0 of the status says it is done.
const RESCAL_START: usize = 0x0;
const RESCAL_STATUS: usize = 0x8;
const RESCAL_BIT: u32 = 1 << 0;

/// Reset lines are 32 to a bank.  In each bank a 1 written to one register
/// asserts a line, and to the next releases it, and a 1 in the third says that
/// it is asserted.  Zeros written change nothing.
const RESET_BANK_LINES: usize = 32;
const RESET_BANK_LEN: usize = 0x18;
const RESET_ASSERT: usize = 0x0;
const RESET_RELEASE: usize = 0x4;
const RESET_STATUS: usize = 0x8;

/// How long a reset line gets to read back as it was set.
const RESET_LIMIT_NS: u64 = 1_000_000;
const RESCAL_LIMIT_NS: u64 = 1_000_000;

/// How long the bridge is held in reset.
const BRIDGE_RESET_NS: u64 = 100_000;
const SERDES_POWER_UP_NS: u64 = 100_000;

/// How long one write to the PHY may take.
const PHY_WRITE_LIMIT_NS: u64 = 1_000_000;
const PHY_CLOCK_SETTLE_NS: u64 = 100_000;

/// The device is left alone for this long after its reset, and then the link has
/// as long again to come up.
const PERST_SETTLE_NS: u64 = 100_000_000;
const LINK_LIMIT_NS: u64 = 100_000_000;

/// How long the device may answer config reads with a retry after its reset.
const ANSWER_LIMIT_NS: u64 = 1_000_000_000;

/// RP1's chip ID, the first register of its peripherals.
const RP1_CHIP: usize = 0;
const RP1_CHIP_ID: u32 = 0x2000_1927;

/// An open window through which the CPU reaches PCI addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Outbound {
    pci: u64,
    cpu: u64,
    size: u64,
}

impl Outbound {
    /// The registers of a closed window: its first address is above its last.
    const CLOSED: [u32; 5] = [0, 0x10, 0, 0, 0];

    /// The registers of window `n`, in the order [`Outbound::decode`] takes and
    /// [`Rc::close`] needs: the end's high part, the low parts of the start and
    /// the end, the start's high part, and the PCI address, high part first.
    fn registers(n: usize) -> [usize; 5] {
        [0x4084 + 8 * n, 0x4070 + 4 * n, 0x4080 + 8 * n, 0x4010 + 8 * n, 0x400c + 8 * n]
    }

    /// The window the registers describe, or `None` if it is closed.
    fn decode([limit_high, base_limit, base_high, pci_high, pci_low]: [u32; 5]) -> Option<Self> {
        let mib = |high: u32, low: u32| u64::from((high & 0xff) << 12 | low & 0xfff);
        let first = mib(base_high, base_limit >> 4);
        let last = mib(limit_high, base_limit >> 20);
        let count = (last + 1).checked_sub(first).filter(|count| *count != 0)?;
        Some(Self {
            pci: join(pci_low, pci_high),
            cpu: first << MIB_SHIFT,
            size: count << MIB_SHIFT,
        })
    }

    /// The registers that describe this window.
    fn encode(&self) -> [u32; 5] {
        let first = self.cpu >> MIB_SHIFT;
        let last = (self.cpu + self.size - 1) >> MIB_SHIFT;
        [
            (last >> 12) as u32,
            range_register(first, last),
            (first >> 12) as u32,
            (self.pci >> 32) as u32,
            self.pci as u32,
        ]
    }

    /// The window for a range of 32-bit PCI memory in the device tree.  A size
    /// that isn't a whole number of MiB is rounded up.
    fn from_range(range: &RangeMapping) -> Result<Self> {
        let (pci, cpu) = (range.child_bus_addr, range.parent_bus_addr);
        if !pci.is_multiple_of(MIB) || !cpu.is_multiple_of(MIB) {
            return Err("the tree's outbound range doesn't start at a whole mib");
        }
        let fits = |start: u64, size: u64, end| start.checked_add(size).is_some_and(|e| e <= end);
        range
            .len
            .checked_next_multiple_of(MIB)
            .filter(|&size| size != 0)
            .filter(|&size| fits(pci, size, PCI_32_END) && fits(cpu, size, OUTBOUND_CPU_END))
            .map(|size| Self { pci, cpu, size })
            .ok_or("the tree's outbound range has no valid size")
    }

    /// The value of ROOT_MEMORY_RANGE that passes this window down.
    fn root_memory_range(&self) -> u32 {
        range_register(self.pci >> MIB_SHIFT, (self.pci + self.size - 1) >> MIB_SHIFT)
    }

    /// The CPU address of `len` bytes at the PCI address `pci`, if this window
    /// covers them all.
    fn translate(&self, pci: u64, len: u64) -> Option<u64> {
        let offset = pci.checked_sub(self.pci)?;
        let end = offset.checked_add(len)?;
        (end <= self.size).then(|| self.cpu + offset)
    }
}

/// A window through which the device reaches CPU addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Inbound {
    pci: u64,
    cpu: u64,
    size: u64,
}

impl Inbound {
    /// The registers of a closed window.
    const CLOSED: [u32; 4] = [0; 4];

    /// The registers of window `n`, counted from 1, in the order
    /// [`Inbound::decode`] takes and [`Rc::close`] needs.  The first holds the
    /// size, and closes the window when it is 0.
    fn registers(n: usize) -> [usize; 4] {
        let (pci, cpu) = if n <= 3 {
            (0x402c + 8 * (n - 1), 0x40ac + 8 * (n - 1))
        } else {
            (0x40d4 + 8 * (n - 4), 0x410c + 8 * (n - 4))
        };
        [pci, pci + 4, cpu, cpu + 4]
    }

    /// The window the registers describe, or `None` if it is closed: either
    /// side can close it.  An error if its size code has no known meaning.
    fn decode([pci_low, pci_high, cpu_low, cpu_high]: [u32; 4]) -> Result<Option<Self>> {
        let size_code = pci_low & 0x1f;
        if size_code == 0 || cpu_low & 1 == 0 {
            return Ok(None);
        }
        let size = match size_code {
            1..=21 => 1 << (size_code + 15),
            0x1c..=0x1f => 1 << (size_code - 0x1c + 12),
            _ => return Err("unknown size code"),
        };
        Ok(Some(Self {
            pci: join(pci_low & !0x1f, pci_high),
            cpu: join(cpu_low & !0xfff, cpu_high),
            size,
        }))
    }

    fn size_code(&self) -> u32 {
        let log2 = self.size.trailing_zeros();
        if log2 < 16 { log2 - 12 + 0x1c } else { log2 - 15 }
    }

    /// The registers that describe this window, whose size is one that
    /// [`Inbound::from_range`] accepts.
    fn encode(&self) -> [u32; 4] {
        [
            self.pci as u32 | self.size_code(),
            (self.pci >> 32) as u32,
            self.cpu as u32 | 1,
            (self.cpu >> 32) as u32,
        ]
    }

    /// The window for a range of PCI memory in the device tree's `dma-ranges`.
    fn from_range(range: &RangeMapping) -> Result<Self> {
        let RangeMapping { child_bus_addr: pci, parent_bus_addr: cpu, len: size } = *range;
        if !size.is_power_of_two() || !(12..=36).contains(&size.trailing_zeros()) {
            return Err("an inbound range in the tree has no valid size");
        }
        if !pci.is_multiple_of(size) || !cpu.is_multiple_of(size) {
            return Err("an inbound range in the tree isn't at a multiple of its size");
        }
        Ok(Self { pci, cpu, size })
    }

    /// The PCI address of the `len` bytes at the CPU address `cpu`, if this window
    /// covers them all.
    fn pci_address(&self, cpu: u64, len: u64) -> Option<u64> {
        moved(cpu, len, self.cpu, self.pci, self.size)
    }

    /// The CPU address the device reaches at the PCI address `pci`.
    fn translate(&self, pci: u64) -> Option<u64> {
        let offset = pci.checked_sub(self.pci)?;
        (offset < self.size).then(|| self.cpu + offset)
    }

    /// Whether the two windows share a PCI address.  Each is at a multiple of
    /// its size, so then the larger holds all of the smaller.
    fn overlaps(&self, other: &Self) -> bool {
        let size = self.size.max(other.size);
        self.pci / size == other.pci / size
    }
}

/// Where the `len` bytes at `address` are on the other side of a window of `size` bytes
/// that leads from `from` to `to`, if it covers them all.
fn moved(address: u64, len: u64, from: u64, to: u64, size: u64) -> Option<u64> {
    let offset = address.checked_sub(from)?;
    let end = offset.checked_add(len)?;
    (end <= size).then(|| to.checked_add(offset))?
}

/// The ranges of RP1's own addresses that lead to PCI, in the tree's order.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DmaRanges([Option<RangeMapping>; DMA_RANGES]);

impl DmaRanges {
    /// Read the ranges from the tree.  A tree without them gives none, and then no device
    /// in RP1 is given memory.
    pub fn new(dt: &DeviceTree) -> Self {
        let ranges = find_rp1(dt).into_iter().flat_map(|rp1| dt.bus_range_iter(rp1, "dma-ranges"));
        let mut found = ranges.filter_map(|bus_range| match bus_range {
            BusRange {
                spaces: Some((_, BusSpace::PCI_MEMORY_32 | BusSpace::PCI_MEMORY_64)),
                range: Range::Translated(range),
            } => Some(range),
            _ => None,
        });
        Self(array::from_fn(|_| found.next()))
    }

    /// The address by which a device in RP1 reaches `memory`, all of which one of the root
    /// complex's `inbound` windows and one of these ranges have to cover.
    ///
    /// The tree has two of these for memory, and the first counts.  It leaves RP1 as the
    /// same PCI address, which is how the datasheet has RP1 pass on addresses below
    /// 512 GiB.  The other would have to be changed on the way, by something that nothing
    /// here sets up.
    fn device_address(&self, inbound: &[Option<Inbound>], memory: PhysRange) -> Result<u64> {
        let len = memory.size() as u64;
        self.0
            .iter()
            .flatten()
            .find_map(|range| {
                let RangeMapping { child_bus_addr, parent_bus_addr, len: size } = *range;
                inbound
                    .iter()
                    .flatten()
                    .filter_map(|window| window.pci_address(memory.start.addr(), len))
                    .find_map(|pci| moved(pci, len, parent_bus_addr, child_bus_addr, size))
            })
            .ok_or("rp1 can't reach the memory")
    }
}

fn join(low: u32, high: u32) -> u64 {
    u64::from(high) << 32 | u64::from(low)
}

/// The low 12 bits of the first and the last MiB of a range, as both the
/// outbound windows and ROOT_MEMORY_RANGE hold them.
fn range_register(first: u64, last: u64) -> u32 {
    ((first & 0xfff) << 4 | (last & 0xfff) << 20) as u32
}

fn link_is_up(status: u32) -> bool {
    status & PCIE_STATUS_UP == PCIE_STATUS_UP
}

/// The root port's primary, secondary and subordinate bus numbers.
fn bus_numbers(reg: u32) -> [u8; 3] {
    let [primary, secondary, subordinate, _] = reg.to_le_bytes();
    [primary, secondary, subordinate]
}

/// The value of ROOT_BUS_NUMBERS that has the root port on bus 0 forward to the
/// device's bus, given the register's present value.
fn with_device_bus(reg: u32) -> u32 {
    reg & !ROOT_BUS_NUMBERS_MASK | u32::from_le_bytes([0, DEVICE_BUS, DEVICE_BUS, 0])
}

/// The link's speed code and its width in lanes.
fn link_speed_width(reg: u32) -> (u32, u32) {
    (reg >> 16 & 0xf, reg >> 20 & 0x3f)
}

/// Where the CPU finds the page at `pci`, through any of `windows`.
fn page_physrange(windows: &[Option<Outbound>], pci: u64) -> Option<PhysRange> {
    let cpu = windows.iter().flatten().find_map(|w| w.translate(pci, PAGE_SIZE_4K as u64))?;
    let start = PhysAddr::new(cpu);
    start.is_multiple_of(PAGE_SIZE_4K as u64).then(|| PhysRange::with_pa_len(start, PAGE_SIZE_4K))
}

/// A BAR of RP1's, by its PCI address.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Bar {
    pci: u64,
    size: u32,
}

impl Bar {
    fn end(&self) -> u64 {
        self.pci.saturating_add(u64::from(self.size))
    }
}

/// What the device tree says about the link to RP1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Layout {
    outbound: Outbound,

    /// The inbound windows, from window 1 on.
    inbound: [Option<Inbound>; INBOUND_WINDOWS],

    /// The PCI address of RP1's peripherals, where the range for RP1 starts.
    peripherals: u64,

    /// The PCI address of RP1's shared SRAM.
    sram: u64,

    /// Where the range for RP1 ends.
    rp1_end: u64,
}

impl Layout {
    /// Read the layout from the tree, given the root complex's node.
    fn new(dt: &DeviceTree, rc: Node) -> Result<Self> {
        let outbound = memory_ranges(dt, rc, "ranges")
            .find(|(space, _)| *space == BusSpace::PCI_MEMORY_32)
            .ok_or("no 32-bit memory range in the tree")?;

        let rp1 = find_rp1(dt).ok_or("no rp1 in the tree")?;
        let range = dt
            .bus_range_iter(rp1, "ranges")
            .find_map(|bus_range| match (bus_range.spaces, bus_range.range) {
                (Some((_, BusSpace::PCI_MEMORY_32)), Range::Translated(range)) => Some(range),
                _ => None,
            })
            .ok_or("no range for rp1 in the tree")?;
        let sram = dt
            .children(&rp1)
            .find(|node| dt.node_is_compatible(node, RP1_SRAM))
            .and_then(|node| dt.property_reg_iter(node).next())
            .and_then(|reg| reg.addr.checked_sub(range.child_bus_addr))
            .filter(|offset| *offset < range.len)
            .and_then(|offset| range.parent_bus_addr.checked_add(offset))
            .ok_or("no rp1 sram in the tree")?;

        Ok(Self {
            outbound: Outbound::from_range(&outbound.1)?,
            inbound: inbound_windows(memory_ranges(dt, rc, "dma-ranges").map(|(_, range)| range))?,
            peripherals: range.parent_bus_addr,
            sram,
            rp1_end: range.parent_bus_addr.checked_add(range.len).ok_or("rp1's range is bad")?,
        })
    }

    /// Where RP1's BARs go, given their sizes: BAR1 is the peripherals and BAR2
    /// the shared SRAM, where the tree has them, and BAR0 goes above both.
    fn place_bars(&self, sizes: [Option<u32>; NUM_BARS]) -> Result<[Bar; 3]> {
        let [Some(size0), Some(size1), Some(size2), None, None, None] = sizes else {
            return Err("rp1 doesn't have the three bars expected");
        };
        let bar1 = Bar { pci: self.peripherals, size: size1 };
        let bar2 = Bar { pci: self.sram, size: size2 };
        let above = bar1.end().max(bar2.end());
        let pci = above.checked_next_multiple_of(u64::from(size0)).ok_or("no room for bar 0")?;
        let bars = [Bar { pci, size: size0 }, bar1, bar2];

        for bar in &bars {
            let size = u64::from(bar.size);
            if !size.is_power_of_two() || !bar.pci.is_multiple_of(size) {
                return Err("an rp1 bar wouldn't be at a multiple of its size");
            }
            if self.outbound.translate(bar.pci, size).is_none() {
                return Err("an rp1 bar doesn't fit the outbound window");
            }
        }
        let (first, second) = if bar1.pci <= bar2.pci { (bar1, bar2) } else { (bar2, bar1) };
        if first.end() > second.pci {
            return Err("rp1's bars would overlap");
        }
        if first.pci > self.peripherals
            || first.end() < second.pci.min(self.rp1_end)
            || second.end() < self.rp1_end
        {
            return Err("rp1's bars don't cover its range in the tree");
        }
        Ok(bars)
    }
}

/// The ranges of PCI memory in the property `name` of the root complex's node,
/// each with its space.
pub fn memory_ranges<'a>(
    dt: &'a DeviceTree,
    rc: Node,
    name: &'a str,
) -> impl Iterator<Item = (BusSpace, RangeMapping)> + 'a {
    dt.bus_range_iter(rc, name).filter_map(|bus_range| match (bus_range.spaces, bus_range.range) {
        (
            Some((space @ (BusSpace::PCI_MEMORY_32 | BusSpace::PCI_MEMORY_64), _)),
            Range::Translated(range),
        ) => Some((space, range)),
        _ => None,
    })
}

/// The inbound windows for `ranges`, in the same order.
fn inbound_windows(
    ranges: impl Iterator<Item = RangeMapping>,
) -> Result<[Option<Inbound>; INBOUND_WINDOWS]> {
    let mut windows = [None; INBOUND_WINDOWS];
    for (n, range) in ranges.enumerate() {
        let window = Inbound::from_range(&range)?;
        if windows.iter().flatten().any(|other| window.overlaps(other)) {
            return Err("inbound ranges in the tree overlap");
        }
        *windows.get_mut(n).ok_or("too many inbound ranges in the tree")? = Some(window);
    }
    if windows[0].is_none() {
        return Err("no inbound ranges in the tree");
    }
    Ok(windows)
}

/// The link the device tree asks for.
#[derive(Debug, PartialEq, Eq)]
struct LinkGoal {
    /// The speed code, where 2 is 5 GT/s.
    speed: u32,
    lanes: u32,
}

impl LinkGoal {
    fn new(dt: &DeviceTree, rc: Node) -> Result<Self> {
        let speed = property_u32(dt, rc, "max-link-speed")
            .filter(|speed| (1..=LINK_CAPABILITY_SPEED).contains(speed))
            .ok_or("no valid link speed in the tree")?;
        let lanes = property_u32(dt, rc, "num-lanes")
            .filter(|lanes| matches!(lanes, 1 | 2 | 4 | 8 | 16))
            .ok_or("no valid link width in the tree")?;
        Ok(Self { speed, lanes })
    }
}

/// Where the root complex's resets are.
#[derive(Debug, PartialEq)]
struct ResetPlaces {
    rescal: PhysRange,

    /// The reset controller that has the bridge's line, and the line.
    bridge: PhysRange,
    line: usize,
}

impl ResetPlaces {
    fn new(dt: &DeviceTree, rc: Node) -> Result<Self> {
        let (node, _) = find_reset(dt, rc, "rescal")
            .filter(|(node, line)| dt.node_is_compatible(node, RESCAL_COMPATIBLE) && line.is_none())
            .ok_or("no rescal reset in the tree")?;
        let rescal = dt
            .node_reg(node, 0)
            .filter(|range| range.size() >= RESCAL_STATUS + 4)
            .ok_or("the rescal reset has too few registers in the tree")?;

        let (node, line) = find_reset(dt, rc, "bridge")
            .filter(|(node, _)| dt.node_is_compatible(node, BRIDGE_RESET_COMPATIBLE))
            .and_then(|(node, line)| Some((node, line? as usize)))
            .ok_or("no bridge reset in the tree")?;
        let bank_end = (line / RESET_BANK_LINES + 1) * RESET_BANK_LEN;
        let bridge = dt
            .node_reg(node, 0)
            .filter(|range| range.size() >= bank_end)
            .ok_or("the bridge's reset line has no registers in the tree")?;
        Ok(Self { rescal, bridge, line })
    }
}

/// The controller of the reset `name` of `node`, and which of its lines it is, or
/// `None` for a controller that has only the one.
fn find_reset(dt: &DeviceTree, node: Node, name: &str) -> Option<(Node, Option<u32>)> {
    let names = dt.property(&node, "reset-names")?;
    let resets = dt.property(&node, "resets")?;
    let mut cells = dt.property_value_as_u32_iter(&resets);
    for reset_name in dt.property_value_bytes(&names)?.split(|b| *b == 0) {
        let controller = dt.node_by_phandle(cells.next()?)?;
        let line = match property_u32(dt, controller, "#reset-cells")? {
            0 => None,
            1 => Some(cells.next()?),
            _ => return None,
        };
        if reset_name == name.as_bytes() {
            return Some((controller, line));
        }
    }
    None
}

fn property_u32(dt: &DeviceTree, node: Node, name: &str) -> Option<u32> {
    dt.property(&node, name).and_then(|prop| dt.property_value_as_u32(&prop))
}

/// All that the device tree says, worked out before the first register is
/// touched.
struct Plan {
    layout: Layout,
    link: LinkGoal,
    resets: ResetPlaces,

    /// The size code of the memory that the device reaches.
    memory_size_code: u32,
}

impl Plan {
    fn new(dt: &DeviceTree, rc: Node) -> Result<Self> {
        let layout = Layout::new(dt, rc)?;
        let memory = layout.inbound[1].ok_or("no inbound range for memory in the tree")?;
        Ok(Self {
            layout,
            link: LinkGoal::new(dt, rc)?,
            resets: ResetPlaces::new(dt, rc)?,
            memory_size_code: memory.size_code(),
        })
    }
}

/// Wait for `ns` nanoseconds.  A write that the time counts from must have been
/// read back.
fn delay(wait: &Wait<'_>, ns: u64) {
    wait(ns, &mut || false);
}

/// The root complex's resets, which are two blocks of registers outside it.
/// Each operation ends with a completed read of the last register written or its
/// status, so what follows can touch another block.
struct Resets<R> {
    rescal: R,
    bridge: R,
    line: usize,
}

impl<R: Registers> Resets<R> {
    /// Hold the bridge in reset, or release it.  The status shows that the write
    /// has arrived.  The registers written aren't read, since what that gives
    /// isn't known.
    fn set_bridge(&self, asserted: bool, wait: &Wait<'_>) -> Result<()> {
        let bank = self.line / RESET_BANK_LINES * RESET_BANK_LEN;
        let bit = 1 << (self.line % RESET_BANK_LINES);
        let (reg, failed) = if asserted {
            (RESET_ASSERT, "the bridge doesn't go into reset")
        } else {
            (RESET_RELEASE, "the bridge doesn't come out of reset")
        };
        self.bridge.write32(bank + reg, bit);
        let done = wait(RESET_LIMIT_NS, &mut || {
            (self.bridge.read32(bank + RESET_STATUS) & bit != 0) == asserted
        });
        complete_accesses();
        if done { Ok(()) } else { Err(failed) }
    }

    /// Run the rescal reset.  The bridge must be out of reset.
    fn rescal(&self, wait: &Wait<'_>) -> Result<()> {
        let idle = self.rescal.read32(RESCAL_START) & !RESCAL_BIT;
        self.rescal.write32_and_wait(RESCAL_START, idle | RESCAL_BIT);
        let done =
            wait(RESCAL_LIMIT_NS, &mut || self.rescal.read32(RESCAL_STATUS) & RESCAL_BIT != 0);
        self.rescal.write32_and_wait(RESCAL_START, idle);
        if done { Ok(()) } else { Err("the rescal reset doesn't finish") }
    }

    /// Take the bridge through a reset, which clears the root complex's registers
    /// and holds the device in reset.  The bridge is released first, because
    /// rescal needs that and the firmware may have left it held.
    fn reset(&self, wait: &Wait<'_>) -> Result<()> {
        self.set_bridge(false, wait)?;
        self.rescal(wait)?;
        self.set_bridge(true, wait)?;
        delay(wait, BRIDGE_RESET_NS);
        self.set_bridge(false, wait)
    }
}

/// One root complex.  Its config space is that of the one device below it, and
/// [`Rc::root`] gives the root port's own.
///
/// Its registers, config space included, are one block of device memory, so
/// accesses to them reach it in program order.  A write to the device's config
/// space is known to have arrived once the same register has been read back,
/// which the operations in [`port::pci`] do.  An access through a window is to
/// other addresses, and nothing orders it after those: see [`Rc::map_page`].
struct Rc<R> {
    regs: R,
}

impl Rc<Mmio> {
    fn new(dt: &DeviceTree, node: Node) -> Result<Self> {
        let range = dt.node_reg(node, 0).ok_or("no registers in the device tree")?;
        if range.size() < REGS_LEN {
            return Err("too few registers in the device tree");
        }
        let range = PhysRange::with_pa_len(range.start, REGS_LEN);
        Ok(Self { regs: map_device_register(range, vm::PageSize::Page4K)? })
    }
}

impl<R: Registers> Rc<R> {
    fn check_link(&self) -> Result<()> {
        if link_is_up(self.regs.read32(PCIE_STATUS)) { Ok(()) } else { Err("the link is down") }
    }

    fn root(&self) -> RootPort<'_, R> {
        RootPort(self)
    }

    /// Check that the device's config register `reg` can be used, and point
    /// CONFIG_DATA at the device.
    fn select_device(&self, reg: usize) -> Result<()> {
        check_register(reg)?;
        let [_, secondary, subordinate] = bus_numbers(self.root().read32(ROOT_BUS_NUMBERS)?);
        if secondary != DEVICE_BUS || subordinate < DEVICE_BUS {
            return Err("the root port doesn't forward to the device");
        }
        self.regs.write32(CONFIG_INDEX, DEVICE_INDEX);
        Ok(())
    }

    fn outbound(&self) -> [Option<Outbound>; OUTBOUND_WINDOWS] {
        array::from_fn(|n| {
            Outbound::decode(Outbound::registers(n).map(|reg| self.regs.read32(reg)))
        })
    }

    /// Inbound window `n`, counted from 1.
    fn inbound(&self, n: usize) -> Result<Option<Inbound>> {
        Inbound::decode(Inbound::registers(n).map(|reg| self.regs.read32(reg)))
    }

    /// Write a window's registers in order.  The first ones close it, so it is
    /// never open at a mixture of its old and new addresses.
    fn close<const N: usize>(&self, registers: [usize; N], closed: [u32; N]) {
        for (reg, value) in registers.into_iter().zip(closed) {
            self.regs.write32(reg, value);
        }
    }

    /// Write a closed window's registers, in the opposite order to
    /// [`Rc::close`], so that the last write opens it.
    fn open<const N: usize>(&self, registers: [usize; N], values: [u32; N]) {
        for (reg, value) in registers.into_iter().zip(values).rev() {
            self.regs.write32(reg, value);
        }
    }

    /// Close every window, then open those of `layout`.
    fn set_windows(&self, layout: &Layout) {
        for n in 0..OUTBOUND_WINDOWS {
            self.close(Outbound::registers(n), Outbound::CLOSED);
        }
        for n in 1..=INBOUND_WINDOWS {
            self.close(Inbound::registers(n), Inbound::CLOSED);
        }
        self.open(Outbound::registers(0), layout.outbound.encode());
        for (n, window) in (1..).zip(layout.inbound.iter().flatten()) {
            self.open(Inbound::registers(n), window.encode());
        }
    }

    /// Print the open windows as they read back, and check that they are those
    /// of `layout`.
    fn check_windows(&self, layout: &Layout) -> Result<()> {
        let outbound = self.outbound();
        for (n, window) in outbound.iter().enumerate() {
            if let Some(Outbound { pci, cpu, size }) = window {
                println!("pcie: outbound {n}: cpu {cpu:#x} to pci {pci:#x}, size {size:#x}");
            }
        }
        let mut matches = outbound == [Some(layout.outbound), None, None, None];
        for (n, expected) in (1..).zip(layout.inbound) {
            let window = self.inbound(n)?;
            if let Some(Inbound { pci, cpu, size }) = window {
                println!("pcie: inbound {n}: pci {pci:#x} to cpu {cpu:#x}, size {size:#x}");
            }
            matches &= window == expected;
        }
        if matches { Ok(()) } else { Err("the windows don't read back as written") }
    }

    /// Map the page of the device at the PCI address `pci`, through a window
    /// that reads back as open there.  The barrier completes that read, and so
    /// every register write before it, ahead of any access to the page.
    fn map_page(&self, pci: u64) -> Result<R> {
        self.check_link()?;
        let range = page_physrange(&self.outbound(), pci).ok_or("no outbound window covers it")?;
        complete_accesses();
        self.regs.map(range)
    }

    /// Reset the root complex and the device, and bring the link up.  The root
    /// complex isn't touched until its bridge is out of reset, because what an
    /// access does before that isn't known.  Each write that a wait counts from is
    /// read back before it.
    fn bring_up(&self, resets: &Resets<R>, plan: &Plan, wait: &Wait<'_>) -> Result<()> {
        resets.reset(wait)?;

        self.change(HARD_DEBUG, HARD_DEBUG_SERDES_OFF, 0, "the serdes doesn't power up")?;
        delay(wait, SERDES_POWER_UP_NS);

        let memory = plan.memory_size_code << MISC_CTRL_MEMORY_SHIFT;
        self.change(
            MISC_CTRL,
            MISC_CTRL_BURST | MISC_CTRL_MEMORY,
            MISC_CTRL_ON | MISC_CTRL_BURST_512 | memory,
            "misc_ctrl didn't take a write",
        )?;
        self.offer_link(&plan.link);
        self.set_bits(CLASS_CODE, CLASS_CODE_MASK, CLASS_CODE_BRIDGE);
        self.change(
            INBOUND_BYTE_ORDER,
            INBOUND_BYTE_ORDER_WINDOW_2,
            0,
            "the byte order didn't take a write",
        )?;

        for (register, value) in PHY_CLOCK {
            self.write_phy(register, value, wait)?;
        }
        delay(wait, PHY_CLOCK_SETTLE_NS);
        self.set_bits(CLOCK_PERIOD, CLOCK_PERIOD_MASK, CLOCK_PERIOD_54_MHZ);

        self.change(PCIE_CTRL, 0, PCIE_CTRL_PERST_N, "perst# isn't released")?;
        delay(wait, PERST_SETTLE_NS);
        if !wait(LINK_LIMIT_NS, &mut || self.check_link().is_ok()) {
            return Err("the link doesn't come up");
        }
        self.change(HARD_DEBUG, HARD_DEBUG_CLKREQ, 0, "the clkreq# mode didn't take a write")
    }

    /// Have the root port offer the speed and width of `link`, and no power
    /// saving.
    fn offer_link(&self, link: &LinkGoal) {
        let width = link.lanes << LINK_CAPABILITY_WIDTH.trailing_zeros();
        let changed = self.regs.read32(LINK_CAPABILITY) & LINK_CAPABILITY_WIDTH != width;
        self.set_bits(
            LINK_CAPABILITY,
            LINK_CAPABILITY_SPEED | LINK_CAPABILITY_WIDTH | LINK_CAPABILITY_L0S,
            link.speed | width,
        );
        if changed {
            self.set_bits(LINK_WIDTH, 0, LINK_WIDTH_CHANGED);
        }
        self.set_bits(
            ROOT_LINK_CONTROL_2,
            ROOT_LINK_CONTROL_2_STATUS | ROOT_LINK_CONTROL_2_SPEED,
            link.speed,
        );
    }

    fn write_phy(&self, register: u32, value: u32, wait: &Wait<'_>) -> Result<()> {
        self.regs.write32_and_wait(PHY_ADDRESS, register);
        self.regs.write32(PHY_WRITE, PHY_WRITE_START | value);
        if wait(PHY_WRITE_LIMIT_NS, &mut || self.regs.read32(PHY_WRITE) & PHY_WRITE_START == 0) {
            Ok(())
        } else {
            Err("a write to the phy doesn't finish")
        }
    }

    /// Wait until the device answers config reads, which it may put off for a time
    /// after its reset.
    fn wait_for_answer(&mut self, wait: &Wait<'_>) -> Result<()> {
        let mut answers = Ok(false);
        wait(ANSWER_LIMIT_NS, &mut || {
            answers = self.answers();
            answers != Ok(false)
        });
        if answers? { Ok(()) } else { Err("the device doesn't answer") }
    }

    /// Move RP1 to where `layout` has it, and check that it answers there.  RP1
    /// answers nowhere from before its BARs change until the windows lead to
    /// its new place.  It is left unable to start accesses of its own.  Returns
    /// where its BARs are.
    fn place_rp1(&mut self, layout: &Layout, wait: &Wait<'_>) -> Result<[Bar; 3]> {
        self.check_link()?;
        let mut root = self.root();
        let (speed, width) = link_speed_width(root.read32(ROOT_LINK)?);
        println!("pcie: link: speed {speed}, width {width}");
        let buses = with_device_bus(root.read32(ROOT_BUS_NUMBERS)?);
        root.write32(ROOT_BUS_NUMBERS, buses)?;

        self.wait_for_answer(wait)?;
        let id = self.id()?;
        println!("pcie: device: {:04x}:{:04x}", id.vendor, id.device);
        if id != RP1 {
            return Err("the device is not an rp1");
        }
        self.change_command(COMMAND_MEMORY | COMMAND_MASTER, 0)?;
        let bars = layout.place_bars(self.bar_sizes()?)?;
        for (n, bar) in bars.iter().enumerate() {
            let address = u32::try_from(bar.pci).map_err(|_| "an rp1 bar is above 4 gib")?;
            self.place_bar(n, address)?;
            println!("pcie: bar {n}: pci {address:#x}, size {:#x}", bar.size);
        }
        report_msix(self)?;

        let mut root = self.root();
        root.write32(ROOT_MEMORY_RANGE, layout.outbound.root_memory_range())?;
        root.change_command(0, COMMAND_MEMORY | COMMAND_MASTER)?;
        self.set_windows(layout);
        self.check_windows(layout)?;

        self.change_command(0, COMMAND_MEMORY)?;
        let [_, peripherals, _] = bars;
        let chip = self.map_page(peripherals.pci)?.read32(RP1_CHIP);
        println!("pcie: rp1: chip {chip:#010x}");
        if chip == RP1_CHIP_ID { Ok(bars) } else { Err("rp1 has the wrong chip id") }
    }

    /// Turn the device's bus mastering off, if the link is up.  Without a link it reaches no
    /// memory, and its config space may not be read, which [`Rc::select_device`] refuses.
    fn keep_device_from_memory(&mut self) -> Result<()> {
        self.change_command(COMMAND_MASTER, 0)
    }

    /// Turn the bits `off` of a register off and the bits `on` on, and wait until
    /// the write has arrived.  Returns what the register then reads.
    fn set_bits(&self, reg: usize, off: u32, on: u32) -> u32 {
        self.regs.write32_and_wait(reg, self.regs.read32(reg) & !off | on)
    }

    /// As [`Rc::set_bits`], and give the error `failed` unless the bits read back.
    fn change(&self, reg: usize, off: u32, on: u32, failed: &'static str) -> Result<()> {
        if self.set_bits(reg, off, on) & (off | on) == on { Ok(()) } else { Err(failed) }
    }
}

impl<R: Registers> ConfigSpace for Rc<R> {
    /// Reading the device's config space faults the CPU if the link is down, and
    /// may if the root port doesn't forward to the device's bus.
    fn read32(&mut self, reg: usize) -> Result<u32> {
        self.select_device(reg)?;
        Ok(self.regs.read32(CONFIG_DATA + reg))
    }

    fn write32(&mut self, reg: usize, value: u32) -> Result<()> {
        self.select_device(reg)?;
        self.regs.write32(CONFIG_DATA + reg, value);
        Ok(())
    }
}

/// The root port's own config space, at the start of the root complex's
/// registers.
struct RootPort<'a, R>(&'a Rc<R>);

impl<R: Registers> ConfigSpace for RootPort<'_, R> {
    fn read32(&mut self, reg: usize) -> Result<u32> {
        check_register(reg)?;
        self.0.check_link()?;
        Ok(self.0.regs.read32(reg))
    }

    fn write32(&mut self, reg: usize, value: u32) -> Result<()> {
        check_register(reg)?;
        self.0.check_link()?;
        self.0.regs.write32(reg, value);
        Ok(())
    }
}

/// Print where the device's MSI-X capability and its table are.
fn report_msix(device: &mut impl ConfigSpace) -> Result<()> {
    let Some(Msix { reg, vectors, enabled, table_bar, table_offset }) = device.msix()? else {
        println!("pcie: msi-x: no capability");
        return Ok(());
    };
    println!(
        "pcie: msi-x: at {reg:#x}, {vectors} vectors, enabled {}, table in bar {table_bar} at {table_offset:#x}",
        u8::from(enabled),
    );
    Ok(())
}

/// RP1, once it is where the device tree has it, with what its interrupts need
/// of the link.  This is the only access to its config space.
pub struct Rp1<R = Mmio> {
    rc: Rc<R>,
    bars: [Bar; 3],
    inbound: [Option<Inbound>; INBOUND_WINDOWS],

    /// A device in it may still use memory that the firmware gave it.
    kept_from_memory: bool,
}

impl<R: Registers> Rp1<R> {
    /// Bring up the link to RP1 and place it.  All registers are mapped before
    /// the first is touched.  `wait` is [`timer::wait_for`].
    fn new(mut rc: Rc<R>, plan: &Plan, wait: &Wait<'_>) -> Result<Self> {
        let resets = Resets {
            rescal: rc.regs.map(plan.resets.rescal)?,
            bridge: rc.regs.map(plan.resets.bridge)?,
            line: plan.resets.line,
        };
        rc.bring_up(&resets, plan, wait)?;
        let bars = rc.place_rp1(&plan.layout, wait)?;
        Ok(Self { rc, bars, inbound: plan.layout.inbound, kept_from_memory: false })
    }

    /// The CPU address of RP1's peripherals.
    pub fn peripherals_address(&self) -> Option<u64> {
        let [_, Bar { pci, size }, _] = self.bars;
        let windows = self.rc.outbound();
        windows.iter().flatten().find_map(|window| window.translate(pci, u64::from(size)))
    }

    /// Map the page of RP1's peripherals at `offset`.
    pub fn map_peripherals(&self, offset: u64) -> Result<R> {
        let [_, peripherals, _] = self.bars;
        if offset >= u64::from(peripherals.size) {
            return Err("no such rp1 peripheral");
        }
        self.rc.map_page(peripherals.pci + offset)
    }

    /// Map the registers of a device in RP1, which are at `range` by the device
    /// tree.  They must be among RP1's peripherals.
    pub fn map_device(&self, range: PhysRange) -> Result<R> {
        self.rc.check_link()?;
        let [_, peripherals, _] = self.bars;
        let start = self.peripherals_address().ok_or("no outbound window covers rp1")?;
        let end = start + u64::from(peripherals.size);
        if range.start.addr() < start || range.end.addr() > end || range.end <= range.start {
            return Err("the device is not among rp1's peripherals");
        }
        complete_accesses();
        self.rc.regs.map(range)
    }

    pub fn msix(&mut self) -> Result<Msix> {
        self.rc.msix()?.ok_or("rp1 has no msi-x capability")
    }

    pub fn map_msix_table(&self, msix: &Msix) -> Result<R> {
        let bar = self.bars.get(msix.table_bar).ok_or("rp1's msi-x table is in no known bar")?;
        let offset = u64::from(msix.table_offset);
        let len = msix.table_len();
        if len > PAGE_SIZE_4K || offset + len as u64 > u64::from(bar.size) {
            return Err("rp1's msi-x table doesn't fit its bar or a page");
        }
        self.rc.map_page(bar.pci + offset)
    }

    pub fn enable_msix(&mut self, msix: &Msix) -> Result<()> {
        self.rc.set_msix(msix, true)
    }

    /// The CPU address that RP1 reaches at the PCI address `pci`.
    pub fn inbound_address(&self, pci: u64) -> Option<u64> {
        self.inbound.iter().flatten().find_map(|window| window.translate(pci))
    }

    /// The address by which a device in RP1 reaches `memory`, an error if it can't reach
    /// all of it.  `ranges` are RP1's in the tree.
    pub fn device_address(&self, ranges: &DmaRanges, memory: PhysRange) -> Result<u64> {
        ranges.device_address(&self.inbound, memory)
    }

    /// Have [`Rp1::set_bus_master`] refuse to let RP1 start accesses from now on.
    pub fn keep_from_memory(&mut self) {
        self.kept_from_memory = true;
    }

    /// Let RP1 start accesses of its own, or stop it.  They are its messages and the DMA
    /// of every device in it, so [`crate::rp1`] keeps account of who needs them.
    pub fn set_bus_master(&mut self, on: bool) -> Result<()> {
        if on && self.kept_from_memory {
            return Err("rp1 is kept from memory, as a device in it may still run");
        }
        let (off, on) = if on { (0, COMMAND_MASTER) } else { (COMMAND_MASTER, 0) };
        self.rc.change_command(off, on)
    }
}

/// The root port and RP1, for programs to read about through the PCI device.  Its
/// root complex is the one [`Rp1`] has.  Both may read the device's config space
/// at any time, because there is only one device to select.
struct Served<R> {
    rc: Rc<R>,
    functions: [devpci::Function; 2],
}

impl<R: Registers> Served<R> {
    fn new(rc: Rc<R>, bars: [Bar; 3]) -> Self {
        let root = devpci::Function { bus: 0, device: 0, function: 0, bars: [None; NUM_BARS] };
        let mut rp1 = devpci::Function { bus: DEVICE_BUS, ..root };
        for (slot, Bar { pci, size }) in rp1.bars.iter_mut().zip(bars) {
            *slot = Some(devpci::Bar { address: pci, size: size.into() });
        }
        Self { rc, functions: [root, rp1] }
    }
}

impl<R: Registers + Sync> devpci::Bus for Served<R> {
    fn functions(&self) -> &[devpci::Function] {
        &self.functions
    }

    fn read32(&self, n: usize, reg: usize) -> Result<u32> {
        self.rc.check_link()?;
        if n == 0 {
            return self.rc.root().read32(reg);
        }
        self.rc.select_device(reg)?;
        Ok(self.rc.regs.read32(CONFIG_DATA + reg))
    }
}

/// What the PCI device serves, once [`serve`] was called.
static SERVED: Once<Served<Mmio>> = Once::new();

/// Whether the link to RP1 is up, so that RP1's registers can be read, and RP1 can reach
/// memory.  Takes no lock.
pub fn rp1_answers() -> bool {
    SERVED.get().is_some_and(|served| served.rc.check_link().is_ok())
}

/// Stop RP1's accesses to memory, and with them its messages, because the kernel ends.
///
/// This takes no lock, so that it works in a kernel that hangs, and goes past the account
/// that [`crate::rp1`] keeps.  So only a kernel that needs no interrupt of RP1's any more may
/// call it.  With several CPUs one that attaches a source or allocates memory at the same
/// time may turn them on again.
pub fn stop_rp1() -> Result<()> {
    let served = SERVED.get().ok_or("there is no rp1")?;
    Rc { regs: served.rc.regs }.keep_device_from_memory()
}

/// Have the PCI device serve the root port and RP1.
pub fn serve(rp1: &Rp1) {
    if let Ok(served) = SERVED.set(Served::new(Rc { regs: rp1.rc.regs }, rp1.bars)) {
        devpci::register(served);
    }
}

/// RP1's node, which has no name of its own to look for.
pub fn find_rp1(dt: &DeviceTree) -> Option<Node> {
    dt.parent(&dt.find_compatible(RP1_PART).next()?)
}

/// The enabled root complex that RP1 is behind.  The firmware can enable the one
/// for the NVMe drive too, which comes first in the tree.
pub fn find(dt: &DeviceTree) -> Option<Node> {
    successors(find_rp1(dt), |node| dt.parent(node))
        .find(|node| dt.node_is_compatible(node, COMPATIBLE))
        .filter(|node| dt.node_is_enabled(node))
}

/// Bring up the link to RP1 and put RP1 where the device tree says it is.
/// Returns it if it answers there; if not, no address of RP1's may be used.  Does
/// nothing on a machine without the root complex.
pub fn init(dt: &DeviceTree) -> Option<Rp1> {
    let node = find(dt)?;
    let bring_up = || {
        timer::checked_frequency()?;
        let plan = Plan::new(dt, node)?;
        Rp1::new(Rc::new(dt, node)?, &plan, &timer::wait_for)
    };
    bring_up().inspect_err(|msg| println!("pcie: rp1 can't be used: {msg}")).ok()
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::rc::Rc as Shared;
    use std::sync::OnceLock;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");

    /// Window 0 as the firmware leaves it, and a closed one.
    const FIRMWARE_WINDOW: [u32; 5] = [0x1c, 0x3ff0_0000, 0x1c, 0, 0x8000_0000];
    const CLOSED_WINDOW: [u32; 5] = [0, 0x10, 0, 0, 0];

    /// PCIE_STATUS with the link up, and without.
    const LINK_UP: u32 = 0xb0;
    const LINK_DOWN: u32 = 0x80;

    const RESCAL: u64 = 0x10_0011_9500;
    const RESCAL_DONE: u64 = RESCAL + 8;
    const RESCAL_END: u64 = RESCAL + 0x10;

    /// The bank of reset lines that has the bridge's, and its bit there.
    const BRIDGE: u64 = 0x10_0150_4330;
    const BRIDGE_RELEASE: u64 = BRIDGE + 4;
    const BRIDGE_STATUS: u64 = BRIDGE + 8;
    const BRIDGE_END: u64 = BRIDGE + 0x18;
    const BRIDGE_BIT: u32 = 1 << 12;

    /// Under this address, which no register has, the waits are recorded among
    /// the writes, each with its limit in microseconds.
    pub const WAIT: usize = 0xa17;

    /// A time that never comes.
    const NEVER: u64 = u64::MAX;

    /// What the model's registers hold after a reset.  Where the sheet doesn't
    /// say, it is what the driver has to change, with other bits it has to keep.
    const RESET_REGS: [(usize, u32); 8] = [
        (0x00dc, 0x0001_0043),
        (0x0188, 0x0000_000d),
        (0x043c, 0x0110_0000),
        (0x04dc, 0x0000_0c13),
        (0x184c, 0x0000_0164),
        (MISC_CTRL, 0x0830_0001),
        (HARD_DEBUG, 0x0820_0006),
        (PCIE_CTRL, 0x0000_0001),
    ];

    /// RP1's registers for UART0's clock, pins and pads.  At reset a pad neither
    /// drives nor reads its pin.
    const RP1_RESET_REGS: [(u64, u32); 6] = [
        (0x1_8054, 0x1000_0020),
        (0x1_8058, 5),
        (0xd_0074, 0x0000_f09f),
        (0xd_007c, 0x0000_f09f),
        (0xf_003c, 0x9a),
        (0xf_0040, 0x96),
    ];
    const STATUS_AND_COMMAND: u32 = 0x0010_0006;

    /// BAR sizes that fit the tree's range for RP1, which leaves BAR0's open.
    const BAR_SIZES: [u32; 6] = [0x4000, 0x40_0000, 0x1_0000, 0, 0, 0];

    /// RP1's MSI-X table in BAR0, and its interrupt configuration in BAR1.
    const TABLE_LEN: usize = 61 * 16;
    const CONFIGURATION: u64 = 0x10_8008;
    const RAW_STATUS: u64 = 0x10_8108;
    const RAW_STATUS_HIGH: u64 = 0x10_810c;

    const MIP: u64 = 0x10_0013_0000;
    const MIP_END: u64 = MIP + 0xc0;

    /// What the stock tree says, which Miri takes as given, because it reads the
    /// tree too slowly.  Emulation is slow at it too, so it is read once.
    fn stock_plan() -> &'static Plan {
        static PLAN: OnceLock<Plan> = OnceLock::new();
        PLAN.get_or_init(|| {
            if cfg!(miri) {
                return expected_plan();
            }
            let dt = DeviceTree::new(PI500_DTB).unwrap();
            Plan::new(&dt, find(&dt).unwrap()).unwrap()
        })
    }

    /// What the stock tree must say.
    fn expected_plan() -> Plan {
        let inbound = |pci, cpu, size| Some(Inbound { pci, cpu, size });
        let mut windows = [None; INBOUND_WINDOWS];
        windows[0] = inbound(0, 0x1f_0000_0000, 4 << 20);
        windows[1] = inbound(0x10_0000_0000, 0, 64 << 30);
        windows[2] = inbound(0xff_ffff_f000, 0x10_0013_0000, 4096);
        Plan {
            layout: Layout {
                outbound: Outbound { pci: 0, cpu: 0x1f_0000_0000, size: 1 << 32 },
                inbound: windows,
                peripherals: 0,
                sram: 0x40_0000,
                rp1_end: 0x41_0000,
            },
            link: LinkGoal { speed: 2, lanes: 4 },
            resets: ResetPlaces {
                rescal: PhysRange::with_end(0x10_0011_9500, 0x10_0011_9510),
                bridge: PhysRange::with_end(0x10_0150_4318, 0x10_0150_4348),
                line: 44,
            },
            memory_size_code: 21,
        }
    }

    /// As [`stock_plan`], for RP1's own ranges.
    pub fn stock_dma_ranges() -> DmaRanges {
        if cfg!(miri) {
            return expected_dma_ranges();
        }
        DmaRanges::new(&DeviceTree::new(PI500_DTB).unwrap())
    }

    fn expected_dma_ranges() -> DmaRanges {
        DmaRanges([
            Some(mapping(0x10_0000_0000, 0x10_0000_0000, 64 << 30)),
            Some(mapping(0xc0_4000_0000, 0, 0x41_0000)),
            Some(mapping(0, 0x10_0000_0000, 64 << 30)),
            None,
        ])
    }

    fn stock_layout() -> Layout {
        stock_plan().layout
    }

    fn mapping(pci: u64, cpu: u64, len: u64) -> RangeMapping {
        RangeMapping { child_bus_addr: pci, parent_bus_addr: cpu, len }
    }

    /// One of RP1's interrupt sources: its configuration, whether its device
    /// raises it, and whether RP1 waits for an acknowledgement.
    #[derive(Clone, Copy, Default)]
    pub struct Source {
        pub configuration: u32,
        pub raised: bool,
        waiting: bool,
        was_active: bool,

        /// The vector's pending bit.
        pub pending: bool,
    }

    /// A block of registers that a write can be on its way to while an access to
    /// another arrives.
    #[derive(Clone, Copy, Debug, PartialEq)]
    enum Block {
        RootComplex,
        Rescal,
        Bridge,
        Rp1,
        Mip,
    }

    impl Block {
        fn at(cpu: u64) -> Self {
            match cpu {
                RESCAL..RESCAL_END => Self::Rescal,
                BRIDGE..BRIDGE_END => Self::Bridge,
                MIP..MIP_END => Self::Mip,
                _ => Self::Rp1,
            }
        }
    }

    /// A device in RP1 that a test brings with it.  It gets the board's time, and
    /// offsets in BAR1.
    pub trait Peripheral {
        fn read(&mut self, now: u64, offset: u64) -> u32;
        fn write(&mut self, now: u64, offset: u64, value: u32);
    }

    /// The USB controllers' registers, by offset in BAR1.
    const USB: core::ops::Range<u64> = 0x20_0000..0x40_0000;

    /// The Ethernet MAC's.
    const ETHERNET: core::ops::Range<u64> = 0x10_0000..0x10_4000;

    /// The root complex, its resets, RP1 and the MIP as the firmware leaves them,
    /// with the link up.  It checks that each access is one the hardware can take,
    /// and records the writes to the root complex by offset, and others by CPU
    /// address.
    pub struct Board {
        /// The time in nanoseconds, which only [`wait_on`] moves on.
        now: u64,

        /// The blocks with a write that no read has followed.
        unread: Vec<Block>,

        bridge_held: bool,
        rescal_done_at: Option<u64>,

        /// The PHY's registers, when it has done the last write, and whether the
        /// address has been read back.
        phy: Vec<(u32, u32)>,
        phy_done_at: u64,
        phy_address_read: bool,

        /// When the link is up, and when RP1 answers config reads, from the
        /// release of PERST# on.
        link_up_at: u64,
        answers_at: u64,

        /// How long each of these takes, or [`NEVER`].
        rescal_ns: u64,
        phy_ns: u64,
        link_ns: u64,
        answer_ns: u64,

        /// The bridge's line stays as it is.
        bridge_stuck: bool,

        /// RP1's registers but those of its interrupts, by offset in BAR1.
        pub rp1_regs: HashMap<u64, u32>,

        /// RP1's USB controllers, for the tests that use them, and its Ethernet.
        pub usb: Option<Box<dyn Peripheral>>,
        pub ethernet: Option<Box<dyn Peripheral>>,

        pub regs: HashMap<usize, u32>,
        pub config: HashMap<usize, u32>,
        bar_sizes: [u32; 6],
        chip: u32,
        pub writes: Vec<(usize, u32)>,
        chip_reads: usize,

        pub sources: [Source; 64],
        pub table: [u32; TABLE_LEN / 4],

        /// The MIP's registers, and the writes that nothing shows to have arrived.
        pub mip: HashMap<u64, u32>,
        mip_on_its_way: Vec<(u64, u32)>,

        /// The GIC's enabled and pending interrupts.
        pub gic_enabled: Vec<usize>,
        pub gic_pending: Vec<usize>,

        /// Why messages didn't become interrupts, and how many RP1 sent.
        pub lost: Vec<&'static str>,
        pub messages: usize,

        /// Messages sent from now on vanish.
        pub drop_messages: bool,

        /// A message under the vector's mask is sent when that goes, and not lost.
        pub keeps_masked: bool,
    }

    impl Board {
        pub fn new() -> Self {
            let mut regs = HashMap::from([
                (HARD_DEBUG, 0),
                (PCIE_CTRL, PCIE_CTRL_PERST_N),
                (ROOT_LINK, 0x7042_0000),
                (0x4034, 0x3b00_0008),
                (0x40b4, 0x3b00_0001),
            ]);
            regs.extend(Outbound::registers(0).into_iter().zip(FIRMWARE_WINDOW));
            for n in 1..OUTBOUND_WINDOWS {
                regs.extend(Outbound::registers(n).into_iter().zip(CLOSED_WINDOW));
            }
            let config = HashMap::from([
                (0x00, 0x0001_1de4),
                (0x04, STATUS_AND_COMMAND),
                (0x10, 0x8041_0000),
                (0x14, 0x8000_0000),
                (0x18, 0x8040_0000),
                (0x34, 0xb0),
                (0xb0, 0x003c_0011),
                (0xb4, 0),
            ]);
            let (bar_sizes, chip) = (BAR_SIZES, RP1_CHIP_ID);
            Self {
                now: 0,
                unread: vec![],
                bridge_held: false,
                rescal_done_at: None,
                phy: vec![],
                phy_done_at: 0,
                phy_address_read: false,
                link_up_at: 0,
                answers_at: 0,
                rescal_ns: 50_000,
                phy_ns: 2_000,
                link_ns: 120_000_000,
                answer_ns: 300_000_000,
                bridge_stuck: false,
                rp1_regs: RP1_RESET_REGS.into(),
                usb: None,
                ethernet: None,
                regs,
                config,
                bar_sizes,
                chip,
                writes: vec![],
                chip_reads: 0,
                sources: [Source::default(); 64],
                table: [0; TABLE_LEN / 4],
                mip: HashMap::new(),
                mip_on_its_way: vec![],
                gic_enabled: vec![],
                gic_pending: vec![],
                lost: vec![],
                messages: 0,
                drop_messages: false,
                keeps_masked: true,
            }
        }

        pub fn reg(&self, reg: usize) -> u32 {
            self.regs.get(&reg).copied().unwrap_or(0)
        }

        fn config(&self, reg: usize) -> u32 {
            self.config.get(&reg).copied().unwrap_or(0)
        }

        fn outbound(&self, n: usize) -> Option<Outbound> {
            Outbound::decode(Outbound::registers(n).map(|reg| self.reg(reg)))
        }

        /// The board with the bridge held in reset, as the firmware may leave it.
        fn in_reset() -> Self {
            let mut board = Self::new();
            board.hold_bridge();
            board
        }

        /// Reset the root complex, whose registers clear, and with it RP1, as
        /// PERST# is asserted.  What a device in RP1 raises is left to the test.
        fn hold_bridge(&mut self) {
            self.bridge_held = true;
            self.regs = RESET_REGS.into();
            for n in 0..OUTBOUND_WINDOWS {
                self.regs.extend(Outbound::registers(n).into_iter().zip(CLOSED_WINDOW));
            }
            self.phy.clear();
            (self.link_up_at, self.answers_at) = (NEVER, NEVER);

            self.config.insert(0x04, STATUS_AND_COMMAND & !0xffff);
            self.config.insert(0xb0, 0x003c_0011);
            for reg in [0x10, 0x14, 0x18] {
                self.config.insert(reg, 0);
            }
            self.rp1_regs = RP1_RESET_REGS.into();
            self.table = [0; TABLE_LEN / 4];
            for source in &mut self.sources {
                *source = Source { raised: source.raised, ..Source::default() };
            }
        }

        /// Start the link, which comes up if the PHY has been set up.
        fn release_perst(&mut self) {
            let ready = self.reg(HARD_DEBUG) & 1 << 27 == 0
                && self.phy == PHY_CLOCK
                && self.reg(CLOCK_PERIOD) & 0xff == 0x12
                && self.reg(LINK_CAPABILITY) & 0x5ff == 0x42;
            self.link_up_at = if ready { self.now.saturating_add(self.link_ns) } else { NEVER };
            self.answers_at = self.now.saturating_add(self.answer_ns);
            self.regs.insert(ROOT_LINK, 0x7042_0000);
        }

        fn link_is_up(&self) -> bool {
            self.now >= self.link_up_at
        }

        /// Check that no write to another of the resets' or the root complex's
        /// registers can still be on its way.
        fn check_order(&self, block: Block) {
            for other in [Block::Rescal, Block::Bridge, Block::RootComplex] {
                let ordered = block == other || !self.unread.contains(&other);
                assert!(ordered, "{block:?} is accessed with a write to {other:?} on its way");
            }
        }

        fn note_read(&mut self, block: Block) {
            self.check_order(block);
            self.unread.retain(|unread| *unread != block);
        }

        fn note_write(&mut self, block: Block) {
            self.check_order(block);
            if !self.unread.contains(&block) {
                self.unread.push(block);
            }
        }

        pub fn check_all_arrived(&self) {
            assert_eq!(self.unread, []);
        }

        fn read_reset(&mut self, cpu: u64) -> u32 {
            match (Block::at(cpu), cpu) {
                (Block::Rescal, RESCAL) => u32::from(self.rescal_done_at.is_some()),
                (Block::Rescal, RESCAL_DONE) => {
                    u32::from(self.rescal_done_at.is_some_and(|at| self.now >= at))
                }
                (Block::Bridge, BRIDGE_STATUS) => 0x8000_0001 | u32::from(self.bridge_held) << 12,
                _ => panic!("a read of a reset at {cpu:#x}"),
            }
        }

        fn write_reset(&mut self, cpu: u64, value: u32) {
            match (Block::at(cpu), cpu) {
                (Block::Rescal, RESCAL) => {
                    assert!(!self.bridge_held, "rescal with the bridge in reset");
                    let done_at = self.now.saturating_add(self.rescal_ns);
                    self.rescal_done_at = (value & 1 != 0).then_some(done_at);
                }
                (Block::Bridge, BRIDGE | BRIDGE_RELEASE) => {
                    assert_eq!(value, BRIDGE_BIT, "another reset line");
                    match cpu {
                        _ if self.bridge_stuck => {}
                        BRIDGE => self.hold_bridge(),
                        _ => self.bridge_held = false,
                    }
                }
                _ => panic!("a write to a reset at {cpu:#x}"),
            }
        }

        fn check_config_access(&self, reg: usize) {
            assert!(self.link_is_up(), "config access with the link down");
            assert!(reg == 0 || self.now >= self.answers_at, "config access before rp1 answers");
            assert_eq!(self.reg(ROOT_BUS_NUMBERS), 0x01_0100);
            assert_eq!(self.reg(CONFIG_INDEX), 0x10_0000);
        }

        fn read(&mut self, reg: usize) -> u32 {
            self.note_read(Block::RootComplex);
            assert!(!self.bridge_held, "a read of {reg:#x} with the bridge in reset");
            match reg {
                CONFIG_DATA..CONFIG_INDEX => {
                    self.check_config_access(reg - CONFIG_DATA);
                    if self.now < self.answers_at {
                        return 0xffff_0001;
                    }
                    self.config(reg - CONFIG_DATA)
                }
                PCIE_STATUS if self.link_is_up() => LINK_UP,
                PCIE_STATUS => LINK_DOWN,
                PHY_ADDRESS => {
                    self.phy_address_read = true;
                    self.reg(reg)
                }
                PHY_WRITE if self.now < self.phy_done_at => self.reg(reg),
                PHY_WRITE => self.reg(reg) & !(1 << 31),
                _ => self.reg(reg),
            }
        }

        fn write(&mut self, reg: usize, value: u32) {
            self.note_write(Block::RootComplex);
            assert!(!self.bridge_held, "a write to {reg:#x} with the bridge in reset");
            if reg == CONFIG_INDEX {
                self.regs.insert(reg, value);
                return;
            }
            self.writes.push((reg, value));
            if (CONFIG_DATA..CONFIG_INDEX).contains(&reg) {
                self.check_config_access(reg - CONFIG_DATA);
                self.write_config(reg - CONFIG_DATA, value);
                return;
            }
            let before = self.regs.insert(reg, value).unwrap_or(0);
            match reg {
                PHY_ADDRESS => self.phy_address_read = false,
                PHY_WRITE => {
                    assert!(self.phy_address_read && self.now >= self.phy_done_at);
                    assert_ne!(value & 1 << 31, 0);
                    self.phy.push((self.reg(PHY_ADDRESS), value & 0xffff));
                    self.phy_done_at = self.now.saturating_add(self.phy_ns);
                }
                PCIE_CTRL if value & !before & 1 << 2 != 0 => self.release_perst(),
                _ => {}
            }
            let window = self.outbound(0);
            let firmware = Outbound::decode(FIRMWARE_WINDOW);
            let known = [None, firmware, Some(stock_layout().outbound)];
            assert!(known.contains(&window), "{reg:#x} opens {window:x?}");
            for n in 1..OUTBOUND_WINDOWS {
                assert_eq!(self.outbound(n), None);
            }
        }

        fn write_config(&mut self, reg: usize, value: u32) {
            let command = self.config(0x04) & 0xffff;
            let kept = match reg {
                0x04 => {
                    assert_eq!(value >> 16, 0, "a write to the status register");
                    STATUS_AND_COMMAND & 0xffff_0000 | value
                }
                0x10..0x28 => {
                    assert_eq!(command & 0b110, 0, "a bar changed while rp1 answers at it");
                    let size = self.bar_sizes[(reg - 0x10) / 4];
                    if size == 0 { 0 } else { value & !(size - 1) }
                }
                0xb0 => value & 0xc000_0000 | self.config(0xb0) & 0x3fff_ffff,
                _ => panic!("a write to config register {reg:#x}"),
            };
            self.config.insert(reg, kept);
        }

        /// The BAR of RP1's that a CPU address leads to, and the offset there.
        fn rp1_place(&self, cpu: u64) -> (usize, u64) {
            assert!(!self.bridge_held && self.link_is_up(), "rp1 is accessed with the link down");
            let window = self.outbound(0).unwrap();
            let pci = cpu - window.cpu + window.pci;
            assert!(cpu >= window.cpu && cpu - window.cpu < window.size);
            let (range, mib) = (self.reg(ROOT_MEMORY_RANGE), pci >> 20);
            assert!((u64::from(range >> 4 & 0xfff)..=u64::from(range >> 20)).contains(&mib));
            assert_eq!(self.reg(0x04), 0b110, "the root port's command");
            assert_ne!(self.config(0x04) & 0b010, 0, "rp1 doesn't answer");
            (0..3)
                .find_map(|n| {
                    let offset = pci.checked_sub(u64::from(self.config(0x10 + 4 * n)))?;
                    (offset < u64::from(self.bar_sizes[n])).then_some((n, offset))
                })
                .expect("no bar there")
        }

        fn read_memory(&mut self, cpu: u64) -> u32 {
            let block = Block::at(cpu);
            self.note_read(block);
            match block {
                Block::Rescal | Block::Bridge => return self.read_reset(cpu),
                Block::Mip => {
                    for (reg, value) in core::mem::take(&mut self.mip_on_its_way) {
                        self.mip.insert(reg, value);
                    }
                    return self.mip_reg(cpu - MIP);
                }
                _ => {}
            }
            match self.rp1_place(cpu) {
                (0, offset) => self.table[offset as usize / 4],
                (1, 0) => {
                    self.chip_reads += 1;
                    self.chip
                }
                (1, offset @ (RAW_STATUS | RAW_STATUS_HIGH)) => {
                    let first = if offset == RAW_STATUS { 0 } else { 32 };
                    (0..32).map(|n| u32::from(self.is_active(first + n)) << n).sum::<u32>()
                }
                (1, offset @ CONFIGURATION..RAW_STATUS) => {
                    self.sources[(offset - CONFIGURATION) as usize / 4].configuration
                }
                (1, offset) if self.rp1_regs.contains_key(&offset) => self.rp1_regs[&offset],
                (1, offset) if USB.contains(&offset) => {
                    self.usb.as_mut().expect("no usb").read(self.now, offset)
                }
                (1, offset) if ETHERNET.contains(&offset) => {
                    self.ethernet.as_mut().expect("no ethernet").read(self.now, offset)
                }
                place => panic!("a read of rp1 at {place:x?}"),
            }
        }

        fn write_memory(&mut self, cpu: u64, value: u32) {
            self.writes.push((cpu as usize, value));
            let block = Block::at(cpu);
            self.note_write(block);
            match block {
                Block::Rescal | Block::Bridge => return self.write_reset(cpu, value),
                Block::Mip => return self.mip_on_its_way.push((cpu - MIP, value)),
                _ => {}
            }
            match self.rp1_place(cpu) {
                (0, offset) => {
                    let word = offset as usize / 4;
                    self.table[word] = value;
                    let source = &mut self.sources[word / 4];
                    if word % 4 == 3 && value & 1 == 0 && core::mem::take(&mut source.pending) {
                        self.message(word / 4);
                    }
                }
                (1, offset @ CONFIGURATION..RAW_STATUS) => {
                    let n = (offset - CONFIGURATION) as usize / 4;
                    let source = &mut self.sources[n];
                    source.configuration = value & 0b1011;
                    source.waiting &= value & 0b100 == 0;
                    self.look_at(n);
                }
                (1, offset) if self.rp1_regs.contains_key(&offset) => {
                    self.rp1_regs.insert(offset, value);
                }
                (1, offset) if USB.contains(&offset) => {
                    self.usb.as_mut().expect("no usb").write(self.now, offset, value)
                }
                (1, offset) if ETHERNET.contains(&offset) => {
                    self.ethernet.as_mut().expect("no ethernet").write(self.now, offset, value)
                }
                place => panic!("a write to rp1 at {place:x?}"),
            }
        }

        fn mip_reg(&self, reg: u64) -> u32 {
            self.mip.get(&reg).copied().unwrap_or(0)
        }

        fn is_active(&self, n: usize) -> bool {
            self.sources[n].raised || self.sources[n].configuration & 0b10 != 0
        }

        /// Raise or drop a source, as its device does.
        pub fn set_raised(&mut self, n: usize, raised: bool) {
            self.sources[n].raised = raised;
            self.look_at(n);
        }

        /// Send a message if source `n` calls for one: whenever it is active and
        /// not waiting for an acknowledgement, or without IACK_EN when it becomes
        /// active.  An edge while the source is off is gone.
        fn look_at(&mut self, n: usize) {
            let active = self.is_active(n);
            let source = &mut self.sources[n];
            let became_active = active && !source.was_active;
            source.was_active = active;
            let enabled = source.configuration & 1 != 0;
            let acknowledges = source.configuration & 0b1000 != 0;
            if enabled && active && if acknowledges { !source.waiting } else { became_active } {
                source.waiting = acknowledges;
                if self.keeps_masked && self.table[4 * n + 3] & 1 != 0 {
                    source.pending = true;
                } else {
                    self.message(n);
                }
            }
        }

        fn message(&mut self, n: usize) {
            self.messages += 1;
            if let Err(why) = self.send(n) {
                self.lost.push(why);
            }
        }

        /// Follow the message of vector `n` to the GIC.
        fn send(&mut self, n: usize) -> core::result::Result<(), &'static str> {
            let check = |ok, why| if ok { Ok(()) } else { Err(why) };
            let entry = &self.table[4 * n..4 * n + 4];
            check(!self.drop_messages, "dropped")?;
            check(self.config(0xb0) >> 30 == 0b10, "msi-x is off")?;
            check(entry[3] & 1 == 0, "the vector is masked")?;
            check(self.config(0x04) & 0b100 != 0, "rp1 may not start accesses")?;
            check(self.reg(MISC_CTRL) & 1 << 12 != 0, "inbound accesses are off")?;
            check(self.reg(INBOUND_BYTE_ORDER) & 0b1100 == 0, "the byte order is wrong")?;
            let window = self.config_window_3().ok_or("no window")?;
            let to = window.translate(join(entry[0], entry[1])).ok_or("outside the window")?;
            check(to == MIP, "not to the mip")?;

            let data = entry[2] as usize;
            let (word, bit) = ((data as u64) / 32 * 0x10, 1 << (data % 32));
            check(self.mip_reg(0x20 + word) & bit != 0, "the mip has a level")?;
            check(self.mip_reg(0x60 + word) & bit != 0, "the firmware gets it too")?;
            check(self.mip_reg(0x40 + word) & bit == 0, "masked at the mip")?;
            check(self.gic_enabled.contains(&(160 + data)), "disabled at the gic")?;
            if !self.gic_pending.contains(&(160 + data)) {
                self.gic_pending.push(160 + data);
            }
            Ok(())
        }

        fn config_window_3(&self) -> Option<Inbound> {
            Inbound::decode(Inbound::registers(3).map(|reg| self.reg(reg))).unwrap()
        }
    }

    /// The board's registers: the root complex's, or others at a CPU address.
    pub struct FakeRegisters {
        pub board: Shared<RefCell<Board>>,
        at: Option<u64>,
    }

    impl Registers for FakeRegisters {
        fn read32(&self, offset: usize) -> u32 {
            let mut board = self.board.borrow_mut();
            match self.at {
                Some(cpu) => board.read_memory(cpu + offset as u64),
                None => board.read(offset),
            }
        }

        fn write32(&self, offset: usize, value: u32) {
            let mut board = self.board.borrow_mut();
            match self.at {
                Some(cpu) => board.write_memory(cpu + offset as u64, value),
                None => board.write(offset, value),
            }
        }

        fn map(&self, range: PhysRange) -> Result<Self> {
            Ok(Self { board: self.board.clone(), at: Some(range.start.addr()) })
        }
    }

    /// [`timer::wait_for`] on the board's time.  Time passes only once every write
    /// has been read back.
    pub fn wait_on(
        board: &Shared<RefCell<Board>>,
    ) -> impl Fn(u64, &mut dyn FnMut() -> bool) -> bool + use<> {
        let board = board.clone();
        move |limit_ns, done| {
            let end = board.borrow().now + limit_ns;
            board.borrow_mut().writes.push((WAIT, (limit_ns / 1000) as u32));
            loop {
                if done() {
                    return true;
                }
                let mut board = board.borrow_mut();
                assert_eq!(board.unread, [], "a wait starts with a write on its way");
                if board.now >= end {
                    return false;
                }
                board.now += limit_ns / 100;
            }
        }
    }

    /// Run the whole sequence on `board`.
    fn try_init(board: Board) -> (Result<Rp1<FakeRegisters>>, Shared<RefCell<Board>>) {
        let board = Shared::new(RefCell::new(board));
        let rc = Rc { regs: FakeRegisters { board: board.clone(), at: None } };
        let rp1 = Rp1::new(rc, stock_plan(), &wait_on(&board));
        (rp1, board)
    }

    /// RP1 where the tree has it, on a board the firmware left as `board`.
    pub fn placed_rp1(board: Board) -> (Rp1<FakeRegisters>, Shared<RefCell<Board>>) {
        let (rp1, board) = try_init(board);
        board.borrow_mut().writes.clear();
        (rp1.ok().unwrap(), board)
    }

    /// Run the whole sequence on `board`, and return what came of it.
    fn bring_up(board: Board) -> (Result<()>, Board) {
        let (result, board) = try_init(board);
        let result = result.map(|_| ());
        (result, Shared::into_inner(board).unwrap().into_inner())
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn rp1s_root_complex_is_found() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let range = dt.node_reg(find(&dt).unwrap(), 0).unwrap();
        assert_eq!(range.start.addr(), 0x10_0012_0000);
        assert!(range.size() >= REGS_LEN);

        let pi4 = DeviceTree::new(RPI4_DTB).unwrap();
        assert!(find(&pi4).is_none());
        assert!(init(&pi4).is_none());
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_tree_gives_the_layout() {
        assert_eq!(stock_layout(), expected_plan().layout);
        assert_eq!(stock_dma_ranges(), expected_dma_ranges());
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_tree_without_the_ranges_is_an_error() {
        for name in ["dma-ranges\0", "mmio-sram\0"] {
            let mut dtb = PI500_DTB.to_vec();
            for at in 0..dtb.len() - name.len() {
                if dtb[at..].starts_with(name.as_bytes()) {
                    dtb[at] = b'x';
                }
            }
            let dt = DeviceTree::new(&dtb).unwrap();
            assert!(Layout::new(&dt, find(&dt).unwrap()).is_err(), "{name}");
        }
    }

    #[test]
    fn the_link_needs_both_bits() {
        assert!(link_is_up(0xb0));
        for status in [0, 0x80, 0x90, 0xa0] {
            assert!(!link_is_up(status));
        }
    }

    #[test]
    fn root_port_registers_are_split() {
        assert_eq!(link_speed_width(0x7042_ffff), (2, 4));
        assert_eq!(link_speed_width(!0), (15, 63));
        assert_eq!(bus_numbers(0xff03_0201), [1, 2, 3]);
        assert_eq!(with_device_bus(0), 0x0001_0100);
        assert_eq!(with_device_bus(0xff03_0201), 0xff01_0100);
    }

    #[test]
    fn the_firmwares_outbound_window_is_decoded() {
        let window = Outbound::decode(FIRMWARE_WINDOW).unwrap();
        let expected = Outbound { pci: 0x8000_0000, cpu: 0x1c_0000_0000, size: 0x4000_0000 };
        assert_eq!(window, expected);
        assert_eq!(window.encode(), FIRMWARE_WINDOW);
        assert_eq!(window.root_memory_range(), 0xbff0_8000);
        assert_eq!(Outbound::decode(CLOSED_WINDOW), None);
        assert_eq!(Outbound::CLOSED, CLOSED_WINDOW);

        assert_eq!(window.translate(0x8000_0000, 4), Some(0x1c_0000_0000));
        assert_eq!(window.translate(0xbfff_f000, 0x1000), Some(0x1c_3fff_f000));
        assert_eq!(window.translate(0xbfff_f000, 0x1001), None);
        assert_eq!(window.translate(0x7fff_ffff, 4), None);
        assert_eq!(window.translate(u64::MAX, 4), None);
    }

    #[test]
    fn any_outbound_register_values_are_decoded() {
        let all = Outbound::decode([!0, 0xfff0_0000, 0, !0, !0]).unwrap();
        assert_eq!(all, Outbound { pci: u64::MAX, cpu: 0, size: 1 << 40 });
        assert_eq!(all.translate(u64::MAX, u64::MAX), None);
        assert_eq!(Outbound::decode([!0; 5]).unwrap().size, 1 << 20);
        assert_eq!(Outbound::decode([0, 0xfff0, 0xff, 0, 0]), None);
    }

    #[test]
    fn outbound_ranges_are_checked_and_rounded_up() {
        let window = Outbound::from_range(&mapping(0x10_0000, 0x1f_0020_0000, 1)).unwrap();
        assert_eq!(window, Outbound { pci: 0x10_0000, cpu: 0x1f_0020_0000, size: 1 << 20 });
        assert_eq!(window.encode(), [0x1f, 0x0020_0020, 0x1f, 0, 0x10_0000]);
        assert_eq!(window.root_memory_range(), 0x0010_0010);
        assert_eq!(Outbound::decode(window.encode()), Some(window));

        for (pci, cpu, len) in [
            (0, 0x1f_0000_0000, 0),
            (0, 0x1f_0000_0000, (1 << 32) + 1),
            (0, 0x1f_0000_0000, u64::MAX),
            (0x10_0000, 0x1f_0000_0000, 0xffff_fffc),
            (0, 0xff_fff0_0000, 0x10_0001),
            (0, 0x1f_0008_0000, 0x10_0000),
            (0x8_0000, 0x1f_0000_0000, 0x10_0000),
            (0, !0xf_ffff, 0x20_0000),
        ] {
            assert!(Outbound::from_range(&mapping(pci, cpu, len)).is_err(), "{pci:#x} {len:#x}");
        }
    }

    #[test]
    fn the_trees_inbound_windows_are_encoded_and_decoded() {
        for (registers, pci, cpu, size) in [
            ([7, 0, 1, 0x1f], 0, 0x1f_0000_0000, 4 << 20),
            ([21, 0x10, 1, 0], 0x10_0000_0000, 0, 64 << 30),
            ([0xffff_f01c, 0xff, 0x0013_0001, 0x10], 0xff_ffff_f000, 0x10_0013_0000, 4096),
        ] {
            let window = Inbound { pci, cpu, size };
            assert_eq!(Inbound::decode(registers), Ok(Some(window)));
            assert_eq!(window.encode(), registers);
        }
    }

    #[test]
    fn every_inbound_size_is_encoded() {
        for log2 in 12..=36 {
            let window = Inbound::from_range(&mapping(1 << log2, 0, 1 << log2)).unwrap();
            assert_eq!(Inbound::decode(window.encode()), Ok(Some(window)), "{log2}");
        }
        for (pci, cpu, len) in [
            (0, 0, 0),
            (0, 0, 1 << 11),
            (0, 0, 1 << 37),
            (0, 0, 0x3000),
            (0x1000, 0, 0x2000),
            (0, 0x1000, 0x2000),
        ] {
            assert!(Inbound::from_range(&mapping(pci, cpu, len)).is_err(), "{pci:#x} {len:#x}");
        }
    }

    #[test]
    fn inbound_ranges_must_exist_fit_and_not_overlap() {
        let page = |n: u64| mapping(n << 12, 0, 0x1000);
        let windows = inbound_windows((0..10).map(page)).unwrap();
        assert_eq!(windows[9].unwrap().pci, 0x9000);
        assert!(inbound_windows((0..11).map(page)).is_err());
        assert!(inbound_windows((0..0).map(page)).is_err());
        let large = mapping(0, 0, 0x4000);
        assert!(inbound_windows([large, page(3)].into_iter()).is_err());
        assert!(inbound_windows([page(3), large].into_iter()).is_err());
        assert!(inbound_windows([large, page(4)].into_iter()).is_ok());
    }

    #[test]
    fn closed_and_unknown_inbound_windows() {
        assert_eq!(Inbound::decode(Inbound::CLOSED), Ok(None));
        assert_eq!(Inbound::decode([0, 0x10, 1, 0]), Ok(None));
        assert_eq!(Inbound::decode([7, 0, 0, 0x1f]), Ok(None));
        for code in 1..0x20 {
            let known = code <= 21 || code >= 0x1c;
            assert_eq!(Inbound::decode([code, 0, 1, 0]).is_ok(), known, "{code:#x}");
        }
        assert_eq!(Inbound::decode([0x1f, 0, 1, 0]).unwrap().unwrap().size, 32 << 10);
        assert_eq!(Inbound::decode([1, 0, 1, 0]).unwrap().unwrap().size, 64 << 10);
    }

    #[test]
    fn window_registers_are_where_the_sheet_says() {
        assert_eq!(Outbound::registers(0), [0x4084, 0x4070, 0x4080, 0x4010, 0x400c]);
        assert_eq!(Outbound::registers(3), [0x409c, 0x407c, 0x4098, 0x4028, 0x4024]);
        assert_eq!(Inbound::registers(1), [0x402c, 0x4030, 0x40ac, 0x40b0]);
        assert_eq!(Inbound::registers(3), [0x403c, 0x4040, 0x40bc, 0x40c0]);
        assert_eq!(Inbound::registers(4), [0x40d4, 0x40d8, 0x410c, 0x4110]);
        assert_eq!(Inbound::registers(10), [0x4104, 0x4108, 0x413c, 0x4140]);
    }

    #[test]
    fn a_page_is_found_through_the_window_that_covers_it() {
        let windows = [CLOSED_WINDOW, FIRMWARE_WINDOW].map(Outbound::decode);
        let uart = page_physrange(&windows, 0x8003_0000).unwrap();
        assert_eq!(uart, PhysRange::with_end(0x1c_0003_0000, 0x1c_0003_1000));
        assert_eq!(page_physrange(&windows, 0x3_0000), None);
        assert_eq!(page_physrange(&windows, 0xc000_0000), None);
        assert_eq!(page_physrange(&windows, 0x8000_0002), None);
    }

    fn sizes(sizes: [u32; 6]) -> [Option<u32>; 6] {
        sizes.map(|size| (size != 0).then_some(size))
    }

    #[test]
    fn bars_go_where_the_tree_has_them_and_bar_0_above() {
        let layout = stock_layout();
        let place = |size0| {
            let bars = layout.place_bars(sizes([size0, 0x40_0000, 0x1_0000, 0, 0, 0])).unwrap();
            assert_eq!([bars[1].pci, bars[2].pci], [0, 0x40_0000]);
            bars[0].pci
        };
        assert_eq!(place(0x4000), 0x41_0000);
        assert_eq!(place(0x2_0000), 0x42_0000);
        assert_eq!(place(0x8000_0000), 0x8000_0000);
    }

    #[test]
    fn bars_that_do_not_suit_the_tree_are_refused() {
        let layout = stock_layout();
        for bad in [
            [0, 0x40_0000, 0x1_0000, 0, 0, 0],
            [0x4000, 0x40_0000, 0x1_0000, 0x1000, 0, 0],
            [0x4000, 0x80_0000, 0x1_0000, 0, 0, 0],
            [0x4000, 0x20_0000, 0x1_0000, 0, 0, 0],
            [0x4000, 0x40_0000, 0x8000, 0, 0, 0],
            [0x4000, 0x40_0000, 0x80_0000, 0, 0, 0],
        ] {
            assert!(layout.place_bars(sizes(bad)).is_err(), "{bad:x?}");
        }
        let outbound = Outbound { size: 0x41_0000, ..layout.outbound };
        let full = Layout { outbound, ..layout };
        assert!(full.place_bars(sizes(BAR_SIZES)).is_err());
        let far = Layout { peripherals: u64::MAX, sram: u64::MAX, ..full };
        assert!(far.place_bars(sizes(BAR_SIZES)).is_err());
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_tree_gives_the_link_and_its_resets() {
        let plan = stock_plan();
        let expected = expected_plan();
        assert_eq!(plan.link, expected.link);
        assert_eq!(plan.memory_size_code, expected.memory_size_code);
        assert_eq!(plan.resets, expected.resets);
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_tree_without_the_link_or_its_resets_is_an_error() {
        for name in [
            "max-link-speed\0",
            "num-lanes\0",
            "reset-names\0",
            "resets\0",
            "bridge\0",
            "rescal\0",
            "brcm,brcmstb-reset\0",
            "brcm,bcm7216-pcie-sata-rescal\0",
        ] {
            let mut dtb = PI500_DTB.to_vec();
            for at in 0..dtb.len() - name.len() {
                if dtb[at..].starts_with(name.as_bytes()) {
                    dtb[at] = b'x';
                }
            }
            let dt = DeviceTree::new(&dtb).unwrap();
            assert!(Plan::new(&dt, find(&dt).unwrap()).is_err(), "{name}");
        }
    }

    /// The writes and waits from the start to the link being up.
    fn bring_up_writes() -> Vec<(usize, u32)> {
        let (rescal, assert, release) = (0x10_0011_9500, 0x10_0150_4330, 0x10_0150_4334);
        let mut expected = vec![
            (release, 0x1000),
            (WAIT, 1000),
            (rescal, 1),
            (WAIT, 1000),
            (rescal, 0),
            (assert, 0x1000),
            (WAIT, 1000),
            (WAIT, 100),
            (release, 0x1000),
            (WAIT, 1000),
            (0x4304, 0x0020_0006),
            (WAIT, 100),
            (0x4008, 0xa820_3481),
            (0x04dc, 0x0842),
            (0x1804, 0b1000),
            (0x00dc, 0x0042),
            (0x043c, 0x0106_0400),
            (0x0188, 1),
        ];
        for (register, value) in [
            (0x1f, 0x8000_1600),
            (0x16, 0x8000_50b9),
            (0x17, 0x8000_bda1),
            (0x18, 0x8000_0094),
            (0x19, 0x8000_97b4),
            (0x1b, 0x8000_5030),
            (0x1c, 0x8000_5030),
            (0x1e, 0x8000_0007),
        ] {
            expected.extend([(0x1100, register), (0x1104, value), (WAIT, 1000)]);
        }
        expected.extend([(WAIT, 100), (0x184c, 0x0112), (0x4064, 0b101)]);
        expected.extend([(WAIT, 100_000), (WAIT, 100_000), (0x4304, 0x0000_0004)]);
        expected
    }

    /// The model board checks each access, so this also shows that the root
    /// complex isn't touched while its bridge is in reset nor RP1 while the link is
    /// down, that each wait starts after the write before it has arrived, that RP1
    /// answers nowhere while its BARs change, and that no window is ever open at an
    /// address between its old and new ones.
    #[test]
    fn rp1_is_brought_up_by_these_writes_in_this_order() {
        let mut expected = bring_up_writes();
        expected.extend([(0x18, 0x0001_0100), (WAIT, 1_000_000), (0x8004, 0)]);
        for n in 0..6 {
            expected.extend([(0x8010 + 4 * n, !0), (0x8010 + 4 * n, 0)]);
        }
        expected.extend([(0x8010, 0x41_0000), (0x8014, 0), (0x8018, 0x40_0000)]);
        expected.extend([(0x20, 0xfff0_0000), (0x04, 0b110)]);
        for n in 0..4 {
            expected.extend([(0x4084 + 8 * n, 0), (0x4070 + 4 * n, 0x10), (0x4080 + 8 * n, 0)]);
            expected.extend([(0x4010 + 8 * n, 0), (0x400c + 8 * n, 0)]);
        }
        for n in 0..3 {
            expected.extend([(0x402c + 8 * n, 0), (0x4030 + 8 * n, 0)]);
            expected.extend([(0x40ac + 8 * n, 0), (0x40b0 + 8 * n, 0)]);
        }
        for n in 0..7 {
            expected.extend([(0x40d4 + 8 * n, 0), (0x40d8 + 8 * n, 0)]);
            expected.extend([(0x410c + 8 * n, 0), (0x4110 + 8 * n, 0)]);
        }
        expected.extend([(0x400c, 0), (0x4010, 0), (0x4080, 0x1f)]);
        expected.extend([(0x4070, 0xfff0_0000), (0x4084, 0x1f)]);
        expected.extend([(0x40b0, 0x1f), (0x40ac, 1), (0x4030, 0), (0x402c, 7)]);
        expected.extend([(0x40b8, 0), (0x40b4, 1), (0x4038, 0x10), (0x4034, 21)]);
        expected.extend([(0x40c0, 0x10), (0x40bc, 0x13_0001), (0x4040, 0xff)]);
        expected.extend([(0x403c, 0xffff_f01c), (0x8004, 0b010)]);

        for board in [Board::new(), Board::in_reset()] {
            let (result, board) = bring_up(board);
            assert_eq!(result, Ok(()));
            assert_eq!(board.chip_reads, 1);
            assert_eq!(board.writes, expected);
        }
    }

    /// A step that never ends gives its own error, and nothing after it is
    /// touched: the last write is the one before the wait, or what ends the
    /// step.
    #[test]
    fn each_wait_ends_and_names_its_step() {
        let all = bring_up_writes();
        let up_to = |at: usize| all[..at].to_vec();
        let phy = all.iter().position(|write| write.0 == 0x1100).unwrap();
        for (change, error, writes) in [
            (
                (|board| board.rescal_ns = NEVER) as fn(&mut Board),
                "the rescal reset doesn't finish",
                up_to(5),
            ),
            (|board| board.bridge_stuck = true, "the bridge doesn't go into reset", up_to(7)),
            (|board| board.phy_ns = NEVER, "a write to the phy doesn't finish", up_to(phy + 3)),
            (|board| board.link_ns = NEVER, "the link doesn't come up", up_to(all.len() - 1)),
        ] {
            let mut board = Board::new();
            change(&mut board);
            let (result, board) = bring_up(board);
            assert_eq!(result, Err(error));
            assert_eq!(board.writes, writes, "{error}");
        }

        let mut board = Board::in_reset();
        board.bridge_stuck = true;
        let (result, board) = bring_up(board);
        assert_eq!(result, Err("the bridge doesn't come out of reset"));
        assert_eq!(board.writes, up_to(2));
    }

    #[test]
    fn the_link_and_rp1_have_a_time_limit() {
        for (link_ns, ok) in [(0, true), (199_000_000, true), (201_000_000, false)] {
            let board = Board { link_ns, ..Board::new() };
            assert_eq!(bring_up(board).0.is_ok(), ok, "{link_ns}");
        }
        for (answer_ns, ok) in [(0, true), (1_000_000_000, true), (NEVER, false)] {
            let (result, board) = bring_up(Board { answer_ns, ..Board::new() });
            assert_eq!(result.is_ok(), ok, "{answer_ns}");
            if !ok {
                assert_eq!(result, Err("the device doesn't answer"));
                assert_eq!(board.writes.last(), Some(&(WAIT, 1_000_000)));
            }
        }
    }

    #[test]
    fn the_width_is_marked_as_changed_only_if_it_was() {
        let board = Shared::new(RefCell::new(Board::new()));
        let rc = Rc { regs: FakeRegisters { board: board.clone(), at: None } };
        board.borrow_mut().regs.insert(LINK_CAPABILITY, 0x43);
        rc.offer_link(&LinkGoal { speed: 2, lanes: 4 });
        assert_eq!(board.borrow().writes, [(0x04dc, 0x42), (0x00dc, 2)]);
    }

    #[test]
    fn another_device_is_left_alone() {
        for id in [0x0002_1de4, !0] {
            let mut board = Board::new();
            board.config.insert(0, id);
            let (result, board) = bring_up(board);
            assert!(result.is_err());
            assert_eq!(
                board.writes[bring_up_writes().len()..],
                [(0x18, 0x0001_0100), (WAIT, 1_000_000)]
            );
        }
    }

    #[test]
    fn unexpected_bars_leave_rp1_off_and_the_windows_alone() {
        let mut board = Board::new();
        board.bar_sizes[1] = 0x80_0000;
        let (result, board) = bring_up(board);
        assert!(result.is_err());
        assert_eq!(board.config(0x04) & 0xffff, 0);
        assert_eq!(board.outbound(0), None);
        assert_eq!(board.chip_reads, 0);
    }

    #[test]
    fn a_wrong_chip_id_is_an_error() {
        let mut board = Board::new();
        board.chip = !0;
        let (result, board) = bring_up(board);
        assert!(result.is_err());
        assert_eq!(board.chip_reads, 1);
    }

    #[test]
    fn inbound_windows_lead_to_the_mip_and_memory() {
        let (rp1, _) = placed_rp1(Board::new());
        assert_eq!(rp1.inbound_address(0xff_ffff_f000), Some(MIP));
        assert_eq!(rp1.inbound_address(0xff_ffff_efff), None);
        assert_eq!(rp1.inbound_address(0x10_0000_1000), Some(0x1000));
        assert_eq!(rp1.peripherals_address(), Some(0x1f_0000_0000));
    }

    #[test]
    fn a_device_in_rp1_finds_memory_64_gib_further_on() {
        let (rp1, _) = placed_rp1(Board::new());
        let ranges = stock_dma_ranges();
        let address = |start, end| rp1.device_address(&ranges, PhysRange::with_end(start, end));
        assert_eq!(address(0, 0x1000), Ok(0x10_0000_0000));
        assert_eq!(address(0x3_1234_5000, 0x3_1234_a000), Ok(0x13_1234_5000));
        assert_eq!(address(0xf_ffff_f000, 0x10_0000_0000), Ok(0x1f_ffff_f000));
        for (start, end) in [
            (0xf_ffff_f000, 0x10_0000_1000),
            (0x10_0000_0000, 0x10_0000_1000),
            (0x1e_ffff_f000, 0x1f_0000_1000),
            (u64::MAX - 0xfff, u64::MAX),
        ] {
            assert!(address(start, end).is_err(), "{start:#x}");
        }
    }

    #[test]
    fn a_window_ends_with_its_last_byte() {
        assert_eq!(moved(0x1ff0, 0x10, 0x1000, 0x5000, 0x1000), Some(0x5ff0));
        assert_eq!(moved(0x1ff0, 0x11, 0x1000, 0x5000, 0x1000), None);
        assert_eq!(moved(0xfff, 1, 0x1000, 0x5000, 0x1000), None);
    }

    /// Both have to cover the memory whole, and either can lead somewhere else.
    #[test]
    fn a_device_address_goes_through_both_windows() {
        let mut ranges = DmaRanges([None; DMA_RANGES]);
        let inbound = [None, Some(Inbound { pci: 0x50_0000, cpu: 0x8000, size: 0x8000 })];
        let address = |ranges: &DmaRanges, start, len| {
            ranges.device_address(&inbound, PhysRange::with_len(start, len))
        };
        assert!(address(&ranges, 0x8000, 0x1000).is_err());
        ranges.0[0] = Some(mapping(0x900_0000, 0x50_3000, 0x2000));
        ranges.0[1] = Some(mapping(0x700_0000, 0x50_0000, 0x10_0000));

        assert_eq!(address(&ranges, 0xb000, 0x2000), Ok(0x900_0000));
        assert_eq!(address(&ranges, 0xc000, 0x1000), Ok(0x900_1000));
        assert_eq!(address(&ranges, 0xc000, 0x2000), Ok(0x700_4000));
        assert_eq!(address(&ranges, 0x8000, 0x8000), Ok(0x700_0000));
        assert!(address(&ranges, 0x7000, 0x2000).is_err());
        assert!(address(&ranges, 0xf000, 0x2000).is_err());
        assert!(ranges.device_address(&[None], PhysRange::with_len(0x8000, 0x1000)).is_err());
        ranges.0[1] = Some(mapping(u64::MAX, 0x50_0000, 0x10_0000));
        assert!(address(&ranges, 0x9000, 0x1000).is_err());
    }

    /// The console on RP1's UART needs no such memory.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_tree_without_rp1s_dma_ranges_still_has_a_layout() {
        let mut dtb = PI500_DTB.to_vec();
        let first = [0x10, 0, 0x4300_0000, 0x10, 0u32].map(u32::to_be_bytes).concat();
        let found: Vec<_> =
            (0..dtb.len() - 20).step_by(4).filter(|at| dtb[*at..].starts_with(&first)).collect();
        let [at] = found[..] else { panic!("{found:?}") };
        for space in [at + 8, at + 8 + 28, at + 8 + 56] {
            dtb[space] = 0;
        }
        let dt = DeviceTree::new(&dtb).unwrap();
        assert!(Layout::new(&dt, find(&dt).unwrap()).is_ok());
        assert_eq!(DmaRanges::new(&dt), DmaRanges([None; DMA_RANGES]));
        let other = DeviceTree::new(RPI4_DTB).unwrap();
        assert_eq!(DmaRanges::new(&other), DmaRanges([None; DMA_RANGES]));
    }

    #[test]
    fn a_device_must_be_among_rp1s_peripherals() {
        let (rp1, board) = placed_rp1(Board::new());
        let map = |start, end| rp1.map_device(PhysRange::with_end(start, end));
        assert_eq!(map(0x1f_0030_0000, 0x1f_0040_0000).ok().unwrap().at, Some(0x1f_0030_0000));
        assert!(map(0x1f_0000_0000, 0x1f_0040_0000).is_ok());
        for (start, end) in [
            (0x1e_ffff_f000, 0x1f_0000_1000),
            (0x1f_0030_0000, 0x1f_0040_0001),
            (0x1f_0040_0000, 0x1f_0040_1000),
            (0x1f_0030_0000, 0x1f_0030_0000),
            (0x1f_0030_0000, 0x1f_0020_0000),
            (0x1c_0030_0000, 0x1c_0040_0000),
        ] {
            assert!(map(start, end).is_err(), "{start:#x} {end:#x}");
        }
        assert!(board.borrow().writes.is_empty());
    }

    #[test]
    fn rp1_can_be_kept_from_memory() {
        let (mut rp1, board) = placed_rp1(Board::new());
        assert_eq!(board.borrow().config(0x04) & 0b110, 0b010);
        rp1.keep_from_memory();
        assert!(rp1.set_bus_master(true).is_err());
        assert_eq!(rp1.set_bus_master(false), Ok(()));
        assert_eq!(board.borrow().config(0x04) & 0b110, 0b010);
    }

    /// Whatever [`crate::rp1`] has let it do.
    #[test]
    fn rp1s_accesses_are_stopped_at_the_end() {
        let (mut rp1, board) = placed_rp1(Board::new());
        assert_eq!(rp1.set_bus_master(true), Ok(()));
        assert_eq!(board.borrow().config(0x04) & 0b110, 0b110);
        for _ in 0..2 {
            assert_eq!(rp1.rc.keep_device_from_memory(), Ok(()));
            assert_eq!(board.borrow().config(0x04) & 0b110, 0b010);
        }
    }

    /// The board's model takes no access to RP1's config space then.
    #[test]
    fn rp1_is_left_alone_at_the_end_without_a_link() {
        let (mut rp1, board) = placed_rp1(Board::new());
        board.borrow_mut().link_up_at = u64::MAX;
        board.borrow_mut().writes.clear();
        assert_eq!(rp1.rc.keep_device_from_memory(), Err("the link is down"));
        assert!(board.borrow().writes.is_empty());
    }

    #[test]
    fn config_space_needs_the_bus_numbers() {
        let board = Shared::new(RefCell::new(Board::new()));
        let mut rc = Rc { regs: FakeRegisters { board: board.clone(), at: None } };
        assert!(rc.id().is_err());
        assert!(rc.write32(4, 0).is_err());
        assert!(rc.map_page(0).is_err());
        assert_eq!(board.borrow().reg(CONFIG_INDEX), 0);
        assert!(board.borrow().writes.is_empty());
    }
}
