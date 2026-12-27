//! The BCM2712's PCIe root complex, and the Pi 5 family's RP1 chip below it.
//!
//! The firmware brings the link up.  [`init`] then moves RP1 from where the
//! firmware put it to where the device tree says it is.
//!
//! Broadcom publishes no manual.  The registers are described in
//! `spike/hardware/bcm2712-pcie.md`.

use core::array;
use core::iter::successors;

use port::Result;
use port::fdt::{BusSpace, DeviceTree, Node, Range, RangeMapping};
use port::mem::{PAGE_SIZE_4K, PhysAddr, PhysRange};
use port::pci::{COMMAND_MASTER, COMMAND_MEMORY, ConfigSpace, Id, Msix, NUM_BARS, check_register};
#[cfg(not(test))]
use port::println;

use crate::deviceutil::{Registers, complete_accesses, map_device_register};
use crate::io::Mmio;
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

/// Bits 3:2 are the byte order of inbound window 2, where 0 is little-endian.
const INBOUND_BYTE_ORDER: usize = 0x0188;
const INBOUND_BYTE_ORDER_WINDOW_2: u32 = 0b11 << 2;

/// MISC_CTRL: bit 12 lets the device's accesses in.
const MISC_CTRL: usize = 0x4008;
const MISC_CTRL_INBOUND: u32 = 1 << 12;

/// PCIE_STATUS: bit 5 is data link active and bit 4 PHY link up.
const PCIE_STATUS: usize = 0x4068;
const PCIE_STATUS_UP: u32 = 0b11 << 4;

/// The device's config space, once CONFIG_INDEX selects the device.
const CONFIG_DATA: usize = 0x8000;
const CONFIG_INDEX: usize = 0x9000;

/// The registers this driver uses end after CONFIG_INDEX.
const REGS_LEN: usize = CONFIG_INDEX + 4;

/// The one device is device 0, function 0 of this bus.
const DEVICE_BUS: u8 = 1;
const DEVICE_INDEX: u32 = (DEVICE_BUS as u32) << 20;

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

    /// The registers that describe this window, whose size is one that
    /// [`Inbound::from_range`] accepts.
    fn encode(&self) -> [u32; 4] {
        let log2 = self.size.trailing_zeros();
        let size_code = if log2 < 16 { log2 - 12 + 0x1c } else { log2 - 15 };
        [
            self.pci as u32 | size_code,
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
#[derive(Debug, PartialEq, Eq)]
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
fn memory_ranges<'a>(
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

    /// Move RP1 to where `layout` has it, and check that it answers there.  RP1
    /// answers nowhere from before its BARs change until the windows lead to
    /// its new place.  It is left unable to start accesses of its own.  Returns
    /// where its BARs are.
    fn place_rp1(&mut self, layout: &Layout) -> Result<[Bar; 3]> {
        self.check_link()?;
        let mut root = self.root();
        let (speed, width) = link_speed_width(root.read32(ROOT_LINK)?);
        println!("pcie: link: speed {speed}, width {width}");
        let buses = with_device_bus(root.read32(ROOT_BUS_NUMBERS)?);
        root.write32(ROOT_BUS_NUMBERS, buses)?;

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

    /// Let the device's accesses in, with the byte order this CPU uses, and
    /// print how the firmware left the two registers.
    fn allow_inbound(&self) -> Result<()> {
        self.check_link()?;
        let control = self.regs.read32(MISC_CTRL);
        let order = self.regs.read32(INBOUND_BYTE_ORDER);
        println!("pcie: from the firmware: misc_ctrl {control:#010x}, 0x188 {order:#010x}");
        self.change(MISC_CTRL, 0, MISC_CTRL_INBOUND)?;
        self.change(INBOUND_BYTE_ORDER, INBOUND_BYTE_ORDER_WINDOW_2, 0)
    }

    /// Turn the bits `off` of a register off and the bits `on` on, unless they
    /// are so already.
    fn change(&self, reg: usize, off: u32, on: u32) -> Result<()> {
        let before = self.regs.read32(reg);
        let wanted = before & !off | on;
        if before == wanted || self.regs.write32_and_wait(reg, wanted) & (off | on) == on {
            Ok(())
        } else {
            Err("a root complex register didn't take a write")
        }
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
}

impl<R: Registers> Rp1<R> {
    fn new(mut rc: Rc<R>, layout: &Layout) -> Result<Self> {
        let bars = rc.place_rp1(layout)?;
        Ok(Self { rc, bars, inbound: layout.inbound })
    }

    /// Map the page of RP1's peripherals at `offset`.
    pub fn map_peripherals(&self, offset: u64) -> Result<R> {
        let [_, peripherals, _] = self.bars;
        if offset >= u64::from(peripherals.size) {
            return Err("no such rp1 peripheral");
        }
        self.rc.map_page(peripherals.pci + offset)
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

    /// Have the root complex let RP1's accesses in.  RP1 makes none until
    /// [`Rp1::set_bus_master`] lets it.
    pub fn allow_inbound(&self) -> Result<()> {
        self.rc.allow_inbound()
    }

    /// Let RP1 start accesses of its own, which its messages are, or stop it.
    pub fn set_bus_master(&mut self, on: bool) -> Result<()> {
        let (off, on) = if on { (0, COMMAND_MASTER) } else { (COMMAND_MASTER, 0) };
        self.rc.change_command(off, on)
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

/// Put RP1 where the device tree says it is.  Returns it if it answers there;
/// if not, no address of RP1's may be used.  Does nothing on a machine without
/// the root complex.
pub fn init(dt: &DeviceTree) -> Option<Rp1> {
    let node = find(dt)?;
    let place = |layout: Layout| Rp1::new(Rc::new(dt, node)?, &layout);
    Layout::new(dt, node)
        .and_then(place)
        .inspect_err(|msg| println!("pcie: rp1 can't be used: {msg}"))
        .ok()
}

#[cfg(test)]
pub mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::collections::HashMap;
    use std::rc::Rc as Shared;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");

    /// Window 0 as the firmware leaves it, and a closed one.
    const FIRMWARE_WINDOW: [u32; 5] = [0x1c, 0x3ff0_0000, 0x1c, 0, 0x8000_0000];
    const CLOSED_WINDOW: [u32; 5] = [0, 0x10, 0, 0, 0];

    const LINK_UP: u32 = 0xb0;
    const STATUS_AND_COMMAND: u32 = 0x0010_0006;

    /// BAR sizes that fit the tree's range for RP1, which leaves BAR0's open.
    const BAR_SIZES: [u32; 6] = [0x4000, 0x40_0000, 0x1_0000, 0, 0, 0];

    /// RP1's MSI-X table in BAR0, and its interrupt configuration in BAR1.
    const TABLE_LEN: usize = 61 * 16;
    const CONFIGURATION: u64 = 0x10_8008;
    const RAW_STATUS: u64 = 0x10_8108;

    const MIP: u64 = 0x10_0013_0000;
    const MIP_LEN: u64 = 0xc0;

    fn stock_layout() -> Layout {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        Layout::new(&dt, find(&dt).unwrap()).unwrap()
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
    }

    /// The root complex, RP1 and the MIP as the firmware leaves them.  It checks
    /// that each access is one the hardware can take, and records the writes to
    /// the root complex by offset, and others by CPU address.
    pub struct Board {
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
    }

    impl Board {
        pub fn new() -> Self {
            let mut regs = HashMap::from([
                (PCIE_STATUS, LINK_UP),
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

        fn check_config_access(&self) {
            assert!(link_is_up(self.reg(PCIE_STATUS)), "config access with the link down");
            assert_eq!(self.reg(ROOT_BUS_NUMBERS), 0x01_0100);
            assert_eq!(self.reg(CONFIG_INDEX), 0x10_0000);
        }

        fn read(&self, reg: usize) -> u32 {
            if (CONFIG_DATA..CONFIG_INDEX).contains(&reg) {
                self.check_config_access();
                return self.config(reg - CONFIG_DATA);
            }
            self.reg(reg)
        }

        fn write(&mut self, reg: usize, value: u32) {
            if reg == CONFIG_INDEX {
                self.regs.insert(reg, value);
                return;
            }
            self.writes.push((reg, value));
            if (CONFIG_DATA..CONFIG_INDEX).contains(&reg) {
                self.check_config_access();
                self.write_config(reg - CONFIG_DATA, value);
                return;
            }
            self.regs.insert(reg, value);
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

        fn is_mip(cpu: u64) -> bool {
            (MIP..MIP + MIP_LEN).contains(&cpu)
        }

        fn read_memory(&mut self, cpu: u64) -> u32 {
            if Self::is_mip(cpu) {
                for (reg, value) in core::mem::take(&mut self.mip_on_its_way) {
                    self.mip.insert(reg, value);
                }
                return self.mip_reg(cpu - MIP);
            }
            match self.rp1_place(cpu) {
                (0, offset) => self.table[offset as usize / 4],
                (1, 0) => {
                    self.chip_reads += 1;
                    self.chip
                }
                (1, RAW_STATUS) => (0..32).map(|n| u32::from(self.is_active(n)) << n).sum::<u32>(),
                (1, offset @ CONFIGURATION..RAW_STATUS) => {
                    self.sources[(offset - CONFIGURATION) as usize / 4].configuration
                }
                place => panic!("a read of rp1 at {place:x?}"),
            }
        }

        fn write_memory(&mut self, cpu: u64, value: u32) {
            self.writes.push((cpu as usize, value));
            if Self::is_mip(cpu) {
                self.mip_on_its_way.push((cpu - MIP, value));
                return;
            }
            match self.rp1_place(cpu) {
                (0, offset) => self.table[offset as usize / 4] = value,
                (1, offset @ CONFIGURATION..RAW_STATUS) => {
                    let n = (offset - CONFIGURATION) as usize / 4;
                    let source = &mut self.sources[n];
                    source.configuration = value & 0b1011;
                    source.waiting &= value & 0b100 == 0;
                    self.look_at(n);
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
        /// active.
        fn look_at(&mut self, n: usize) {
            let active = self.is_active(n) && self.sources[n].configuration & 1 != 0;
            let source = &mut self.sources[n];
            let became_active = active && !source.was_active;
            source.was_active = active;
            let acknowledges = source.configuration & 0b1000 != 0;
            if active && if acknowledges { !source.waiting } else { became_active } {
                source.waiting = acknowledges;
                self.messages += 1;
                if let Err(why) = self.send(n) {
                    self.lost.push(why);
                }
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

    /// RP1 where the tree has it, on a board the firmware left as `board`.
    pub fn placed_rp1(board: Board) -> (Rp1<FakeRegisters>, Shared<RefCell<Board>>) {
        let board = Shared::new(RefCell::new(board));
        let rc = Rc { regs: FakeRegisters { board: board.clone(), at: None } };
        let rp1 = Rp1::new(rc, &stock_layout()).ok().unwrap();
        board.borrow_mut().writes.clear();
        (rp1, board)
    }

    /// Run the whole sequence on `board`.
    fn place_rp1(board: Board) -> (Result<()>, Board) {
        let board = Shared::new(RefCell::new(board));
        let result = Rc { regs: FakeRegisters { board: board.clone(), at: None } }
            .place_rp1(&stock_layout())
            .map(|_| ());
        (result, Shared::into_inner(board).unwrap().into_inner())
    }

    #[test]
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
    fn the_stock_tree_gives_the_layout() {
        let inbound = |pci, cpu, size| Some(Inbound { pci, cpu, size });
        let mut windows = [None; INBOUND_WINDOWS];
        windows[0] = inbound(0, 0x1f_0000_0000, 4 << 20);
        windows[1] = inbound(0x10_0000_0000, 0, 64 << 30);
        windows[2] = inbound(0xff_ffff_f000, 0x10_0013_0000, 4096);
        let expected = Layout {
            outbound: Outbound { pci: 0, cpu: 0x1f_0000_0000, size: 1 << 32 },
            inbound: windows,
            peripherals: 0,
            sram: 0x40_0000,
            rp1_end: 0x41_0000,
        };
        assert_eq!(stock_layout(), expected);
    }

    #[test]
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

    /// The model board checks each access, so this also shows that RP1 answers
    /// nowhere while its BARs change, and that no window is ever open at an
    /// address between its old and new ones.
    #[test]
    fn rp1_is_placed_by_these_writes_in_this_order() {
        let (result, board) = place_rp1(Board::new());
        assert_eq!(result, Ok(()));
        assert_eq!(board.chip_reads, 1);

        let mut expected = vec![(0x18, 0x0001_0100), (0x8004, 0)];
        for (n, before) in [0x8041_0000, 0x8000_0000, 0x8040_0000, 0, 0, 0].into_iter().enumerate()
        {
            expected.extend([(0x8010 + 4 * n, !0), (0x8010 + 4 * n, before)]);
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
        assert_eq!(board.writes, expected);
    }

    #[test]
    fn nothing_is_touched_with_the_link_down() {
        let mut board = Board::new();
        board.regs.insert(PCIE_STATUS, 0x80);
        let (result, board) = place_rp1(board);
        assert!(result.is_err());
        assert!(board.writes.is_empty());
        assert_eq!(board.reg(CONFIG_INDEX), 0);
    }

    #[test]
    fn another_device_is_left_alone() {
        for id in [0x0002_1de4, !0] {
            let mut board = Board::new();
            board.config.insert(0, id);
            let (result, board) = place_rp1(board);
            assert!(result.is_err());
            assert_eq!(board.writes, [(0x18, 0x0001_0100)]);
        }
    }

    #[test]
    fn unexpected_bars_leave_rp1_off_and_the_windows_alone() {
        let mut board = Board::new();
        board.bar_sizes[1] = 0x80_0000;
        let (result, board) = place_rp1(board);
        assert!(result.is_err());
        assert_eq!(board.config(0x04) & 0xffff, 0);
        assert_eq!(board.outbound(0), Outbound::decode(FIRMWARE_WINDOW));
        assert_eq!(board.chip_reads, 0);
    }

    #[test]
    fn a_wrong_chip_id_is_an_error() {
        let mut board = Board::new();
        board.chip = !0;
        let (result, board) = place_rp1(board);
        assert!(result.is_err());
        assert_eq!(board.chip_reads, 1);
    }

    #[test]
    fn inbound_accesses_are_let_in_and_other_bits_kept() {
        for (control, order, writes) in [
            (0x0030_0480, 0x0000_000d, &[(0x4008, 0x0030_1480), (0x0188, 1)][..]),
            (0x0030_1480, 0x0000_0001, &[]),
        ] {
            let mut board = Board::new();
            board.regs.extend([(MISC_CTRL, control), (INBOUND_BYTE_ORDER, order)]);
            let (rp1, board) = placed_rp1(board);
            assert_eq!(rp1.allow_inbound(), Ok(()));
            assert_eq!(board.borrow().writes, writes);
        }
    }

    #[test]
    fn inbound_windows_lead_to_the_mip_and_memory() {
        let (rp1, _) = placed_rp1(Board::new());
        assert_eq!(rp1.inbound_address(0xff_ffff_f000), Some(MIP));
        assert_eq!(rp1.inbound_address(0xff_ffff_efff), None);
        assert_eq!(rp1.inbound_address(0x10_0000_1000), Some(0x1000));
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
