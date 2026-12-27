//! The BCM2712's PCIe root complex, and the Pi 5 family's RP1 chip below it.
//!
//! For now this only reports what the firmware left.  The console may be behind
//! this link, so the one register written is the config index.
//!
//! Broadcom publishes no manual.  The registers are described in
//! `spike/hardware/bcm2712-pcie.md`.

use core::array;
use core::iter::successors;
use core::ops::Range;

use port::Result;
use port::fdt::{DeviceTree, Node};
use port::mem::{PAGE_SIZE_4K, PhysAddr, PhysRange};
use port::pci::{self, ConfigSpace, Id};
#[cfg(not(test))]
use port::println;

use crate::deviceutil::map_device_register;
use crate::gic;
use crate::io::Mmio;
use crate::vm;

const COMPATIBLE: &str = "brcm,bcm2712-pcie";
const MIP_COMPATIBLE: &str = "brcm,bcm2712-mip";

/// A device that is only in RP1.
const RP1_PART: &str = "raspberrypi,rp1-gpio";

/// The root port's bus numbers: primary in bits 7:0, secondary in 15:8,
/// subordinate in 23:16.
const ROOT_BUS_NUMBERS: usize = 0x18;

/// The root port's link status, in the top half: speed in bits 19:16, width in
/// 25:20.
const ROOT_LINK: usize = 0xac + 0x10;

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

const RP1: Id = Id { vendor: 0x1de4, device: 0x0001 };

/// Command register bit 1: the device answers at its memory BARs.
const COMMAND_MEMORY: u16 = 1 << 1;

/// Pages of RP1's peripherals, as offsets from BAR1.
const RP1_CHIP: u64 = 0;
const RP1_CLOCKS: u64 = 0x1_8000;
const RP1_UART0: u64 = 0x3_0000;
const RP1_GPIO: u64 = 0xd_0000;
const RP1_INTERRUPTS: u64 = 0x10_8000;

/// Offsets in the page RP1_CLOCKS.
const CLK_UART_CTRL: usize = 0x54;
const CLK_UART_DIV: usize = 0x58;

/// CLK_UART_CTRL bit 11: the clock is on.
const CLK_UART_CTRL_ON: u32 = 1 << 11;

/// The PL011's baud rate divisors, whole and 64ths.
const UART_IBRD: usize = 0x24;
const UART_FBRD: usize = 0x28;

/// The rate the firmware set the UART to.
const UART_BAUD: u64 = 115_200;

/// UART0's interrupt, as a source of RP1 and as a GIC interrupt.
const UART0_SOURCE: usize = 25;

/// The GIC interrupts the MIP raises, one for each source of RP1.
const MIP_INTIDS: Range<usize> = 160..224;
const UART0_INTID: usize = MIP_INTIDS.start + UART0_SOURCE;

/// The MIP's host configuration, host mask and firmware mask.  Each has the bits
/// for vectors 31:0, and those for 63:32 a further MIP_HIGH on.
const MIP_EDGE: usize = 0x20;
const MIP_MASK: usize = 0x40;
const MIP_FIRMWARE_MASK: usize = 0x60;
const MIP_HIGH: usize = 0x10;
const MIP_LEN: usize = MIP_FIRMWARE_MASK + MIP_HIGH + 4;

/// An open window through which the CPU reaches PCI addresses.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Outbound {
    pci: u64,
    cpu: u64,
    size: u64,
}

impl Outbound {
    /// The registers of window `n`, in the order [`Outbound::decode`] takes.
    fn registers(n: usize) -> [usize; 5] {
        [0x400c + 8 * n, 0x4010 + 8 * n, 0x4070 + 4 * n, 0x4080 + 8 * n, 0x4084 + 8 * n]
    }

    /// The window the registers describe, or `None` if it is closed.
    fn decode([pci_low, pci_high, base_limit, base_high, limit_high]: [u32; 5]) -> Option<Self> {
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

    /// The CPU address of `len` bytes at the PCI address `pci`, if this window
    /// covers them all.
    fn translate(&self, pci: u64, len: u64) -> Option<u64> {
        let offset = pci.checked_sub(self.pci)?;
        let end = offset.checked_add(len)?;
        (end <= self.size).then(|| self.cpu + offset)
    }

    /// The PCI address the CPU reaches at `cpu`, if this window covers it.
    fn pci_address(&self, cpu: u64) -> Option<u64> {
        let offset = cpu.checked_sub(self.cpu).filter(|offset| *offset < self.size)?;
        self.pci.checked_add(offset)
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
    /// The registers of window `n`, counted from 1, in the order
    /// [`Inbound::decode`] takes.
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
}

fn join(low: u32, high: u32) -> u64 {
    u64::from(high) << 32 | u64::from(low)
}

fn link_is_up(status: u32) -> bool {
    status & PCIE_STATUS_UP == PCIE_STATUS_UP
}

/// The root port's primary, secondary and subordinate bus numbers.
fn bus_numbers(reg: u32) -> [u8; 3] {
    let [primary, secondary, subordinate, _] = reg.to_le_bytes();
    [primary, secondary, subordinate]
}

/// The link's speed code and its width in lanes.
fn link_speed_width(reg: u32) -> (u32, u32) {
    (reg >> 16 & 0xf, reg >> 20 & 0x3f)
}

/// The PCI address a 32-bit memory BAR holds.
fn memory_bar(bar: u32) -> Option<u64> {
    (bar & 0b111 == 0).then_some(u64::from(bar & !0xf))
}

/// Where the CPU finds the page at `pci`, through any of `windows`.
fn page_physrange(windows: &[Option<Outbound>], pci: u64) -> Option<PhysRange> {
    let cpu = windows.iter().flatten().find_map(|w| w.translate(pci, PAGE_SIZE_4K as u64))?;
    let start = PhysAddr::new(cpu);
    start.is_multiple_of(PAGE_SIZE_4K as u64).then(|| PhysRange::with_pa_len(start, PAGE_SIZE_4K))
}

/// The UART clock that gives [`UART_BAUD`] with these baud rate divisors.
fn uart_clock_hz(whole: u32, sixty_fourths: u32) -> u64 {
    UART_BAUD * 16 * (u64::from(whole) * 64 + u64::from(sixty_fourths)) / 64
}

/// One root complex.  Its config space is that of the one device below it.
struct Rc {
    regs: Mmio,
}

impl Rc {
    fn new(dt: &DeviceTree, node: Node) -> Result<Self> {
        Ok(Self { regs: map_start(dt, node, REGS_LEN)? })
    }

    fn status(&self) -> u32 {
        self.regs.read32(PCIE_STATUS)
    }

    fn check_link(&self) -> Result<()> {
        if link_is_up(self.status()) { Ok(()) } else { Err("the link is down") }
    }

    /// Read a register of the root port's own config space.
    fn read_root(&self, reg: usize) -> Result<u32> {
        self.check_link()?;
        Ok(self.regs.read32(reg))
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

    /// Map the page of the device at the PCI address `pci`.
    fn map_page(&self, pci: u64) -> Result<Mmio> {
        self.check_link()?;
        let range = page_physrange(&self.outbound(), pci).ok_or("no outbound window covers it")?;
        map_device_register(range, vm::PageSize::Page4K)
    }
}

impl ConfigSpace for Rc {
    /// Reading the device's config space faults the CPU if the link is down, and
    /// may if the root port doesn't forward to the device's bus.
    fn read32(&mut self, reg: usize) -> Result<u32> {
        pci::check_register(reg)?;
        let [_, secondary, subordinate] = bus_numbers(self.read_root(ROOT_BUS_NUMBERS)?);
        if secondary != DEVICE_BUS || subordinate < DEVICE_BUS {
            return Err("the root port doesn't forward to the device");
        }
        self.regs.write32(CONFIG_INDEX, DEVICE_INDEX);
        Ok(self.regs.read32(CONFIG_DATA + reg))
    }
}

/// Map the first `len` bytes of the node's first register range.
fn map_start(dt: &DeviceTree, node: Node, len: usize) -> Result<Mmio> {
    let range = dt.node_reg(node, 0).ok_or("no registers in the device tree")?;
    if range.size() < len {
        return Err("too few registers in the device tree");
    }
    map_device_register(PhysRange::with_pa_len(range.start, len), vm::PageSize::Page4K)
}

/// The enabled root complex that RP1 is behind.  The firmware can enable the one
/// for the NVMe drive too, which comes first in the tree.
fn find(dt: &DeviceTree) -> Option<Node> {
    let rp1_part = dt.find_compatible(RP1_PART).next()?;
    successors(dt.parent(&rp1_part), |node| dt.parent(node))
        .find(|node| dt.node_is_compatible(node, COMPATIBLE))
        .filter(|node| dt.node_is_enabled(node))
}

/// The CPU address of RP1's peripherals, according to the device tree.
fn rp1_from_tree(dt: &DeviceTree) -> Option<u64> {
    dt.find_compatible_reg(RP1_PART, 0)?.start.addr().checked_sub(RP1_GPIO)
}

/// The MIP that turns the MSI-X messages of the root complex `rc` into GIC
/// interrupts.
fn find_mip(dt: &DeviceTree, rc: Node) -> Option<Node> {
    let phandle = dt.property_value_as_u32(&dt.property(&rc, "msi-parent")?)?;
    dt.node_by_phandle(phandle).filter(|node| dt.node_is_compatible(node, MIP_COMPATIBLE))
}

/// Print what the firmware left of the link to RP1, of RP1 and of its
/// interrupts.  Prints nothing on a machine without the root complex.
pub fn report(dt: &DeviceTree) {
    let Some(node) = find(dt) else {
        return;
    };
    if let Some(range) = dt.node_reg(node, 0) {
        println!("pcie: root complex at {:#x}", range.start.addr());
    }
    let rp1 = rp1_from_tree(dt);
    print_failure("root complex", Rc::new(dt, node).map(|mut rc| report_rc(&mut rc, rp1)));
    let mip = find_mip(dt, node).ok_or("not in the device tree");
    print_failure("mip0", mip.and_then(|mip| map_start(dt, mip, MIP_LEN)).map(|r| report_mip(&r)));
    match gic::priority(UART0_INTID) {
        Some(priority) => println!("pcie: gic: interrupt {UART0_INTID} priority {priority:#04x}"),
        None => println!("pcie: gic: no interrupt {UART0_INTID}"),
    }
    let ours = MIP_INTIDS.filter(|&id| gic::priority(id).is_some_and(|p| p != 0)).count();
    println!("pcie: gic: {ours} of the mip's {} interrupts are ours", MIP_INTIDS.len());
}

fn print_failure(step: &str, result: Result<()>) {
    if let Err(msg) = result {
        println!("pcie: {step}: {msg}");
    }
}

/// Report the root complex and RP1, whose peripherals are at the CPU address
/// `rp1` according to the device tree.  That address serves when config space
/// can't be read to find them.
fn report_rc(rc: &mut Rc, rp1: Option<u64>) {
    report_windows(rc);
    print_failure("link", report_link(rc));
    let bar1 = report_device(rc).or_else(|msg| {
        println!("pcie: device: {msg}");
        let find = |cpu| rc.outbound().iter().flatten().find_map(|w| w.pci_address(cpu));
        rp1.and_then(find).ok_or("no outbound window covers it")
    });
    print_failure("rp1", bar1.map(|bar1| report_rp1(rc, bar1)));
}

fn report_windows(rc: &Rc) {
    for (n, window) in rc.outbound().iter().enumerate() {
        if let Some(Outbound { pci, cpu, size }) = window {
            println!("pcie: outbound {n}: cpu {cpu:#x} to pci {pci:#x}, size {size:#x}");
        }
    }
    for n in 1..=INBOUND_WINDOWS {
        match rc.inbound(n) {
            Ok(Some(Inbound { pci, cpu, size })) => {
                println!("pcie: inbound {n}: pci {pci:#x} to cpu {cpu:#x}, size {size:#x}");
            }
            Ok(None) => {}
            Err(msg) => println!("pcie: inbound {n}: {msg}"),
        }
    }
}

fn report_link(rc: &Rc) -> Result<()> {
    let (speed, width) = link_speed_width(rc.read_root(ROOT_LINK)?);
    let [primary, secondary, subordinate] = bus_numbers(rc.read_root(ROOT_BUS_NUMBERS)?);
    println!("pcie: link: up, speed {speed}, width {width}, status {:#010x}", rc.status());
    println!("pcie: buses: primary {primary}, secondary {secondary}, subordinate {subordinate}");
    Ok(())
}

/// Report the device's config space.  Returns the PCI address of RP1's
/// peripherals, or an error if they can't be read.
fn report_device(rc: &mut Rc) -> Result<u64> {
    let id = rc.id()?;
    let command = rc.command()?;
    println!("pcie: device: {:04x}:{:04x}, command {command:#06x}", id.vendor, id.device);
    let bars = rc.bars()?;
    let [bar0, bar1, bar2, bar3, bar4, bar5] = bars;
    println!("pcie: bars: {bar0:#010x} {bar1:#010x} {bar2:#010x} {bar3:#x} {bar4:#x} {bar5:#x}");
    print_failure("msi-x", report_msix(rc));

    if id != RP1 {
        return Err("not an rp1");
    }
    if command & COMMAND_MEMORY == 0 {
        return Err("memory access is off");
    }
    memory_bar(bar1).ok_or("bar 1 is not a 32-bit memory bar")
}

fn report_msix(rc: &mut Rc) -> Result<()> {
    let reg = rc.capability(pci::CAP_MSIX)?.ok_or("no capability")?;
    let control = rc.read32(reg)?;
    let table = rc.read32(reg + 4)?;
    println!(
        "pcie: msi-x: at {reg:#x}, {} vectors, enabled {}, masked {}, table in bar {} at {:#x}",
        (control >> 16 & 0x7ff) + 1,
        control >> 31,
        control >> 30 & 1,
        table & 0b111,
        table & !0b111,
    );
    Ok(())
}

/// Report RP1's own registers, given the PCI address its peripherals are at.
fn report_rp1(rc: &Rc, bar1: u64) {
    println!("pcie: rp1: peripherals at pci {bar1:#x}");
    let page = |offset| rc.map_page(bar1 + offset);
    print_failure("rp1", page(RP1_CHIP).map(|r| println!("pcie: rp1: chip {:#010x}", r.read32(0))));
    print_failure("uart0", report_uart0(page));
    print_failure("gpio", page(RP1_GPIO).map(|r| report_gpio(&r)));
    print_failure("rp1 interrupts", page(RP1_INTERRUPTS).map(|r| report_interrupt(&r)));
}

/// The UART's own registers are left alone if its clock is off, since they may
/// not answer then.
fn report_uart0(page: impl Fn(u64) -> Result<Mmio>) -> Result<()> {
    let clocks = page(RP1_CLOCKS)?;
    let control = clocks.read32(CLK_UART_CTRL);
    let source = control >> 5 & 0x1f;
    let divisor = clocks.read32(CLK_UART_DIV);
    println!("pcie: uart0: clock {control:#010x}, source {source}, divisor {divisor:#x}");
    if control & CLK_UART_CTRL_ON == 0 {
        return Err("the clock is off");
    }

    let uart = page(RP1_UART0)?;
    let whole = uart.read32(UART_IBRD) & 0xffff;
    let sixty_fourths = uart.read32(UART_FBRD) & 0x3f;
    let hz = uart_clock_hz(whole, sixty_fourths);
    println!("pcie: uart0: baud divisors {whole} {sixty_fourths}, {hz} Hz if at {UART_BAUD} baud");
    Ok(())
}

fn report_gpio(gpio: &Mmio) {
    for n in [14, 15] {
        let control = gpio.read32(4 + 8 * n);
        println!("pcie: gpio {n}: function {}, control {control:#010x}", control & 0x1f);
    }
}

fn report_interrupt(interrupts: &Mmio) {
    let configuration = interrupts.read32(8 + 4 * UART0_SOURCE);
    println!("pcie: rp1 interrupt {UART0_SOURCE}: configuration {configuration:#010x}");
}

fn report_mip(mip: &Mmio) {
    let read = |offset| join(mip.read32(offset), mip.read32(offset + MIP_HIGH));
    println!("pcie: mip0: edge {:#018x}", read(MIP_EDGE));
    println!("pcie: mip0: masked {:#018x}", read(MIP_MASK));
    println!("pcie: mip0: masked for the firmware {:#018x}", read(MIP_FIRMWARE_MASK));
}

#[cfg(test)]
mod tests {
    use super::*;
    use port::mem::VirtRange;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");

    /// Window 0 as the firmware leaves it, and a closed one.
    const FIRMWARE_WINDOW: [u32; 5] = [0x8000_0000, 0, 0x3ff0_0000, 0x1c, 0x1c];
    const CLOSED_WINDOW: [u32; 5] = [0, 0, 0x10, 0, 0];

    const LINK_UP: (usize, u32) = (PCIE_STATUS, 0xb0);
    const BUS_1: (usize, u32) = (ROOT_BUS_NUMBERS, 0x0001_0100);

    /// A root complex whose registers are ordinary memory, and that memory.
    fn fake_rc(registers: &[(usize, u32)]) -> (Rc, *mut [u32]) {
        let words = Box::leak(vec![0u32; REGS_LEN / 4].into_boxed_slice());
        for (reg, value) in registers {
            words[reg / 4] = *value;
        }
        let words: *mut [u32] = words;
        let range = VirtRange::with_len(words.cast::<u32>() as usize, REGS_LEN);
        // SAFETY: the memory is never freed, and is aligned for 32-bit access.
        (Rc { regs: unsafe { Mmio::new(range) } }, words)
    }

    fn contents(words: *mut [u32]) -> Vec<u32> {
        // SAFETY: the memory is never freed, and one thread uses it.
        unsafe { (*words).to_vec() }
    }

    #[test]
    fn rp1_and_its_root_complex_are_found() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let node = find(&dt).unwrap();
        let range = dt.node_reg(node, 0).unwrap();
        assert_eq!(range.start.addr(), 0x10_0012_0000);
        assert!(range.size() >= REGS_LEN);

        let mip = dt.node_reg(find_mip(&dt, node).unwrap(), 0).unwrap();
        assert_eq!(mip.start.addr(), 0x10_0013_0000);
        assert!(mip.size() >= MIP_LEN);

        assert_eq!(rp1_from_tree(&dt), Some(0x1f_0000_0000));
        let pi4 = DeviceTree::new(RPI4_DTB).unwrap();
        assert!(find(&pi4).is_none());
        assert_eq!(rp1_from_tree(&pi4), None);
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
    }

    #[test]
    fn the_firmwares_outbound_window_is_decoded() {
        let window = Outbound::decode(FIRMWARE_WINDOW).unwrap();
        let expected = Outbound { pci: 0x8000_0000, cpu: 0x1c_0000_0000, size: 0x4000_0000 };
        assert_eq!(window, expected);
        assert_eq!(Outbound::decode(CLOSED_WINDOW), None);

        assert_eq!(window.translate(0x8000_0000, 4), Some(0x1c_0000_0000));
        assert_eq!(window.translate(0xbfff_f000, 0x1000), Some(0x1c_3fff_f000));
        assert_eq!(window.translate(0xbfff_f000, 0x1001), None);
        assert_eq!(window.translate(0x7fff_ffff, 4), None);
        assert_eq!(window.translate(u64::MAX, 4), None);

        assert_eq!(window.pci_address(0x1c_0003_0000), Some(0x8003_0000));
        assert_eq!(window.pci_address(0x1c_4000_0000), None);
        assert_eq!(window.pci_address(0x1b_ffff_ffff), None);
    }

    #[test]
    fn any_outbound_register_values_are_decoded() {
        let all = Outbound::decode([!0, !0, 0xfff0_0000, 0, !0]).unwrap();
        assert_eq!(all, Outbound { pci: u64::MAX, cpu: 0, size: 1 << 40 });
        assert_eq!(all.translate(u64::MAX, u64::MAX), None);
        assert_eq!(Outbound::decode([!0; 5]).unwrap().size, 1 << 20);
        assert_eq!(Outbound::decode([0, 0, 0xfff0, 0xff, 0]), None);
    }

    #[test]
    fn the_trees_inbound_windows_are_decoded() {
        for (registers, pci, cpu, size) in [
            ([7, 0, 1, 0x1f], 0, 0x1f_0000_0000, 4 << 20),
            ([21, 0x10, 1, 0], 0x10_0000_0000, 0, 64 << 30),
            ([0xffff_f01c, 0xff, 0x0013_0001, 0x10], 0xff_ffff_f000, 0x10_0013_0000, 4096),
        ] {
            assert_eq!(Inbound::decode(registers), Ok(Some(Inbound { pci, cpu, size })));
        }
    }

    #[test]
    fn closed_and_unknown_inbound_windows() {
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
        assert_eq!(Outbound::registers(0), [0x400c, 0x4010, 0x4070, 0x4080, 0x4084]);
        assert_eq!(Outbound::registers(3), [0x4024, 0x4028, 0x407c, 0x4098, 0x409c]);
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

    #[test]
    fn only_a_32_bit_memory_bar_is_taken() {
        assert_eq!(memory_bar(0x8000_0000), Some(0x8000_0000));
        assert_eq!(memory_bar(0x8000_0008), Some(0x8000_0000));
        for bar in [0x8000_0001, 0x8000_0004, !0] {
            assert_eq!(memory_bar(bar), None);
        }
    }

    #[test]
    fn baud_divisors_give_the_clock() {
        assert_eq!(uart_clock_hz(26, 3), 48_009_600);
        assert_eq!(uart_clock_hz(27, 8), 49_996_800);
        assert_eq!(uart_clock_hz(0xffff, 0x3f), 120_795_926_400);
    }

    #[test]
    fn config_space_is_not_touched_without_a_link_and_a_bus() {
        let id = (CONFIG_DATA, 0x0001_1de4);
        for registers in [&[BUS_1, id][..], &[LINK_UP, id], &[LINK_UP, id, (0x18, 0x0002_0200)]] {
            let (mut rc, words) = fake_rc(registers);
            assert!(rc.id().is_err());
            assert_eq!(contents(words)[CONFIG_INDEX / 4], 0);
        }
        let (rc, _) = fake_rc(&[BUS_1]);
        assert!(rc.read_root(ROOT_LINK).is_err());
        assert!(rc.map_page(0).is_err());
    }

    /// The report as far as config space, on registers like those the firmware
    /// leaves, writes the config index and nothing else.
    #[test]
    fn the_report_writes_only_the_config_index() {
        let mut registers = vec![
            LINK_UP,
            BUS_1,
            (ROOT_LINK, 0x7042_0000),
            (CONFIG_DATA, 0x0001_1de4),
            (CONFIG_DATA + 0x04, 0x0010_0006),
            (CONFIG_DATA + 0x14, 0x8000_0000),
            (CONFIG_DATA + 0x34, 0xb0),
            (CONFIG_DATA + 0xb0, 0x003c_0011),
            (0x4034, 21),
            (0x4038, 0x10),
            (0x40b4, 1),
        ];
        registers.extend(Outbound::registers(0).into_iter().zip(FIRMWARE_WINDOW));
        for n in 1..OUTBOUND_WINDOWS {
            registers.extend(Outbound::registers(n).into_iter().zip(CLOSED_WINDOW));
        }
        let (mut rc, words) = fake_rc(&registers);
        let mut expected = contents(words);

        report_windows(&rc);
        assert_eq!(report_link(&rc), Ok(()));
        assert_eq!(report_device(&mut rc), Ok(0x8000_0000));

        expected[CONFIG_INDEX / 4] = 0x10_0000;
        assert_eq!(contents(words), expected);
    }
}
