//! A PCI host whose config space is all in memory (ECAM, in the PCI Express Base
//! Specification), as QEMU's `virt` machine has.  Nothing has set up its functions:
//! [`init`] finds them, and places their BARs in the 32-bit memory window that the
//! device tree gives.
//!
//! Only bus 0 is used, so a bridge is listed and left alone, and so are I/O BARs.
//! Interrupts are MSI-X messages to a GICv2m frame.
//!
//! A host is used only if its devices see memory as the CPU does: at the same
//! addresses, and through the caches.

use alloc::vec;
use alloc::vec::Vec;

use core::sync::atomic::{AtomicBool, Ordering};

use port::Result;
use port::devpci;
use port::fdt::{BusSpace, DeviceTree, Node, RangeMapping};
use port::mem::{PhysAddr, PhysRange};
use port::once::Once;
use port::pci::{
    BarKind, COMMAND_IO, COMMAND_MASTER, COMMAND_MEMORY, ConfigSpace, MsixEntry, NUM_BARS, Window,
    check_register,
};
#[cfg(not(test))]
use port::println;

use crate::deviceutil::{Registers, map_device_register};
use crate::io::Mmio;
use crate::v2m::{self, Frame};
use crate::{gic, pcie, vm};

const COMPATIBLE: &str = "pci-host-ecam-generic";

/// A bus has 32 devices of 8 functions, each with 4 KiB of config space.
const DEVICES: u8 = 32;
const FUNCTIONS: u8 = 8;
const BUS_LEN: usize = 1 << 20;

/// The IDs in `msi-map` that bus 0 has.
const BUS_REQUESTERS: u32 = 1 << 8;

/// The class code of an xHCI USB controller.
pub const XHCI: u32 = 0x0c_0330;

/// What the device tree says about a host.
#[derive(Debug, PartialEq)]
struct Description {
    /// The config space of bus 0.
    config: PhysRange,

    /// The 32-bit memory window.
    window: RangeMapping,

    /// The GICv2m frame that takes the messages.
    frame: PhysRange,
}

impl Description {
    fn new(dt: &DeviceTree, node: Node) -> Result<Self> {
        let first_bus = dt.property(&node, "bus-range");
        if first_bus.and_then(|prop| dt.property_value_as_u32(&prop)).unwrap_or(0) != 0 {
            return Err("the buses don't start at 0");
        }
        let config = dt.node_reg(node, 0).ok_or("no config space in the tree")?;
        if config.size() < BUS_LEN {
            return Err("the config space is too small");
        }
        let (_, window) = pcie::memory_ranges(dt, node, "ranges")
            .find(|(space, _)| *space == BusSpace::PCI_MEMORY_32)
            .ok_or("no 32-bit memory range in the tree")?;
        if window.child_bus_addr.checked_add(window.len).is_none_or(|end| end > 1 << 32) {
            return Err("the 32-bit memory range is too long");
        }
        if window.parent_bus_addr.checked_add(window.len).is_none() {
            return Err("the cpu has no such addresses as the 32-bit memory range");
        }
        let has_dma_ranges = dt
            .property(&node, "dma-ranges")
            .is_some_and(|prop| dt.property_value_bytes(&prop) != Some(&[]));
        if has_dma_ranges || dt.property(&node, "dma-coherent").is_none() {
            return Err("its devices don't see memory as the cpu does");
        }

        let map = dt.property(&node, "msi-map").ok_or("no msi-map in the tree")?;
        let mut map = dt.property_value_as_u32_iter(&map);
        let (Some(0), Some(phandle), Some(_), Some(BUS_REQUESTERS..)) =
            (map.next(), map.next(), map.next(), map.next())
        else {
            return Err("no msi-map for bus 0 in the tree");
        };
        let frame = dt
            .node_by_phandle(phandle)
            .filter(|frame| dt.node_is_compatible(frame, v2m::COMPATIBLE))
            .filter(|frame| v2m::OVERRIDES.iter().all(|name| dt.property(frame, name).is_none()))
            .and_then(|frame| dt.node_reg(frame, 0))
            .filter(|range| range.size() >= v2m::REGISTERS_LEN)
            .ok_or("no v2m frame in the tree that can be used")?;
        Ok(Self { config: PhysRange::with_pa_len(config.start, BUS_LEN), window, frame })
    }
}

/// The config space of the function of bus 0 whose registers start at `base`.
struct Config<'a, R> {
    regs: &'a R,
    base: usize,
}

impl<'a, R> Config<'a, R> {
    fn new(regs: &'a R, device: u8, function: u8) -> Result<Self> {
        if device >= DEVICES || function >= FUNCTIONS {
            return Err("no such pci function");
        }
        Ok(Self { regs, base: usize::from(device) << 15 | usize::from(function) << 12 })
    }
}

impl<R: Registers> ConfigSpace for Config<'_, R> {
    fn read32(&mut self, reg: usize) -> Result<u32> {
        check_register(reg)?;
        Ok(self.regs.read32(self.base + reg))
    }

    fn write32(&mut self, reg: usize, value: u32) -> Result<()> {
        check_register(reg)?;
        self.regs.write32(self.base + reg, value);
        Ok(())
    }
}

/// Turn a function off, and place its memory BARs in `window`.  Returns where they
/// are.  After an error it must stay off, because a BAR may be anywhere.
fn place(
    config: &mut impl ConfigSpace,
    window: &mut Window,
) -> Result<[Option<devpci::Bar>; NUM_BARS]> {
    config.change_command(COMMAND_IO | COMMAND_MEMORY | COMMAND_MASTER, 0)?;
    let kinds = config.bars()?;
    let mut bars = [None; NUM_BARS];
    for (n, kind) in kinds.into_iter().enumerate() {
        bars[n] = match kind {
            None | Some(BarKind::Io) => None,
            Some(BarKind::Memory32(size)) => {
                let address = window.take(size.into())?;
                let low = u32::try_from(address).map_err(|_| "a pci bar is above 4 gib")?;
                config.place_bar(n, low)?;
                Some(devpci::Bar { address, size: size.into() })
            }
            Some(BarKind::Memory64(size)) => {
                let address = window.take(size)?;
                config.place_wide_bar(n, address)?;
                Some(devpci::Bar { address, size })
            }
        };
    }
    Ok(bars)
}

/// A host and the functions on its bus 0.
struct Host<R> {
    config: R,
    window: RangeMapping,
    frame: Frame,
    functions: Vec<devpci::Function>,

    /// Whether there is a [`Device`] of each function.
    is_open: Vec<AtomicBool>,
}

impl<R: Registers> Host<R> {
    /// Find and place all functions.  `config` must be the registers at
    /// `description.config`.
    fn new(config: R, description: &Description) -> Result<Self> {
        let Description { window, frame, .. } = *description;
        let frame = Frame::new(&config.map(frame)?, frame)?;
        let mut free = Window::new(window.child_bus_addr, window.len)?;
        let mut functions = Vec::new();
        for device in 0..DEVICES {
            for function in 0..FUNCTIONS {
                let mut config = Config::new(&config, device, function)?;
                if config.answers()? {
                    let bars = place(&mut config, &mut free).unwrap_or_else(|err| {
                        println!("pci: 0.{device}.{function} left alone: {err}");
                        [None; NUM_BARS]
                    });
                    functions.push(devpci::Function { bus: 0, device, function, bars });
                } else if function == 0 {
                    break;
                }
                if function == 0 && !config.has_more_functions()? {
                    break;
                }
            }
        }
        let is_open = functions.iter().map(|_| AtomicBool::new(false)).collect();
        Ok(Self { config, window, frame, functions, is_open })
    }

    fn config(&self, n: usize) -> Result<Config<'_, R>> {
        let function = self.functions.get(n).ok_or("no such pci function")?;
        Config::new(&self.config, function.device, function.function)
    }

    fn open(&self, class: u32) -> Result<Option<Device<'_, R>>> {
        for (n, (function, is_open)) in self.functions.iter().zip(&self.is_open).enumerate() {
            let mut config = self.config(n)?;
            if config.class()? != class
                || function.bars.iter().all(Option::is_none)
                || is_open.swap(true, Ordering::Acquire)
            {
                continue;
            }
            let mut device = Device { host: self, config, function, is_open };
            device.config.change_command(0, COMMAND_MEMORY)?;
            return Ok(Some(device));
        }
        Ok(None)
    }
}

impl<R: Registers + Sync> devpci::Bus for Host<R> {
    fn functions(&self) -> &[devpci::Function] {
        &self.functions
    }

    fn read32(&self, n: usize, reg: usize) -> Result<u32> {
        self.config(n)?.read32(reg)
    }
}

/// A function that answers at its BARs, and is its driver's alone.  Dropping this
/// turns the function off, and lets it be opened again if that worked.
pub struct Device<'a, R: Registers = Mmio> {
    host: &'a Host<R>,
    config: Config<'a, R>,
    function: &'a devpci::Function,
    is_open: &'a AtomicBool,
}

impl<R: Registers> Drop for Device<'_, R> {
    fn drop(&mut self) {
        match self.turn_off() {
            Ok(()) => self.is_open.store(false, Ordering::Release),
            Err(err) => println!("pci: a function stays on, and isn't opened again: {err}"),
        }
    }
}

impl<'a, R: Registers> Device<'a, R> {
    /// Keep the function from answering, from DMA and from messages, in that order, so
    /// that it doesn't fall back to its interrupt pin while it can still be a master.
    fn turn_off(&mut self) -> Result<()> {
        self.config.change_command(COMMAND_MEMORY | COMMAND_MASTER, 0)?;
        match self.config.msix()? {
            Some(msix) => self.config.set_msix(&msix, false),
            None => Ok(()),
        }
    }

    /// Let the function start accesses of its own, which are DMA and messages.  Its
    /// driver should reset it first, so that it doesn't go on with old ones.
    pub fn enable_bus_master(&mut self) -> Result<()> {
        self.config.change_command(0, COMMAND_MASTER)
    }

    /// Map the registers in memory BAR `n`.
    pub fn map_bar(&self, n: usize) -> Result<R> {
        let bar = self.bar(n)?;
        self.map(n, 0, bar.size)
    }

    /// The bytes of memory BAR `n`.
    pub fn bar_len(&self, n: usize) -> Result<usize> {
        self.bar(n).map(|bar| bar.size as usize)
    }

    fn bar(&self, n: usize) -> Result<devpci::Bar> {
        self.function.bars.get(n).copied().flatten().ok_or("the pci function has no such bar")
    }

    /// Map the `len` bytes at `offset` in BAR `n`.
    fn map(&self, n: usize, offset: u64, len: u64) -> Result<R> {
        let bar = self.bar(n)?;
        if offset.checked_add(len).is_none_or(|end| end > bar.size) {
            return Err("the registers don't fit their pci bar");
        }
        let RangeMapping { child_bus_addr, parent_bus_addr, .. } = self.host.window;
        let start = PhysAddr::new(bar.address - child_bus_addr + parent_bus_addr + offset);
        self.host.config.map(PhysRange::with_pa_len(start, len as usize))
    }

    /// Turn the function's MSI-X on, with every vector masked.  The vectors keep the
    /// function on, so whatever else needs the device comes before this.
    pub fn vectors(mut self) -> Result<Vectors<'a, R>> {
        let msix = self.config.msix()?.ok_or("the pci function has no msi-x capability")?;
        let len = msix.table_len() as u64;
        let table = self.map(msix.table_bar, msix.table_offset.into(), len)?;
        for vector in 0..msix.vectors {
            set_masked(&table, vector, true);
        }
        self.config.set_msix(&msix, true)?;
        Ok(Vectors { device: self, table, intids: vec![None; msix.vectors] })
    }
}

/// Mask or unmask a vector, and leave the reserved bits beside the mask alone.
fn set_masked(table: &impl Registers, vector: usize, masked: bool) {
    let [.., control] = MsixEntry::registers(vector);
    let others = table.read32(control) & !MsixEntry::MASKED;
    table.write32_and_wait(control, others | if masked { MsixEntry::MASKED } else { 0 });
}

/// The MSI-X vectors of a function, which stays on as long as this is there.
pub struct Vectors<'a, R: Registers = Mmio> {
    device: Device<'a, R>,
    table: R,

    /// The GIC interrupt of each vector that is attached.
    intids: Vec<Option<usize>>,
}

/// A vector that has a GIC interrupt and its handler.
#[must_use]
#[derive(Debug, PartialEq)]
pub struct Attached {
    vector: usize,
    intid: usize,
}

impl Attached {
    /// The ID of the GIC interrupt, which is what the handler is given.
    pub fn intid(&self) -> usize {
        self.intid
    }
}

impl<R: Registers> Vectors<'_, R> {
    /// Give `vector` a GIC interrupt that calls `handler`.  The vector stays masked
    /// until [`Vectors::unmask`], so that a driver can first keep the interrupt's ID
    /// where the handler looks for it.
    pub fn attach(&mut self, vector: usize, handler: gic::Handler) -> Result<Attached> {
        self.connect(vector, |intid| gic::enable_edge(intid, handler))
    }

    /// As [`Vectors::attach`], where `enable` is what enables the GIC interrupt.
    fn connect(
        &mut self,
        vector: usize,
        enable: impl FnOnce(usize) -> Result<()>,
    ) -> Result<Attached> {
        let slot = self.intids.get_mut(vector).ok_or("the pci function has no such vector")?;
        if slot.is_some() {
            return Err("the pci function's vector is attached already");
        }
        let frame = &self.device.host.frame;
        let intid = frame.take()?;
        enable(intid)?;
        *slot = Some(intid);
        let [address_low, address_high, data, _] = MsixEntry::registers(vector);
        let message = frame.message(intid).message();
        for (reg, value) in [address_low, address_high, data].into_iter().zip(message) {
            self.table.write32(reg, value);
        }
        Ok(Attached { vector, intid })
    }

    /// Let the function send the vector's message, at once if it has waited to.  Each
    /// is an edge: what happens in the device while the handler runs must be looked
    /// for there.
    pub fn unmask(&self, attached: &Attached) -> Result<()> {
        self.check(attached)?;
        set_masked(&self.table, attached.vector, false);
        Ok(())
    }

    /// Mask a vector and its GIC interrupt.  A message may still be on its way, so the
    /// interrupt keeps its handler, and isn't used again.
    pub fn detach(&mut self, attached: Attached) -> Result<()> {
        self.disconnect(attached, gic::mask)
    }

    /// As [`Vectors::detach`], where `mask` is what masks the GIC interrupt.
    fn disconnect(&mut self, attached: Attached, mask: impl FnOnce(usize)) -> Result<()> {
        self.check(&attached)?;
        set_masked(&self.table, attached.vector, true);
        mask(attached.intid);
        self.intids[attached.vector] = None;
        Ok(())
    }

    /// Keep the function from starting accesses of its own, DMA and messages, for good.
    /// This is for one that failed, whose vectors stay attached.
    pub fn stop(&mut self) -> Result<()> {
        self.device.config.change_command(COMMAND_MASTER, 0)
    }

    /// Check that `attached` is a vector of this function that is attached now.  No two
    /// ever have the same interrupt.
    fn check(&self, attached: &Attached) -> Result<()> {
        if self.intids.get(attached.vector) == Some(&Some(attached.intid)) {
            Ok(())
        } else {
            Err("the vector isn't attached")
        }
    }
}

static HOST: Once<Host<Mmio>> = Once::new();

/// Find and place the functions of the first host in the tree, and serve them as
/// files.  Does nothing on a machine without such a host.
pub fn init(dt: &DeviceTree) {
    let Some(node) = dt.find_compatible(COMPATIBLE).find(|node| dt.node_is_enabled(node)) else {
        return;
    };
    match start(dt, node) {
        Ok(host) => devpci::register(host),
        Err(err) => println!("pci: host left alone: {err}"),
    }
}

fn start(dt: &DeviceTree, node: Node) -> Result<&'static Host<Mmio>> {
    let description = Description::new(dt, node)?;
    let config = map_device_register(description.config, vm::PageSize::Page4K)?;
    HOST.set(Host::new(config, &description)?).map_err(|_| "there is one already")
}

/// Have the first function of `class`, a [class code](ConfigSpace::class), answer at
/// its BARs.  `None` if there is none left that has BARs in place and isn't open.
pub fn open(class: u32) -> Result<Option<Device<'static>>> {
    HOST.get().map_or(Ok(None), |host| host.open(class))
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    use std::rc::Rc;

    static VIRT_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test9.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");
    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");

    const CONFIG: u64 = 0x40_1000_0000;
    const FRAME: u64 = 0x802_0000;

    /// Memory, by address, in which BARs and the command register keep only the bits
    /// that a mask has.  What nothing has reads as all ones.
    #[derive(Default)]
    struct Machine {
        words: BTreeMap<u64, u32>,
        masks: BTreeMap<u64, (u32, u32)>,
        writes: Vec<(u64, u32)>,
    }

    impl Machine {
        fn new() -> Self {
            let mut machine = Self::default();
            machine.words.insert(FRAME + 8, 0x0050_0040);
            machine
        }

        /// Add a function with these BARs, each what it keeps of all ones and its
        /// flags.
        fn add(
            &mut self,
            device: u64,
            function: u64,
            header_class: (u32, u32),
            bars: &[(u32, u32)],
        ) {
            let base = CONFIG + (device << 15) + (function << 12);
            let (header, class) = header_class;
            for reg in (0..0x100).step_by(4) {
                self.words.insert(base + reg, 0);
            }
            let list = [(0x00, 0x000d_1b36), (0x04, 0x0010_0007), (0x08, class << 8 | 1)];
            let msix = [(0x0c, header), (0x34, 0x90), (0x90, 0x000f_0011), (0x94, 0x3000)];
            for (reg, value) in list.into_iter().chain(msix) {
                self.words.insert(base + reg, value);
            }
            self.masks.insert(base + 4, (0x7, 0x0010_0000));
            for (reg, bar) in (0x10..0x28).step_by(4).zip(bars.iter().chain(&[(0, 0); 6])) {
                self.words.insert(base + reg, bar.1);
                self.masks.insert(base + reg, *bar);
            }
        }
    }

    #[derive(Clone)]
    struct FakeRegisters {
        machine: Rc<RefCell<Machine>>,
        range: PhysRange,
    }

    impl FakeRegisters {
        fn address(&self, offset: usize) -> u64 {
            assert!(offset.is_multiple_of(4) && offset + 4 <= self.range.size(), "{offset:#x}");
            self.range.start.addr() + offset as u64
        }
    }

    impl Registers for FakeRegisters {
        fn read32(&self, offset: usize) -> u32 {
            *self.machine.borrow().words.get(&self.address(offset)).unwrap_or(&!0)
        }

        /// A BAR may change only while the function doesn't answer at any.
        fn write32(&self, offset: usize, value: u32) {
            let address = self.address(offset);
            let mut machine = self.machine.borrow_mut();
            if address >= CONFIG && (0x10..0x28).contains(&(address & 0xfff)) {
                assert_eq!(machine.words[&(address & !0xfff | 4)] & 0b11, 0, "{address:#x}");
            }
            let (mask, flags) = *machine.masks.get(&address).unwrap_or(&(!0, 0));
            machine.words.insert(address, value & mask | flags);
            machine.writes.push((address, value));
        }

        fn map(&self, range: PhysRange) -> Result<Self> {
            Ok(Self { machine: Rc::clone(&self.machine), range })
        }
    }

    fn description() -> Description {
        Description {
            config: PhysRange::with_len(CONFIG, BUS_LEN),
            window: RangeMapping {
                child_bus_addr: 0x1000_0000,
                parent_bus_addr: 0x1000_0000,
                len: 0x2eff_0000,
            },
            frame: PhysRange::with_len(FRAME, 0x1000),
        }
    }

    impl Host<FakeRegisters> {
        /// What the command register of function 0 of `device` holds.
        fn command(&self, device: u64) -> u32 {
            self.config.machine.borrow().words[&(CONFIG + (device << 15) + 4)]
        }

        /// The writes since this was last called.
        fn writes(&self) -> Vec<(u64, u32)> {
            std::mem::take(&mut self.config.machine.borrow_mut().writes)
        }
    }

    fn host(machine: Machine, description: &Description) -> Result<Host<FakeRegisters>> {
        let machine = Rc::new(RefCell::new(machine));
        Host::new(FakeRegisters { machine, range: description.config }, description)
    }

    /// A network card with an I/O BAR, two memory BARs of 32 bits and one of 64, and
    /// an xHCI controller.
    fn two_devices() -> Machine {
        let mut machine = Machine::new();
        let card = [(0xffff_ffe0, 1), (!0xfff, 0), (0, 0), (0, 0), (0xffff_c000, 0xc), (!0, 0)];
        machine.add(1, 0, (0, 0x02_0000), &card);
        machine.add(2, 0, (0, XHCI), &[(0xffff_c000, 4), (!0, 0)]);
        machine
    }

    fn bar(address: u64, size: u64) -> Option<devpci::Bar> {
        Some(devpci::Bar { address, size })
    }

    #[test]
    fn the_tree_of_virt_gives_the_host() {
        let dt = DeviceTree::new(VIRT_DTB).unwrap();
        let node = dt.find_compatible(COMPATIBLE).next().unwrap();
        assert_eq!(Description::new(&dt, node), Ok(description()));
    }

    #[test]
    fn a_tree_that_lacks_something_is_an_error() {
        for name in ["reg\0", "ranges\0", "msi-map\0", "dma-coherent\0", "arm,gic-v2m-frame\0"] {
            let mut dtb = VIRT_DTB.to_vec();
            for at in 0..dtb.len() - name.len() {
                if dtb[at..].starts_with(name.as_bytes()) {
                    dtb[at] = b'x';
                }
            }
            let dt = DeviceTree::new(&dtb).unwrap();
            let node = dt.find_compatible(COMPATIBLE).next().unwrap();
            assert!(Description::new(&dt, node).is_err(), "{name:?}");
        }
    }

    fn word(dtb: &[u8], at: usize) -> usize {
        u32::from_be_bytes(dtb[at..at + 4].try_into().unwrap()) as usize
    }

    /// The tree of `virt`, where cell `n` of the first property `name`, which is the
    /// host's, holds `value`.
    fn tree_with(name: &str, n: usize, value: u32) -> Vec<u8> {
        with_cell(VIRT_DTB, name, n, value)
    }

    fn with_cell(dtb: &[u8], name: &str, n: usize, value: u32) -> Vec<u8> {
        let mut dtb = dtb.to_vec();
        let (structs, strings) = (word(&dtb, 8), word(&dtb, 12));
        let name = format!("\0{name}\0");
        let name = dtb[strings..].windows(name.len()).position(|w| w == name.as_bytes()).unwrap();
        let property = (structs..strings)
            .step_by(4)
            .find(|at| word(&dtb, *at) == 3 && word(&dtb, at + 8) == name + 1)
            .unwrap();
        let cell = property + 12 + 4 * n;
        assert!(4 * n < word(&dtb, property + 4));
        dtb[cell..cell + 4].copy_from_slice(&value.to_be_bytes());
        dtb
    }

    /// The tree of `virt`, where `node` has the property `name` too, of these cells.
    fn tree_with_new(node: &str, name: &str, cells: &[u32]) -> Vec<u8> {
        let mut dtb = VIRT_DTB.to_vec();
        let strings_len = word(&dtb, 32);
        let start = dtb.windows(node.len()).position(|w| w == node.as_bytes()).unwrap();
        let start = (start + node.len() + 1).next_multiple_of(4);
        let header = [3, 4 * cells.len() as u32, strings_len as u32];
        let property: Vec<_> = header.iter().chain(cells).flat_map(|v| v.to_be_bytes()).collect();
        dtb.splice(start..start, property.iter().copied());
        dtb.extend(name.bytes().chain([0]));
        let grown = [(4, property.len() + name.len() + 1), (12, property.len())];
        for (at, more) in grown.into_iter().chain([(32, name.len() + 1), (36, property.len())]) {
            let value = (word(&dtb, at) + more) as u32;
            dtb[at..at + 4].copy_from_slice(&value.to_be_bytes());
        }
        dtb
    }

    fn describe(dtb: &[u8]) -> Result<Description> {
        let dt = DeviceTree::new(dtb).unwrap();
        let node = dt.find_compatible(COMPATIBLE).next().unwrap();
        Description::new(&dt, node)
    }

    #[test]
    fn values_that_cannot_be_used_are_errors() {
        for (name, n, good, bad) in [
            ("bus-range", 0, 0, 1),
            ("reg", 3, 0x10_0000, 0xf_ffff),
            ("ranges", 7, 0x0200_0000, 0x0300_0000),
            ("ranges", 7, 0x0200_0000, 0x0100_0000),
            ("ranges", 13, 0xf000_0000, 0xf000_0001),
            ("msi-map", 0, 0, 1),
            ("msi-map", 3, 0x100, 0xff),
        ] {
            assert!(describe(&tree_with(name, n, good)).is_ok(), "{name} {good:#x}");
            assert!(describe(&tree_with(name, n, bad)).is_err(), "{name} {bad:#x}");
        }
    }

    #[test]
    fn a_window_that_the_cpu_cannot_address_is_an_error() {
        let high = tree_with("ranges", 10, !0);
        assert!(describe(&high).is_ok());
        assert!(describe(&with_cell(&high, "ranges", 11, 0xd100_ffff)).is_ok());
        assert!(describe(&with_cell(&high, "ranges", 11, 0xd101_0000)).is_err());
    }

    #[test]
    fn properties_that_change_the_meaning_of_others_are_errors() {
        let (host, frame) = ("pcie@10000000", "v2m@8020000");
        assert_eq!(describe(&tree_with_new(host, "dma-ranges", &[])), Ok(description()));
        assert_eq!(describe(&tree_with_new(frame, "x", &[80])), Ok(description()));
        for (node, name, cells) in [
            (host, "dma-ranges", &[0x0200_0000, 0, 0, 0, 0, 1, 0][..]),
            (host, "dma-ranges", &[0]),
            (frame, "arm,msi-base-spi", &[80]),
            (frame, "arm,msi-num-spis", &[64]),
        ] {
            assert!(describe(&tree_with_new(node, name, cells)).is_err(), "{name} {cells:x?}");
        }
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_boards_have_no_such_host() {
        for dtb in [RPI4_DTB, PI500_DTB] {
            let dt = DeviceTree::new(dtb).unwrap();
            assert!(dt.find_compatible(COMPATIBLE).next().is_none());
        }
    }

    #[test]
    fn a_function_has_its_place_in_config_space() {
        let machine = Rc::new(RefCell::new(Machine::new()));
        let regs = FakeRegisters { machine, range: PhysRange::with_len(CONFIG, BUS_LEN) };
        let base = |device, function| Config::new(&regs, device, function).map(|c| c.base);
        assert_eq!(base(0, 0), Ok(0));
        assert_eq!(base(2, 1), Ok(0x1_1000));
        assert_eq!(base(31, 7), Ok(0xf_f000));
        assert!(base(32, 0).is_err());
        assert!(base(0, 8).is_err());

        let mut last = Config::new(&regs, 31, 7).unwrap();
        assert_eq!(last.read32(0xffc), Ok(!0));
        for reg in [0x1000, 0xffe, 1, usize::MAX & !3] {
            assert!(last.read32(reg).is_err(), "{reg:#x}");
            assert!(last.write32(reg, 0).is_err(), "{reg:#x}");
        }
    }

    #[test]
    fn functions_are_found_and_their_bars_placed() {
        let host = host(two_devices(), &description()).unwrap();
        let [card, xhci] = &host.functions[..] else { panic!("{:?}", host.functions) };
        assert_eq!((card.bus, card.device, card.function), (0, 1, 0));
        assert_eq!((xhci.bus, xhci.device, xhci.function), (0, 2, 0));
        let none = None;
        let expected = [none, bar(0x1000_0000, 0x1000), none, none, bar(0x1000_4000, 0x4000), none];
        assert_eq!(card.bars, expected);
        assert_eq!(xhci.bars, [bar(0x1000_8000, 0x4000), none, none, none, none, none]);
        assert_eq!(host.command(2), 0x0010_0000);
    }

    /// Off before a BAR holds ones, and each BAR put back before the next.
    #[test]
    fn a_function_is_off_before_its_bars_change() {
        let host = host(two_devices(), &description()).unwrap();
        let base = CONFIG + (2 << 15);
        let writes = host.writes();
        let writes: Vec<_> =
            writes.iter().filter(|w| w.0 >= base).map(|w| (w.0 - base, w.1)).collect();
        let mut expected = vec![(0x04, 0), (0x10, !0), (0x10, 4)];
        expected.extend((0x14..0x28).step_by(4).flat_map(|reg| [(reg, !0), (reg, 0)]));
        expected.extend([(0x10, 0x1000_8000), (0x14, 0)]);
        assert_eq!(writes, expected);
    }

    #[test]
    fn functions_beyond_the_first_are_found_only_where_there_are_more() {
        let mut machine = Machine::new();
        machine.add(3, 0, (0x0080_0000, 0), &[]);
        machine.add(3, 5, (0, 0), &[(!0xfff, 0)]);
        machine.add(4, 0, (0, 0), &[]);
        machine.add(4, 1, (0, 0), &[]);
        machine.add(5, 1, (0, 0), &[]);
        let host = host(machine, &description()).unwrap();
        let found: Vec<_> = host.functions.iter().map(|f| (f.device, f.function)).collect();
        assert_eq!(found, [(3, 0), (3, 5), (4, 0)]);
        assert_eq!(host.functions[1].bars[0], bar(0x1000_0000, 0x1000));
    }

    /// Such a vendor stands for a function that isn't ready yet.
    #[test]
    fn a_function_that_asks_for_a_retry_is_not_there() {
        let mut machine = two_devices();
        machine.words.insert(CONFIG + (1 << 15), 0xffff_0001);
        let host = host(machine, &description()).unwrap();
        let found: Vec<_> = host.functions.iter().map(|f| f.device).collect();
        assert_eq!(found, [2]);
    }

    /// The bridge, and the function whose BAR is too big, are listed, and the one
    /// after them still finds its place.  Neither can be turned on.
    #[test]
    fn a_function_that_cannot_be_placed_stays_off() {
        let mut machine = two_devices();
        machine.add(0, 0, (0x0001_0000, 0x06_0400), &[(!0xfff, 0)]);
        machine.add(1, 0, (0, 0), &[(0xc000_0000, 0)]);
        let host = host(machine, &description()).unwrap();
        let bars: Vec<_> = host.functions.iter().map(|f| f.bars[0]).collect();
        assert_eq!(bars, [None, None, bar(0x1000_0000, 0x4000)]);
        for class in [0, 0x06_0400] {
            assert!(host.open(class).unwrap().is_none(), "{class:#x}");
        }
        for device in [0, 1] {
            assert_eq!(host.command(device) & 0x7, 0, "{device}");
        }
    }

    /// The CPU has the window elsewhere than the bus.
    #[test]
    fn a_device_is_opened_by_class_and_its_bar_mapped() {
        let window = RangeMapping { parent_bus_addr: 0x70_0000_0000, ..description().window };
        let host = host(two_devices(), &Description { window, ..description() }).unwrap();
        assert!(host.open(0x0c_0320).unwrap().is_none());
        let device = host.open(XHCI).unwrap().unwrap();
        assert_eq!(device.function.device, 2);
        assert_eq!(host.command(2), 0x0010_0002);
        let range = PhysRange::with_len(0x70_0000_8000, 0x4000);
        assert_eq!(device.map_bar(0).unwrap().range, range);
        assert_eq!(device.bar_len(0), Ok(0x4000));
        for n in [1, 6] {
            assert!(device.map_bar(n).is_err(), "{n}");
        }
    }

    /// The MSI-X table of the xHCI controller of [`two_devices`].
    const TABLE: u64 = 0x1000_b000;

    #[test]
    fn a_function_is_on_only_while_it_is_open() {
        let host = host(two_devices(), &description()).unwrap();
        let mut device = host.open(XHCI).unwrap().unwrap();
        assert_eq!(host.command(2), 0x0010_0002);
        assert!(host.open(XHCI).unwrap().is_none());
        device.enable_bus_master().unwrap();
        assert_eq!(host.command(2), 0x0010_0006);
        let vectors = device.vectors().unwrap();
        assert_eq!(host.command(2), 0x0010_0006);
        assert!(host.open(XHCI).unwrap().is_none());
        drop(vectors);
        assert_eq!(host.command(2), 0x0010_0000);
        assert!(host.open(XHCI).unwrap().is_some());
    }

    /// Its driver may drop it with a vector attached and unmasked.  The next one finds
    /// MSI-X off, and it isn't on again before the old vector is masked.
    #[test]
    fn a_function_that_was_dropped_has_no_msix_left() {
        let host = host(two_devices(), &description()).unwrap();
        let control = CONFIG + (2 << 15) + 0x90;
        let word = |address| host.config.machine.borrow().words[&address];
        let mut vectors = host.open(XHCI).unwrap().unwrap().vectors().unwrap();
        let old = vectors.connect(0, |_| Ok(())).unwrap();
        vectors.unmask(&old).unwrap();
        assert_eq!((word(control), word(TABLE + 12) & 1), (0x800f_0011, 0));
        let _ = host.writes();
        drop(vectors);
        let command = CONFIG + (2 << 15) + 4;
        assert_eq!(host.writes(), [(command, 0), (control, 0x000f_0011)]);

        let vectors = host.open(XHCI).unwrap().unwrap().vectors().unwrap();
        assert_eq!((word(control), word(TABLE + 12) & 1), (0x800f_0011, 1));
        assert_eq!(vectors.unmask(&old), Err("the vector isn't attached"));
    }

    #[test]
    fn a_function_that_failed_can_be_stopped() {
        let host = host(two_devices(), &description()).unwrap();
        let mut device = host.open(XHCI).unwrap().unwrap();
        device.enable_bus_master().unwrap();
        let mut vectors = device.vectors().unwrap();
        let attached = vectors.connect(0, |_| Ok(())).unwrap();
        assert_eq!(host.command(2), 0x0010_0006);
        assert_eq!(vectors.stop(), Ok(()));
        assert_eq!(host.command(2), 0x0010_0002);
        assert_eq!(vectors.stop(), Ok(()));
        assert_eq!(vectors.disconnect(attached, |_| {}), Ok(()));
    }

    /// The command register, or the control of MSI-X, keeps a bit that is on.
    #[test]
    fn a_function_that_stays_on_is_not_opened_again() {
        for (reg, kept) in [(0x04, 0x0010_0004), (0x90, 0x800f_0011)] {
            let host = host(two_devices(), &description()).unwrap();
            let mut device = host.open(XHCI).unwrap().unwrap();
            device.enable_bus_master().unwrap();
            let mut vectors = device.vectors().unwrap();
            let masks = &host.config.machine;
            masks.borrow_mut().masks.insert(CONFIG + (2 << 15) + reg, (0x7, kept));
            assert_eq!(vectors.stop().is_err(), reg == 0x04);
            drop(vectors);
            assert!(host.open(XHCI).unwrap().is_none(), "{reg:#x}");
        }
    }

    #[test]
    fn functions_of_one_class_are_opened_one_after_another() {
        let mut machine = two_devices();
        machine.add(3, 0, (0, XHCI), &[(0xffff_c000, 4), (!0, 0)]);
        let host = host(machine, &description()).unwrap();
        let first = host.open(XHCI).unwrap().unwrap();
        let second = host.open(XHCI).unwrap().unwrap();
        assert_eq!((first.function.device, second.function.device), (2, 3));
        assert!(host.open(XHCI).unwrap().is_none());
        drop(first);
        assert_eq!((host.command(2), host.command(3)), (0x0010_0000, 0x0010_0002));
        assert_eq!(host.open(XHCI).unwrap().unwrap().function.device, 2);

        let mut others = second.vectors().unwrap();
        let mut vectors = host.open(XHCI).unwrap().unwrap().vectors().unwrap();
        let of_other = others.connect(0, |_| Ok(())).unwrap();
        let own = vectors.connect(0, |_| Ok(())).unwrap();
        assert_ne!(of_other, own);
        let _ = host.writes();
        assert!(vectors.unmask(&of_other).is_err());
        assert!(vectors.disconnect(of_other, |_| panic!("masked at the gic")).is_err());
        assert!(host.writes().is_empty());
    }

    #[test]
    fn every_vector_is_masked_before_msix_is_on() {
        let host = host(two_devices(), &description()).unwrap();
        let device = host.open(XHCI).unwrap().unwrap();
        for vector in 0..16 {
            let control = TABLE + 16 * vector + 12;
            host.config.machine.borrow_mut().words.insert(control, 0xabcd_0000);
        }
        let _ = host.writes();
        let vectors = device.vectors().unwrap();
        assert_eq!(vectors.intids.len(), 16);
        let masks = (0..16).map(|vector| (TABLE + 16 * vector + 12, 0xabcd_0001));
        let expected: Vec<_> = masks.chain([(CONFIG + (2 << 15) + 0x90, 0x800f_0011)]).collect();
        assert_eq!(host.writes(), expected);
    }

    #[test]
    fn a_vector_gets_an_interrupt_of_the_frame() {
        let host = host(two_devices(), &description()).unwrap();
        let mut vectors = host.open(XHCI).unwrap().unwrap().vectors().unwrap();
        let entry = TABLE + 0x30;
        host.config.machine.borrow_mut().words.insert(entry + 12, 0xabcd_0001);
        let _ = host.writes();

        let enabled = RefCell::new(vec![]);
        let enable = |intid| {
            assert!(host.writes().is_empty(), "the gic comes first");
            enabled.borrow_mut().push(intid);
            Ok(())
        };
        let attached = vectors.connect(3, enable).unwrap();
        assert_eq!(attached.intid(), 80);
        assert_eq!(host.writes(), [(entry, 0x802_0040), (entry + 4, 0), (entry + 8, 80)]);
        assert!(vectors.connect(3, enable).is_err());
        assert!(vectors.connect(16, enable).is_err());
        assert!(host.writes().is_empty());

        assert_eq!(vectors.unmask(&attached), Ok(()));
        assert_eq!(host.writes(), [(entry + 12, 0xabcd_0000)]);
        assert_eq!(vectors.connect(0, enable).unwrap().intid(), 81);
        assert!(vectors.connect(5, |_| Err("no")).is_err());
        let _ = host.writes();
        assert_eq!(vectors.connect(5, enable).unwrap().intid(), 83);
        assert_eq!(*enabled.borrow(), [80, 81, 83]);
        let _ = host.writes();

        let mut masked = None;
        let mask = |intid| {
            assert_eq!(host.writes(), [(entry + 12, 0xabcd_0001)], "the function comes first");
            masked = Some(intid);
        };
        assert_eq!(vectors.disconnect(attached, mask), Ok(()));
        assert_eq!(masked, Some(80));
        assert_eq!(vectors.connect(3, enable).unwrap().intid(), 84);
    }

    #[test]
    fn a_table_outside_its_bar_is_refused() {
        for table in [0x3f10, 0x3001, 0xffff_fff8] {
            let mut machine = two_devices();
            machine.words.insert(CONFIG + (2 << 15) + 0x94, table);
            let host = host(machine, &description()).unwrap();
            assert!(host.open(XHCI).unwrap().unwrap().vectors().is_err(), "{table:#x}");
        }
    }
}
