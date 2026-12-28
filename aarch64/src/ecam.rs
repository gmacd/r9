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

use alloc::vec::Vec;

use core::sync::atomic::{AtomicUsize, Ordering};

use port::Result;
use port::devpci;
use port::fdt::{BusSpace, DeviceTree, Node, Range, RangeMapping};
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
use crate::{gic, pcie, timer, vm};

const COMPATIBLE: &str = "pci-host-ecam-generic";

/// A bus has 32 devices of 8 functions, each with 4 KiB of config space.
const DEVICES: u8 = 32;
const FUNCTIONS: u8 = 8;
const BUS_LEN: usize = 1 << 20;

/// The IDs in `msi-map` that bus 0 has.
const BUS_REQUESTERS: u32 = 1 << 8;

/// The class code of an xHCI USB controller.
pub const XHCI: u32 = 0x0c_0330;

/// The version of an xHCI controller is in bits 31:16 of its first register.
const XHCI_VERSION_SHIFT: u32 = 16;

/// The self-test sends this many messages.
const SELFTEST_ROUNDS: usize = 2;

/// How long the self-test waits for each, which takes microseconds.
const SELFTEST_LIMIT_NS: u64 = 1_000_000_000;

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
        let translated = dt
            .bus_range_iter(node, "dma-ranges")
            .any(|bus_range| matches!(bus_range.range, Range::Translated(_)));
        if translated || dt.property(&node, "dma-coherent").is_none() {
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
            .and_then(|frame| dt.node_reg(frame, 0))
            .filter(|range| range.size() >= v2m::REGISTERS_LEN)
            .ok_or("no v2m frame in the tree")?;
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
    frame: Frame<R>,
    functions: Vec<devpci::Function>,
}

impl<R: Registers> Host<R> {
    /// Find and place all functions.  `config` must be the registers at
    /// `description.config`.
    fn new(config: R, description: &Description) -> Result<Self> {
        let Description { window, frame, .. } = *description;
        let frame = Frame::new(config.map(frame)?, frame)?;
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
        Ok(Self { config, window, frame, functions })
    }

    fn config(&self, n: usize) -> Result<Config<'_, R>> {
        let function = self.functions.get(n).ok_or("no such pci function")?;
        Config::new(&self.config, function.device, function.function)
    }

    fn open(&self, class: u32) -> Result<Option<Device<'_, R>>> {
        for (n, function) in self.functions.iter().enumerate() {
            let mut config = self.config(n)?;
            if config.class()? == class {
                if function.bars.iter().all(Option::is_none) {
                    return Err("the pci function has no bar in place");
                }
                config.change_command(0, COMMAND_MEMORY | COMMAND_MASTER)?;
                return Ok(Some(Device { host: self, config, function }));
            }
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

/// A function that answers at its BARs and may start accesses of its own.
pub struct Device<'a, R = Mmio> {
    host: &'a Host<R>,
    config: Config<'a, R>,
    function: &'a devpci::Function,
}

impl<'a, R: Registers> Device<'a, R> {
    /// Map the registers in memory BAR `n`.
    pub fn map_bar(&self, n: usize) -> Result<R> {
        let bar = self.bar(n)?;
        self.map(n, 0, bar.size)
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

    /// Turn the function's MSI-X on, with every vector masked.
    pub fn vectors(&mut self) -> Result<Vectors<'a, R>> {
        let msix = self.config.msix()?.ok_or("the pci function has no msi-x capability")?;
        let len = msix.table_len() as u64;
        let table = self.map(msix.table_bar, msix.table_offset.into(), len)?;
        for vector in 0..msix.vectors {
            let [.., control] = MsixEntry::registers(vector);
            table.write32_and_wait(control, MsixEntry::MASKED);
        }
        self.config.set_msix(&msix, true)?;
        Ok(Vectors { frame: &self.host.frame, table, count: msix.vectors })
    }
}

/// The MSI-X vectors of a function.
pub struct Vectors<'a, R = Mmio> {
    frame: &'a Frame<R>,
    table: R,
    count: usize,
}

impl<R: Registers> Vectors<'_, R> {
    /// Call `handler` each time the function sends `vector`, which is an edge: what
    /// happens in the device while the handler runs must be looked for there.
    /// Returns the ID of the GIC interrupt, which is what `handler` is given.
    pub fn attach(&self, vector: usize, handler: gic::Handler) -> Result<usize> {
        self.connect(vector, |intid| gic::enable_edge(intid, handler))
    }

    /// Set up the way of a vector's messages from the GIC, which `enable` does, back
    /// to the function.
    fn connect(&self, vector: usize, enable: impl FnOnce(usize) -> Result<()>) -> Result<usize> {
        self.check(vector)?;
        let intid = self.frame.take()?;
        enable(intid)?;
        let [address_low, address_high, data, control] = MsixEntry::registers(vector);
        self.table.write32_and_wait(control, MsixEntry::MASKED);
        let message = self.frame.message(intid).message();
        for (reg, value) in [address_low, address_high, data].into_iter().zip(message) {
            self.table.write32(reg, value);
        }
        self.table.write32_and_wait(control, 0);
        Ok(intid)
    }

    /// Mask `vector`, whose GIC interrupt is `intid`.  A message may still be on its
    /// way, so the interrupt keeps its handler, and isn't used again.
    pub fn detach(&self, vector: usize, intid: usize) -> Result<()> {
        self.check(vector)?;
        let [.., control] = MsixEntry::registers(vector);
        self.table.write32_and_wait(control, MsixEntry::MASKED);
        gic::mask(intid);
        Ok(())
    }

    /// Send by hand the message that the table has for `vector`.
    fn raise(&self, vector: usize) -> Result<()> {
        self.check(vector)?;
        let [low, high, data, _] = MsixEntry::registers(vector).map(|reg| self.table.read32(reg));
        self.frame.send(MsixEntry { address: u64::from(high) << 32 | u64::from(low), data })
    }

    fn check(&self, vector: usize) -> Result<()> {
        if vector < self.count { Ok(()) } else { Err("the pci function has no such vector") }
    }
}

static HOST: Once<Host<Mmio>> = Once::new();

/// Find and place the functions of the first host in the tree, serve them as
/// files, and test the interrupts of an xHCI controller if there is one.  Does
/// nothing on a machine without such a host.  IRQ must be unmasked, and the timer
/// running.
pub fn init(dt: &DeviceTree) {
    let Some(node) = dt.find_compatible(COMPATIBLE).find(|node| dt.node_is_enabled(node)) else {
        return;
    };
    match start(dt, node) {
        Ok(host) => devpci::register(host),
        Err(err) => return println!("pci: host left alone: {err}"),
    }
    if let Err(err) = selftest() {
        println!("pci: self-test failed: {err}");
    }
}

fn start(dt: &DeviceTree, node: Node) -> Result<&'static Host<Mmio>> {
    let description = Description::new(dt, node)?;
    let config = map_device_register(description.config, vm::PageSize::Page4K)?;
    HOST.set(Host::new(config, &description)?).map_err(|_| "there is one already")
}

/// Turn on the first function of `class`, a [class code](ConfigSpace::class), or
/// `None` if there is none.  Its driver should be the only one to ask for it.
pub fn open(class: u32) -> Result<Option<Device<'static>>> {
    HOST.get().map_or(Ok(None), |host| host.open(class))
}

static TAKEN: AtomicUsize = AtomicUsize::new(0);

/// Check that an xHCI controller answers at its BAR, and that a message with what
/// its table has for a vector arrives, each time it is sent.
fn selftest() -> Result<()> {
    let Some(mut device) = open(XHCI)? else {
        return Ok(());
    };
    let first = device.map_bar(0)?.read32(0);
    if first == !0 {
        return Err("the xhci controller doesn't answer at its bar");
    }
    let version = first >> XHCI_VERSION_SHIFT;
    let devpci::Function { device: number, function, .. } = device.function;
    println!("pci: 0.{number}.{function}: xhci {:x}.{:02x}", version >> 8, version & 0xff);

    let vectors = device.vectors()?;
    let intid = vectors.attach(0, |_| {
        TAKEN.fetch_add(1, Ordering::Relaxed);
    })?;
    let result = (1..=SELFTEST_ROUNDS).try_for_each(|round| {
        let mut arrived = || TAKEN.load(Ordering::Relaxed) == round;
        vectors.raise(0)?;
        if timer::wait_for(SELFTEST_LIMIT_NS, &mut arrived) || arrived() {
            Ok(())
        } else {
            Err("a message didn't arrive once")
        }
    });
    vectors.detach(0, intid)?;
    result?;
    println!("pci: interrupt ok");
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::cell::RefCell;
    use std::collections::BTreeMap;
    use std::rc::Rc;

    static VIRT_DTB: &[u8] = include_bytes!("../../port/lib/test/fdt/test7.dtb");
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

        fn write32(&self, offset: usize, value: u32) {
            let address = self.address(offset);
            let mut machine = self.machine.borrow_mut();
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
        let command = CONFIG + (2 << 15) + 4;
        assert_eq!(host.config.machine.borrow().words[&command], 0x0010_0000);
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
            assert!(host.open(class).is_err(), "{class:#x}");
        }
        for device in [0, 1] {
            let command = CONFIG + (device << 15) + 4;
            assert_eq!(host.config.machine.borrow().words[&command] & 0x7, 0, "{device}");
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
        let command = CONFIG + (2 << 15) + 4;
        assert_eq!(host.config.machine.borrow().words[&command], 0x0010_0006);
        let range = PhysRange::with_len(0x70_0000_8000, 0x4000);
        assert_eq!(device.map_bar(0).unwrap().range, range);
        for n in [1, 6] {
            assert!(device.map_bar(n).is_err(), "{n}");
        }
    }

    #[test]
    fn a_vector_gets_an_interrupt_of_the_frame() {
        let host = host(two_devices(), &description()).unwrap();
        let mut device = host.open(XHCI).unwrap().unwrap();
        let vectors = device.vectors().unwrap();
        assert_eq!((vectors.count, vectors.table.range.start.addr()), (16, 0x1000_b000));
        let writes = || std::mem::take(&mut host.config.machine.borrow_mut().writes);
        let _ = writes();

        let enabled = RefCell::new(vec![]);
        let enable = |intid| {
            assert!(host.config.machine.borrow().writes.is_empty(), "the gic comes first");
            enabled.borrow_mut().push(intid);
            Ok(())
        };
        assert_eq!(vectors.connect(3, enable), Ok(80));
        let entry = 0x1000_b030;
        let expected = [
            (entry + 12, 1),
            (entry, 0x802_0040),
            (entry + 4, 0),
            (entry + 8, 80),
            (entry + 12, 0),
        ];
        assert_eq!(writes(), expected);
        assert_eq!(vectors.connect(0, enable), Ok(81));
        assert_eq!(*enabled.borrow(), [80, 81]);

        let _ = writes();
        assert_eq!(vectors.raise(3), Ok(()));
        assert_eq!(writes(), [(FRAME + 0x40, 80)]);
        assert!(vectors.raise(4).is_err());
        assert!(vectors.raise(16).is_err());
        assert!(vectors.connect(16, enable).is_err());
        assert!(vectors.connect(5, |_| Err("no")).is_err());
        assert!(writes().is_empty());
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
