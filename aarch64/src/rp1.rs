//! RP1, the Pi 5 family's I/O chip: its interrupts, the memory that devices in it use,
//! the clock and pins of its UART0, and the pins of its USB sockets' power.
//!
//! # Interrupts
//!
//! RP1 has no wires to the GIC.  When a source is raised, RP1 writes a message,
//! MSI-X vector n for source n, to the MIP, which raises the GIC interrupt that
//! [`interrupt`] takes.
//!
//! Most sources are levels.  RP1 sends one message for a level, and no other until it
//! is told to look at the source again.  That acknowledgement follows the handler:
//! before it, the source would still be raised and RP1 would send another message at
//! once, and without it the source goes quiet for good.
//!
//! The USB controllers' sources are edges by the tree, and each gives a message without being
//! acknowledged.  One that comes while the handler runs is not lost: the interrupt is an
//! edge for the GIC too, which keeps it until the handler has returned.  So a handler has
//! to clear what the device shows as pending *before* it looks for what has happened.
//! What happens after the look is then a new edge.  An edge that comes before its source
//! is attached is gone, and one that comes while it is masked may be.  For that
//! [`unmask`](Shared::unmask) calls the handler of an edge itself.
//!
//! A message is a write that nothing waits for, and so is the write that sets
//! it off.  What a message passes through is therefore set up from the far end:
//! the GIC, the MIP, RP1's vector, and the source last.  Each step is read back
//! before the next, because they are different devices, and only a read shows
//! that a write has arrived.
//!
//! # Bus mastering
//!
//! Messages and DMA are both accesses that RP1 starts, and one bit allows them all.  Its
//! users are the attached sources and the blocks of [`Memory`].  It is on from the first
//! of them to the last, whichever kind that is.  Nothing here can turn the bit on after
//! [`pcie::Rp1::keep_from_memory`], which is called before all this for a USB controller or
//! an Ethernet MAC that may still run, or later by [`Memory::give_up`].
//!
//! # A device that fails
//!
//! Bus mastering can't be turned off to keep one failed USB controller from memory,
//! because the UART's messages need it.  The controller has to be reset instead, in two
//! steps (the sections are those of the xHCI specification):
//!
//! 1. At once, in an interrupt handler or a process: write 0 to USBCMD, which clears Run
//!    and the interrupts' enable, and [`mask`](Shared::mask) the source.  Neither waits.
//! 2. In a process: wait up to 100 ms for HCHalted (5.4.1.1 has 16 ms), then set HCRST,
//!    and wait up to 1 s until it clears and Controller Not Ready is 0 (4.2).  This can't
//!    be done in an interrupt handler, as nothing else would run on that CPU meanwhile,
//!    and the UART's FIFO is full after 3 ms.
//!
//! After that the controller has forgotten every address that it was given, and its memory
//! may be [freed](Memory::free).  If either wait runs out, or the registers read as all
//! ones, its driver [gives the memory up](Memory::give_up): it is never used for anything
//! else, as a controller that still runs can go on using what it was given, and RP1 can't be
//! made a bus master again once the UART's source has gone too.  A controller that uses
//! other addresses can't be stopped in this way, as there is no IOMMU.
//!
//! A controller that doesn't halt may not be given HCRST (5.4.1).  What would stop it is a
//! reset from outside xHCI.  Three are likely to exist, and `spike/hardware` describes
//! none: a soft reset of the `dwc3` core among its own registers, the controllers' lines in
//! RP1's reset block at 0x4001_4000, and their blocks at 0x4016_0000 and 0x4016_4000.
//! RP1's datasheet gives the addresses of these blocks and nothing of what is in them.
//!
//! # Locks
//!
//! One lock, `rp1`, protects the interrupts' registers from here to the MIP, RP1's
//! config space, what is attached, and the number of blocks of memory.  Under it the lock
//! of the GIC is taken, and the console's when a line is printed, never the other way
//! round.  It is not held while a handler runs, nor while memory is allocated and mapped,
//! which take the locks of the kernel's page table and the page allocator.
//!
//! The GIC runs an interrupt on one CPU at a time.  But [`unmask`](Shared::unmask) and
//! [`detach`](Shared::detach) say how a handler can still run where it isn't expected.
//!
//! The registers are in chapter 6 of the RP1 datasheet, and in
//! `spike/hardware/bcm2712-pcie.md`.

use port::Result;
use port::arch::{splhi, splx};
use port::fdt::{DeviceTree, Node};
use port::mcslock::IrqLock;
use port::mem::{PhysAddr, PhysRange, VirtRange};
use port::pci::{Msix, MsixEntry};
#[cfg(not(test))]
use port::println;

use crate::deviceutil::{self, Registers, complete_accesses};
use crate::gic::Trigger;
use crate::io::Mmio;
use crate::mip::{self, Mip};
use crate::timer::{self, Wait};
use crate::{gic, pcie};

/// The interrupt configuration registers, among RP1's peripherals.
const CONFIGURATION: u64 = 0x10_8000;

/// A source's configuration.
const ENABLE: u32 = 1 << 0;

/// Raises the source by hand.
const TEST: u32 = 1 << 1;

/// Has RP1 look at the source again.  The bit clears itself.
const IACK: u32 = 1 << 2;

/// Has RP1 wait for IACK between two messages.
const IACK_EN: u32 = 1 << 3;

/// The configuration of a source that is on: only a level waits for IACK.
fn enabled(trigger: Trigger) -> u32 {
    match trigger {
        Trigger::Level => ENABLE | IACK_EN,
        Trigger::Edge => ENABLE,
    }
}

/// The state of the sources, 32 to a word.
const RAW_STATUS: usize = 0x108;

/// The sources that have a configuration register.
const MAX_SOURCES: usize = 64;

/// The flags cell of a source in the device tree: a rising edge, or a level that is
/// active high.
const RISING_EDGE: u32 = 1;
const LEVEL_HIGH: u32 = 4;

/// The self-test raises the source this often.  The second time shows that the
/// acknowledgement of the first worked.
const SELFTEST_ROUNDS: usize = 2;

/// How long the self-test waits for an interrupt, which takes microseconds.
const SELFTEST_LIMIT_NS: u64 = 100_000_000;

/// How long the self-test lets interrupts that it didn't raise come in.
const SELFTEST_QUIET_NS: u64 = 1_000_000;

/// A source that interrupts more often than this in the self-test doesn't stop.
const SELFTEST_MAX_TAKEN: usize = 16;

/// UART0's registers, among RP1's peripherals.
const UART0_REGISTERS: u64 = 0x3_0000;

/// The page of the clock registers, and UART0's there.  Its control has the
/// enable in bit 11 and the source in 9:5, where 2 is the crystal.
const CLOCKS: u64 = 0x1_8000;
const CLOCK_CONTROL: usize = 0x54;
const CLOCK_DIVISOR: usize = 0x58;
const CLOCK_ENABLE: u32 = 1 << 11;
const CLOCK_SOURCE: u32 = 0x1f << 5;
const CLOCK_SOURCE_CRYSTAL: u32 = 2 << 5;
const CLOCK_DIVISOR_MASK: u32 = 0xff;

/// A bank of pins: the first, how many there are, and the pages of their controls
/// and of their pads.
struct PinBank {
    first: usize,
    count: usize,
    controls: u64,
    pads: u64,
}

/// The banks that have a use here.  Bank 1 is GPIO 28 to 33.
const PIN_BANKS: [PinBank; 2] = [
    PinBank { first: 0, count: 28, controls: 0xd_0000, pads: 0xf_0000 },
    PinBank { first: 34, count: 20, controls: 0xd_8000, pads: 0xf_8000 },
];

/// A pin's control.  Bits 4:0 are the function, and 15:14 and 13:12 override what
/// it does with the output, unless they are 0.
const PIN_FUNCTION: u32 = 0x1f;
const PIN_OVERRIDES: u32 = 0b1111 << 12;

/// A pin's pad.
const PAD_OUTPUT_OFF: u32 = 1 << 7;
const PAD_INPUT_ON: u32 = 1 << 6;
const PAD_PULL_UP: u32 = 1 << 3;
const PAD_PULL_DOWN: u32 = 1 << 2;
const PAD_DIRECTION: u32 = PAD_OUTPUT_OFF | PAD_INPUT_ON;
const PAD_PULLS: u32 = PAD_PULL_UP | PAD_PULL_DOWN;

/// The two pins of a device, in one bank, each with its pad's settings, and the
/// function that connects them to it.  Only the bits `pad_mask` of the pads are set.
struct PinPair {
    function: u32,
    pad_mask: u32,
    pins: [(usize, u32); 2],
}

/// UART0's.  The transmit pin is only an output, without a pull, and the receive
/// pin only an input, pulled up.
const UART0_PINS: PinPair = PinPair {
    function: 4,
    pad_mask: PAD_DIRECTION | PAD_PULLS,
    pins: [(14, 0), (15, PAD_OUTPUT_OFF | PAD_INPUT_ON | PAD_PULL_UP)],
};

/// The switch of the USB sockets' power, and what reports that they draw too much.
/// Both can drive and be read.  The tree says nothing of their pulls, so those stay.
const USB_POWER_PINS: PinPair = PinPair {
    function: 2,
    pad_mask: PAD_DIRECTION,
    pins: [(42, PAD_INPUT_ON), (43, PAD_INPUT_ON)],
};

/// What a pin's registers hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PinState {
    pub pin: usize,
    pub pad: u32,
    pub control: u32,
}

const USB_COMPATIBLE: &str = "snps,dwc3";
const CLOCKS_COMPATIBLE: &str = "raspberrypi,rp1-clocks";
const CRYSTAL_COMPATIBLE: &str = "fixed-clock";

/// The rate of the crystal that RP1's clocks come from, given the node of a
/// device in RP1 that has one of them.
fn crystal_hz(dt: &DeviceTree, node: Node) -> Option<u32> {
    let property = |node: Node, name| {
        dt.property(&node, name).and_then(|prop| dt.property_value_as_u32(&prop))
    };
    let first_clock = |node, compatible| {
        dt.node_by_phandle(property(node, "clocks")?)
            .filter(|clock| dt.node_is_compatible(clock, compatible))
    };
    let clocks = first_clock(node, CLOCKS_COMPATIBLE)?;
    property(first_clock(clocks, CRYSTAL_COMPATIBLE)?, "clock-frequency")
}

/// Turn the bits `off` of a register off and the bits `on` on, and wait until the
/// write has arrived.
pub fn set_bits(regs: &impl Registers, reg: usize, off: u32, on: u32) {
    regs.write32_and_wait(reg, regs.read32(reg) & !off | on);
}

/// The registers of a device's pins, before they are connected to it.
struct Pins<R> {
    pair: PinPair,
    first: usize,
    controls: R,
    pads: R,
}

impl<R: Registers> Pins<R> {
    fn map(rp1: &pcie::Rp1<R>, pair: PinPair) -> Result<Self> {
        let PinBank { first, controls, pads, .. } = PIN_BANKS
            .iter()
            .find(|bank| {
                pair.pins.iter().all(|(pin, _)| (bank.first..bank.first + bank.count).contains(pin))
            })
            .ok_or("the pins are in no known bank of rp1's")?;
        let pads = rp1.map_peripherals(*pads)?;
        let controls = rp1.map_peripherals(*controls)?;
        Ok(Self { pair, first: *first, controls, pads })
    }

    /// The registers of a pin: its pad's among the pads, and its control's.
    fn registers(&self, pin: usize) -> (usize, usize) {
        let n = pin - self.first;
        (4 + 4 * n, 4 + 8 * n)
    }

    fn state(&self) -> [PinState; 2] {
        self.pair.pins.map(|(pin, _)| {
            let (pad, control) = self.registers(pin);
            PinState { pin, pad: self.pads.read32(pad), control: self.controls.read32(control) }
        })
    }

    /// Set each pin's pad, and then its function.
    fn connect(&self) {
        let PinPair { function, pad_mask, pins } = self.pair;
        for (pin, value) in pins {
            let (pad, control) = self.registers(pin);
            set_bits(&self.pads, pad, pad_mask, value);
            set_bits(&self.controls, control, PIN_FUNCTION | PIN_OVERRIDES, function);
        }
    }
}

/// Have the USB controllers' port power switch the sockets'.  Returns what the pins'
/// registers held before.
pub fn set_up_usb_power<R: Registers>(rp1: &pcie::Rp1<R>) -> Result<[PinState; 2]> {
    let pins = Pins::map(rp1, USB_POWER_PINS)?;
    let before = pins.state();
    pins.connect();
    Ok(before)
}

/// Start UART0's clock, from the crystal, and connect the UART to GPIO 14 and 15.
/// `node` must be UART0's.  Returns the clock's rate.  The UART's registers may be
/// used after this and not before, and none is touched here.
pub fn set_up_uart0<R: Registers>(dt: &DeviceTree, node: Node, rp1: &pcie::Rp1<R>) -> Result<u32> {
    let place = rp1.peripherals_address().map(|start| start + UART0_REGISTERS);
    if place.is_none() || dt.node_reg(node, 0).map(|range| range.start.addr()) != place {
        return Err("the uart is not rp1's uart0");
    }
    let clock_hz = crystal_hz(dt, node).ok_or("no rate for rp1's crystal in the tree")?;
    let clocks = rp1.map_peripherals(CLOCKS)?;
    let pins = Pins::map(rp1, UART0_PINS)?;

    set_bits(&clocks, CLOCK_CONTROL, CLOCK_ENABLE, 0);
    set_bits(&clocks, CLOCK_DIVISOR, CLOCK_DIVISOR_MASK, 1);
    set_bits(&clocks, CLOCK_CONTROL, CLOCK_SOURCE, CLOCK_SOURCE_CRYSTAL);
    set_bits(&clocks, CLOCK_CONTROL, 0, CLOCK_ENABLE);
    pins.connect();
    Ok(clock_hz)
}

/// The configuration register of a source.
fn configuration_register(source: usize) -> usize {
    0x008 + 4 * source
}

/// An interrupt source of RP1's, as the device tree describes it.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Source {
    pub number: usize,
    pub trigger: Trigger,
}

/// The first source of the interrupts of a device in RP1.
pub fn source_from_dt(dt: &DeviceTree, node: Node) -> Result<Source> {
    let rp1 = pcie::find_rp1(dt).ok_or("no rp1 in the tree")?;
    if dt.interrupt_controller(&node) != Some(rp1) {
        return Err("the interrupt is not an rp1 source");
    }
    let prop = dt.property(&node, "interrupts").ok_or("node has no interrupts")?;
    let mut cells = dt.property_value_as_u32_iter(&prop);
    let (Some(number), Some(flags)) = (cells.next(), cells.next()) else {
        return Err("node has too few interrupts");
    };
    let trigger = match flags {
        RISING_EDGE => Trigger::Edge,
        LEVEL_HIGH => Trigger::Level,
        _ => return Err("the rp1 source is neither a rising edge nor a high level"),
    };
    Ok(Source { number: number as usize, trigger })
}

/// The GIC, as far as RP1's interrupts need it.
pub trait Gic {
    /// Have the interrupt `intid` call [`Shared::interrupt`].
    fn enable(&self, intid: usize) -> Result<()>;
    fn mask(&self, intid: usize);

    /// Undo [`Gic::mask`], and drop what is pending from before.
    fn unmask(&self, intid: usize);
    fn is_pending(&self, intid: usize) -> bool;
}

pub struct SystemGic;

impl Gic for SystemGic {
    fn enable(&self, intid: usize) -> Result<()> {
        gic::enable_edge(intid, interrupt)
    }

    fn mask(&self, intid: usize) {
        gic::mask(intid);
    }

    fn unmask(&self, intid: usize) {
        gic::unmask_edge(intid);
    }

    fn is_pending(&self, intid: usize) -> bool {
        gic::is_pending(intid)
    }
}

/// The self-test of a source, while it runs.
struct Selftest {
    source: usize,

    /// The interrupts taken since it began.
    taken: usize,

    /// Raise the source once more when the handler has returned, before the interrupt
    /// ends.
    raise_again: bool,
}

/// How far a message got, to print when it didn't arrive.
struct Trace {
    configuration: u32,
    raw_status: u32,
    mip_raised: bool,
    gic_pending: bool,
}

/// A source that has a handler.
struct Attached {
    handler: gic::Handler,
    trigger: Trigger,
    masked: bool,
}

/// A set of sources, a bit for each.
#[derive(Clone, Copy, Default)]
struct Sources(u64);

impl Sources {
    fn set(&mut self, source: usize, is_in: bool) {
        self.0 = self.0 & !(1 << source) | u64::from(is_in) << source;
    }

    fn has(self, source: usize) -> bool {
        self.0 >> source & 1 != 0
    }
}

/// RP1's interrupts and all they pass through.
struct Interrupts<R, G> {
    rp1: pcie::Rp1<R>,
    dma_ranges: pcie::DmaRanges,
    msix: Msix,
    table: R,
    configuration: R,
    mip_description: mip::Description,
    mip: Mip<R>,
    gic: G,

    /// What each source calls, or `None` while it is off, and which of them are edges and
    /// which are masked.
    handlers: [Option<gic::Handler>; MAX_SOURCES],
    edges: Sources,
    masked: Sources,

    /// The sources whose GIC interrupt calls [`Shared::interrupt`].  The GIC keeps that
    /// when a source goes away.
    known_to_gic: Sources,

    /// The blocks of [`Memory`] that devices have.
    blocks: usize,
    selftest: Option<Selftest>,
}

impl<R: Registers, G: Gic> Interrupts<R, G> {
    /// Set up what all sources share, and mask every vector.  RP1 can't send
    /// anything yet.  Everything is found and mapped before the first write.
    fn new(
        mut rp1: pcie::Rp1<R>,
        dma_ranges: pcie::DmaRanges,
        mip_description: mip::Description,
        gic: G,
    ) -> Result<Self> {
        let msix = rp1.msix()?;
        let table = rp1.map_msix_table(&msix)?;
        let configuration = rp1.map_peripherals(CONFIGURATION)?;
        let mip::Description { registers, address, .. } = mip_description;
        if rp1.inbound_address(address) != Some(registers.start.addr()) {
            return Err("rp1's messages wouldn't reach the mip");
        }
        let mip_registers = configuration.map(registers)?;

        let mip = Mip::new(mip_registers);
        for vector in 0..msix.vectors {
            let [.., control] = MsixEntry::registers(vector);
            table.write32_and_wait(control, MsixEntry::MASKED);
        }
        Ok(Self {
            rp1,
            dma_ranges,
            msix,
            table,
            configuration,
            mip_description,
            mip,
            gic,
            handlers: [None; MAX_SOURCES],
            edges: Sources::default(),
            masked: Sources::default(),
            known_to_gic: Sources::default(),
            blocks: 0,
            selftest: None,
        })
    }

    fn attach(&mut self, source: Source, handler: gic::Handler) -> Result<()> {
        let Source { number, trigger } = source;
        if number >= self.msix.vectors.min(MAX_SOURCES) {
            return Err("the rp1 source has no msi-x vector");
        }
        if self.handlers[number].is_some() {
            return Err("the rp1 source already has a handler");
        }
        let intid = self.mip_description.intid(number)?;
        self.handlers[number] = Some(handler);
        self.edges.set(number, trigger == Trigger::Edge);
        self.masked.set(number, true);
        self.connect(number, intid).inspect_err(|_| self.detach(number))
    }

    /// Set up the way of a source's messages from the GIC back to RP1's vector, which
    /// stays masked.  The source stays off.
    fn connect(&mut self, source: usize, intid: usize) -> Result<()> {
        self.configuration.write32_and_wait(configuration_register(source), 0);
        if !self.known_to_gic.has(source) {
            self.gic.enable(intid)?;
            self.known_to_gic.set(source, true);
        } else {
            self.gic.unmask(intid);
        }
        self.mip.unmask(source);
        self.rp1.set_bus_master(true)?;

        let [address_low, address_high, data, control] = MsixEntry::registers(source);
        let entry = MsixEntry { address: self.mip_description.address, data: source as u32 };
        for (reg, value) in [address_low, address_high, data].into_iter().zip(entry.message()) {
            self.table.write32(reg, value);
        }
        self.table.write32_and_wait(control, MsixEntry::MASKED);
        self.rp1.enable_msix(&self.msix)
    }

    /// Stop RP1's accesses if the user that has just gone was the last one.
    fn release_bus_master(&mut self) {
        let is_needed = self.blocks > 0 || self.handlers.iter().any(Option::is_some);
        if !is_needed && let Err(msg) = self.rp1.set_bus_master(false) {
            println!("rp1: can't stop its accesses: {msg}");
        }
    }

    fn detach(&mut self, source: usize) {
        let Ok(intid) = self.mip_description.intid(source) else {
            return;
        };
        if self.handlers.get_mut(source).and_then(Option::take).is_none() {
            return;
        }
        self.configuration.write32_and_wait(configuration_register(source), 0);
        self.set_masked(source, true);
        self.mip.mask(source);
        if self.known_to_gic.has(source) {
            self.gic.mask(intid);
        }
        self.release_bus_master();
    }

    /// Mask or unmask the vector of a source.
    fn set_masked(&self, source: usize, masked: bool) {
        let [.., control] = MsixEntry::registers(source);
        self.table.write32_and_wait(control, if masked { MsixEntry::MASKED } else { 0 });
    }

    fn attached(&self, source: usize) -> Result<Attached> {
        let handler =
            self.handlers.get(source).copied().flatten().ok_or("the rp1 source is off")?;
        let trigger = if self.edges.has(source) { Trigger::Edge } else { Trigger::Level };
        Ok(Attached { handler, trigger, masked: self.masked.has(source) })
    }

    /// Mask a source that is attached.  An edge that comes now is left to its vector.
    fn mask(&mut self, source: usize) -> Result<()> {
        self.attached(source)?;
        self.masked.set(source, true);
        self.set_masked(source, true);
        Ok(())
    }

    /// Unmask a source that is attached, and switch it on.  RP1 looks at a level again,
    /// because a message that was on its way when it was masked has been ignored.
    fn unmask(&mut self, source: usize) -> Result<Attached> {
        let attached = self.attached(source)?;
        self.masked.set(source, false);
        self.set_masked(source, false);
        let (register, on) = (configuration_register(source), enabled(attached.trigger));
        match attached.trigger {
            Trigger::Level => {
                self.configuration.write32(register, IACK_EN);
                self.configuration.write32(register, on);
                self.configuration.write32_and_wait(register, on | IACK);
            }
            Trigger::Edge => {
                self.configuration.write32_and_wait(register, on);
            }
        }
        Ok(attached)
    }

    /// The source that raised `intid`, and its handler, unless it is off or masked.
    ///
    /// In the self-test, this drops TEST, as a handler makes a device drop its
    /// interrupt, and switches off a source that doesn't stop.
    fn take(&mut self, intid: usize) -> Option<(usize, gic::Handler)> {
        let source = self.mip_description.interrupt(intid)?;
        let Attached { handler, trigger, masked } = self.attached(source).ok()?;
        if let Some(selftest) = self.selftest.as_mut().filter(|test| test.source == source) {
            selftest.taken += 1;
            if selftest.taken > SELFTEST_MAX_TAKEN {
                self.detach(source);
                return None;
            }
            self.configuration.write32(configuration_register(source), enabled(trigger));
        }
        (!masked).then_some((source, handler))
    }

    /// End an interrupt whose handler has returned.  RP1 looks at a level again.  Writes
    /// to one device stay in order, so the handler's to RP1 come first.  A masked source is
    /// left alone: [`Interrupts::unmask`] has RP1 look, and one that was attached again
    /// while the old handler ran must stay off until then.
    fn finish(&mut self, source: usize) {
        if let Some(selftest) = self.selftest.as_mut().filter(|test| test.source == source)
            && core::mem::take(&mut selftest.raise_again)
        {
            self.raise();
        }
        if let Ok(Attached { trigger: Trigger::Level, masked: false, .. }) = self.attached(source) {
            let on = enabled(Trigger::Level);
            self.configuration.write32(configuration_register(source), on | IACK);
        }
    }

    /// Count a block of memory, if RP1 reaches it, and return its address for a device.
    fn share(&mut self, pages: PhysRange, align: usize) -> Result<u64> {
        let address = self.rp1.device_address(&self.dma_ranges, pages)?;
        if !address.is_multiple_of(align as u64) {
            return Err("the memory is not aligned for the device");
        }
        self.blocks += 1;
        self.rp1.set_bus_master(true).inspect_err(|_| self.unshare())?;
        Ok(address)
    }

    fn unshare(&mut self) {
        self.blocks -= 1;
        self.release_bus_master();
    }

    /// Count a block no more that a device may still use, and let nothing make RP1 a bus
    /// master again.
    fn give_up(&mut self) {
        self.rp1.keep_from_memory();
        self.unshare();
    }

    fn begin_selftest(&mut self, source: usize) -> Result<()> {
        self.attached(source)?;
        if self.selftest.is_some() {
            return Err("another rp1 source is under test");
        }
        self.selftest = Some(Selftest { source, taken: 0, raise_again: false });
        Ok(())
    }

    /// Raise the source under test by hand.  It is low before, so this is an edge.
    fn raise(&mut self) {
        if let Some(Selftest { source, .. }) = self.selftest
            && let Ok(Attached { trigger, .. }) = self.attached(source)
        {
            let (register, on) = (configuration_register(source), enabled(trigger));
            self.configuration.write32_and_wait(register, on);
            self.configuration.write32_and_wait(register, on | TEST);
        }
    }

    /// Raise the source under test, and once more while its handler runs.
    fn raise_twice(&mut self) {
        if let Some(selftest) = &mut self.selftest {
            selftest.raise_again = true;
        }
        self.raise();
    }

    /// The interrupts taken in the self-test, or `None` once its source is off.
    fn taken(&self) -> Option<usize> {
        let selftest = self.selftest.as_ref()?;
        self.handlers[selftest.source].map(|_| selftest.taken)
    }

    fn trace(&self, source: usize) -> Trace {
        let raw_status = self.configuration.read32(RAW_STATUS + 4 * (source / 32));
        Trace {
            configuration: self.configuration.read32(configuration_register(source)),
            raw_status,
            mip_raised: self.mip.is_raised(source),
            gic_pending: self
                .mip_description
                .intid(source)
                .is_ok_and(|intid| self.gic.is_pending(intid)),
        }
    }
}

/// RP1's interrupts and bus mastering, once [`init`] has set them up.  A source is named
/// by its number, which is also what its handler is given.
pub struct Shared<R, G>(IrqLock<Option<Interrupts<R, G>>>);

impl<R: Registers, G: Gic> Shared<R, G> {
    const fn new() -> Self {
        Self(IrqLock::new("rp1", None))
    }

    /// Call `f` with the interrupts, an error if there are none.
    fn with<T>(&self, f: impl FnOnce(&mut Interrupts<R, G>) -> T) -> Result<T> {
        self.0
            .with(|interrupts| interrupts.as_mut().map(f))
            .ok_or("rp1's interrupts are not set up")
    }

    fn interrupt(&self, intid: usize) {
        if let Ok(Some((source, handler))) = self.with(|interrupts| interrupts.take(intid)) {
            handler(source);
            let _ = self.with(|interrupts| interrupts.finish(source));
        }
    }

    /// Give `source` a handler.  It stays masked until [`Shared::unmask`], so that a
    /// driver can first put what the handler looks for in its place.  After an error the
    /// source is off.
    pub fn attach(&self, source: Source, handler: gic::Handler) -> Result<()> {
        self.with(|interrupts| interrupts.attach(source, handler))?
    }

    /// Let an attached source interrupt.
    ///
    /// For an edge this calls the handler once itself, because an edge may have come and
    /// gone before.  That call is not in an interrupt: it is in the process that calls
    /// this, or in the boot, with interrupts masked on this CPU alone.  So the caller may
    /// hold no lock that the handler takes.  With several CPUs the real interrupt can run
    /// the handler on another at the same time, so what the handler uses needs an
    /// [`IrqLock`], and masked interrupts don't stand in for one.
    pub fn unmask(&self, source: usize) -> Result<()> {
        let status = splhi();
        let unmasked = self.with(|interrupts| interrupts.unmask(source)).flatten();
        if let Ok(Attached { handler, trigger: Trigger::Edge, .. }) = unmasked {
            handler(source);
        }
        splx(status);
        unmasked.map(|_| ())
    }

    /// Keep an attached source from interrupting until [`Shared::unmask`].  This doesn't
    /// wait, and a handler may call it.
    ///
    /// The handler can still run, and even start, after this on another CPU: it is looked
    /// up under the lock and called without it, by an interrupt and by [`Shared::unmask`].
    pub fn mask(&self, source: usize) -> Result<()> {
        self.with(|interrupts| interrupts.mask(source))?
    }

    /// Switch a source off, from RP1 on, and forget its handler.  It can be attached again.
    /// Does nothing if the source is off.
    ///
    /// A message may still be on its way, which is ignored.  But as with [`Shared::mask`],
    /// the handler can still run, and even start, on another CPU.  So this alone doesn't
    /// allow the caller to free what the handler uses: that has to stay for good, or be
    /// where the handler looks for it under a lock and finds it gone.
    pub fn detach(&self, source: usize) {
        let _ = self.with(|interrupts| interrupts.detach(source));
    }

    /// Check that an unmasked source's interrupts arrive, and go on arriving, by
    /// raising it by hand.  For an edge that includes one that comes while the handler
    /// runs.  The device's own interrupt must be masked, IRQ unmasked, and the timer
    /// running.  `wait` is [`timer::wait_for`].  After an error the source is off.
    pub fn selftest(&self, source: Source, wait: &Wait<'_>) -> Result<()> {
        self.with_selftest(source.number, || {
            (0..SELFTEST_ROUNDS).try_for_each(|round| self.selftest_round(round, wait))?;
            if source.trigger == Trigger::Edge {
                self.selftest_in_handler(wait)?;
            }
            self.quiet(wait).map(|_| ())
        })
    }

    /// Check that an unmasked edge that comes under the mask doesn't interrupt, and
    /// return whether it does afterwards.  Either is good, as [`Shared::unmask`] allows for
    /// both.  Under the same conditions as [`Shared::selftest`].
    ///
    /// The source is unmasked twice, so that nothing of the edge can be left for whoever
    /// attaches the source next.
    pub fn selftest_mask(&self, source: usize, wait: &Wait<'_>) -> Result<bool> {
        self.with_selftest(source, || {
            let before = self.quiet(wait)?;
            self.mask(source)?;
            self.with(Interrupts::raise)?;
            if self.quiet(wait)? != before {
                return Err("rp1's interrupt arrives though it is masked");
            }
            self.with(|interrupts| interrupts.unmask(source))??;
            let after = self.quiet(wait)?;
            self.mask(source)?;
            self.with(|interrupts| interrupts.unmask(source))??;
            if after > before + 1 || self.quiet(wait)? != after {
                return Err("rp1's interrupt arrives again after its mask");
            }
            Ok(after != before)
        })
    }

    /// Run `test` as the self-test of `source`.  After an error the source is off, and how
    /// far its message got is printed.
    fn with_selftest<T>(&self, source: usize, test: impl FnOnce() -> Result<T>) -> Result<T> {
        self.with(|interrupts| interrupts.begin_selftest(source))??;
        let result = test();
        let trace = self.with(|interrupts| {
            interrupts.selftest = None;
            result.is_err().then(|| {
                let trace = interrupts.trace(source);
                interrupts.detach(source);
                trace
            })
        })?;
        if let Some(Trace { configuration, raw_status, mip_raised, gic_pending }) = trace {
            println!("rp1: source {source}: configuration {configuration:#x}, raw {raw_status:#x}");
            println!("rp1: raised at the mip: {mip_raised}, pending at the gic: {gic_pending}");
        }
        result
    }

    /// Let interrupts come in that nothing here raised, such as one left over
    /// from the firmware, and return how many the self-test has seen so far.
    fn quiet(&self, wait: &Wait<'_>) -> Result<usize> {
        wait(SELFTEST_QUIET_NS, &mut || false);
        self.with(|interrupts| interrupts.taken())?.ok_or("rp1's interrupt doesn't stop")
    }

    fn selftest_round(&self, round: usize, wait: &Wait<'_>) -> Result<()> {
        let before = self.quiet(wait)?;
        self.with(Interrupts::raise)?;
        let arrived = wait(SELFTEST_LIMIT_NS, &mut || {
            self.with(|interrupts| interrupts.taken()) != Ok(Some(before))
        });
        match (arrived, round) {
            (true, _) => Ok(()),
            (false, 0) => Err("rp1's interrupt doesn't arrive"),
            (false, _) => Err("rp1's interrupt arrives only once"),
        }
    }

    fn selftest_in_handler(&self, wait: &Wait<'_>) -> Result<()> {
        let both = self.quiet(wait)? + 2;
        self.with(Interrupts::raise_twice)?;
        let arrived = wait(SELFTEST_LIMIT_NS, &mut || {
            self.with(|interrupts| interrupts.taken()).is_ok_and(|taken| taken >= Some(both))
        });
        if arrived { Ok(()) } else { Err("an rp1 edge is lost while its handler runs") }
    }

    /// As [`Interrupts::share`].
    fn share(&self, pages: PhysRange, align: usize) -> Result<u64> {
        self.with(|interrupts| interrupts.share(pages, align))?
    }

    /// Undo [`Shared::share`].
    fn unshare(&self) {
        let _ = self.with(Interrupts::unshare);
    }

    /// As [`Interrupts::give_up`].
    fn give_up(&self) {
        let _ = self.with(Interrupts::give_up);
    }
}

pub static INTERRUPTS: Shared<Mmio, SystemGic> = Shared::new();

/// Set up RP1's interrupts, with every source off.
pub fn init(dt: &DeviceTree, rp1: pcie::Rp1) -> Result<()> {
    let rc = pcie::find(dt).ok_or("no root complex in the tree")?;
    let mip = mip::Description::new(dt, rc)?;
    Interrupts::new(rp1, pcie::DmaRanges::new(dt), mip, SystemGic)
        .map(|interrupts| INTERRUPTS.0.with(|slot| *slot = Some(interrupts)))
}

/// The handler of every GIC interrupt that RP1's messages raise.
fn interrupt(intid: usize) {
    INTERRUPTS.interrupt(intid);
}

/// Memory that one device in RP1 shares with the kernel.  RP1 doesn't look in the caches,
/// so the kernel's mapping goes past them.
///
/// Dropping this gives nothing back: the memory stays mapped and allocated, and RP1 a bus
/// master.  That is right for a device that works for as long as the kernel runs.  For one
/// that can't be stopped there is [`Memory::give_up`].
#[must_use]
pub struct Memory {
    /// Where the kernel has it.
    pub range: VirtRange,

    /// Where the device finds it.
    pub address: u64,
    pages: PhysRange,
}

impl Memory {
    /// Give the memory back, and stop RP1's accesses if nothing else needs them.
    ///
    /// # Safety
    /// The kernel uses the memory no more, and the device has let go of it: the device has
    /// been reset, or has said that it is done with every address in here.
    pub unsafe fn free(self) {
        INTERRUPTS.unshare();
        // SAFETY: as the caller says.
        unsafe { deviceutil::free_uncached(self.range, self.pages) };
    }

    /// Give the memory up, because a device may still use it that should not: one whose
    /// reset has failed, for which its driver calls this.
    ///
    /// The memory stays mapped and allocated for good, so that a device that still runs
    /// spoils nothing else.  It no longer keeps RP1 a bus master, and nothing can make RP1
    /// one from now on: no source can be attached and no memory allocated for any device in
    /// it.  Sources and memory that are in use go on working, and until the last of them
    /// has gone RP1 stays a bus master, and the device can reach memory too.  This doesn't
    /// wait, and a handler may call it.
    pub fn give_up(self) {
        INTERRUPTS.give_up();
    }
}

/// Allocate `len` bytes, or somewhat more, for a device in RP1, and let RP1 start accesses
/// of its own.  The memory is contiguous and zeroed, and starts at a multiple of `align`, a
/// power of two, for the CPU and for the device.  A device that was running before has to be
/// reset first.  It is an error if RP1 can't reach the memory or is kept from it, and then
/// nothing is allocated.  Interrupt handlers may not call this.
pub fn allocate(len: usize, align: usize) -> Result<Memory> {
    const ANYWHERE: PhysAddr = PhysAddr::new(u64::MAX);
    let (range, pages) = deviceutil::alloc_uncached(len, align, ANYWHERE)?;
    let address = INTERRUPTS.share(pages, align).inspect_err(|_| {
        // SAFETY: no device has been told of the memory, and nothing here uses it.
        unsafe { deviceutil::free_uncached(range, pages) }
    })?;
    Ok(Memory { range, address, pages })
}

/// The sources of the enabled USB controllers in RP1.
fn usb_sources<'a>(dt: &'a DeviceTree<'a>) -> impl Iterator<Item = Result<Source>> + 'a {
    let rp1 = pcie::find_rp1(dt);
    dt.find_compatible(USB_COMPATIBLE)
        .filter(move |node| rp1.is_some() && dt.parent(node) == rp1 && dt.node_is_enabled(node))
        .map(|node| source_from_dt(dt, node))
}

/// Check the interrupts of the USB controllers in RP1, and the memory that they will use.
/// The controllers aren't touched, and their own interrupts must be off.  Their sources are
/// off again after this, and nothing of the test is left for their driver.  IRQ must be
/// unmasked, and the timer running.
pub fn selftest(dt: &DeviceTree) {
    if INTERRUPTS.with(|_| ()).is_err() {
        return;
    }
    for source in usb_sources(dt) {
        let source = match source {
            Ok(source) => source,
            Err(msg) => {
                println!("rp1: a usb controller has no interrupt: {msg}");
                continue;
            }
        };
        let number = source.number;
        match selftest_usb(source) {
            Ok(kept) => {
                let fate = if kept { "kept" } else { "lost" };
                println!("rp1: source {number}: edge self-test ok, one under the mask is {fate}");
            }
            Err(msg) => println!("rp1: source {number}: edge self-test failed: {msg}"),
        }
    }
    if let Err(msg) = selftest_memory() {
        println!("rp1: memory self-test failed: {msg}");
    }
}

fn selftest_usb(source: Source) -> Result<bool> {
    fn ignore(_source: usize) {}
    if source.trigger != Trigger::Edge {
        return Err("the source is not an edge");
    }
    INTERRUPTS.attach(source, ignore)?;
    let kept = INTERRUPTS
        .unmask(source.number)
        .and_then(|()| INTERRUPTS.selftest(source, &timer::wait_for))
        .and_then(|()| INTERRUPTS.selftest_mask(source.number, &timer::wait_for));
    INTERRUPTS.detach(source.number);
    kept
}

/// The length and alignment of the block that the self-test allocates.  The alignment is
/// more than a page, which the allocator gives by itself.
const SELFTEST_LEN: usize = 0x6000;
const SELFTEST_ALIGN: usize = 0x1_0000;

/// Allocate a block, check that it is zeroed and takes writes, and free it.  Whether a
/// device finds it at its address is not shown.  A block that fails is given up, as no
/// device in RP1 can be trusted with memory like it.
fn selftest_memory() -> Result<()> {
    let memory = allocate(SELFTEST_LEN, SELFTEST_ALIGN)?;
    let words = core::ptr::with_exposed_provenance_mut::<u32>(memory.range.start);
    let mut good = true;
    for n in 0..SELFTEST_LEN / size_of::<u32>() {
        // SAFETY: the word is in the block, which is mapped, and nothing else uses it.
        good &= unsafe {
            let was_zero = words.add(n).read_volatile() == 0;
            words.add(n).write_volatile(!(n as u32));
            complete_accesses();
            was_zero && words.add(n).read_volatile() == !(n as u32)
        };
    }
    println!(
        "rp1: {SELFTEST_LEN:#x} bytes at {}, {:#x} for a device",
        memory.pages, memory.address
    );
    if !good {
        memory.give_up();
        return Err("it isn't zeroed, or doesn't take writes");
    }
    // SAFETY: no device was told of the block, and this is done with it.
    unsafe { memory.free() };
    Ok(())
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcie::tests::{Board, FakeRegisters, placed_rp1, stock_dma_ranges};
    use std::cell::RefCell;
    use std::rc::Rc;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");

    const UART0: usize = 25;
    const LEVEL: Source = Source { number: UART0, trigger: Trigger::Level };

    /// The USB controllers' sources and the GIC's interrupts for them.
    const USB: [Source; 2] = [
        Source { number: 31, trigger: Trigger::Edge },
        Source { number: 36, trigger: Trigger::Edge },
    ];
    const USB_INTIDS: [usize; 2] = [191, 196];
    const INTID: usize = 185;

    type SharedBoard = Rc<RefCell<Board>>;

    std::thread_local! {
        /// The board, for [`handler`], and how often that has run.
        static BOARD: RefCell<Option<SharedBoard>> = const { RefCell::new(None) };
        static HANDLED: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };

        /// The calls of [`first`] and of [`second`], and what [`first`] does besides.
        static CALLS: RefCell<[Vec<usize>; 2]> = const { RefCell::new([vec![], vec![]]) };
        static FIRST: RefCell<Option<Box<dyn FnOnce()>>> = const { RefCell::new(None) };
    }

    fn first(source: usize) {
        CALLS.with_borrow_mut(|calls| calls[0].push(source));
        if let Some(action) = FIRST.take() {
            action();
        }
    }

    fn second(source: usize) {
        CALLS.with_borrow_mut(|calls| calls[1].push(source));
    }

    /// How often [`first`] and [`second`] were called, each with its own source.
    fn calls() -> [usize; 2] {
        CALLS.with_borrow(|calls| {
            assert!(calls[0].iter().all(|source| *source == USB[0].number));
            assert!(calls[1].iter().all(|source| *source == USB[1].number));
            [calls[0].len(), calls[1].len()]
        })
    }

    /// Serves the source's device, which then drops its interrupt.
    fn handler(source: usize) {
        HANDLED.set(HANDLED.get() + 1);
        BOARD.with_borrow(|board| board.as_ref().unwrap().borrow_mut().set_raised(source, false));
    }

    struct FakeGic(SharedBoard);

    /// An address no register has, under which the GIC's changes are recorded.
    const GIC_ENABLE: usize = 0x61c_0000;
    const GIC_DISABLE: usize = 0x61c_0004;

    impl Gic for FakeGic {
        fn enable(&self, intid: usize) -> Result<()> {
            let mut board = self.0.borrow_mut();
            board.writes.push((GIC_ENABLE, intid as u32));
            board.gic_enabled.push(intid);
            Ok(())
        }

        fn mask(&self, intid: usize) {
            let mut board = self.0.borrow_mut();
            board.writes.push((GIC_DISABLE, intid as u32));
            board.gic_enabled.retain(|enabled| *enabled != intid);
        }

        fn unmask(&self, intid: usize) {
            let mut board = self.0.borrow_mut();
            board.writes.push((GIC_ENABLE, intid as u32));
            board.gic_pending.retain(|pending| *pending != intid);
            board.gic_enabled.push(intid);
        }

        fn is_pending(&self, intid: usize) -> bool {
            self.0.borrow().gic_pending.contains(&intid)
        }
    }

    /// The GIC of a machine whose firmware keeps the interrupt.
    struct RefusingGic(FakeGic);

    impl Gic for RefusingGic {
        fn enable(&self, _intid: usize) -> Result<()> {
            Err("refused")
        }

        fn mask(&self, intid: usize) {
            self.0.mask(intid);
        }

        fn unmask(&self, intid: usize) {
            self.0.unmask(intid);
        }

        fn is_pending(&self, intid: usize) -> bool {
            self.0.is_pending(intid)
        }
    }

    /// RP1's MIP in the stock tree, which Miri takes as given, because it reads
    /// the tree too slowly.
    fn stock_mip() -> mip::Description {
        if cfg!(miri) {
            return mip::tests::expected();
        }
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        mip::Description::new(&dt, pcie::find(&dt).unwrap()).unwrap()
    }

    fn set_up<G: Gic>(
        board: Board,
        gic: fn(FakeGic) -> G,
    ) -> (Shared<FakeRegisters, G>, SharedBoard) {
        let mip = stock_mip();
        let (rp1, board) = placed_rp1(board);
        BOARD.set(Some(board.clone()));
        HANDLED.set(0);
        CALLS.set([vec![], vec![]]);
        FIRST.set(None);
        let interrupts = Interrupts::new(rp1, stock_dma_ranges(), mip, gic(FakeGic(board.clone())))
            .ok()
            .unwrap();
        let shared = Shared::new();
        shared.0.with(|slot| *slot = Some(interrupts));
        (shared, board)
    }

    fn enabled(board: Board) -> (Shared<FakeRegisters, FakeGic>, SharedBoard) {
        let (shared, board) = set_up(board, |gic| gic);
        assert_eq!(shared.attach(LEVEL, handler), Ok(()));
        assert_eq!(shared.unmask(UART0), Ok(()));
        (shared, board)
    }

    /// Both of the USB controllers' sources, unmasked, with the calls that this makes
    /// forgotten.
    fn edges(board: Board) -> (&'static Shared<FakeRegisters, FakeGic>, SharedBoard) {
        let (shared, board) = set_up(board, |gic| gic);
        for (source, handler) in USB.into_iter().zip([first as fn(usize), second]) {
            assert_eq!(shared.attach(source, handler), Ok(()));
            assert_eq!(shared.unmask(source.number), Ok(()));
        }
        assert_eq!(calls(), [1, 1]);
        CALLS.set([vec![], vec![]]);
        (Box::leak(Box::new(shared)), board)
    }

    /// A board that keeps an edge under the mask, or loses it.
    fn board_that(keeps_masked: bool) -> Board {
        let mut board = Board::new();
        board.keeps_masked = keeps_masked;
        board
    }

    /// The device of `source` raises an edge, and drops it.
    fn pulse(board: &SharedBoard, source: Source) {
        board.borrow_mut().set_raised(source.number, true);
        board.borrow_mut().set_raised(source.number, false);
    }

    fn is_bus_master(board: &SharedBoard) -> bool {
        board.borrow().config[&0x04] & 0b100 != 0
    }

    /// Take one interrupt if there is one, as [`gic::irq`] does.
    fn take_one<G: Gic>(shared: &Shared<FakeRegisters, G>, board: &SharedBoard) -> bool {
        let intid = board.borrow_mut().gic_pending.pop();
        intid.inspect(|intid| shared.interrupt(*intid)).is_some()
    }

    /// Run the self-test, taking interrupts while it waits.
    fn selftest(shared: &Shared<FakeRegisters, FakeGic>, board: &SharedBoard) -> Result<()> {
        shared.selftest(LEVEL, &|_, done| {
            (0..100).any(|_| {
                take_one(shared, board);
                done()
            })
        })
    }

    fn assert_off(board: &SharedBoard) {
        let board = board.borrow();
        assert_eq!(board.sources[UART0].configuration, 0);
        assert_eq!(board.table[4 * UART0 + 3], 1);
        assert_eq!(board.mip[&0x40], !0);
        assert!(board.gic_enabled.is_empty());
        assert_eq!(board.config[&0x04] & 0b110, 0b010);
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_tree_gives_uart0s_source() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        assert_eq!(source_from_dt(&dt, dt.alias_node("uart0").unwrap()), Ok(LEVEL));
        assert!(source_from_dt(&dt, dt.alias_node("serial10").unwrap()).is_err());
        assert!(source_from_dt(&dt, pcie::find_rp1(&dt).unwrap()).is_err());
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_trees_usb_controllers_have_edges() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        assert_eq!(usb_sources(&dt).collect::<Vec<_>>(), USB.map(Ok));
        let other = DeviceTree::new(include_bytes!("../lib/bcm2711-rpi-4-b.dtb")).unwrap();
        assert_eq!(usb_sources(&other).count(), 0);
    }

    /// The two controllers' sources are in the two words of the raw status.
    #[test]
    fn a_failure_shows_the_raw_status_of_its_source() {
        let (shared, board) = edges(Board::new());
        for source in USB {
            board.borrow_mut().set_raised(source.number, true);
            let trace = shared.with(|interrupts| interrupts.trace(source.number)).unwrap();
            assert_eq!(trace.raw_status, 1 << (source.number % 32));
            board.borrow_mut().set_raised(source.number, false);
        }
    }

    /// The clock is off while its source changes, and other bits are kept.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn uart0_gets_its_clock_and_then_its_pins() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let (rp1, board) = placed_rp1(Board::new());
        let set_up = |alias| set_up_uart0(&dt, dt.alias_node(alias).unwrap(), &rp1);

        assert!(set_up("uart1").is_err());
        assert!(set_up("serial10").is_err());
        assert!(board.borrow().writes.is_empty());

        assert_eq!(set_up("uart0"), Ok(50_000_000));
        let expected = [
            (0x1f_0001_8054, 0x1000_0020),
            (0x1f_0001_8058, 1),
            (0x1f_0001_8054, 0x1000_0040),
            (0x1f_0001_8054, 0x1000_0840),
            (0x1f_000f_003c, 0x12),
            (0x1f_000d_0074, 0x84),
            (0x1f_000f_0040, 0xda),
            (0x1f_000d_007c, 0x84),
        ];
        assert_eq!(board.borrow().writes, expected);
        board.borrow().check_all_arrived();
    }

    /// Their pulls, of which the model's pads have one each, stay as they are.
    #[test]
    fn the_usb_power_pins_are_set_in_their_own_bank() {
        let (rp1, board) = placed_rp1(Board::new());
        let kept = [(0xd_8044, 0xf09f), (0xd_804c, 0xf09f), (0xf_8024, 0x9a), (0xf_8028, 0x96)];
        board.borrow_mut().rp1_regs.extend(kept);

        let state = |pin, pad| PinState { pin, pad, control: 0xf09f };
        assert_eq!(set_up_usb_power(&rp1), Ok([state(42, 0x9a), state(43, 0x96)]));
        let expected = [
            (0x1f_000f_8024, 0x5a),
            (0x1f_000d_8044, 0x82),
            (0x1f_000f_8028, 0x56),
            (0x1f_000d_804c, 0x82),
        ];
        assert_eq!(board.borrow().writes, expected);
        board.borrow().check_all_arrived();
    }

    #[test]
    fn pins_outside_one_known_bank_are_refused() {
        let (rp1, board) = placed_rp1(Board::new());
        for pins in [(27, 28), (28, 29), (33, 34), (53, 54), (0, 34)] {
            let pair = PinPair { function: 2, pad_mask: 0, pins: [(pins.0, 0), (pins.1, 0)] };
            assert!(Pins::map(&rp1, pair).is_err(), "{pins:?}");
        }
        assert_eq!(board.borrow().writes, []);
    }

    #[test]
    fn a_source_is_enabled_from_the_far_end() {
        let (_, board) = enabled(Board::new());
        let board = board.borrow();

        let mip = 0x10_0013_0000;
        let mut expected = vec![];
        for reg in [0x40, 0x50, 0x60, 0x70, 0x20, 0x30] {
            expected.push((mip + reg, !0));
        }
        let table = 0x1f_0041_0000;
        expected.extend((0..61).map(|n| (table + 16 * n + 12, 1)));
        let configuration = 0x1f_0010_806c;
        expected.extend([
            (configuration, 0),
            (GIC_ENABLE, 185),
            (mip + 0x40, 0xfdff_ffff),
            (0x8004, 0b110),
            (table + 0x190, 0xffff_f000),
            (table + 0x194, 0xff),
            (table + 0x198, 25),
            (table + 0x19c, 1),
            (0x80b0, 0x803c_0011),
            (table + 0x19c, 0),
            (configuration, 0b1000),
            (configuration, 0b1001),
            (configuration, 0b1101),
        ]);
        assert_eq!(board.writes, expected);
        assert_eq!(board.messages, 0);
    }

    /// The model loses a message that is sent before its way is ready.
    #[test]
    fn a_source_already_raised_interrupts_as_soon_as_it_is_enabled() {
        let mut board = Board::new();
        board.sources[UART0].raised = true;
        let (shared, board) = enabled(board);
        assert!(take_one(&shared, &board));
        assert!(!take_one(&shared, &board));
        assert_eq!(HANDLED.get(), 1);
        assert_eq!(board.borrow().lost, [""; 0]);
    }

    #[test]
    fn each_level_gives_one_interrupt() {
        let (shared, board) = enabled(Board::new());
        for n in 1..=3 {
            board.borrow_mut().set_raised(UART0, true);
            assert!(take_one(&shared, &board));
            assert!(!take_one(&shared, &board));
            assert_eq!((HANDLED.get(), board.borrow().messages), (n, n));
        }
        assert_eq!(board.borrow().lost, [""; 0]);
    }

    #[test]
    fn the_selftest_raises_the_source_twice() {
        let (shared, board) = enabled(Board::new());
        assert_eq!(selftest(&shared, &board), Ok(()));
        assert_eq!(HANDLED.get(), 2);

        board.borrow_mut().set_raised(UART0, true);
        assert!(take_one(&shared, &board));
        assert_eq!(HANDLED.get(), 3);
        assert_eq!(board.borrow().lost, [""; 0]);
    }

    /// An interrupt left over from before can't stand in for the self-test's.
    #[test]
    fn the_selftest_does_not_count_a_stray_interrupt() {
        let (shared, board) = enabled(Board::new());
        board.borrow_mut().gic_pending.push(INTID);
        board.borrow_mut().drop_messages = true;
        assert_eq!(selftest(&shared, &board), Err("rp1's interrupt doesn't arrive"));
        assert_off(&board);
    }

    #[test]
    fn a_failed_selftest_switches_the_source_off_and_late_interrupts_are_ignored() {
        let (shared, board) = enabled(Board::new());
        assert_eq!(shared.selftest(LEVEL, &|_, _| false), Err("rp1's interrupt doesn't arrive"));
        assert_off(&board);

        assert!(take_one(&shared, &board), "the message was on its way");
        assert_eq!(HANDLED.get(), 0);
        assert_eq!(board.borrow().sources[UART0].configuration, 0);

        let messages = board.borrow().messages;
        board.borrow_mut().set_raised(UART0, true);
        assert_eq!(board.borrow().messages, messages);
        assert!(shared.selftest(LEVEL, &|_, _| true).is_err());
    }

    /// A source without its acknowledgement gives one interrupt only.
    #[test]
    fn the_selftest_notices_a_source_that_goes_quiet() {
        let (shared, board) = enabled(Board::new());
        let result = shared.selftest(LEVEL, &|_, done| {
            let intid = board.borrow_mut().gic_pending.pop();
            if let Some(intid) = intid {
                assert!(shared.with(|interrupts| interrupts.take(intid)).unwrap().is_some());
            }
            done()
        });
        assert_eq!(result, Err("rp1's interrupt arrives only once"));
        assert_off(&board);
    }

    #[test]
    fn the_selftest_stops_a_source_that_does_not() {
        fn does_nothing(_source: usize) {}
        let mut board = Board::new();
        board.sources[UART0].raised = true;
        let (shared, board) = set_up(board, |gic| gic);
        assert_eq!(shared.attach(LEVEL, does_nothing), Ok(()));
        assert_eq!(shared.unmask(UART0), Ok(()));
        assert_eq!(selftest(&shared, &board), Err("rp1's interrupt doesn't stop"));
        assert_off(&board);
        assert!(!take_one(&shared, &board));
    }

    #[test]
    fn an_error_while_enabling_switches_the_source_off() {
        let (shared, board) = set_up(Board::new(), RefusingGic);
        let enable = |number| shared.attach(Source { number, ..LEVEL }, handler);
        assert_eq!(enable(UART0), Err("refused"));
        assert_off(&board);
        assert!(enable(61).is_err());
        assert!(enable(usize::MAX).is_err());
    }

    /// Another device has the interrupt, which goes on working.
    #[test]
    fn an_interrupt_that_the_gic_refuses_stays_its_owners() {
        let mut board = Board::new();
        board.gic_enabled.push(INTID);
        let (shared, board) = set_up(board, RefusingGic);
        assert_eq!(shared.attach(LEVEL, handler), Err("refused"));
        assert_eq!(board.borrow().gic_enabled, [INTID]);
        assert!(!is_bus_master(&board));
    }

    /// Its new owner hasn't unmasked it.
    #[test]
    fn a_level_attached_again_while_its_old_handler_runs_stays_off() {
        let (shared, board) = enabled(Board::new());
        let shared: &'static _ = Box::leak(Box::new(shared));
        shared.detach(UART0);
        assert_eq!(shared.attach(LEVEL, |_| FIRST.take().unwrap()()), Ok(()));
        FIRST.set(Some(Box::new(|| {
            shared.detach(UART0);
            assert_eq!(shared.attach(LEVEL, handler), Ok(()));
        })));
        assert_eq!(shared.unmask(UART0), Ok(()));
        board.borrow_mut().set_raised(UART0, true);
        assert!(take_one(shared, &board));
        assert_eq!(board.borrow().sources[UART0].configuration, 0);
        assert!(!take_one(shared, &board));

        assert_eq!(shared.unmask(UART0), Ok(()));
        assert!(take_one(shared, &board));
        assert_eq!(HANDLED.get(), 1);
    }

    #[test]
    fn interrupts_of_no_source_are_ignored() {
        let (shared, _) = enabled(Board::new());
        for intid in [0, 159, 160, 184, 186, 223, 224, 1019] {
            shared.interrupt(intid);
        }
        assert_eq!(HANDLED.get(), 0);
        Shared::<FakeRegisters, FakeGic>::new().interrupt(INTID);
    }

    /// The model loses a message that is sent before its way is ready.
    #[test]
    fn each_edge_gives_its_own_handler_one_interrupt_without_iack() {
        let (shared, board) = edges(Board::new());
        board.borrow_mut().writes.clear();
        for n in 1..=3 {
            pulse(&board, USB[0]);
            assert!(take_one(shared, &board));
            assert_eq!(calls(), [n, n - 1]);
            pulse(&board, USB[1]);
            assert!(take_one(shared, &board));
            assert!(!take_one(shared, &board));
            assert_eq!(calls(), [n, n]);
        }
        let board = board.borrow();
        assert_eq!(board.writes, []);
        assert_eq!(USB.map(|usb| board.sources[usb.number].configuration), [1, 1]);
        assert_eq!((board.messages, &board.lost[..]), (6, &[][..]));
    }

    #[test]
    fn an_edge_is_attached_masked_and_unmasked_last() {
        let (shared, board) = set_up(Board::new(), |gic| gic);
        board.borrow_mut().writes.clear();
        assert_eq!(shared.attach(USB[1], second), Ok(()));
        let (table, configuration) = (0x1f_0041_0000 + 36 * 16, 0x1f_0010_8098);
        let attached = [
            (configuration, 0),
            (GIC_ENABLE, 196),
            (0x10_0013_0050, !0b1_0000),
            (0x8004, 0b110),
            (table, 0xffff_f000),
            (table + 4, 0xff),
            (table + 8, 36),
            (table + 12, 1),
            (0x80b0, 0x803c_0011),
        ];
        assert_eq!(std::mem::take(&mut board.borrow_mut().writes), attached);
        assert_eq!(calls(), [0, 0]);
        assert_eq!(shared.unmask(36), Ok(()));
        assert_eq!(board.borrow().writes, [(table + 12, 0), (configuration, 1)]);
        assert_eq!(calls(), [0, 1]);
        board.borrow().check_all_arrived();
        assert!(shared.attach(USB[1], first).is_err());
    }

    /// It comes after the handler has looked at the device, and before it returns.
    #[test]
    fn an_edge_while_the_handler_runs_interrupts_again() {
        let (shared, board) = edges(Board::new());
        let device = board.clone();
        FIRST.set(Some(Box::new(move || pulse(&device, USB[0]))));
        pulse(&board, USB[0]);
        assert!(take_one(shared, &board));
        assert_eq!(calls(), [1, 0]);
        assert!(take_one(shared, &board));
        assert!(!take_one(shared, &board));
        assert_eq!(calls(), [2, 0]);
    }

    #[test]
    fn unmask_calls_the_handler_with_interrupts_masked() {
        let (shared, _) = set_up(Board::new(), |gic| gic);
        assert_eq!(shared.attach(USB[0], first), Ok(()));
        FIRST.set(Some(Box::new(|| assert!(!port::arch::islo()))));
        assert!(port::arch::islo());
        assert_eq!(shared.unmask(31), Ok(()));
        assert_eq!(calls(), [1, 0]);
        assert!(port::arch::islo());
        assert!(shared.unmask(36).is_err());
        assert!(port::arch::islo());
    }

    /// RP1 forgets an edge of a source that is off, and may forget one under the mask.
    /// The handler is called by [`Shared::unmask`] in its place.
    #[test]
    fn an_edge_before_the_source_can_interrupt_is_made_up_for() {
        for keeps_masked in [true, false] {
            let (shared, board) = set_up(board_that(keeps_masked), |gic| gic);
            pulse(&board, USB[0]);
            assert_eq!(shared.attach(USB[0], first), Ok(()));
            pulse(&board, USB[0]);
            assert!(!take_one(&shared, &board));
            assert_eq!(calls(), [0, 0]);
            assert_eq!(shared.unmask(31), Ok(()));
            assert_eq!(calls(), [1, 0]);
            assert!(!take_one(&shared, &board));

            assert_eq!(shared.mask(31), Ok(()));
            pulse(&board, USB[0]);
            assert!(!take_one(&shared, &board));
            assert_eq!(shared.unmask(31), Ok(()));
            assert_eq!(calls(), [2, 0]);
            assert_eq!(take_one(&shared, &board), keeps_masked);
            assert_eq!(calls(), [2 + usize::from(keeps_masked), 0]);
        }
    }

    /// A message was on its way when each was masked.  An acknowledgement brings the
    /// level's back.
    #[test]
    fn nothing_is_called_for_a_masked_source() {
        let (shared, board) = edges(Board::new());
        pulse(&board, USB[0]);
        assert_eq!(shared.mask(31), Ok(()));
        assert!(take_one(shared, &board));
        assert_eq!(calls(), [0, 0]);
        pulse(&board, USB[1]);
        assert!(take_one(shared, &board));
        assert_eq!(calls(), [0, 1]);

        let (shared, board) = enabled(Board::new());
        board.borrow_mut().set_raised(UART0, true);
        assert_eq!(shared.mask(UART0), Ok(()));
        assert!(take_one(&shared, &board));
        assert_eq!(HANDLED.get(), 0);
        assert!(!take_one(&shared, &board));
        assert_eq!(shared.unmask(UART0), Ok(()));
        assert_eq!(HANDLED.get(), 0);
        assert!(take_one(&shared, &board));
        assert_eq!(HANDLED.get(), 1);
    }

    /// The lock would panic, or hang, if it were held around a handler.
    #[test]
    fn a_handler_may_mask_or_detach_its_source() {
        let (shared, board) = edges(Board::new());
        FIRST.set(Some(Box::new(|| assert_eq!(shared.mask(31), Ok(())))));
        pulse(&board, USB[0]);
        assert!(take_one(shared, &board));
        assert_eq!(board.borrow().table[4 * 31 + 3], 1);

        FIRST.set(Some(Box::new(|| shared.detach(31))));
        assert_eq!(shared.unmask(31), Ok(()));
        assert_eq!(calls(), [2, 0]);
        assert_eq!(shared.mask(31), Err("the rp1 source is off"));
        assert!(shared.unmask(31).is_err());
        assert!(shared.mask(usize::MAX).is_err());
        shared.detach(usize::MAX);
    }

    /// What it raised before must not reach its next handler as an interrupt.
    #[test]
    fn a_source_goes_away_and_comes_back() {
        let (shared, board) = edges(Board::new());
        pulse(&board, USB[0]);
        shared.detach(31);
        {
            let board = board.borrow();
            assert_eq!((board.sources[31].configuration, board.table[4 * 31 + 3]), (0, 1));
            assert_eq!((board.mip[&0x40], &board.gic_enabled[..]), (!0, &USB_INTIDS[1..]));
        }
        pulse(&board, USB[0]);
        assert_eq!(shared.attach(USB[0], first), Ok(()));
        assert_eq!(shared.unmask(31), Ok(()));
        assert_eq!(calls(), [1, 0]);
        assert!(!take_one(shared, &board));
        pulse(&board, USB[0]);
        assert!(take_one(shared, &board));
        assert_eq!(calls(), [2, 0]);
        assert_eq!(board.borrow().lost, [""; 0]);
    }

    #[test]
    fn a_late_interrupt_of_a_source_that_went_away_is_ignored() {
        let (shared, board) = edges(Board::new());
        pulse(&board, USB[0]);
        shared.detach(31);
        assert!(take_one(shared, &board));
        assert_eq!(calls(), [0, 0]);
    }

    /// Wait as [`timer::wait_for`] does, with interrupts taken meanwhile.
    fn waiting<'a>(
        shared: &'a Shared<FakeRegisters, FakeGic>,
        board: &'a SharedBoard,
    ) -> impl Fn(u64, &mut dyn FnMut() -> bool) -> bool + 'a {
        |_, done| {
            (0..100).any(|_| {
                take_one(shared, board);
                done()
            })
        }
    }

    #[test]
    fn the_selftest_of_an_edge_leaves_nothing_behind() {
        for keeps_masked in [true, false] {
            let (shared, board) = edges(board_that(keeps_masked));
            let wait = waiting(shared, &board);
            assert_eq!(shared.selftest(USB[0], &wait), Ok(()));
            assert_eq!(calls(), [4, 0]);
            assert_eq!(shared.selftest_mask(31, &wait), Ok(keeps_masked));
            shared.detach(31);
            {
                let board = board.borrow();
                assert_eq!((board.sources[31].configuration, board.table[4 * 31 + 3]), (0, 1));
                assert!(!board.sources[31].pending && board.gic_pending.is_empty());
            }
            CALLS.set([vec![], vec![]]);
            assert_eq!(shared.attach(USB[0], first), Ok(()));
            assert_eq!(shared.unmask(31), Ok(()));
            assert!(!take_one(shared, &board));
            assert_eq!(calls(), [1, 0]);
        }
    }

    /// Each alone makes the next one an edge, so without either nothing else fails while
    /// the other is there.
    #[test]
    fn test_goes_low_before_it_is_raised_and_when_it_is_taken() {
        let (shared, board) = edges(Board::new());
        assert_eq!(shared.with(|interrupts| interrupts.begin_selftest(31)), Ok(Ok(())));
        board.borrow_mut().writes.clear();
        assert_eq!(shared.with(Interrupts::raise), Ok(()));
        let configuration = 0x1f_0010_8084;
        let raised = [(configuration, 0b1), (configuration, 0b11)];
        assert_eq!(std::mem::take(&mut board.borrow_mut().writes), raised);
        assert!(take_one(shared, &board));
        assert_eq!(board.borrow().writes, [(configuration, 0b1)]);
    }

    /// The GIC, which has a level here, forgets what comes while the interrupt is active.
    #[test]
    fn the_selftest_notices_an_edge_lost_in_the_handler() {
        let (shared, board) = edges(Board::new());
        let result = shared.selftest(USB[0], &|_, done| {
            (0..100).any(|_| {
                if take_one(shared, &board) {
                    board.borrow_mut().gic_pending.clear();
                }
                done()
            })
        });
        assert_eq!(result, Err("an rp1 edge is lost while its handler runs"));
        assert_eq!(board.borrow().sources[31].configuration, 0);
        assert_eq!(calls(), [3, 0]);
        assert!(shared.selftest(USB[0], &|_, _| true).is_err());
    }

    #[test]
    fn the_selftest_notices_a_mask_that_does_not_work() {
        let (shared, board) = edges(Board::new());
        let wait = waiting(shared, &board);
        let result = shared.selftest_mask(31, &|limit, done| {
            board.borrow_mut().table[4 * 31 + 3] = 0;
            if board.borrow().sources[31].configuration & 0b10 != 0 {
                board.borrow_mut().gic_pending.push(USB_INTIDS[0]);
            }
            wait(limit, done)
        });
        assert_eq!(result, Err("rp1's interrupt arrives though it is masked"));
    }

    #[test]
    fn one_source_is_tested_at_a_time() {
        let (shared, _) = edges(Board::new());
        let result = shared.selftest(USB[0], &|_, _| {
            assert_eq!(
                shared.selftest(USB[1], &|_, _| true),
                Err("another rp1 source is under test")
            );
            false
        });
        assert_eq!(result, Err("rp1's interrupt doesn't arrive"));
        assert_eq!(shared.with(|interrupts| interrupts.begin_selftest(36)), Ok(Ok(())));
    }

    const PAGES: PhysRange = PhysRange::with_len(0x1234_0000, 0x6000);

    /// The sources and the memory go in any order, and the last one ends it.
    #[test]
    fn rp1_is_a_bus_master_while_anything_needs_it() {
        let (shared, board) = set_up(Board::new(), |gic| gic);
        assert!(!is_bus_master(&board));
        assert_eq!(shared.share(PAGES, 0x1000), Ok(0x10_1234_0000));
        assert!(is_bus_master(&board));
        assert_eq!(shared.attach(LEVEL, handler), Ok(()));
        shared.detach(UART0);
        assert!(is_bus_master(&board));
        assert_eq!(shared.share(PAGES, 0x1000), Ok(0x10_1234_0000));
        shared.unshare();
        assert!(is_bus_master(&board));

        assert_eq!(shared.attach(USB[0], first), Ok(()));
        assert_eq!(shared.attach(USB[1], second), Ok(()));
        shared.unshare();
        assert!(is_bus_master(&board));
        shared.detach(31);
        shared.detach(31);
        assert!(is_bus_master(&board));
        shared.detach(36);
        assert!(!is_bus_master(&board));
    }

    #[test]
    fn a_source_that_fails_leaves_the_memory_in_use() {
        let (shared, board) = edges(Board::new());
        assert!(shared.share(PAGES, 0x1000).is_ok());
        for source in USB {
            assert!(shared.selftest(source, &|_, _| false).is_err());
        }
        assert!(is_bus_master(&board));
        shared.unshare();
        assert!(!is_bus_master(&board));
    }

    /// What is in use goes on, and the last one ends it for good.
    #[test]
    fn memory_that_is_given_up_ends_bus_mastering_for_good() {
        let (shared, board) = enabled(Board::new());
        for _ in 0..2 {
            assert!(shared.share(PAGES, 0x1000).is_ok());
        }
        shared.give_up();
        assert!(is_bus_master(&board));
        assert!(shared.share(PAGES, 0x1000).is_err());
        assert!(shared.attach(USB[0], first).is_err());
        assert_eq!(shared.with(|interrupts| interrupts.blocks), Ok(1));
        board.borrow_mut().set_raised(UART0, true);
        assert!(take_one(&shared, &board));
        assert_eq!(HANDLED.get(), 1);

        shared.unshare();
        assert!(is_bus_master(&board));
        shared.detach(UART0);
        assert!(!is_bus_master(&board));
        assert!(shared.attach(LEVEL, handler).is_err());
        assert!(shared.share(PAGES, 0x1000).is_err());
        assert!(!is_bus_master(&board));
    }

    #[test]
    fn memory_that_a_device_cannot_use_is_no_user() {
        let (shared, board) = set_up(Board::new(), |gic| gic);
        let outside = PhysRange::with_end(0xf_ffff_f000, 0x10_0000_1000);
        assert_eq!(shared.share(outside, 0x1000), Err("rp1 can't reach the memory"));
        assert!(shared.share(PhysRange::with_len(0x1234_1000, 0x1000), 0x2000).is_err());
        assert!(!is_bus_master(&board));
        assert_eq!(shared.with(|interrupts| interrupts.blocks), Ok(0));
    }

    /// The firmware's controllers may still run, so neither kind of user turns it on.
    #[test]
    fn nothing_makes_rp1_a_bus_master_that_is_kept_from_memory() {
        let mip = stock_mip();
        let (mut rp1, board) = placed_rp1(Board::new());
        rp1.keep_from_memory();
        let gic = FakeGic(board.clone());
        let interrupts = Interrupts::new(rp1, stock_dma_ranges(), mip, gic).ok().unwrap();
        let shared = Shared(IrqLock::new("rp1", Some(interrupts)));
        assert!(shared.share(PAGES, 0x1000).is_err());
        assert!(shared.attach(LEVEL, handler).is_err());
        assert!(shared.attach(USB[0], first).is_err());
        assert!(shared.unmask(31).is_err());
        assert_eq!(shared.with(|interrupts| interrupts.blocks), Ok(0));
        assert!(!is_bus_master(&board));
        assert!(!board.borrow().writes.contains(&(0x8004, 0b110)));
    }
}
