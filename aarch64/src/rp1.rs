//! RP1, the Pi 5 family's I/O chip: its interrupts, the clock and pins of its UART0,
//! and the pins of its USB sockets' power.
//!
//! RP1 has no wires to the GIC.  When a source is raised, RP1 writes a message,
//! MSI-X vector n for source n, to the MIP, which raises the GIC interrupt that
//! [`interrupt`] takes.
//!
//! The sources used here are levels.  RP1 sends one message for a level, and no
//! other until it is told to look at the source again.  That acknowledgement
//! follows the handler: before it, the source would still be raised and RP1
//! would send another message at once, and without it the source goes quiet for
//! good.
//!
//! A message is a write that nothing waits for, and so is the write that sets
//! it off.  What a message passes through is therefore set up from the far end:
//! the GIC, the MIP, RP1's vector, and the source last.  Each step is read back
//! before the next, because they are different devices, and only a read shows
//! that a write has arrived.
//!
//! The registers are in chapter 6 of the RP1 datasheet, and in
//! `spike/hardware/bcm2712-pcie.md`.

use port::Result;
use port::fdt::{DeviceTree, Node};
use port::mcslock::IrqLock;
use port::pci::{Msix, MsixEntry};
#[cfg(not(test))]
use port::println;

use crate::deviceutil::Registers;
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

/// The configuration of an enabled source.
const ENABLED: u32 = ENABLE | IACK_EN;

/// The state of the sources, 32 to a word.
const RAW_STATUS: usize = 0x108;

/// The sources that have a configuration register.
const MAX_SOURCES: usize = 64;

/// The flags cell of a level source, active high, in the device tree.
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

/// The source of the interrupt of a device in RP1.
pub fn source_from_dt(dt: &DeviceTree, node: Node) -> Result<usize> {
    let rp1 = pcie::find_rp1(dt).ok_or("no rp1 in the tree")?;
    if dt.interrupt_controller(&node) != Some(rp1) {
        return Err("the interrupt is not an rp1 source");
    }
    let prop = dt.property(&node, "interrupts").ok_or("node has no interrupts")?;
    let mut cells = dt.property_value_as_u32_iter(&prop);
    match (cells.next(), cells.next()) {
        (Some(source), Some(LEVEL_HIGH)) => Ok(source as usize),
        (Some(_), Some(_)) => Err("the rp1 source is not a level"),
        _ => Err("node has too few interrupts"),
    }
}

/// The GIC, as far as RP1's interrupts need it.
trait Gic {
    /// Have the interrupt `intid` call [`Shared::interrupt`].
    fn enable(&self, intid: usize) -> Result<()>;
    fn mask(&self, intid: usize);
    fn is_pending(&self, intid: usize) -> bool;
}

struct SystemGic;

impl Gic for SystemGic {
    fn enable(&self, intid: usize) -> Result<()> {
        gic::enable_edge(intid, interrupt)
    }

    fn mask(&self, intid: usize) {
        gic::mask(intid);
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
}

/// How far a message got, to print when it didn't arrive.
struct Trace {
    configuration: u32,
    raw_status: u32,
    mip_raised: bool,
    gic_pending: bool,
}

/// RP1's interrupts and all they pass through.
struct Interrupts<R, G> {
    rp1: pcie::Rp1<R>,
    msix: Msix,
    table: R,
    configuration: R,
    mip_description: mip::Description,
    mip: Mip<R>,
    gic: G,

    /// What each source calls, or `None` while it is off.
    handlers: [Option<gic::Handler>; MAX_SOURCES],
    selftest: Option<Selftest>,
}

impl<R: Registers, G: Gic> Interrupts<R, G> {
    /// Set up what all sources share, and mask every vector.  RP1 can't send
    /// anything yet.  Everything is found and mapped before the first write.
    fn new(mut rp1: pcie::Rp1<R>, mip_description: mip::Description, gic: G) -> Result<Self> {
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
        let handlers = [None; MAX_SOURCES];
        Ok(Self {
            rp1,
            msix,
            table,
            configuration,
            mip_description,
            mip,
            gic,
            handlers,
            selftest: None,
        })
    }

    /// Call `handler` with `source` each time it is raised.  After an error the
    /// source is off.
    fn enable(&mut self, source: usize, handler: gic::Handler) -> Result<()> {
        if source >= self.msix.vectors.min(MAX_SOURCES) {
            return Err("the rp1 source has no msi-x vector");
        }
        if self.handlers[source].is_some() {
            return Err("the rp1 source already has a handler");
        }
        let intid = self.mip_description.intid(source)?;
        self.handlers[source] = Some(handler);
        self.connect(source, intid).inspect_err(|_| self.disable(source))
    }

    /// Set up the way of a source's messages from the GIC back to RP1, and then
    /// the source.
    fn connect(&mut self, source: usize, intid: usize) -> Result<()> {
        let configuration = configuration_register(source);
        self.configuration.write32_and_wait(configuration, 0);
        self.gic.enable(intid)?;
        self.mip.unmask(source);
        self.rp1.set_bus_master(true)?;

        let [address_low, address_high, data, control] = MsixEntry::registers(source);
        let entry = MsixEntry { address: self.mip_description.address, data: source as u32 };
        for (reg, value) in [address_low, address_high, data].into_iter().zip(entry.message()) {
            self.table.write32(reg, value);
        }
        self.table.write32_and_wait(control, 0);
        self.rp1.enable_msix(&self.msix)?;

        self.configuration.write32(configuration, IACK_EN);
        self.configuration.write32(configuration, ENABLED);
        self.configuration.write32_and_wait(configuration, ENABLED | IACK);
        Ok(())
    }

    /// Switch a source off, from RP1 on.  With no source left, RP1 can start no
    /// accesses at all.
    ///
    /// A message may still be on its way, so the GIC keeps its handler, and
    /// [`Shared::interrupt`] ignores a source that is off.  That also means that
    /// the source can't be enabled again.
    fn disable(&mut self, source: usize) {
        let Ok(intid) = self.mip_description.intid(source) else {
            return;
        };
        self.configuration.write32_and_wait(configuration_register(source), 0);
        let [.., control] = MsixEntry::registers(source);
        self.table.write32_and_wait(control, MsixEntry::MASKED);
        self.mip.mask(source);
        self.gic.mask(intid);
        self.handlers[source] = None;
        if self.handlers.iter().all(Option::is_none)
            && let Err(msg) = self.rp1.set_bus_master(false)
        {
            println!("rp1: can't stop its accesses: {msg}");
        }
    }

    /// The source that raised `intid`, and its handler, unless it is off.
    ///
    /// In the self-test, this drops TEST, as a handler makes a device drop its
    /// interrupt, and switches off a source that doesn't stop.
    fn take(&mut self, intid: usize) -> Option<(usize, gic::Handler)> {
        let source = self.mip_description.interrupt(intid)?;
        let handler = (*self.handlers.get(source)?)?;
        if let Some(selftest) = self.selftest.as_mut().filter(|test| test.source == source) {
            selftest.taken += 1;
            if selftest.taken > SELFTEST_MAX_TAKEN {
                self.disable(source);
                return None;
            }
            self.configuration.write32(configuration_register(source), ENABLED);
        }
        Some((source, handler))
    }

    /// Have RP1 look at the source again, once its handler has returned.  Writes
    /// to one device stay in order, so the handler's to RP1 come first.
    fn acknowledge(&mut self, source: usize) {
        if self.handlers[source].is_some() {
            self.configuration.write32(configuration_register(source), ENABLED | IACK);
        }
    }

    fn begin_selftest(&mut self, source: usize) -> Result<()> {
        if self.handlers.get(source).is_none_or(Option::is_none) {
            return Err("the rp1 source is off");
        }
        self.selftest = Some(Selftest { source, taken: 0 });
        Ok(())
    }

    /// Raise the source under test by hand.
    fn raise(&mut self) {
        if let Some(Selftest { source, .. }) = self.selftest {
            let register = configuration_register(source);
            self.configuration.write32_and_wait(register, ENABLED | TEST);
        }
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

/// RP1's interrupts, once [`init`] has set them up.  Handlers run with the lock
/// released.
struct Shared<R, G>(IrqLock<Option<Interrupts<R, G>>>);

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
            let _ = self.with(|interrupts| interrupts.acknowledge(source));
        }
    }

    /// Check that an enabled source's interrupts arrive, and go on arriving, by
    /// raising it by hand.  The device's own interrupt must be masked.  `wait` is
    /// [`timer::wait_for`].  After an error the source is off.
    fn selftest(&self, source: usize, wait: &Wait<'_>) -> Result<()> {
        self.with(|interrupts| interrupts.begin_selftest(source))??;
        let result = (0..SELFTEST_ROUNDS)
            .try_for_each(|round| self.selftest_round(round, wait))
            .and_then(|()| self.quiet(wait).map(|_| ()));
        let trace = self.with(|interrupts| {
            interrupts.selftest = None;
            result.is_err().then(|| {
                let trace = interrupts.trace(source);
                interrupts.disable(source);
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
}

static INTERRUPTS: Shared<Mmio, SystemGic> = Shared::new();

/// Set up RP1's interrupts, with every source off.
pub fn init(dt: &DeviceTree, rp1: pcie::Rp1) -> Result<()> {
    let rc = pcie::find(dt).ok_or("no root complex in the tree")?;
    let mip = mip::Description::new(dt, rc)?;
    let interrupts = Interrupts::new(rp1, mip, SystemGic)?;
    INTERRUPTS.0.with(|slot| *slot = Some(interrupts));
    Ok(())
}

/// Call `handler` with `source` each time that source is raised.  After an
/// error the source is off.
pub fn enable(source: usize, handler: gic::Handler) -> Result<()> {
    INTERRUPTS.with(|interrupts| interrupts.enable(source, handler))?
}

/// Check that the interrupts of an enabled source arrive.  IRQ must be unmasked,
/// the timer running, and the device's own interrupt masked.  After an error the
/// source is off.
pub fn selftest(source: usize) -> Result<()> {
    INTERRUPTS.selftest(source, &timer::wait_for)
}

/// The handler of every GIC interrupt that RP1's messages raise.
fn interrupt(intid: usize) {
    INTERRUPTS.interrupt(intid);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcie::tests::{Board, FakeRegisters, placed_rp1};
    use std::cell::RefCell;
    use std::rc::Rc;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");

    const UART0: usize = 25;
    const INTID: usize = 185;

    type SharedBoard = Rc<RefCell<Board>>;

    std::thread_local! {
        /// The board, for [`handler`], and how often that has run.
        static BOARD: RefCell<Option<SharedBoard>> = const { RefCell::new(None) };
        static HANDLED: core::cell::Cell<usize> = const { core::cell::Cell::new(0) };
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
        let interrupts = Interrupts::new(rp1, mip, gic(FakeGic(board.clone()))).ok().unwrap();
        let shared = Shared::new();
        shared.0.with(|slot| *slot = Some(interrupts));
        (shared, board)
    }

    fn enabled(board: Board) -> (Shared<FakeRegisters, FakeGic>, SharedBoard) {
        let (shared, board) = set_up(board, |gic| gic);
        assert_eq!(shared.with(|interrupts| interrupts.enable(UART0, handler)), Ok(Ok(())));
        (shared, board)
    }

    /// Take one interrupt if there is one, as [`gic::irq`] does.
    fn take_one<G: Gic>(shared: &Shared<FakeRegisters, G>, board: &SharedBoard) -> bool {
        let intid = board.borrow_mut().gic_pending.pop();
        intid.inspect(|intid| shared.interrupt(*intid)).is_some()
    }

    /// Run the self-test, taking interrupts while it waits.
    fn selftest(shared: &Shared<FakeRegisters, FakeGic>, board: &SharedBoard) -> Result<()> {
        shared.selftest(UART0, &|_, done| {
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
        assert_eq!(source_from_dt(&dt, dt.alias_node("uart0").unwrap()), Ok(UART0));
        assert!(source_from_dt(&dt, dt.alias_node("serial10").unwrap()).is_err());
        assert!(source_from_dt(&dt, pcie::find_rp1(&dt).unwrap()).is_err());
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
            (table + 0x19c, 0),
            (0x80b0, 0x803c_0011),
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
        assert_eq!(shared.selftest(UART0, &|_, _| false), Err("rp1's interrupt doesn't arrive"));
        assert_off(&board);

        assert!(take_one(&shared, &board), "the message was on its way");
        assert_eq!(HANDLED.get(), 0);
        assert_eq!(board.borrow().sources[UART0].configuration, 0);

        let messages = board.borrow().messages;
        board.borrow_mut().set_raised(UART0, true);
        assert_eq!(board.borrow().messages, messages);
        assert!(shared.selftest(UART0, &|_, _| true).is_err());
    }

    /// A source without its acknowledgement gives one interrupt only.
    #[test]
    fn the_selftest_notices_a_source_that_goes_quiet() {
        let (shared, board) = enabled(Board::new());
        let result = shared.selftest(UART0, &|_, done| {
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
        assert_eq!(shared.with(|interrupts| interrupts.enable(UART0, does_nothing)), Ok(Ok(())));
        assert_eq!(selftest(&shared, &board), Err("rp1's interrupt doesn't stop"));
        assert_off(&board);
        assert!(!take_one(&shared, &board));
    }

    #[test]
    fn an_error_while_enabling_switches_the_source_off() {
        let (shared, board) = set_up(Board::new(), RefusingGic);
        let enable = |source| shared.with(|interrupts| interrupts.enable(source, handler)).unwrap();
        assert_eq!(enable(UART0), Err("refused"));
        assert_off(&board);
        assert!(enable(61).is_err());
        assert!(enable(usize::MAX).is_err());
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
}
