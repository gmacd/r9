//! The USB host controllers, which are all xHCI ones: those on the PCI bus of QEMU's
//! `virt`, and the two in RP1.
//!
//! [`init_pci`] starts those on PCI.  The driver is [`port::usb::xhci::driver`], and this
//! gives each controller its registers, its memory, which the caches keep coherent, and
//! its interrupt.  How the interrupt comes is known to [`Interface`] alone.  The kernel
//! gives them no command before the scheduler runs.  Until then a start may wait for five
//! times [`Limits::start_ns`], 5 s for a controller that does nothing right.  [`test`]
//! runs in a process, and may take [`Limits::command_ms`] and [`Limits::abort_ms`] more.
//! `virt` has no watchdog that these would have to fit.
//!
//! # RP1
//!
//! RP1's are in a Synopsys `dwc3` core.  [`init`] readies them and prints what they are
//! and what is connected to their USB 2 ports.  They are never set running, so they use
//! no memory and raise no interrupt.
//!
//! Synopsys publishes no manual.  The core's own registers, and the order in which
//! they are set, are described in `spike/hardware/rp1-usb.md`.  xHCI's are in
//! [`port::usb::xhci`], and the sections named here are those of its specification.

use alloc::boxed::Box;
use core::sync::atomic::{AtomicUsize, Ordering};
use core::{array, fmt};

use port::Result;
use port::devusb;
use port::dma::{self, Shared};
use port::fdt::{DeviceTree, Node};
use port::mcslock::IrqLock;
use port::once::Once;
#[cfg(not(test))]
use port::println;
use port::usb::xhci::driver::{Host, Limits};
use port::usb::xhci::{
    CONFIG, CONFIG_SLOTS, Capabilities, PAGESIZE, PORTSC_CONNECTED, PORTSC_ENABLED,
    PORTSC_OVERCURRENT, PORTSC_POWER, Protocol, USBCMD, USBCMD_INTERRUPTS, USBCMD_RESET,
    USBCMD_RUN, USBSTS, USBSTS_HALTED, USBSTS_NOT_READY, default_speed_name, page_size,
    port_speed_id, portsc, portsc_with_power,
};

use crate::deviceutil::{self, Registers, alloc_coherent};
use crate::ecam::{self, Attached, Vectors};
use crate::io::Mmio;
use crate::pcie;
use crate::rp1::{self, PinState, set_bits};
use crate::timer::{self, Wait};
use crate::watchdog;

const COMPATIBLE: &str = "snps,dwc3";

/// The outstanding bus requests, less one, in bits 11:8.
const GSBUSCFG1: usize = 0xc104;
const GSBUSCFG1_REQUESTS_SHIFT: u32 = 8;
const GSBUSCFG1_REQUESTS: u32 = 0xf << GSBUSCFG1_REQUESTS_SHIFT;

/// The role in bits 13:12, where 1 is a host.  Bits 5:4 shorten the timers for a
/// simulation, bit 3 turns scrambling off, and bit 0 turns clock gating off.
const GCTL: usize = 0xc110;
const GCTL_ROLE: u32 = 0b11 << 12;
const GCTL_ROLE_HOST: u32 = 1 << 12;
const GCTL_OFF: u32 = 0b11 << 4 | 1 << 3 | 1 << 0;

/// Bit 19 turns on the enhanced handling of NAKs at full speed.  Bits 17 and 15
/// turn park mode off, at SuperSpeed and at full and low speed.
const GUCTL1: usize = 0xc11c;
const GUCTL1_ENHANCED_NAK: u32 = 1 << 19;
const GUCTL1_NO_PARK_SUPERSPEED: u32 = 1 << 17;
const GUCTL1_NO_PARK_FULL_LOW: u32 = 1 << 15;

/// The core and its version, and those that this driver knows.
const GSNPSID: usize = 0xc120;
const KNOWN_CORES: [u32; 2] = [0x5533_330a, 0x5533_330b];

/// The PHYs' registers, one for each USB 2 port and each SuperSpeed port.  Bit 6 of
/// the first kind and bit 17 of the second let the PHY suspend, and bit 28 of the
/// second turns off the detection of receivers in the P3 state.
const GUSB2PHYCFG: [usize; 2] = [0xc200, 0xc204];
const GUSB2PHYCFG_SUSPEND: u32 = 1 << 6;
const GUSB3PIPECTL: usize = 0xc2c0;
const GUSB3PIPECTL_SUSPEND: u32 = 1 << 17;
const GUSB3PIPECTL_NO_DETECT_IN_P3: u32 = 1 << 28;

/// The core's own registers end before this offset.
const REGS_LEN: usize = 0xc700;

/// How long the controller may take to be ready, and to reset itself.  The
/// specification has no limit for either.
const READY_LIMIT_NS: u64 = 1_000_000_000;
const RESET_LIMIT_NS: u64 = 1_000_000_000;

/// How long a port's power bit may take to follow a write.
const POWER_LIMIT_NS: u64 = 100_000_000;

/// How long the controller may take to halt.  The specification has 16 ms (5.4.1.1).
const HALT_LIMIT_NS: u64 = 100_000_000;

/// From the ports' power being on to their connections being settled: 20 ms until
/// the power is good (5.4.8), then 1 s in which a device has to connect, and 100 ms
/// for the connection to bounce.  The last two are those of 7.1.7.3 of the USB 2.0
/// specification, where the notice "USB 2.0 Connect Timing Update" has raised the
/// first of them from 100 ms.
const SETTLE_NS: u64 = 20_000_000 + 1_000_000_000 + DEBOUNCE_NS;
const DEBOUNCE_NS: u64 = 100_000_000;

/// How long to go on looking if nothing has connected by then: so many steps of so
/// many milliseconds.
const LATE_STEPS: u64 = 30;
const LATE_STEP_MS: u64 = 100;

/// More protocols than a controller has.
const MAX_PROTOCOLS: usize = 8;

/// What registers give that nothing answers for.
const NO_ANSWER: u32 = !0;

/// Whether a PORTSC shows a device.
fn is_connected(portsc: u32) -> bool {
    portsc != NO_ANSWER && portsc & PORTSC_CONNECTED != 0
}

/// Takes each line that is to be printed.
type Print<'a> = dyn FnMut(fmt::Arguments<'_>) + 'a;

/// What the device tree asks for, as bits of the core's registers.
#[derive(Debug, PartialEq, Eq)]
struct Settings {
    /// The field in GSBUSCFG1, unless it is to stay as it is.
    bus_requests: Option<u32>,
    guctl1: u32,
    pipectl: u32,
}

impl Settings {
    fn new(dt: &DeviceTree, node: Node) -> Result<Self> {
        let bytes = |name| {
            dt.property(&node, name).map(|prop| dt.property_value_bytes(&prop).unwrap_or(&[]))
        };
        let bit = |name, bit| if bytes(name).is_some() { bit } else { 0 };
        if bytes("dr_mode") != Some(b"host\0") {
            return Err("the tree doesn't make it a host");
        }
        let bus_requests = match bytes("snps,axi-pipe-limit") {
            None => None,
            Some(&[limit @ 1..=16]) => Some(u32::from(limit - 1) << GSBUSCFG1_REQUESTS_SHIFT),
            Some(_) => return Err("the tree's axi pipe limit is not from 1 to 16"),
        };
        Ok(Self {
            bus_requests,
            guctl1: bit("snps,enhanced-nak-fs-quirk", GUCTL1_ENHANCED_NAK)
                | bit("snps,parkmode-disable-ss-quirk", GUCTL1_NO_PARK_SUPERSPEED)
                | bit("snps,parkmode-disable-fsls-quirk", GUCTL1_NO_PARK_FULL_LOW),
            pipectl: bit("snps,dis_rxdet_inp3_quirk", GUSB3PIPECTL_NO_DETECT_IN_P3),
        })
    }
}

/// A controller whose core is one that this driver knows.
struct Controller<R> {
    regs: R,

    /// The size of the registers in bytes.
    len: usize,
    capabilities: Capabilities,

    settings: Settings,

    /// The protocols that it named when they were last read.
    protocols: [Option<Protocol>; MAX_PROTOCOLS],
}

impl<R: Registers> Controller<R> {
    /// The controller with the `len` bytes of registers `regs`.  Nothing but the
    /// core's version is read unless that is a known one.
    fn new(regs: R, len: usize, settings: Settings, print: &mut Print<'_>) -> Result<Self> {
        if len < REGS_LEN {
            return Err("the controller has too few registers in the tree");
        }
        let core = regs.read32(GSNPSID);
        print(format_args!("core {core:#010x}"));
        if !KNOWN_CORES.contains(&core) {
            return Err("the core is not a known one");
        }
        let capabilities = Capabilities::read(|reg| regs.read32(reg))?;
        Ok(Self { regs, len, capabilities, settings, protocols: [None; MAX_PROTOCOLS] })
    }

    /// Read the protocols again, and keep them for when the controller no longer
    /// answers.
    fn read_protocols(&mut self) {
        let mut found = self.capabilities.protocols(self.len, |reg| self.regs.read32(reg));
        self.protocols = array::from_fn(|_| found.next());
    }

    fn protocols(&self) -> impl Iterator<Item = Protocol> {
        self.protocols.into_iter().flatten()
    }

    /// The root ports that the controller names, or those of USB 2 alone.
    fn ports(&self, usb2_only: bool) -> impl Iterator<Item = u8> {
        self.protocols()
            .filter(move |protocol| protocol.major == 2 || !usb2_only)
            .flat_map(|protocol| protocol.ports())
    }

    /// Where an operational register is.
    fn at(&self, reg: usize) -> usize {
        self.capabilities.operational + reg
    }

    fn portsc(&self, port: u8) -> u32 {
        self.regs.read32(self.at(portsc(port)))
    }

    /// Set the core's own registers.
    fn set_up_core(&self) {
        let settings = &self.settings;
        for reg in GUSB2PHYCFG {
            set_bits(&self.regs, reg, GUSB2PHYCFG_SUSPEND, 0);
        }
        set_bits(&self.regs, GUSB3PIPECTL, GUSB3PIPECTL_SUSPEND, settings.pipectl);
        set_bits(&self.regs, GCTL, GCTL_OFF, 0);
        if let Some(requests) = settings.bus_requests {
            set_bits(&self.regs, GSBUSCFG1, GSBUSCFG1_REQUESTS, requests);
        }
        set_bits(&self.regs, GUCTL1, 0, settings.guctl1);
        set_bits(&self.regs, GCTL, GCTL_ROLE, GCTL_ROLE_HOST);
    }

    /// Wait until the controller may be written to (4.2).
    fn wait_until_ready(&self, wait: &Wait<'_>) -> Result<()> {
        let status = self.at(USBSTS);
        if wait(READY_LIMIT_NS, &mut || self.regs.read32(status) & USBSTS_NOT_READY == 0) {
            Ok(())
        } else {
            Err("the controller doesn't get ready")
        }
    }

    /// Whether the controller runs, as the firmware may leave it.
    fn is_running(&self) -> bool {
        self.regs.read32(self.at(USBSTS)) & (USBSTS_HALTED | USBSTS_NOT_READY) == 0
    }

    /// Stop the controller.  Its ports go off first, because that is a write that it
    /// has to take only while it runs (5.4.8), and so that their transfers end.  The
    /// specification has its rings emptied before (5.4.1.1), but they are the
    /// firmware's.  It halts in 16 ms all the same.  One that doesn't may not be reset
    /// (5.4.1).
    fn stop(&self, wait: &Wait<'_>, print: &mut Print<'_>) -> Result<()> {
        self.switch_power(|| self.ports(false), false, wait);
        let status = self.at(USBSTS);
        set_bits(&self.regs, self.at(USBCMD), USBCMD_RUN | USBCMD_INTERRUPTS, 0);
        if !wait(HALT_LIMIT_NS, &mut || self.regs.read32(status) & USBSTS_HALTED != 0) {
            let [command, status] = [USBCMD, USBSTS].map(|reg| self.regs.read32(self.at(reg)));
            print(format_args!("usbcmd {command:#010x}, usbsts {status:#010x}"));
            return Err("the controller was running and doesn't halt");
        }
        print(format_args!("it was running, and was stopped"));
        Ok(())
    }

    /// Reset the controller, which has to be halted (5.4.1).
    fn reset(&self, wait: &Wait<'_>) -> Result<()> {
        if self.regs.read32(self.at(USBSTS)) & USBSTS_HALTED == 0 {
            return Err("the controller is running before its reset");
        }
        let command = self.at(USBCMD);
        set_bits(&self.regs, command, USBCMD_RUN, USBCMD_RESET);
        if !wait(RESET_LIMIT_NS, &mut || self.regs.read32(command) & USBCMD_RESET == 0) {
            return Err("the controller's reset doesn't finish");
        }
        self.wait_until_ready(wait)
    }

    /// Switch the power of the ports that `ports` gives, if it isn't as wanted, and
    /// say whether all have followed.
    fn switch_power<I: Iterator<Item = u8>>(
        &self,
        ports: impl Fn() -> I,
        on: bool,
        wait: &Wait<'_>,
    ) -> bool {
        let is_as_wanted = |port| (self.portsc(port) & PORTSC_POWER != 0) == on;
        for port in ports().filter(|port| !is_as_wanted(*port)) {
            let reg = self.at(portsc(port));
            self.regs.write32_and_wait(reg, portsc_with_power(self.regs.read32(reg), on));
        }
        wait(POWER_LIMIT_NS, &mut || ports().all(is_as_wanted))
    }

    /// Set the core up, reset the controller, and power its USB 2 ports.  One that runs
    /// is stopped before anything else in it changes.
    ///
    /// The ports are off during the reset, so that it doesn't make their power
    /// glitch.  A controller need not take a write to a port while it is halted
    /// (5.4.8), so that is no error.  The reset turns the ports on (4.19.4), and
    /// only a port that is still off is written to.  The controller may wait for its
    /// slots to be enabled before it gives any port power (4.19.4).
    fn ready(&mut self, wait: &Wait<'_>, print: &mut Print<'_>) -> Result<()> {
        if self.is_running() {
            self.stop(wait, print)?;
        }
        self.set_up_core();
        self.wait_until_ready(wait)?;
        if !self.switch_power(|| self.ports(false), false, wait) {
            print(format_args!("the ports keep their power before the reset"));
        }
        print(format_args!("resetting"));
        self.reset(wait)?;
        self.read_protocols();
        self.print_capabilities(print);
        if self.ports(true).next().is_none() {
            return Err("the controller names no usb 2 ports");
        }
        if !self.switch_power(|| self.ports(true), true, wait) {
            let slots = self.capabilities.slots;
            print(format_args!("a usb 2 port has no power: enabling {slots} slots"));
            set_bits(&self.regs, self.at(CONFIG), CONFIG_SLOTS, slots.into());
            if !self.switch_power(|| self.ports(true), true, wait) {
                print(format_args!("the usb 2 ports don't all get power"));
            }
        }
        Ok(())
    }

    fn print_phys(&self, when: &str, print: &mut Print<'_>) {
        let [first, second] = GUSB2PHYCFG.map(|reg| self.regs.read32(reg));
        let pipe = self.regs.read32(GUSB3PIPECTL);
        print(format_args!(
            "phys {when}: usb2 {first:#010x} {second:#010x}, superspeed {pipe:#010x}"
        ));
    }

    fn print_capabilities(&self, print: &mut Print<'_>) {
        let Capabilities {
            version,
            slots,
            interrupters,
            ports,
            scratchpads,
            context_size,
            power_switches,
            ..
        } = self.capabilities;
        print(format_args!(
            "xhci {version:#06x}, {slots} slots, {interrupters} interrupters, {ports} ports"
        ));
        let page = page_size(self.regs.read32(self.at(PAGESIZE))).unwrap_or(0);
        print(format_args!(
            "contexts of {context_size} bytes, pages of {page}, {scratchpads} scratchpad buffers"
        ));
        let power = if power_switches { "can" } else { "can't" };
        print(format_args!("port power {power} be switched"));
        for protocol in self.protocols() {
            let (first, last) = protocol.ports().into_inner();
            let Protocol { major, minor, .. } = protocol;
            let kind = if major == 2 { "usb 2" } else { "superspeed" };
            print(format_args!("ports {first} to {last}: {kind}, version {major:x}.{minor:02x}"));
        }
    }

    /// Whether a USB 2 port shows a device.
    fn has_device(&self) -> bool {
        self.ports(true).any(|port| is_connected(self.portsc(port)))
    }

    /// Print what the USB 2 ports show, after `who`.  The speed is what the register
    /// has, though it is only sure to be the device's after a reset of the port
    /// (5.4.8), which is also what enables one.
    fn print_ports(&self, who: &str, print: &mut Print<'_>) {
        for protocol in self.protocols().filter(|protocol| protocol.major == 2) {
            for port in protocol.ports() {
                let portsc = self.portsc(port);
                let id = port_speed_id(portsc);
                let name = if protocol.own_speeds { "own" } else { default_speed_name(id) };
                let power = if portsc & PORTSC_POWER != 0 { "" } else { ", no power" };
                let current = if portsc & PORTSC_OVERCURRENT != 0 { ", overcurrent" } else { "" };
                let sure =
                    if portsc & PORTSC_ENABLED != 0 { ", enabled" } else { " before a port reset" };
                if portsc == NO_ANSWER {
                    print(format_args!("{who}port {port}: portsc {portsc:#010x}, doesn't answer"));
                } else if is_connected(portsc) {
                    print(format_args!(
                        "{who}port {port}: portsc {portsc:#010x}, connected{power}{current}, speed {id} ({name}){sure}"
                    ));
                } else {
                    print(format_args!(
                        "{who}port {port}: portsc {portsc:#010x}, not connected{power}{current}"
                    ));
                }
            }
        }
    }

    /// Print how the firmware left the controller.
    fn print_left(&mut self, print: &mut Print<'_>) {
        self.read_protocols();
        let [command, status, config] =
            [USBCMD, USBSTS, CONFIG].map(|reg| self.regs.read32(self.at(reg)));
        print(format_args!(
            "firmware left: usbcmd {command:#010x}, usbsts {status:#010x}, config {config:#010x}"
        ));
        self.print_ports("firmware left: ", print);
        self.print_phys("before", print);
    }
}

/// The enabled USB controllers in RP1, in the tree's order.
fn find<'a>(dt: &'a DeviceTree<'a>) -> impl Iterator<Item = Node> + 'a {
    let rp1 = pcie::find_rp1(dt);
    dt.find_compatible(COMPATIBLE)
        .filter(move |node| rp1.is_some() && dt.parent(node) == rp1 && dt.node_is_enabled(node))
}

/// Map the controller at `node`, check it, and print how the firmware left it.  This
/// writes nothing.
fn open<R: Registers>(
    dt: &DeviceTree,
    node: Node,
    rp1: &pcie::Rp1<R>,
    print: &mut Print<'_>,
) -> Result<Controller<R>> {
    let range = dt.node_reg(node, 0).ok_or("the controller has no registers in the tree")?;
    print(format_args!("controller at {:#x}", range.start.addr()));
    let settings = Settings::new(dt, node)?;
    let mut controller = Controller::new(rp1.map_device(range)?, range.size(), settings, print)?;
    controller.print_left(print);
    Ok(controller)
}

/// Give the ports their power's pins, which all controllers share, and ready the
/// controller.
fn start<R: Registers>(
    controller: &mut Controller<R>,
    rp1: &pcie::Rp1<R>,
    wait: &Wait<'_>,
    print: &mut Print<'_>,
) -> Result<()> {
    for PinState { pin, pad, control } in rp1::set_up_usb_power(rp1)? {
        print(format_args!("gpio {pin} was: pad {pad:#010x}, control {control:#010x}"));
    }
    controller.ready(wait, print)
}

/// The USB controllers that RP1 has.
const MAX_CONTROLLERS: usize = 2;

/// Prints a line when a bus error is first seen.  It stays pending until something
/// takes it, so a later one can't be told from it.
struct BusErrors<'a> {
    is_pending: &'a dyn Fn() -> bool,
    seen: bool,
}

impl BusErrors<'_> {
    fn check(&mut self, when: fmt::Arguments<'_>, print: &mut Print<'_>) {
        if !self.seen && (self.is_pending)() {
            self.seen = true;
            print(format_args!("a bus error (serror) is pending {when}"));
        }
    }
}

/// Wait until the connections have settled, and go on for a while if there are none.
fn settle<R: Registers>(
    controllers: &[Option<Controller<R>>],
    wait: &Wait<'_>,
    print: &mut Print<'_>,
) {
    let has_device = || controllers.iter().flatten().any(Controller::has_device);
    wait(SETTLE_NS, &mut || false);
    if has_device() {
        return;
    }
    print(format_args!("nothing is connected yet"));
    match (1..=LATE_STEPS).find(|_| wait(LATE_STEP_MS * 1_000_000, &mut || has_device())) {
        Some(step) => {
            print(format_args!(
                "a device has connected after up to {} ms more",
                step * LATE_STEP_MS
            ));
            wait(DEBOUNCE_NS, &mut || false);
        }
        None => {
            print(format_args!("nothing has connected after {} ms more", LATE_STEPS * LATE_STEP_MS))
        }
    }
}

/// Ready all controllers, wait for what is connected to them, and print each one's
/// ports.  One that fails doesn't stop the other.  `bus_error` says whether a bus
/// error is pending.
///
/// All of them are printed as the firmware left them before anything is written,
/// because readying one changes the pins that the others' ports have their power by.
///
/// Returns whether RP1 may be let at memory.  A controller that failed may still run,
/// with rings of the firmware's in memory that is used for something else now.
///
/// The waits take 7 s at most to ready the controllers, 3.5 s for each, and then
/// 4.22 s for what is connected.  The watchdog is fed between the two, and nowhere
/// else here, so a hang in either still resets the board: 15 s after
/// [`watchdog::init`], or after it was fed here.
fn look<R: Registers>(
    dt: &DeviceTree,
    rp1: &pcie::Rp1<R>,
    wait: &Wait<'_>,
    bus_error: &dyn Fn() -> bool,
    print: &mut Print<'_>,
) -> bool {
    let mut controllers = [const { None }; MAX_CONTROLLERS];
    let mut all_stopped = true;
    let mut errors = BusErrors { is_pending: bus_error, seen: false };
    for (n, (slot, node)) in controllers.iter_mut().zip(find(dt)).enumerate() {
        if n == 0 {
            errors.check(format_args!("before usb is touched"), print);
        }
        let line = &mut |line: fmt::Arguments<'_>| print(format_args!("{n}: {line}"));
        *slot = open(dt, node, rp1, line)
            .inspect_err(|msg| line(format_args!("can't be used: {msg}")))
            .ok();
        all_stopped &= slot.is_some();
        errors.check(format_args!("after reading controller {n}"), print);
    }
    for (n, slot) in controllers.iter_mut().enumerate() {
        let Some(controller) = slot else {
            continue;
        };
        let line = &mut |line: fmt::Arguments<'_>| print(format_args!("{n}: {line}"));
        if let Err(msg) = start(controller, rp1, wait, line) {
            line(format_args!("can't be used: {msg}"));
            *slot = None;
            all_stopped = false;
        }
        errors.check(format_args!("after controller {n}"), print);
    }
    if !all_stopped {
        print(format_args!("a controller may still run, so rp1 is kept from memory"));
    }
    if controllers.iter().all(Option::is_none) {
        return all_stopped;
    }
    watchdog::feed();
    settle(&controllers, wait, print);
    for (n, controller) in controllers.iter().enumerate() {
        if let Some(controller) = controller {
            let line = &mut |line: fmt::Arguments<'_>| print(format_args!("{n}: {line}"));
            controller.print_ports("", line);
            controller.print_phys("after", line);
        }
    }
    errors.check(format_args!("after the ports"), print);
    all_stopped
}

/// Ready RP1's USB controllers and print what they find.  Does nothing on a machine
/// without them.  RP1 must not be a bus master yet, because the firmware leaves the
/// controllers running, and it stays kept from memory if one can't be stopped.
pub fn init(dt: &DeviceTree, rp1: Option<&mut pcie::Rp1>) {
    if let Some(rp1) = rp1 {
        let bus_error = &deviceutil::serror_is_pending;
        let all_stopped =
            look(dt, rp1, &timer::wait_for, bus_error, &mut |line| println!("usb: {line}"));
        if !all_stopped {
            rp1.keep_from_memory();
        }
    }
}

/// How long a controller on PCI may take.  The start needs some microseconds.
const PCI_LIMITS: Limits =
    Limits { start_ns: 1_000_000_000, command_ms: 5_000, address_ms: 5_000, abort_ms: 5_000 };

/// The commands of [`test`], which go round both rings of 256 places many times, in less
/// than 0.1 s on QEMU.
const TEST_COMMANDS: usize = 10_000;

/// The registers of a controller that is started, and the way that its interrupt comes.
struct Interface {
    regs: Mmio,

    /// The GIC interrupt, or 0 before there is one.
    intid: AtomicUsize,

    /// The function's vectors with the one in use, once there are and until the controller
    /// fails.  The function is on for as long as they are kept.
    vectors: IrqLock<Option<(Vectors<'static>, Attached)>>,

    /// The vectors of a function that was cut off.
    stopped: IrqLock<Option<Vectors<'static>>>,
}

impl dma::Registers for Interface {
    fn read32(&self, offset: usize) -> u32 {
        self.regs.read32(offset)
    }

    fn write32(&self, offset: usize, value: u32) {
        self.regs.write32(offset, value)
    }

    fn barrier(&self) {
        dma::Registers::barrier(&self.regs)
    }
}

impl Host for Interface {
    /// Stop the function's DMA and messages, and mask its interrupt.  Its registers go on
    /// answering.
    fn cut_off(&self) -> bool {
        let Some((mut vectors, attached)) = self.vectors.with_leaf(Option::take) else {
            return false;
        };
        println!("usb: a controller failed, and is cut off from memory");
        let stopped = vectors.stop();
        if let Err(err) = stopped {
            println!("usb: it may still use memory: {err}");
        }
        if let Err(err) = vectors.detach(attached) {
            println!("usb: its interrupt is not masked: {err}");
        }
        self.stopped.with_leaf(|place| *place = Some(vectors));
        stopped.is_ok()
    }
}

type Started = port::usb::xhci::driver::Controller<Interface>;

/// The controllers that run.
static STARTED: [Once<Box<Started>>; MAX_CONTROLLERS] = [const { Once::new() }; MAX_CONTROLLERS];

/// Start the controllers on the PCI bus.  Does nothing on a machine that has none.
/// [`ecam::init`] comes first.
///
/// The first that can't be started ends this, and any after it are left alone too: it is
/// turned off again, so the next search would find it, not them.
pub fn init_pci() {
    for place in &STARTED {
        match start_pci(place) {
            Ok(true) => {}
            Ok(false) => break,
            Err(err) => return println!("usb: pci controller left alone: {err}"),
        }
    }
}

/// Start the next controller on the PCI bus, and keep it in `place`.  Returns false if
/// there is none left.  One that can't be started is turned off again.
fn start_pci(place: &'static Once<Box<Started>>) -> Result<bool> {
    let Some(device) = ecam::open(ecam::XHCI)? else {
        return Ok(false);
    };
    let started = place.set(start_function(device)?).map_err(|_| "its place is taken")?;
    started.host().vectors.with_leaf(|vectors| {
        let (vectors, attached) = vectors.as_ref().ok_or("its interrupt was not prepared")?;
        vectors.unmask(attached)
    })?;
    started.interrupt();
    devusb::USB.register(&**started)?;
    let Capabilities { version, slots, ports, .. } = started.capabilities();
    let (major, minor) = (version >> 8, version & 0xff);
    println!("usb: xhci {major:x}.{minor:02x} on pci, {slots} slots, {ports} ports");
    Ok(true)
}

/// Start the controller that `device` is, with its interrupt masked.
///
/// This is not inlined, because a controller is large for the caller's stack frame.  It is
/// made in the heap for the same reason.
#[inline(never)]
fn start_function(mut device: ecam::Device<'static>) -> Result<Box<Started>> {
    let regs = device.map_bar(0)?;
    let len = device.bar_len(0)?;
    let interface = Interface {
        regs,
        intid: AtomicUsize::new(0),
        vectors: IrqLock::new("usb vectors", None),
        stopped: IrqLock::new("usb stopped", None),
    };
    let prepare = |interface: &Interface, len: usize| {
        let (range, physical) = alloc_coherent(len)?;
        device.enable_bus_master()?;
        let mut vectors = device.vectors()?;
        let attached = vectors.attach(0, handle)?;
        interface.intid.store(attached.intid(), Ordering::Relaxed);
        interface.vectors.with_leaf(|place| *place = Some((vectors, attached)));
        // SAFETY: the pages were just allocated and mapped, for this device alone, and are
        // never given back.
        Ok(unsafe { Shared::new(range, physical.start) })
    };
    Started::start(interface, len, PCI_LIMITS, &timer::wait_for, prepare).map(Box::new)
}

/// Take the interrupt `id` for the controller it belongs to.
fn handle(id: usize) {
    let mut started = STARTED.iter().filter_map(Once::get);
    if let Some(controller) =
        started.find(|controller| controller.host().intid.load(Ordering::Relaxed) == id)
    {
        controller.interrupt();
    }
}

/// Give each controller that runs commands that do nothing, and check that each command
/// completes by an interrupt.  A process must call this.
pub fn test() {
    for controller in STARTED.iter().filter_map(Once::get) {
        match controller.test(TEST_COMMANDS) {
            Ok(()) => println!("usb: {TEST_COMMANDS} commands ok, each by an interrupt"),
            Err(err) => println!("usb: self-test failed: {err}: {:?}", controller.counts()),
        }
    }
}

/// Let every device go, now that the programs have ended, and check that nothing was
/// forgotten.  Panics if a file of an endpoint is still open, as nobody is left who could
/// close it.  Memory that a controller may still use is only told of: it has to be kept, and
/// that is no error of the kernel's.
pub fn check_all_let_go() {
    devusb::USB.settle(|remains| {
        assert_eq!(remains.open_files, 0, "usb: endpoints are still open");
        if remains.kept_devices > 0 {
            println!("usb: a controller keeps the memory of {} devices", remains.kept_devices);
        }
    });
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::pcie::tests::{Board, FakeRegisters, Peripheral, WAIT, placed_rp1, wait_on};
    use std::cell::{Cell, RefCell};
    use std::collections::HashMap;
    use std::rc::Rc;

    static PI500_DTB: &[u8] = include_bytes!("../lib/bcm2712-rpi-500.dtb");
    static RPI4_DTB: &[u8] = include_bytes!("../lib/bcm2711-rpi-4-b.dtb");

    const NEVER: u64 = u64::MAX;

    /// The operational registers of the model.
    const COMMAND: u64 = 0x20;
    const STATUS: u64 = 0x24;
    const SLOTS: u64 = 0x58;
    const PORTS: core::ops::Range<u64> = 0x420..0x450;

    /// The bits of PORTSC that a 1 clears or that start something, and the reserved.
    const PORTSC_HARMFUL: u32 = 0x80ff_0012 | 0x3000_0004;

    /// One port: what it shows but its power and connection, since when it has
    /// power, and when it follows the last write to its power.
    #[derive(Clone, Copy)]
    struct Port {
        other: u32,
        on_since: Option<u64>,
        wanted: bool,
        follows_at: u64,
    }

    /// One controller, which checks that each access is one that it can take.
    #[derive(Clone)]
    struct Model {
        core: u32,
        core_read: bool,
        regs: HashMap<u64, u32>,
        ports: [Port; 3],

        /// The ports with a device, and how long one takes to connect.
        connected: [bool; 3],
        connect_ns: u64,

        /// How long these take, and when they are done.
        ready_ns: u64,
        reset_ns: u64,
        power_ns: u64,
        ready_at: Option<u64>,
        reset_done_at: Option<u64>,

        /// Until it halts, only its ports and its command may be written to.
        halted: bool,
        stop_ns: u64,
        halts_at: Option<u64>,
        on_after_reset: bool,
        takes_power_writes: bool,

        /// The ports get no power before slots are enabled.
        needs_slots: bool,
        has_slots: bool,
    }

    impl Model {
        fn new(connected: [bool; 3]) -> Self {
            let regs = HashMap::from([
                (0x00, 0x0120_0020),
                (0x04, 0x0300_0440),
                (0x08, 0x0800_00f1),
                (0x10, 0x0220_fe6d),
                (0x28, 1),
                (0x880, 0x0000_0401),
                (0x890, 0x0200_0402),
                (0x894, 0x2042_5355),
                (0x898, 0x0018_0201),
                (0x8a0, 0x0300_0002),
                (0x8a4, 0x2042_5355),
                (0x8a8, 0x0000_0103),
                (0xc104, 0x0000_1300),
                (0xc110, 0x30c1_2039),
                (0xc11c, 0x0000_0002),
                (0xc200, 0x0000_2540),
                (0xc204, 0x0000_2540),
                (0xc2c0, 0x010e_0002),
            ]);
            let port = Port { other: 0x0e00_00a0, on_since: Some(0), wanted: true, follows_at: 0 };
            Self {
                core: 0x5533_330b,
                core_read: false,
                regs,
                ports: [port; 3],
                connected,
                connect_ns: 500_000_000,
                ready_ns: 1_000_000,
                reset_ns: 1_000_000,
                power_ns: 1_000_000,
                ready_at: None,
                reset_done_at: None,
                halted: true,
                stop_ns: 5_000_000,
                halts_at: None,
                on_after_reset: true,
                takes_power_writes: true,
                needs_slots: false,
                has_slots: false,
            }
        }

        /// As the firmware leaves it: running, with its interrupts on, and a keyboard
        /// on an enabled port.
        fn running() -> Self {
            Self { halted: false, ready_ns: 0, connect_ns: 0, ..Self::new(KEYBOARD) }
        }

        fn is_halted(&self, now: u64) -> bool {
            self.halted || self.halts_at.is_some_and(|at| now >= at)
        }

        fn command(&self, now: u64) -> u32 {
            match (self.reset_done_at, self.halts_at) {
                (Some(_), _) => u32::from(self.is_resetting(now)) << 1,
                (None, Some(_)) => 0x400,
                (None, None) => {
                    if self.halted {
                        0
                    } else {
                        0x40d
                    }
                }
            }
        }

        fn is_ready(&mut self, now: u64) -> bool {
            let ready_ns = self.ready_ns;
            now >= *self.ready_at.get_or_insert(now.saturating_add(ready_ns))
        }

        fn is_resetting(&self, now: u64) -> bool {
            self.reset_done_at.is_some_and(|at| now < at)
        }

        fn port(&mut self, n: usize, now: u64) -> u32 {
            let port = &mut self.ports[n];
            if now >= port.follows_at && port.wanted != port.on_since.is_some() {
                port.on_since = port.wanted.then_some(now);
            }
            let Some(since) = port.on_since else {
                return port.other & !0xffff;
            };
            let on = port.other | 1 << 9;
            if self.connected[n] && !self.halted && self.reset_done_at.is_none() {
                return port.other & !0x1e0 | 1 << 9 | 1 << 10 | 0b11;
            }
            if self.connected[n] && now - since >= self.connect_ns {
                return on | 1 << 17 | 1 << 10 | 0b111 << 5 | 1;
            }
            on
        }

        fn read(&mut self, now: u64, reg: u64) -> u32 {
            if reg == 0xc120 {
                self.core_read = true;
                return self.core;
            }
            self.check_core(reg);
            match reg {
                COMMAND => self.command(now),
                SLOTS => u32::from(self.has_slots) * 64,
                STATUS => u32::from(self.is_halted(now)) | u32::from(!self.is_ready(now)) << 11,
                _ if PORTS.contains(&reg) => self.port((reg - PORTS.start) as usize / 0x10, now),
                _ => *self.regs.get(&reg).unwrap_or_else(|| panic!("a read of usb at {reg:#x}")),
            }
        }

        fn check_core(&self, reg: u64) {
            let known = [0x5533_330a, 0x5533_330b].contains(&self.core);
            assert!(self.core_read && known, "{reg:#x} is used before the core is checked");
        }

        fn write(&mut self, now: u64, reg: u64, value: u32) {
            self.check_core(reg);
            if reg < 0xc100 {
                assert!(self.is_ready(now), "a write to {reg:#x} before it is ready");
                assert!(!self.is_resetting(now), "a write to {reg:#x} in a reset");
            }
            match reg {
                COMMAND => {
                    assert_eq!(value & 1, 0, "the controller is set running");
                    if !self.is_halted(now) {
                        assert_eq!(value, 0x400, "a stop that keeps the rest");
                        self.halts_at = Some(now.saturating_add(self.stop_ns));
                        return;
                    }
                    assert_eq!(value & !0x400, 0b10);
                    self.reset_done_at = Some(now.saturating_add(self.reset_ns));
                    self.ready_at = None;
                    for port in &mut self.ports {
                        port.on_since = self.on_after_reset.then_some(now);
                        port.wanted = self.on_after_reset;
                    }
                }
                _ if PORTS.contains(&reg) => {
                    assert_eq!(value & PORTSC_HARMFUL, 0, "a write of {value:#x} to a port");
                    assert_eq!(value & 0x0e00_c000, 0x0e00_0000, "a port loses its settings");
                    let port = &mut self.ports[(reg - PORTS.start) as usize / 0x10];
                    if self.takes_power_writes && (self.has_slots || !self.needs_slots) {
                        port.wanted = value & 1 << 9 != 0;
                        port.follows_at = now.saturating_add(self.power_ns);
                    }
                }
                SLOTS => {
                    assert_eq!(value, 64);
                    self.has_slots = true;
                }
                0xc100..0xc700 => {
                    assert!(self.is_halted(now), "{reg:#x} changes while the controller runs");
                    self.regs.insert(reg, value).expect("no such register of the core's");
                }
                _ => panic!("a write to usb at {reg:#x}"),
            }
        }
    }

    /// Both controllers.
    struct Usb([Model; 2]);

    impl Peripheral for Usb {
        fn read(&mut self, now: u64, offset: u64) -> u32 {
            self.0[(offset >> 20) as usize - 2].read(now, offset & 0xf_ffff)
        }

        fn write(&mut self, now: u64, offset: u64, value: u32) {
            self.0[(offset >> 20) as usize - 2].write(now, offset & 0xf_ffff, value)
        }
    }

    const NOTHING: [bool; 3] = [false; 3];
    const KEYBOARD: [bool; 3] = [true, false, false];

    /// The lines printed, and the writes with the waits among them.
    type Outcome = (Vec<String>, Vec<(usize, u32)>);

    fn board_with(models: [Model; 2]) -> (pcie::Rp1<FakeRegisters>, Rc<RefCell<Board>>) {
        let (rp1, board) = placed_rp1(Board::new());
        let pins = [(0xd_8044, 0x9f), (0xd_804c, 0x9f), (0xf_8024, 0x9a), (0xf_8028, 0x96)];
        board.borrow_mut().rp1_regs.extend(pins);
        board.borrow_mut().usb = Some(Box::new(Usb(models)));
        (rp1, board)
    }

    fn look_at(dtb: &[u8], models: [Model; 2]) -> Outcome {
        let (rp1, board) = board_with(models);
        let mut lines = vec![];
        let dt = DeviceTree::new(dtb).unwrap();
        let command = board.borrow().config[&0x04];
        let stopped =
            look(&dt, &rp1, &wait_on(&board), &|| false, &mut |line| lines.push(line.to_string()));
        let failed = lines.iter().any(|line: &String| line.contains("can't be used"));
        assert_eq!(stopped, !failed);
        let board = board.borrow();
        board.check_all_arrived();
        assert_eq!(board.config[&0x04], command, "rp1's bus mastering changed");
        (lines, board.writes.clone())
    }

    /// Ready one controller, without the tree, which Miri reads too slowly.
    fn ready(model: Model) -> (Result<()>, Vec<String>, Vec<(usize, u32)>) {
        ready_on(&board_with([model.clone(), model.clone()]), Usb([model.clone(), model]))
    }

    fn ready_on(
        (rp1, board): &(pcie::Rp1<FakeRegisters>, Rc<RefCell<Board>>),
        usb: impl Peripheral + 'static,
    ) -> (Result<()>, Vec<String>, Vec<(usize, u32)>) {
        board.borrow_mut().usb = Some(Box::new(usb));
        board.borrow_mut().writes.clear();
        let mut lines = vec![];
        let mut print = |line: fmt::Arguments<'_>| lines.push(line.to_string());
        let range = port::mem::PhysRange::with_len(0x1f_0020_0000, 0x10_0000);
        let wait = wait_on(board);
        let result = Controller::new(
            rp1.map_device(range).ok().unwrap(),
            range.size(),
            stock_settings(),
            &mut print,
        )
        .and_then(|mut controller| {
            controller.print_left(&mut print);
            controller.ready(&wait, &mut print)?;
            let controllers = [Some(controller)];
            settle(&controllers, &wait, &mut print);
            controllers.iter().flatten().for_each(|one| one.print_ports("", &mut print));
            Ok(())
        });
        let writes = board.borrow().writes.clone();
        (result, lines, writes)
    }

    /// What the stock tree must say of each controller.
    fn stock_settings() -> Settings {
        Settings { bus_requests: Some(0x700), guctl1: 0x000a_8000, pipectl: 0x1000_0000 }
    }

    /// The pads' pulls stay as they are in [`board_with`].
    const PIN_WRITES: [(usize, u32); 4] = [
        (0x1f_000f_8024, 0x5a),
        (0x1f_000d_8044, 0x82),
        (0x1f_000f_8028, 0x56),
        (0x1f_000d_804c, 0x82),
    ];

    /// The writes and waits that ready the controller at `base`.
    fn ready_writes(base: usize) -> Vec<(usize, u32)> {
        vec![
            (base + 0xc200, 0x0000_2500),
            (base + 0xc204, 0x0000_2500),
            (base + 0xc2c0, 0x110c_0002),
            (base + 0xc110, 0x30c1_2000),
            (base + 0xc104, 0x0000_1700),
            (base + 0xc11c, 0x000a_8002),
            (base + 0xc110, 0x30c1_1000),
            (WAIT, 1_000_000),
            (base + 0x420, 0x0e00_0000),
            (base + 0x430, 0x0e00_0000),
            (base + 0x440, 0x0e00_0000),
            (WAIT, 100_000),
            (base + 0x20, 0b10),
            (WAIT, 1_000_000),
            (WAIT, 1_000_000),
            (WAIT, 100_000),
        ]
    }

    const SETTLE: (usize, u32) = (WAIT, 1_120_000);

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_stock_tree_gives_two_controllers_and_their_settings() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        let nodes: Vec<_> = find(&dt).collect();
        let starts = [0, 1].map(|n| dt.node_reg(nodes[n], 0).unwrap().start.addr());
        assert_eq!((nodes.len(), starts), (2, [0x1f_0020_0000, 0x1f_0030_0000]));
        for node in nodes {
            assert_eq!(Settings::new(&dt, node), Ok(stock_settings()));
        }
    }

    /// A property that is missing or changed, by its bytes in the tree.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn settings_that_make_no_sense_are_an_error() {
        let changed = |from: &[u8], to: &[u8]| {
            let mut dtb = PI500_DTB.to_vec();
            let at = dtb.windows(from.len()).position(|bytes| bytes == from).unwrap();
            dtb[at..at + to.len()].copy_from_slice(to);
            let dt = DeviceTree::new(&dtb).unwrap();
            let node = find(&dt).next().unwrap();
            Settings::new(&dt, node)
        };
        assert!(changed(b"dr_mode\0", b"xx_mode\0").is_err());
        let without_limit = Settings { bus_requests: None, ..stock_settings() };
        assert_eq!(changed(b"snps,axi-pipe-limit\0", b"x"), Ok(without_limit));
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn the_pipe_limit_has_a_range() {
        let limit = |dtb: &[u8]| {
            let dt = DeviceTree::new(dtb).unwrap();
            let node = find(&dt).next().unwrap();
            let prop = dt.property(&node, "snps,axi-pipe-limit").unwrap();
            let at = dt.property_value_bytes(&prop).unwrap().as_ptr().addr() - dtb.as_ptr().addr();
            (at, Settings::new(&dt, node).ok().and_then(|settings| settings.bus_requests))
        };
        let mut dtb = PI500_DTB.to_vec();
        let (at, _) = limit(&dtb);
        for (byte, field) in [(0, None), (1, Some(0)), (16, Some(0xf00)), (17, None), (255, None)] {
            dtb[at] = byte;
            assert_eq!(limit(&dtb), (at, field), "{byte}");
        }
    }

    /// The GIC's node is outside RP1, and has no status that would disable it.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_controller_outside_rp1_is_not_ours() {
        let mut dtb = PI500_DTB.to_vec();
        let at = dtb.windows(12).position(|bytes| bytes == b"arm,gic-400\0").unwrap();
        dtb[at..at + 12].copy_from_slice(b"snps,dwc3\0\0\0");
        let dt = DeviceTree::new(&dtb).unwrap();
        let enabled = dt.find_compatible(COMPATIBLE).filter(|node| dt.node_is_enabled(node));
        assert_eq!((enabled.count(), find(&dt).count()), (3, 2));
    }

    /// The model checks each access, so this also shows that nothing is touched
    /// before the core is checked, that the controller never runs, and that no write
    /// to a port has a 1 in a bit that a 1 clears.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn both_controllers_are_readied_by_these_writes_and_give_these_lines() {
        let (lines, writes) = look_at(PI500_DTB, [Model::new(NOTHING), Model::new(KEYBOARD)]);
        let mut expected = vec![];
        for base in [0x1f_0020_0000, 0x1f_0030_0000] {
            expected.extend(PIN_WRITES);
            expected.extend(ready_writes(base));
        }
        expected.push(SETTLE);
        assert_eq!(writes, expected);

        let left = |n, address| {
            [
                format!("{n}: controller at {address}"),
                format!("{n}: core 0x5533330b"),
                format!(
                    "{n}: firmware left: usbcmd 0x00000000, usbsts 0x00000801, config 0x00000000"
                ),
                format!("{n}: firmware left: port 1: portsc 0x0e0002a0, not connected"),
                format!("{n}: firmware left: port 2: portsc 0x0e0002a0, not connected"),
                format!("{n}: phys before: usb2 0x00002540 0x00002540, superspeed 0x010e0002"),
            ]
            .to_vec()
        };
        let start = |n, [pad42, pad43, control]: [&str; 3]| {
            [
                format!("{n}: gpio 42 was: pad {pad42}, control {control}"),
                format!("{n}: gpio 43 was: pad {pad43}, control {control}"),
                format!("{n}: resetting"),
                format!("{n}: xhci 0x0120, 64 slots, 4 interrupters, 3 ports"),
                format!("{n}: contexts of 64 bytes, pages of 4096, 1 scratchpad buffers"),
                format!("{n}: port power can be switched"),
                format!("{n}: ports 1 to 2: usb 2, version 2.00"),
                format!("{n}: ports 3 to 3: superspeed, version 3.00"),
            ]
            .to_vec()
        };
        let mut expected = [
            left(0, "0x1f00200000"),
            left(1, "0x1f00300000"),
            start(0, ["0x0000009a", "0x00000096", "0x0000009f"]),
            start(1, ["0x0000005a", "0x00000056", "0x00000082"]),
        ]
        .concat();
        expected.extend(
            [
                "0: port 1: portsc 0x0e0002a0, not connected",
                "0: port 2: portsc 0x0e0002a0, not connected",
                "0: phys after: usb2 0x00002500 0x00002500, superspeed 0x110c0002",
                "1: port 1: portsc 0x0e0206e1, connected, speed 1 (full) before a port reset",
                "1: port 2: portsc 0x0e0002a0, not connected",
                "1: phys after: usb2 0x00002500 0x00002500, superspeed 0x110c0002",
            ]
            .map(String::from),
        );
        assert_eq!(lines, expected);
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_machine_without_the_controllers_prints_nothing() {
        let mut dtb = PI500_DTB.to_vec();
        let mut at = 0;
        let mut find = |dtb: &[u8], bytes: &[u8]| {
            let further = dtb[at..].windows(bytes.len()).position(|window| window == bytes)?;
            at += further;
            Some(at)
        };
        while find(&dtb, b"snps,dwc3\0").is_some() {
            let status = find(&dtb, b"okay\0").unwrap();
            dtb[status..status + 4].copy_from_slice(b"fail");
        }
        for dtb in [RPI4_DTB, &dtb] {
            let outcome = look_at(dtb, [Model::new(KEYBOARD), Model::new(KEYBOARD)]);
            assert_eq!(outcome, (vec![], vec![]));
        }
    }

    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn one_controller_that_fails_does_not_stop_the_other() {
        let broken = Model { core: 0x5533_300a, ..Model::new(KEYBOARD) };
        let (lines, writes) = look_at(PI500_DTB, [broken.clone(), Model::new(KEYBOARD)]);
        assert_eq!(lines[2], "0: can't be used: the core is not a known one");
        assert!(lines.iter().any(|line| line.starts_with("1: port 1: ")));
        assert_eq!(writes[..4], PIN_WRITES);
        assert_eq!(writes[4..], [ready_writes(0x1f_0030_0000), vec![SETTLE]].concat());

        let (lines, writes) = look_at(PI500_DTB, [broken.clone(), broken]);
        assert_eq!((lines.len(), writes), (7, vec![]));
    }

    #[test]
    fn an_unknown_core_is_left_alone() {
        for core in [0, !0, 0x5533_330c, 0x3331_330b] {
            let (result, _, writes) = ready(Model { core, ..Model::new(KEYBOARD) });
            assert_eq!(result, Err("the core is not a known one"));
            assert_eq!(writes, []);
        }
    }

    /// A step that never ends gives its own error, and nothing is written after it.
    #[test]
    fn each_wait_ends_and_names_its_step() {
        let all = ready_writes(0x1f_0020_0000);
        for (change, error, writes) in [
            (
                (|model| model.ready_ns = NEVER) as fn(&mut Model),
                "the controller doesn't get ready",
                8,
            ),
            (|model| model.reset_ns = NEVER, "the controller's reset doesn't finish", 14),
        ] {
            let mut model = Model::new(KEYBOARD);
            change(&mut model);
            let (result, _, written) = ready(model);
            assert_eq!(result, Err(error));
            assert_eq!(written, all[..writes], "{error}");
        }
    }

    /// The reset is worth trying, and the ports worth printing, in any case.
    #[test]
    fn ports_that_do_not_follow_get_a_line_and_no_error() {
        let ignores = Model { takes_power_writes: false, ..Model::new(KEYBOARD) };
        let (result, lines, _) = ready(ignores.clone());
        assert_eq!(result, Ok(()));
        assert!(lines.contains(&"the ports keep their power before the reset".into()));
        assert!(lines.iter().any(|line| line.contains("connected, speed 1 (full)")));

        let (result, lines, writes) = ready(Model { on_after_reset: false, ..ignores });
        assert_eq!(result, Ok(()));
        assert!(lines.contains(&"a usb 2 port has no power: enabling 64 slots".into()));
        assert!(lines.contains(&"the usb 2 ports don't all get power".into()));
        assert!(lines.contains(&"nothing has connected after 3000 ms more".into()));
        assert!(lines.contains(&"port 1: portsc 0x0e000000, not connected, no power".into()));
        assert_eq!(writes[writes.len() - 31], SETTLE);
        assert_eq!(writes[writes.len() - 30..], [(WAIT, 100_000); 30]);
    }

    /// Only those of USB 2 are.
    #[test]
    fn ports_that_the_reset_leaves_off_are_turned_on() {
        let model = Model { on_after_reset: false, ..Model::new(KEYBOARD) };
        let (result, lines, writes) = ready(model);
        assert_eq!(result, Ok(()));
        let on = [(0x1f_0020_0420, 0x0e00_0200), (0x1f_0020_0430, 0x0e00_0200)];
        assert_eq!(writes[15..], [on[0], on[1], (WAIT, 100_000), SETTLE]);
        assert!(lines.iter().any(|line| line.contains("connected, speed 1 (full)")));
    }

    #[test]
    fn a_device_may_take_a_second_to_connect() {
        for (connect_ns, late) in [(0, false), (1_000_000_000, false), (1_250_000_000, true)] {
            let (_, lines, writes) = ready(Model { connect_ns, ..Model::new(KEYBOARD) });
            assert!(lines.iter().any(|line| line.contains(", connected")));
            assert_eq!(lines.contains(&"nothing is connected yet".into()), late);
            assert_eq!(writes.last() == Some(&SETTLE), !late);
        }
    }

    #[test]
    fn a_late_device_is_waited_for_and_then_given_up() {
        let late = |ms: u64| Model { connect_ns: ms * 1_000_000, ..Model::new(KEYBOARD) };
        let (_, lines, writes) = ready(late(2_000));
        assert!(lines.contains(&"a device has connected after up to 900 ms more".into()));
        assert!(lines.iter().any(|line| line.contains(", connected")));
        let settled = writes.iter().position(|write| *write == SETTLE).unwrap();
        assert_eq!(writes[settled + 1..], [(WAIT, 100_000); 10]);

        let (_, lines, writes) = ready(late(4_500));
        assert!(lines.contains(&"nothing has connected after 3000 ms more".into()));
        assert!(!lines.iter().any(|line| line.contains(", connected")));
        assert_eq!(writes[settled + 1..], [(WAIT, 100_000); 30]);
    }

    /// The write that enables slots comes after an attempt without it, and the
    /// ports' power after both.
    #[test]
    fn ports_that_wait_for_slots_get_them() {
        let model = Model { needs_slots: true, on_after_reset: false, ..Model::new(KEYBOARD) };
        let (result, lines, writes) = ready(model);
        assert_eq!(result, Ok(()));
        let on = [(0x1f_0020_0420, 0x0e00_0200), (0x1f_0020_0430, 0x0e00_0200)];
        let wait = (WAIT, 100_000);
        let slots = (0x1f_0020_0058, 64);
        assert_eq!(writes[15..], [on[0], on[1], wait, slots, on[0], on[1], wait, SETTLE]);
        assert!(lines.contains(&"a usb 2 port has no power: enabling 64 slots".into()));
        assert!(!lines.contains(&"the usb 2 ports don't all get power".into()));
        assert!(lines.iter().any(|line| line.contains(", connected")));
    }

    #[test]
    fn overcurrent_and_a_protocols_own_speeds_are_printed() {
        let mut model = Model::new(KEYBOARD);
        model.regs.insert(0x898, 0x1018_0201);
        model.regs.insert(0x10, 0x0220_fe65);
        for port in &mut model.ports {
            port.other |= 1 << 3;
        }
        let (_, lines, _) = ready(model);
        for line in [
            "port power can't be switched",
            "port 1: portsc 0x0e0206e9, connected, overcurrent, speed 1 (own) before a port reset",
            "port 2: portsc 0x0e0002a8, not connected, overcurrent",
        ] {
            assert!(lines.contains(&line.into()), "{line}: {lines:?}");
        }
    }

    /// Otherwise one that died would end the look for a device on the other.
    #[test]
    fn a_port_that_does_not_answer_has_no_device() {
        assert!(is_connected(0x0002_06e1));
        assert!(!is_connected(0x0000_02a0));
        assert!(!is_connected(NO_ANSWER));
    }

    /// The writes that stop a running controller, which come before those that ready
    /// it: its ports, while it runs, and then the command.
    fn stop_writes() -> Vec<(usize, u32)> {
        let base = 0x1f_0020_0000;
        vec![
            (base + 0x420, 0x0e00_0000),
            (base + 0x430, 0x0e00_0000),
            (base + 0x440, 0x0e00_0000),
            (WAIT, 100_000),
            (base + 0x20, 0x400),
            (WAIT, 100_000),
        ]
    }

    /// Its ports are off by the time that a halted one's would be turned off.  The
    /// firmware has reset the port, so the speed there is sure.
    #[test]
    fn a_running_controller_is_stopped_before_its_core_changes() {
        let (result, lines, writes) = ready(Model::running());
        assert_eq!(result, Ok(()));
        let mut expected = stop_writes();
        expected.extend(ready_writes(0x1f_0020_0000));
        expected.retain(|(at, _)| !(0x1f_0020_0420..0x1f_0020_0450).contains(at));
        expected.splice(0..0, stop_writes()[..3].iter().copied());
        let reset = expected.iter_mut().find(|(_, value)| *value == 0b10).unwrap();
        reset.1 = 0x402;
        expected.push(SETTLE);
        assert_eq!(writes, expected);
        assert_eq!(
            lines[1..5],
            [
                "firmware left: usbcmd 0x0000040d, usbsts 0x00000000, config 0x00000000",
                "firmware left: port 1: portsc 0x0e000603, connected, speed 1 (full), enabled",
                "firmware left: port 2: portsc 0x0e0002a0, not connected",
                "phys before: usb2 0x00002540 0x00002540, superspeed 0x010e0002",
            ]
        );
        assert_eq!(lines[5..7], ["it was running, and was stopped", "resetting"]);
        assert!(
            lines.iter().any(|line| line.starts_with("port 1: ") && line.contains("connected"))
        );
    }

    #[test]
    fn a_halted_controller_is_not_stopped() {
        let (_, lines, writes) = ready(Model::new(KEYBOARD));
        assert_eq!(writes[..16], ready_writes(0x1f_0020_0000));
        assert!(!lines.iter().any(|line| line.contains("running")));
    }

    /// It isn't reset, nor is its core changed.
    #[test]
    fn a_controller_that_does_not_halt_is_given_up() {
        let (result, lines, writes) = ready(Model { stop_ns: NEVER, ..Model::running() });
        assert_eq!(result, Err("the controller was running and doesn't halt"));
        assert_eq!(writes, stop_writes());
        assert_eq!(lines.last().unwrap(), "usbcmd 0x00000400, usbsts 0x00000000");
    }

    /// The other controller is still looked at, but RP1 may not write to memory.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn rp1_is_kept_from_memory_if_a_controller_does_not_halt() {
        let stuck = Model { stop_ns: NEVER, ..Model::running() };
        let (lines, _) = look_at(PI500_DTB, [stuck, Model::running()]);
        let kept = "a controller may still run, so rp1 is kept from memory";
        assert!(lines.contains(&kept.into()));
        assert!(lines.iter().any(|line| line.starts_with("1: port 1: ")));
        assert!(!lines.iter().any(|line| line.starts_with("0: port ")));
        let at = |part: &str| lines.iter().rposition(|line| line.contains(part)).unwrap();
        let first_change = lines.iter().position(|line| line.contains("gpio")).unwrap();
        assert!(lines[at("firmware left: port 1")].starts_with("1: "));
        assert!(at("firmware left") < first_change);
        let (lines, _) = look_at(PI500_DTB, [Model::running(), Model::running()]);
        assert!(!lines.contains(&kept.into()));
    }

    /// Answers all ones, and takes no write, after `left` accesses.
    struct Dying {
        usb: Usb,
        left: usize,
        died: Rc<Cell<bool>>,
    }

    impl Dying {
        fn lives(&mut self) -> bool {
            self.died.set(self.left == 0);
            self.left = self.left.saturating_sub(1);
            !self.died.get()
        }
    }

    impl Peripheral for Dying {
        fn read(&mut self, now: u64, offset: u64) -> u32 {
            if self.lives() { self.usb.read(now, offset) } else { NO_ANSWER }
        }

        fn write(&mut self, now: u64, offset: u64, value: u32) {
            if self.lives() {
                self.usb.write(now, offset, value);
            }
        }
    }

    /// Wherever it dies, the look ends in time, and says so by an error or by a line
    /// for each port.
    #[test]
    #[cfg_attr(miri, ignore = "so many runs take too long")]
    fn a_controller_that_dies_part_way_is_noticed() {
        let board = board_with([Model::new(NOTHING), Model::new(NOTHING)]);
        let mut ports_silent = 0;
        for left in 0.. {
            assert!(left < 2000, "the look never ends before the controller dies");
            let died = Rc::new(Cell::new(false));
            let usb = Usb([Model::new(KEYBOARD), Model::new(KEYBOARD)]);
            let (result, lines, writes) = ready_on(&board, Dying { usb, left, died: died.clone() });
            let waits = writes.iter().filter(|(at, _)| *at == WAIT).map(|(_, us)| *us);
            assert!(waits.sum::<u32>() <= 3_300_000 + 4_220_000, "{left}");
            if !died.get() {
                break;
            }
            let has = |start: &str| lines.iter().any(|line| line.starts_with(start));
            assert!(result.is_err() || has("port 1: ") && has("port 2: "), "{left}: {lines:?}");
            assert!(result.is_ok() || !has("port 1: "));
            ports_silent += usize::from(
                lines
                    .iter()
                    .any(|line| line.starts_with("port") && line.contains("doesn't answer")),
            );
        }
        assert!(ports_silent >= 5, "{ports_silent}");
    }

    /// An error that was there before is not blamed on a controller, and none is
    /// reported twice.
    #[test]
    #[cfg_attr(miri, ignore = "reading a whole device tree takes too long")]
    fn a_bus_error_is_placed() {
        let dt = DeviceTree::new(PI500_DTB).unwrap();
        for (first, when) in [
            (0, Some("before usb is touched")),
            (1, Some("after reading controller 0")),
            (2, Some("after reading controller 1")),
            (3, Some("after controller 0")),
            (4, Some("after controller 1")),
            (5, Some("after the ports")),
            (6, None),
        ] {
            let (rp1, board) = board_with([Model::new(KEYBOARD), Model::new(NOTHING)]);
            let checks = Cell::new(0);
            let bus_error = || checks.replace(checks.get() + 1) >= first;
            let mut lines = vec![];
            let print = &mut |line: fmt::Arguments<'_>| lines.push(line.to_string());
            look(&dt, &rp1, &wait_on(&board), &bus_error, print);
            let errors: Vec<_> = lines.iter().filter(|line| line.contains("serror")).collect();
            let expected = when.map(|when| format!("a bus error (serror) is pending {when}"));
            assert_eq!(errors, expected.iter().collect::<Vec<_>>());
        }
    }

    /// Without any protocol there is no port to touch.
    #[test]
    fn a_controller_without_usb_2_ports_is_an_error() {
        let mut model = Model::new(KEYBOARD);
        model.regs.insert(0x10, 0x0000_fe6d);
        let (result, _, writes) = ready(model);
        assert_eq!(result, Err("the controller names no usb 2 ports"));
        assert!(!writes.iter().any(|(reg, _)| (0x1f_0020_0420..0x1f_0020_0450).contains(reg)));
    }

    /// The name of the first capability repeats at every word after it.
    #[test]
    fn a_capability_list_without_an_end_is_given_up() {
        let mut model = Model::new(KEYBOARD);
        for reg in (0x880..0x1000).step_by(4) {
            model.regs.insert(reg, 0x0101);
        }
        assert_eq!(ready(model).0, Err("the controller names no usb 2 ports"));
    }

    #[test]
    fn too_few_registers_are_refused_before_any_is_read() {
        let (rp1, _) = board_with([Model::new(NOTHING), Model::new(NOTHING)]);
        let range = port::mem::PhysRange::with_len(0x1f_0020_0000, 0xc000);
        let mut print = |line: fmt::Arguments<'_>| panic!("{line}");
        let regs = rp1.map_device(range).ok().unwrap();
        assert!(Controller::new(regs, range.size(), stock_settings(), &mut print).is_err());
    }
}
