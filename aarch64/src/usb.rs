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
//! Each that passes [`test`] is served to programs by [`devusb`].  That comes before the
//! first program runs, so none can use a controller in the middle of the test.
//!
//! # RP1
//!
//! RP1's are in a Synopsys `dwc3` core.  [`init`] stops what the firmware left running,
//! readies them, and prints what they are and what is connected to their USB 2 ports.  Until
//! then RP1 can't access memory.  [`start_in_rp1`] starts them with the same driver, once
//! RP1's interrupts work.
//!
//! ## Addresses
//!
//! RP1 has no IOMMU, so a controller with a wrong address reads or writes anywhere in
//! memory.  It is given these, and each lies in the one block that [`rp1::allocate`] gave
//! for it, contiguous and at the address that RP1 has for it:
//!
//! - DCBAAP, the table of contexts, is the block's start.  The table has at most 256 entries
//!   and the driver keeps half a page for them.  When it starts, all are 0 but the first.
//! - The first is the table of scratchpads, which is the first page of the controller's
//!   after all else that is named here, and the scratchpads are the pages after that one.
//!   Their number and the page's size are the controller's word, and the length of the block
//!   is worked out from the same two numbers.
//! - ERSTBA, the table of the event ring's segments, is the second half of the first page.
//!   Its one entry has the ring's address and its 256 places, which are a page.
//! - ERDP, the position in the event ring, is an index below 256 from the ring's start.
//! - CRCR, the command ring, is a page as well.  Its last place is a link to its first, so
//!   the controller never leaves it.  After an abort CRCR is a place in the same page.
//!
//! These follow while it runs, and all of them are places in the same block:
//!
//! - The other entries of the table of contexts.  Each is the start of the pages that the
//!   driver keeps for one device, which begin with the device's 32 contexts, 64 bytes each.
//! - What a command names: the input context, which is a page, and for an endpoint that goes
//!   on elsewhere its ring, or a place that is never given to the controller.
//! - The ring of each endpoint, in the input context, and the link at the ring's end.
//! - The buffers of transfers, which are in the pages of the device, or of the open endpoint.
//!   A buffer of a process is never given to a controller.
//!
//! The driver has one way to make an address, [`Shared`], which adds the offset in the block
//! to the address that RP1 has for the block.  What the controller says is compared with such
//! an address, and never used as one.
//!
//! [`check_addresses`] doesn't take the driver's word for the first of them.  When the driver
//! sets the controller running, it reads all of the first list back, from the registers and
//! from the block, and the controller isn't started if one is outside.  Those of the second
//! list aren't read back.  A command would have to be looked for in its ring, and the
//! controller need not keep up what an endpoint's context says of its ring until the endpoint
//! stops (4.6.9).  They are checked in the driver's tests, where the model of a controller has other addresses than
//! the CPU and fails at any that is outside.
//!
//! Until it runs, a controller uses none of these addresses but one: it reads the table of
//! segments when the low half of ERSTBA is written.  So that read comes before the check, with
//! an address that nothing has looked at.  It is a read, so a wrong address there spoils no
//! memory, and what it brings isn't used if the check finds the address wrong.
//!
//! ## A controller that fails
//!
//! Bus mastering can't be turned off for one controller, so it is stopped in the two steps
//! that [`rp1`] describes.  `cut_off` is the first: it doesn't wait, and answers that the
//! controller may still use memory.  [`finish_resets`] is the second, in a process: the test
//! at boot calls it, and from then on a process of its own that `cut_off` wakes.  Once the
//! reset is certain it tells the driver, which lets go the devices that it still had.  Their
//! memory is part of the block, and the block of a controller that ran is never freed.  So a
//! program that still has a device open, or was reading from one, gets an error, and nothing
//! is taken away under it.  If the reset isn't certain, the memory is given up, and then RP1
//! gives none to any device any more.  That is why it never happens before both controllers
//! have had their turn to start, with their memory and their interrupts.  Nothing here
//! panics, and one that fails doesn't stop the other.
//!
//! ## The end of the kernel
//!
//! A controller that runs goes on when the kernel doesn't, and writes to its event ring and its
//! scratchpads, where the next kernel or the firmware may have something else.  Whether a reset
//! of the board resets RP1 isn't known.  So [`stop`] tells all in RP1 to stop, waits until
//! they have halted, and prints whether they have.  A halted controller uses no memory.  It
//! is called before a reset by the keys, after a panic, and when `init` has ended.
//!
//! One halts within 16 ms if nothing is under way: no transfer at any endpoint, and no command
//! (5.4.1.1).  An open endpoint of a keyboard always has transfers queued.  So when `init` has
//! ended, every device is let go first, by [`check_all_let_go`] or [`let_all_go`], which stops
//! its endpoints.  Those are commands, and take a process, locks and interrupts, which a kernel
//! that hangs or has panicked may not have.  There the controllers are told to stop as they are.
//! What is under way then is one transaction on the bus, most often, so they are likely to halt
//! in time all the same, but nothing promises it.
//!
//! Before the reset and after a panic, one that doesn't halt has RP1's bus mastering taken away
//! from it.  When `init` has ended that isn't done: the console's interrupt needs it too,
//! and the reset keys would no longer work.  Nothing hurries there, so the wait is longer.  One
//! that doesn't halt even so goes on with the memory that it has, which nobody else gets while
//! this kernel is up, and the reset by the keys sees to it.
//!
//! Nothing stops them when the watchdog resets the board, or when the kernel faults once more
//! after a panic, which ends in the same reset.  Then they run until something else resets
//! them.  The reset may do so, if it reaches RP1.  If it doesn't, the firmware may, if it
//! uses USB itself, and at the latest [`init`] does, before RP1 can reach memory by this kernel's
//! doing.  But nothing protects the memory until then.  A line of [`start_in_rp1`] tells of
//! it afterwards if it can: that the firmware left a controller with an address in memory
//! which this kernel has given to one, which is where an earlier r9 had it too.  It is no proof
//! of the opposite if the line isn't there, as another build uses other memory.
//!
//! Those on PCI are not stopped, as a reset of QEMU's machine resets them.
//!
//! ## Time
//!
//! The watchdog resets the board 15 s after it was fed, until the scheduler runs.  It is fed
//! where a step has ended that has a limit, whatever came of it:
//!
//! - [`init`] takes 7 s at most, and is fed after that.
//! - The wait for what is connected takes 4.22 s, and RP1's self-tests less than 1 s.
//! - Then it is fed before each start, and after the last.  A start takes 0.1 s for the ports'
//!   power and five times [`Limits::start_ns`], which is 5.1 s.
//!
//! What comes in processes is not part of this, as they sleep while they wait.
//!
//! ## Locks
//!
//! `memory` in [`Behind`] is a leaf, and only processes and the boot take it.  Everything
//! else there is atomic, so `cut_off` takes no lock but that of [`rp1::INTERRUPTS`], and
//! [`stop`] takes none at all: the reset keys have to work in a kernel that hangs.
//!
//! Synopsys publishes no manual.  The core's own registers, and the order in which
//! they are set, are described in `spike/hardware/rp1-usb.md`.  xHCI's are in
//! [`port::usb::xhci`], and the sections named here are those of its specification.

use alloc::boxed::Box;
use core::sync::atomic::{AtomicU8, AtomicU32, AtomicUsize, Ordering};
use core::{array, fmt};

use port::Result;
use port::devusb;
use port::dma::{self, Shared};
use port::fdt::{DeviceTree, Node};
use port::mcslock::IrqLock;
use port::mem::{PhysAddr, VirtRange};
use port::once::Once;
#[cfg(not(test))]
use port::println;
use port::sleep::{Rendez, sleep_ms_uninterrupted};
use port::usb::xhci::driver::{self, Host, Limits};
use port::usb::xhci::{
    CONFIG, CONFIG_SLOTS, CRCR, Capabilities, DCBAAP, ERDP, ERSTBA, ERSTSZ, ERSTSZ_SIZE, PAGESIZE,
    PORTSC_CONNECTED, PORTSC_ENABLED, PORTSC_OVERCURRENT, PORTSC_POWER, Protocol, RTSOFF,
    RTSOFF_RESERVED, USBCMD, USBCMD_INTERRUPTS, USBCMD_RESET, USBCMD_RUN, USBSTS, USBSTS_HALTED,
    USBSTS_NOT_READY, default_speed_name, page_size, port_speed_id, portsc, portsc_with_power,
};

use crate::deviceutil::{self, Registers, alloc_coherent, complete_accesses};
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
pub struct Controller<R = Mmio> {
    regs: R,

    /// The size of the registers in bytes.
    len: usize,
    capabilities: Capabilities,

    settings: Settings,

    /// The protocols that it named when they were last read.
    protocols: [Option<Protocol>; MAX_PROTOCOLS],

    /// DCBAAP as the firmware left it.
    left_contexts: u64,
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
        Ok(Self {
            regs,
            len,
            capabilities,
            settings,
            protocols: [None; MAX_PROTOCOLS],
            left_contexts: 0,
        })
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

    fn read64(&self, reg: usize) -> u64 {
        u64::from(self.regs.read32(reg + 4)) << 32 | u64::from(self.regs.read32(reg))
    }

    /// Print how the firmware left the controller.  DCBAAP shows by which addresses it had
    /// the controller reach memory.
    fn print_left(&mut self, print: &mut Print<'_>) {
        self.read_protocols();
        let [command, status, config] =
            [USBCMD, USBSTS, CONFIG].map(|reg| self.regs.read32(self.at(reg)));
        print(format_args!(
            "firmware left: usbcmd {command:#010x}, usbsts {status:#010x}, config {config:#010x}"
        ));
        self.left_contexts = self.read64(self.at(DCBAAP));
        print(format_args!("firmware left: dcbaap {:#x}", self.left_contexts));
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
/// Keeps RP1 from memory if one fails.  A controller that failed may still run,
/// with rings of the firmware's in memory that is used for something else now.
///
/// The waits take 7 s at most to ready the controllers, 3.5 s for each, and then
/// 4.22 s for what is connected.  The watchdog is fed between the two, and nowhere
/// else here, so a hang in either still resets the board: 15 s after
/// [`watchdog::init`], or after it was fed here.
fn look<R: Registers>(
    dt: &DeviceTree,
    rp1: &mut pcie::Rp1<R>,
    wait: &Wait<'_>,
    bus_error: &dyn Fn() -> bool,
    print: &mut Print<'_>,
) -> [Option<Controller<R>>; MAX_CONTROLLERS] {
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
        rp1.keep_from_memory();
    }
    if controllers.iter().all(Option::is_none) {
        return controllers;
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
    controllers
}

/// Ready RP1's USB controllers and print what they find.  Does nothing on a machine
/// without them.  RP1 must not be a bus master yet, because the firmware leaves the
/// controllers running, and it stays kept from memory if one can't be stopped.
///
/// Returns those that are ready, for [`start_in_rp1`].
pub fn init(dt: &DeviceTree, rp1: Option<&mut pcie::Rp1>) -> [Option<Controller>; MAX_CONTROLLERS] {
    let Some(rp1) = rp1 else {
        return [const { None }; MAX_CONTROLLERS];
    };
    let bus_error = &deviceutil::serror_is_pending;
    look(dt, rp1, &timer::wait_for, bus_error, &mut |line| println!("usb: {line}"))
}

/// How long a controller on PCI may take.  The start needs some microseconds.
const PCI_LIMITS: Limits =
    Limits { start_ns: 1_000_000_000, command_ms: 5_000, address_ms: 5_000, abort_ms: 5_000 };

/// How long one in RP1 may take, which the time at boot has room for.
const RP1_LIMITS: Limits = PCI_LIMITS;

/// The commands of [`test`], which go round both rings of 256 places many times, in less
/// than 0.1 s on QEMU.
const TEST_COMMANDS: usize = 10_000;

/// The machine's side of a controller that is started: its registers, and the way that its
/// interrupt comes.
enum Interface {
    Pci(Box<Function>),
    Rp1(&'static Behind),
}

impl dma::Registers for Interface {
    fn read32(&self, offset: usize) -> u32 {
        match self {
            Self::Pci(function) => function.regs.read32(offset),
            Self::Rp1(behind) => behind.read32(offset),
        }
    }

    fn write32(&self, offset: usize, value: u32) {
        match self {
            Self::Pci(function) => function.regs.write32(offset, value),
            Self::Rp1(behind) => behind.write32(offset, value),
        }
    }

    fn barrier(&self) {
        complete_accesses();
    }
}

impl Host for Interface {
    fn cut_off(&self) -> bool {
        match self {
            Self::Pci(function) => function.cut_off(),
            Self::Rp1(behind) => behind.cut_off(),
        }
    }
}

/// A function on PCI that is a controller.
struct Function {
    regs: Mmio,

    /// The GIC interrupt, or 0 before there is one.
    intid: AtomicUsize,

    /// The function's vectors with the one in use, once there are and until the controller
    /// fails.  The function is on for as long as they are kept.
    vectors: IrqLock<Option<(Vectors<'static>, Attached)>>,

    /// The vectors of a function that was cut off.
    stopped: IrqLock<Option<Vectors<'static>>>,
}

impl Function {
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

type Started = driver::Controller<Interface>;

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
    let Interface::Pci(function) = started.host() else {
        return Err("it is not on pci");
    };
    function.vectors.with_leaf(|vectors| {
        let (vectors, attached) = vectors.as_ref().ok_or("its interrupt was not prepared")?;
        vectors.unmask(attached)
    })?;
    started.interrupt();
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
    let interface = Interface::Pci(Box::new(Function {
        regs,
        intid: AtomicUsize::new(0),
        vectors: IrqLock::new("usb vectors", None),
        stopped: IrqLock::new("usb stopped", None),
    }));
    let prepare = |interface: &Interface, len: usize| {
        let Interface::Pci(function) = interface else {
            return Err("it is not on pci");
        };
        let (range, physical) = alloc_coherent(len)?;
        device.enable_bus_master()?;
        let mut vectors = device.vectors()?;
        let attached = vectors.attach(0, handle)?;
        function.intid.store(attached.intid(), Ordering::Relaxed);
        function.vectors.with_leaf(|place| *place = Some((vectors, attached)));
        // SAFETY: the pages were just allocated and mapped, for this device alone, and are
        // never given back.
        Ok(unsafe { Shared::new(range, physical.start) })
    };
    Started::start(interface, len, PCI_LIMITS, &timer::wait_for, prepare).map(Box::new)
}

/// Take the interrupt `id` for the controller it belongs to.
fn handle(id: usize) {
    let has_id = |host: &Interface| matches!(host, Interface::Pci(function) if function.intid.load(Ordering::Relaxed) == id);
    if let Some(controller) = find_started(has_id) {
        controller.interrupt();
    }
}

/// The controller that runs whose host is the one that `is_it` says.
fn find_started(is_it: impl Fn(&Interface) -> bool) -> Option<&'static Started> {
    STARTED.iter().filter_map(Once::get).find(|started| is_it(started.host())).map(|one| &**one)
}

/// Give each controller that runs commands that do nothing, and check that each command
/// completes by an interrupt.  A process must call this, before there are programs.
///
/// It is an error if an interrupt hasn't come [`Limits::command_ms`] after its completion was
/// found.  On RP1 nothing holds an interrupt up for that long, so such a one is lost.  But
/// there another interrupt can stand in for it, that of a port which has seen its device
/// again after the reset.  The number found late tells: a process looks for a completion
/// itself after 0.1 s, so on a machine that isn't emulated it is 0 unless one was lost.
///
/// One that passes is served to programs from then on.  So no program can use a controller
/// that is being tested, and none ever sees one that failed.  One that doesn't pass, or can't
/// be served, is cut off, as nothing would ever use it.
///
/// Then it finishes the reset of the controllers that have failed so far, and has a process
/// wait for those that fail later.
pub fn test() {
    let started = STARTED.iter().enumerate().filter_map(|(n, place)| Some((n, &**place.get()?)));
    let test = |controller: &Started| controller.test(TEST_COMMANDS);
    let register = |controller: &'static Started| devusb::USB.register(controller).map(|_| ());
    test_each(started, test, register, &mut |line| println!("usb: {line}"));
    finish_resets(behind_rp1(), &wait_asleep, confirm);
    if behind_rp1().next().is_some() {
        port::proc::kproc("usb-reset", reset_failed, 0);
    }
}

/// `test` each controller that has `started`, and `register` it for programs if it passes.
/// Give up those that don't, or that can't be served.
fn test_each<'a, H: Host + 'a>(
    started: impl Iterator<Item = (usize, &'a driver::Controller<H>)>,
    test: impl Fn(&'a driver::Controller<H>) -> Result<()>,
    register: impl Fn(&'a driver::Controller<H>) -> Result<()>,
    print: &mut Print<'_>,
) {
    for (n, controller) in started {
        let start = timer::monotonic_ns();
        let result = test(controller);
        let ms = (timer::monotonic_ns() - start) / 1_000_000;
        let counts = controller.counts();
        let late = counts.found_late;
        if let Err(err) = result {
            print(format_args!("self-test failed: controller {n}: {err}: {counts:?}"));
            controller.stop(err);
            continue;
        }
        print(format_args!(
            "{TEST_COMMANDS} commands ok, each by an interrupt, {late} found late, controller {n}, {ms} ms"
        ));
        if let Err(err) = register(controller) {
            print(format_args!("controller {n} is not served to programs: {err}"));
            controller.stop(err);
        }
    }
}

/// A block of memory that a controller was given.
#[derive(Clone, Copy)]
struct Block {
    /// Where the kernel has it.
    range: VirtRange,

    /// Where the controller has it.
    address: u64,
}

impl Block {
    /// Where in the block the `len` bytes at the controller's address `at` are, if they are
    /// all in it, and start at a multiple of `align`.
    fn find(&self, at: u64, len: u64, align: u64) -> Option<usize> {
        let offset = at.checked_sub(self.address)?;
        let end = offset.checked_add(len)?;
        (end <= self.range.size() as u64 && at.is_multiple_of(align)).then_some(offset as usize)
    }

    /// The number at `offset`, which [`Block::find`] gave.
    fn read64(&self, offset: usize) -> u64 {
        assert!(offset + size_of::<u64>() <= self.range.size());
        let at = core::ptr::with_exposed_provenance::<u64>(self.range.start + offset);
        // SAFETY: the bytes are in the block, which is mapped for as long as this is used,
        // and aligned, as all that is looked for is.
        u64::from_le(unsafe { at.read_volatile() })
    }
}

/// Check that every address which the controller `core` finds when it starts to run is in
/// `block`: those in its registers, and those in the memory that they lead to.  `crcr` is
/// what was written to CRCR, which can't be read.  The low bits of the registers are no part
/// of the addresses, and those that are reserved may read as anything.
fn check_addresses<R: Registers>(core: &Controller<R>, crcr: u64, block: &Block) -> Result<()> {
    const ENTRY: u64 = size_of::<u64>() as u64;
    const RESERVED: u64 = 0x3f;
    const TRB: u64 = 16;
    const LINE: u64 = 64;
    const LINK: u64 = 6;
    let Capabilities { slots, scratchpads, context_size, .. } = core.capabilities;
    let page = page_size(core.regs.read32(core.at(PAGESIZE))).ok_or("it has no page size")? as u64;

    let contexts = block
        .find(core.read64(core.at(DCBAAP)) & !RESERVED, ENTRY * (u64::from(slots) + 1), LINE)
        .ok_or("the table of contexts is outside its memory")?;
    for slot in 1..=usize::from(slots) {
        let context = block.read64(contexts + slot * size_of::<u64>());
        if context != 0 && block.find(context, 32 * context_size as u64, LINE).is_none() {
            return Err("a context is outside its memory");
        }
    }
    if scratchpads > 0 {
        let table = block
            .find(block.read64(contexts), ENTRY * u64::from(scratchpads), LINE)
            .ok_or("the table of scratchpads is outside its memory")?;
        for n in 0..usize::from(scratchpads) {
            block
                .find(block.read64(table + n * size_of::<u64>()), page, page)
                .ok_or("a scratchpad is outside its memory")?;
        }
    }

    let runtime = (core.regs.read32(RTSOFF) & !RTSOFF_RESERVED) as usize;
    let segments = u64::from(core.regs.read32(runtime + ERSTSZ) & ERSTSZ_SIZE);
    let table = block
        .find(core.read64(runtime + ERSTBA) & !RESERVED, TRB * segments, LINE)
        .filter(|_| segments > 0)
        .ok_or("the event ring's table is outside its memory")?;
    for segment in (table..).step_by(TRB as usize).take(segments as usize) {
        let trbs = block.read64(segment + size_of::<u64>()) & u64::from(ERSTSZ_SIZE);
        block
            .find(block.read64(segment), TRB * trbs, LINE)
            .filter(|_| trbs > 0)
            .ok_or("the event ring is outside its memory")?;
    }
    block
        .find(core.read64(runtime + ERDP) & !0xf, TRB, TRB)
        .ok_or("the event ring's position is outside its memory")?;

    let commands =
        block.find(crcr & !RESERVED, TRB, LINE).ok_or("the command ring is outside its memory")?;
    let link = (commands..block.range.size())
        .step_by(TRB as usize)
        .find(|trb| block.read64(trb + size_of::<u64>()) >> (32 + 10) & 0x3f == LINK)
        .ok_or("the command ring has no end")?;
    block
        .find(block.read64(link) & !0xf, TRB, TRB)
        .ok_or("the command ring leads out of its memory")?;
    Ok(())
}

/// How far a controller in RP1 is: it has not failed, it has and has to be reset, and
/// nothing is left to do about it.
const WORKS: u8 = 0;
const FAILED: u8 = 1;
const SETTLED: u8 = 2;

/// What RP1 and the kernel do for a controller there.  The tests have one that notes it.
trait Machine {
    type Memory;

    /// Allocate memory as [`rp1::allocate`] does.
    fn allocate(&self, len: usize, align: usize) -> Result<(Block, Self::Memory)>;
    fn attach(&self, source: rp1::Source) -> Result<()>;
    fn mask(&self, source: usize) -> Result<()>;
    fn detach(&self, source: usize);

    /// Wake the process that finishes the resets.
    fn wake(&self);

    /// # Safety
    /// As [`rp1::Memory::free`] says.
    unsafe fn free(&self, memory: Self::Memory);

    /// Give memory up, as [`rp1::Memory::give_up`] does.
    fn give_up(&self, memory: Self::Memory);
}

/// The real one.
struct Rp1;

impl Machine for Rp1 {
    type Memory = rp1::Memory;

    fn allocate(&self, len: usize, align: usize) -> Result<(Block, rp1::Memory)> {
        let memory = rp1::allocate(len, align)?;
        Ok((Block { range: memory.range, address: memory.address }, memory))
    }

    fn attach(&self, source: rp1::Source) -> Result<()> {
        rp1::INTERRUPTS.attach(source, handle_rp1)
    }

    fn mask(&self, source: usize) -> Result<()> {
        rp1::INTERRUPTS.mask(source)
    }

    fn detach(&self, source: usize) {
        rp1::INTERRUPTS.detach(source);
    }

    fn wake(&self) {
        RESET.wakeup();
    }

    unsafe fn free(&self, memory: rp1::Memory) {
        // SAFETY: as the caller says.
        unsafe { memory.free() };
    }

    fn give_up(&self, memory: rp1::Memory) {
        memory.give_up();
    }
}

/// A controller in RP1 that is started, or was to be.
struct Behind<R = Mmio, M: Machine = Rp1> {
    machine: M,
    number: usize,
    core: Controller<R>,
    source: rp1::Source,
    stage: AtomicU8,

    /// What was last written to CRCR, the low half first.
    crcr: [AtomicU32; 2],
    block: Once<Block>,

    /// The memory that `block` describes, until it is given back or given up.
    memory: IrqLock<Option<M::Memory>>,
}

impl<R: Registers, M: Machine> Behind<R, M> {
    fn new(machine: M, number: usize, core: Controller<R>, source: rp1::Source) -> Self {
        Self {
            machine,
            number,
            core,
            source,
            stage: AtomicU8::new(WORKS),
            crcr: [const { AtomicU32::new(0) }; 2],
            block: Once::new(),
            memory: IrqLock::new("usb memory", None),
        }
    }

    fn read32(&self, offset: usize) -> u32 {
        self.core.regs.read32(offset)
    }

    /// Write a register for the driver, but don't set the controller running with an address
    /// outside its memory.  The driver then finds that it doesn't start.
    fn write32(&self, offset: usize, value: u32) {
        if offset == self.core.at(USBCMD)
            && value & USBCMD_RUN != 0
            && let Err(why) = self.check()
        {
            println!("usb: {}: refused to start: {why}", self.number);
            return;
        }
        for (half, last) in self.crcr.iter().enumerate() {
            if offset == self.core.at(CRCR) + half * size_of::<u32>() {
                last.store(value, Ordering::Relaxed);
            }
        }
        self.core.regs.write32(offset, value);
    }

    /// Allocate the `len` bytes that the controller, which was just reset, shares with the
    /// driver, and connect its interrupt, which stays masked.
    fn prepare(&self, len: usize) -> Result<Shared> {
        let pagesize = self.core.regs.read32(self.core.at(PAGESIZE));
        let page = page_size(pagesize).ok_or("it has no page size")?;
        let (block, memory) = self.machine.allocate(len, page)?;
        self.memory.with_leaf(|place| *place = Some(memory));
        self.block.set(block).map_err(|_| "it has memory already")?;
        self.machine.attach(self.source)?;
        // SAFETY: the pages were just allocated and mapped, for this controller alone.  They
        // go back only if the driver doesn't start it, and then nothing has this any more.
        Ok(unsafe { Shared::new(block.range, PhysAddr::new(block.address)) })
    }

    fn check(&self) -> Result<()> {
        let block = self.block.get().ok_or("it has no memory")?;
        let [low, high] = [0, 1].map(|half| u64::from(self.crcr[half].load(Ordering::Relaxed)));
        check_addresses(&self.core, high << 32 | low, block)
    }

    /// Tell the controller to stop, mask its interrupt, and leave the rest to
    /// [`finish_resets`].  A handler or a process may call this, and it doesn't wait.  The
    /// answer is that the controller may still use memory.  Again it does nothing.
    fn cut_off(&self) -> bool {
        self.core.regs.write32(self.core.at(USBCMD), 0);
        let has_failed =
            self.stage.compare_exchange(WORKS, FAILED, Ordering::AcqRel, Ordering::Relaxed);
        if has_failed.is_ok() {
            println!("usb: {}: failed, and is told to stop", self.number);
            if let Err(err) = self.machine.mask(self.source.number) {
                println!("usb: {}: its interrupt is not masked: {err}", self.number);
            }
            self.machine.wake();
        }
        false
    }

    /// Whether the controller has halted.  One whose registers read as all ones hasn't, though
    /// it seems so.
    fn is_halted(&self) -> bool {
        let status = self.core.regs.read32(self.core.at(USBSTS));
        status != NO_ANSWER && status & USBSTS_HALTED != 0
    }

    /// Wait until the controller has halted, and reset it, after which it has forgotten every
    /// address.  One that doesn't halt may not be reset (5.4.1).
    fn reset(&self, wait: &Wait<'_>) -> Result<()> {
        if !wait(HALT_LIMIT_NS, &mut || self.is_halted()) {
            return Err("it doesn't halt");
        }
        self.core.reset(wait)
    }
}

/// The controllers in RP1 that [`start_in_rp1`] has tried to start.
static BEHIND_RP1: [Once<Behind>; MAX_CONTROLLERS] = [const { Once::new() }; MAX_CONTROLLERS];

/// Where [`reset_failed`] sleeps until a controller in RP1 fails.
static RESET: Rendez = Rendez::new();

/// Those controllers in RP1.
fn behind_rp1() -> impl Iterator<Item = &'static Behind> + Clone {
    BEHIND_RP1.iter().filter_map(Once::get)
}

/// Whether a controller in RP1 has failed and has to be reset.
fn has_failed<R, M: Machine>(behind: &Behind<R, M>) -> bool {
    behind.stage.load(Ordering::Acquire) == FAILED
}

/// Tell the driver of `behind` that its controller is cut off, if it ran.  Returns whether
/// it did.
fn confirm(behind: &Behind) -> bool {
    let is_it =
        |host: &Interface| matches!(host, Interface::Rp1(one) if core::ptr::eq(*one, behind));
    confirm_to(STARTED.iter().filter_map(Once::get).map(|one| &**one), is_it)
}

/// Do as [`confirm`] does for the first of `drivers` whose host is the one that `is_it` says.
fn confirm_to<'a, H: Host + 'a>(
    mut drivers: impl Iterator<Item = &'a driver::Controller<H>>,
    is_it: impl Fn(&H) -> bool,
) -> bool {
    drivers.find(|driver| is_it(driver.host())).inspect(|one| one.confirm_cut_off()).is_some()
}

/// Finish the reset of those `behinds` that have failed, and see to their memory.  Only one
/// process at a time may call this.  `wait` waits as [`wait_asleep`] does, and `confirm` is
/// [`confirm`], which may sleep until the users of the devices have found out that these are
/// gone.
///
/// The driver of one that ran keeps the block, and learns that the controller has let go of
/// it.  The block of one that never ran goes back, as nothing else knows of it.
fn finish_resets<'a, R: Registers + 'a, M: Machine + 'a>(
    behinds: impl Iterator<Item = &'a Behind<R, M>>,
    wait: &Wait<'_>,
    confirm: impl Fn(&'a Behind<R, M>) -> bool,
) {
    for behind in behinds.filter(|behind| has_failed(behind)) {
        let Behind { number, core, machine, .. } = behind;
        let [command, status] = [USBCMD, USBSTS].map(|reg| core.regs.read32(core.at(reg)));
        println!("usb: {number}: before its reset: usbcmd {command:#010x}, usbsts {status:#010x}");
        let result = behind.reset(wait);
        behind.stage.store(SETTLED, Ordering::Release);
        machine.detach(behind.source.number);
        let take_memory = || behind.memory.with_leaf(Option::take);
        match result {
            Ok(()) if confirm(behind) => {
                println!("usb: {number}: was reset, and uses no memory any more");
            }
            Ok(()) => {
                println!("usb: {number}: was reset, and is left alone");
                if let Some(memory) = take_memory() {
                    // SAFETY: the reset has made the controller forget the memory, and the
                    // driver had it only while it tried to start.
                    unsafe { machine.free(memory) };
                }
            }
            Err(err) => match take_memory() {
                Some(memory) => {
                    println!("usb: {number}: may still use its memory, which is given up: {err}");
                    machine.give_up(memory);
                }
                None => println!("usb: {number}: can't be reset, and has no memory: {err}"),
            },
        }
    }
}

/// The process that resets the controllers in RP1 that fail once the machine is up.
fn reset_failed(_arg: usize) {
    loop {
        RESET.sleep_uninterrupted(|| behind_rp1().any(has_failed));
        finish_resets(behind_rp1(), &wait_asleep, confirm);
    }
}

/// How long the controllers may take to halt at the end of the kernel, all together, where a
/// reset waits for it.  The specification has 16 ms (5.4.1.1).
const STOP_LIMIT_NS: u64 = 20_000_000;

/// What becomes of the kernel after [`stop`].
#[derive(Clone, Copy, PartialEq)]
pub enum End {
    /// It resets the machine, or has panicked and only waits for the reset keys.
    Now,

    /// `init` has ended, and the console goes on, for the reset keys.  Only a process may say
    /// so.
    Idle,
}

impl End {
    /// How long the controllers may take to halt, and how to wait for that.  Only a kernel that
    /// goes on can sleep: after a panic there may be no process, and interrupts are masked.
    fn wait(self) -> (u64, &'static Wait<'static>) {
        match self {
            End::Now => (STOP_LIMIT_NS, &timer::wait_for),
            End::Idle => (HALT_LIMIT_NS, &wait_asleep),
        }
    }
}

/// Stop the controllers in RP1 for good, because the kernel ends.  Prints whether each has
/// halted, and nothing if there is none.
///
/// For [`End::Now`] RP1 is kept from memory after that, whether they have halted or not, so
/// that whatever runs next doesn't rest on what a controller with transfers queued does.
/// This ends RP1's interrupts too.  The console's UART in RP1 needs none here: it sends and
/// is read by the CPU's accesses to its registers, which go on, and [`crate::devcons`] looks
/// for the reset keys itself after a panic.  Only if the firmware refuses the reset that they ask
/// for may the console stay deaf, when nothing but its interrupt has it read.
///
/// This takes no lock and allocates nothing, and handlers and a panic may call it, any number
/// of times.  It takes [`STOP_LIMIT_NS`] at most, or for [`End::Idle`] [`HALT_LIMIT_NS`], in
/// which other processes run.  The driver isn't told: with interrupts
/// off in USBCMD, it finds out when it looks at the controller next.
pub fn stop(end: End) {
    if behind_rp1().next().is_none() {
        return;
    }
    if !pcie::rp1_answers() {
        println!("usb: rp1 can't be reached, and its controllers can't reach memory");
        return;
    }
    stop_for(end, behind_rp1(), pcie::stop_rp1, &mut |line| println!("usb: {line}"));
}

/// Do as [`stop`] does with `behinds`, where `keep_from_memory` is [`pcie::stop_rp1`].
fn stop_for<'a, R: Registers + 'a, M: Machine + 'a>(
    end: End,
    behinds: impl Iterator<Item = &'a Behind<R, M>> + Clone,
    keep_from_memory: impl FnOnce() -> Result<()>,
    print: &mut Print<'_>,
) {
    let (limit_ns, wait) = end.wait();
    stop_all(behinds, limit_ns, wait, print);
    if end == End::Now {
        match keep_from_memory() {
            Ok(()) => print(format_args!("rp1 is kept from memory")),
            Err(err) => print(format_args!("rp1 may still use memory: {err}")),
        }
    }
}

/// Tell `behinds` to stop, and wait until they have halted, for `limit_ns` at most.  Prints
/// whether each has.  All are told before one is waited for, so that they halt at the
/// same time.
fn stop_all<'a, R: Registers + 'a, M: Machine + 'a>(
    behinds: impl Iterator<Item = &'a Behind<R, M>> + Clone,
    limit_ns: u64,
    wait: &Wait<'_>,
    print: &mut Print<'_>,
) {
    for Behind { core, .. } in behinds.clone() {
        core.regs.write32(core.at(USBCMD), 0);
    }
    wait(limit_ns, &mut || behinds.clone().all(Behind::is_halted));
    for behind in behinds {
        let number = behind.number;
        if behind.is_halted() {
            print(format_args!("{number}: has halted for the end"));
        } else {
            let status = behind.core.regs.read32(behind.core.at(USBSTS));
            print(format_args!("{number}: doesn't halt for the end: usbsts {status:#010x}"));
        }
    }
}

/// Wait as [`timer::wait_for`] does, but let other processes run meanwhile.
fn wait_asleep(limit_ns: u64, done: &mut dyn FnMut() -> bool) -> bool {
    let end = timer::monotonic_ns() + limit_ns;
    loop {
        let is_late = timer::monotonic_ns() >= end;
        if done() {
            return true;
        }
        if is_late {
            return false;
        }
        sleep_ms_uninterrupted(1);
    }
}

/// Start the controllers in RP1 that [`init`] has readied.  [`rp1::init`] comes first, and
/// so does [`rp1::selftest`], which raises their interrupts by hand.
pub fn start_in_rp1(dt: &DeviceTree, controllers: [Option<Controller>; MAX_CONTROLLERS]) {
    let print = &mut |line: fmt::Arguments<'_>| println!("usb: {line}");
    let mut errors = BusErrors { is_pending: &deviceutil::serror_is_pending, seen: false };
    for (n, (controller, node)) in controllers.into_iter().zip(find(dt)).enumerate() {
        let Some(controller) = controller else {
            continue;
        };
        watchdog::feed();
        let result = rp1::source_from_dt(dt, node)
            .and_then(|source| start_behind_rp1(n, controller, source));
        if let Err(err) = result {
            print(format_args!("{n}: can't be started: {err}"));
        }
        errors.check(format_args!("after the start of controller {n}"), print);
        watchdog::feed();
    }
    print_never_reset(behind_rp1(), print);
}

/// Print which of `behinds` the firmware left with a table of contexts in memory that this
/// kernel has given to one of them.
fn print_never_reset<'a, R: 'a, M: Machine + 'a>(
    behinds: impl Iterator<Item = &'a Behind<R, M>> + Clone,
    print: &mut Print<'_>,
) {
    for Behind { number, core, .. } in behinds.clone() {
        let left = core.left_contexts;
        let mut blocks = behinds.clone().filter_map(|behind| behind.block.get());
        if blocks.any(|block| block.find(left, 1, 1).is_some()) {
            print(format_args!(
                "{number}: the firmware left it with {left:#x}, which is an address of r9's: no reset reached it"
            ));
        }
    }
}

/// Start the controller `core` in RP1, and keep it at the place `number`.  After an error
/// [`finish_resets`] has to see to it.
fn start_behind_rp1(number: usize, core: Controller, source: rp1::Source) -> Result<()> {
    let behind = BEHIND_RP1[number]
        .set(Behind::new(Rp1, number, core, source))
        .map_err(|_| "its place is taken")?;
    run_behind_rp1(behind).inspect_err(|_| _ = behind.cut_off())
}

/// As [`start_behind_rp1`], for one that has its place.
///
/// The ports are off during the reset, as in [`Controller::ready`], and the driver turns
/// those of USB 2 on again.
///
/// It is not inlined for the reason that [`start_function`] has.
#[inline(never)]
fn run_behind_rp1(behind: &'static Behind) -> Result<()> {
    let core = &behind.core;
    core.switch_power(|| core.ports(false), false, &timer::wait_for);
    let prepare = |_: &Interface, len: usize| behind.prepare(len);
    let interface = Interface::Rp1(behind);
    let started = Started::start(interface, core.len, RP1_LIMITS, &timer::wait_for, prepare)?;
    let started =
        STARTED[behind.number].set(Box::new(started)).map_err(|_| "its place is taken")?;
    rp1::INTERRUPTS.unmask(behind.source.number)?;
    let Capabilities { version, slots, ports, .. } = started.capabilities();
    let (major, minor) = (version >> 8, version & 0xff);
    let Block { range, address } = behind.block.get().ok_or("it has no memory")?;
    println!(
        "usb: {}: xhci {major:x}.{minor:02x} in rp1, {slots} slots, {ports} ports, {:#x} bytes at {address:#x}",
        behind.number,
        range.size()
    );
    Ok(())
}

/// Take the interrupt of the controller in RP1 whose source is `source`.
/// [`rp1::INTERRUPTS`] also calls this once itself when it unmasks the source.
fn handle_rp1(source: usize) {
    let has_source =
        |host: &Interface| matches!(host, Interface::Rp1(one) if one.source.number == source);
    if let Some(controller) = find_started(has_source) {
        controller.interrupt();
    }
}

/// Let every device go, when `init` has ended as it shouldn't, and may have left programs that
/// use them.  A process must call this.  A controller that answers no more is given up on the
/// way, which takes the limits of a command and of its abort.
pub fn let_all_go() {
    devusb::USB.settle(|_| {});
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
                (0x50, 0x3b40_0000),
                (0x54, 0x10),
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
        let (mut rp1, board) = board_with(models);
        let mut lines = vec![];
        let dt = DeviceTree::new(dtb).unwrap();
        let command = board.borrow().config[&0x04];
        let print = &mut |line: fmt::Arguments<'_>| lines.push(line.to_string());
        look(&dt, &mut rp1, &wait_on(&board), &|| false, print);
        let failed = lines.iter().any(|line: &String| line.contains("can't be used"));
        let writes = {
            let board = board.borrow();
            board.check_all_arrived();
            assert_eq!(board.config[&0x04], command, "rp1's bus mastering changed");
            board.writes.clone()
        };
        assert_eq!(rp1.set_bus_master(true).is_err(), failed, "whether rp1 is kept from memory");
        (lines, writes)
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

    /// A controller in RP1 with the registers that a start needs, which runs no commands.
    #[derive(Clone)]
    struct Core(Rc<RefCell<Inner>>);

    struct Inner {
        regs: HashMap<usize, u32>,
        writes: Vec<(usize, u32)>,

        never_halts: bool,
        never_resets: bool,
        is_gone: bool,

        /// Changes what a register reads as after it was written.
        spoils: Option<(usize, u32)>,
    }

    /// Where the model has its runtime registers and doorbells.
    const RUNTIME: usize = 0x440;
    const DOORBELLS: usize = 0x480;

    impl Core {
        fn new() -> Self {
            let mut regs: HashMap<usize, u32> = [
                (0x00, 0x0110_0020),
                (0x04, 0x0300_0440),
                (0x08, 0x1000_00f1),
                (0x10, 0x0220_fe6d),
                (0x14, DOORBELLS as u32),
                (0x18, RUNTIME as u32),
                (0x20, 0),
                (0x24, 1),
                (0x28, 1),
                (0x880, 0x0200_0002),
                (0x884, 0x2042_5355),
                (0x888, 0x0000_0201),
            ]
            .into();
            for reg in [0x38, 0x3c, 0x50, 0x54, 0x58, 0x420, 0x430, 0x440] {
                regs.insert(reg, 0);
            }
            for reg in (RUNTIME + 0x20..RUNTIME + 0x40).step_by(4) {
                regs.insert(reg, 0);
            }
            Self(Rc::new(RefCell::new(Inner {
                regs,
                writes: vec![],
                never_halts: false,
                never_resets: false,
                is_gone: false,
                spoils: None,
            })))
        }

        fn is_running(&self) -> bool {
            self.0.borrow().regs[&0x24] & 1 == 0
        }
    }

    impl Registers for Core {
        fn read32(&self, offset: usize) -> u32 {
            let inner = self.0.borrow();
            if inner.is_gone {
                return !0;
            }
            match inner.spoils {
                Some((reg, value)) if reg == offset => value,
                _ => *inner.regs.get(&offset).unwrap_or_else(|| panic!("a read at {offset:#x}")),
            }
        }

        fn write32(&self, offset: usize, value: u32) {
            let mut inner = self.0.borrow_mut();
            inner.writes.push((offset, value));
            if offset != 0x20 {
                assert!(inner.regs.insert(offset, value).is_some(), "a write at {offset:#x}");
                return;
            }
            if value & 0b10 != 0 {
                assert_eq!(inner.regs[&0x24] & 1, 1, "a reset while it runs");
                let command = if inner.never_resets { 0b10 } else { 0 };
                inner.regs.insert(0x20, command);
                return;
            }
            let halted = u32::from(value & 1 == 0 && !inner.never_halts);
            inner.regs.insert(0x20, value);
            let was_halted = inner.regs[&0x24] & 1;
            inner.regs.insert(0x24, if value & 1 == 0 { halted | was_halted } else { 0 });
        }

        fn map(&self, _range: port::mem::PhysRange) -> Result<Self> {
            Err("nothing else to map")
        }
    }

    /// The memory of a controller, which finds it far from where the kernel has it.
    const BLOCK_AT: u64 = 0x10_0160_0000;
    const BLOCK_LEN: usize = 0x3_8000;

    fn block() -> Block {
        let layout = std::alloc::Layout::from_size_align(BLOCK_LEN, 0x1000).unwrap();
        // SAFETY: the layout has a size.  The memory is never freed.
        let start = unsafe { std::alloc::alloc_zeroed(layout) }.expose_provenance();
        Block { range: VirtRange::with_len(start, BLOCK_LEN), address: BLOCK_AT }
    }

    /// What was asked of RP1 and the kernel for a controller, in order.
    #[derive(Clone, Debug, PartialEq)]
    enum Asked {
        Allocate(usize, usize),
        Attach(usize),
        Mask(usize),
        Detach(usize),
        Wake,
        Free,
        GiveUp,

        /// The driver was told that the controller is cut off.
        Confirm,
    }

    /// Does nothing but note what it is asked, and what `at_wake` does.
    #[derive(Default)]
    struct Notes {
        asked: RefCell<Vec<Asked>>,
        at_wake: RefCell<Option<Box<dyn FnOnce()>>>,
    }

    impl Notes {
        fn note(&self, asked: Asked) {
            self.asked.borrow_mut().push(asked);
        }

        fn take(&self) -> Vec<Asked> {
            self.asked.borrow_mut().split_off(0)
        }
    }

    impl Machine for Notes {
        type Memory = ();

        fn allocate(&self, len: usize, align: usize) -> Result<(Block, ())> {
            assert!(len <= BLOCK_LEN);
            self.note(Asked::Allocate(len, align));
            Ok((block(), ()))
        }

        fn attach(&self, source: rp1::Source) -> Result<()> {
            self.note(Asked::Attach(source.number));
            Ok(())
        }

        fn mask(&self, source: usize) -> Result<()> {
            self.note(Asked::Mask(source));
            Ok(())
        }

        fn detach(&self, source: usize) {
            self.note(Asked::Detach(source));
        }

        fn wake(&self) {
            self.note(Asked::Wake);
            if let Some(op) = self.at_wake.take() {
                op();
            }
        }

        unsafe fn free(&self, (): ()) {
            self.note(Asked::Free);
        }

        fn give_up(&self, (): ()) {
            self.note(Asked::GiveUp);
        }
    }

    type BehindCore = Behind<Core, Notes>;

    impl Host for &'static BehindCore {
        fn cut_off(&self) -> bool {
            Behind::cut_off(self)
        }
    }

    impl dma::Registers for &'static BehindCore {
        fn read32(&self, offset: usize) -> u32 {
            Behind::read32(self, offset)
        }

        fn write32(&self, offset: usize, value: u32) {
            Behind::write32(self, offset, value);
        }

        fn barrier(&self) {}
    }

    type StartedCore = port::usb::xhci::driver::Controller<&'static BehindCore>;

    fn behind(core: &Core) -> &'static BehindCore {
        behind_left(core, 0)
    }

    /// As [`behind`], for one that the firmware left with `left_contexts` in DCBAAP.
    fn behind_left(core: &Core, left_contexts: u64) -> &'static BehindCore {
        let regs = core.clone();
        let capabilities = Capabilities::read(|reg| regs.read32(reg)).unwrap();
        let protocols = [None; MAX_PROTOCOLS];
        let settings = stock_settings();
        let controller =
            Controller { regs, len: 0x1000, capabilities, settings, protocols, left_contexts };
        let source = rp1::Source { number: 31, trigger: crate::gic::Trigger::Edge };
        Box::leak(Box::new(Behind::new(Notes::default(), 0, controller, source)))
    }

    /// Start `core` with the driver.
    fn start_core(core: &Core) -> (Result<StartedCore>, &'static BehindCore) {
        let behind = behind(core);
        let prepare = |behind: &&'static BehindCore, len: usize| behind.prepare(len);
        (StartedCore::start(behind, 0x1000, RP1_LIMITS, &at_once, prepare), behind)
    }

    fn at_once(_ns: u64, done: &mut dyn FnMut() -> bool) -> bool {
        done()
    }

    /// Finish the resets of `behinds`, of which those with a driver in `drivers` ran.
    fn finish(behinds: &[&'static BehindCore], drivers: &[&StartedCore]) {
        let confirm = |behind: &BehindCore| {
            let ran = confirm_to(drivers.iter().copied(), |host| core::ptr::eq(*host, behind));
            if ran {
                behind.machine.note(Asked::Confirm);
            }
            ran
        };
        finish_resets(behinds.iter().copied(), &at_once, confirm);
    }

    /// The controller has pages of 4 KiB or more, and its memory starts at one of them.
    #[test]
    fn memory_is_aligned_to_the_controllers_page() {
        for (pagesize, page) in [(1, 0x1000), (0b100, 0x4000)] {
            let core = Core::new();
            core.0.borrow_mut().regs.insert(0x28, pagesize);
            let behind = behind(&core);
            assert!(behind.prepare(0x6000).is_ok());
            let asked = [Asked::Allocate(0x6000, page), Asked::Attach(31)];
            assert_eq!(behind.machine.take(), asked);
        }
    }

    /// Bits that are no part of an address may read as anything.
    #[test]
    fn reserved_bits_of_the_registers_are_ignored() {
        for (reg, value) in
            [(0x50, 0x0160_003f), (RUNTIME + 0x30, 0x0160_083f), (RUNTIME + 0x38, 0x0160_200f)]
        {
            let core = Core::new();
            core.0.borrow_mut().spoils = Some((reg, value));
            assert!(start_core(&core).0.is_ok(), "{reg:#x}");
        }
        let core = Core::new();
        let (_started, behind) = start_core(&core);
        behind.write32(0x38, 0x0160_103f);
        assert_eq!(behind.check(), Ok(()));
    }

    /// The driver has never had it, so its memory goes back, once it is reset.  The start
    /// has cut it off already, and does so once more.
    #[test]
    fn a_controller_that_never_ran_is_reset_and_gives_its_memory_back() {
        let core = Core::new();
        core.0.borrow_mut().spoils = Some((0x54, 0x11));
        let (started, behind) = start_core(&core);
        assert!(started.is_err());
        behind.cut_off();
        let asked = behind.machine.take();
        assert_eq!(asked[1..], [Asked::Attach(31), Asked::Mask(31), Asked::Wake]);
        core.0.borrow_mut().writes.clear();
        finish(&[behind], &[]);
        assert_eq!(core.0.borrow().writes, [(0x20, 0b10)]);
        assert_eq!(behind.machine.take(), [Asked::Detach(31), Asked::Free]);
        finish(&[behind], &[]);
        assert_eq!((behind.machine.take(), core.0.borrow().writes.len()), (vec![], 1));
    }

    /// The driver finds that the controller doesn't answer, and has it cut off.
    fn fail(core: &Core, driver: &StartedCore) {
        core.0.borrow_mut().is_gone = true;
        driver.interrupt();
        core.0.borrow_mut().is_gone = false;
    }

    /// Two run, and one of them fails, and then the other.  The driver keeps the memory.
    #[test]
    fn controllers_that_ran_are_reset_and_their_drivers_told() {
        let cores = [Core::new(), Core::new()];
        let [(first, a), (second, b)] = cores.each_ref().map(start_core);
        let (first, second) = (first.unwrap(), second.unwrap());
        let finish = || finish(&[a, b], &[&first, &second]);
        [a, b].iter().for_each(|behind| _ = behind.machine.take());
        finish();
        assert_eq!([a, b].map(|behind| behind.machine.take()), [vec![], vec![]]);

        fail(&cores[1], &second);
        assert_eq!(b.machine.take(), [Asked::Mask(31), Asked::Wake]);
        assert!(!second.is_cut_off());
        for asked in [vec![Asked::Detach(31), Asked::Confirm], vec![]] {
            finish();
            assert_eq!((a.machine.take(), b.machine.take()), (vec![], asked));
        }
        assert!(second.is_cut_off() && !first.is_cut_off() && cores[0].is_running());

        fail(&cores[0], &first);
        finish();
        let asked = [Asked::Mask(31), Asked::Wake, Asked::Detach(31), Asked::Confirm];
        assert_eq!((a.machine.take(), b.machine.take()), (asked.to_vec(), vec![]));
        assert!(first.is_cut_off());
        assert_eq!([a, b].map(|behind| behind.memory.with_leaf(|memory| *memory)), [Some(()); 2]);
    }

    /// The process that resets runs on another CPU, and is done before `cut_off` returns.
    #[test]
    fn a_reset_may_be_over_before_the_driver_has_its_answer() {
        let core = Core::new();
        let (driver, behind) = start_core(&core);
        let driver: &'static StartedCore = Box::leak(Box::new(driver.unwrap()));
        let its_core = core.clone();
        let reset = move || {
            its_core.0.borrow_mut().is_gone = false;
            finish(&[behind], &[driver]);
        };
        behind.machine.at_wake.replace(Some(Box::new(reset)));
        fail(&core, driver);
        assert_eq!(behind.stage.load(Ordering::Relaxed), SETTLED);
        assert!(driver.is_cut_off());
    }

    /// One that isn't certain to be off keeps its memory for good, whether it ran or not, and
    /// its driver is told nothing.
    #[test]
    fn memory_of_a_controller_that_is_not_reset_is_given_up() {
        for ran in [true, false] {
            let core = Core::new();
            if !ran {
                core.0.borrow_mut().spoils = Some((0x54, 0x11));
            }
            let (driver, behind) = start_core(&core);
            behind.cut_off();
            behind.machine.take();
            core.0.borrow_mut().never_resets = true;
            let drivers: Vec<&StartedCore> = driver.iter().collect();
            assert_eq!(drivers.len(), usize::from(ran));
            for asked in [vec![Asked::Detach(31), Asked::GiveUp], vec![]] {
                finish(&[behind], &drivers);
                assert_eq!(behind.machine.take(), asked);
            }
            assert!(drivers.iter().all(|driver| !driver.is_cut_off()));
        }
        let core = Core::new();
        let behind = behind(&core);
        behind.cut_off();
        core.0.borrow_mut().is_gone = true;
        finish(&[behind], &[]);
        assert_eq!(behind.machine.take(), [Asked::Mask(31), Asked::Wake, Asked::Detach(31)]);
    }

    /// All are told before one is waited for, and the wait has one limit.  Nothing else is
    /// asked of the machine, which may hang.
    #[test]
    fn all_controllers_are_stopped_at_the_end() {
        for (never_halts, is_gone) in [(false, false), (true, false), (false, true)] {
            let cores = [Core::new(), Core::new()];
            let [(_first, a), (_second, b)] = cores.each_ref().map(start_core);
            [a, b].iter().for_each(|behind| _ = behind.machine.take());
            cores[0].0.borrow_mut().never_halts = never_halts;
            cores[0].0.borrow_mut().is_gone = is_gone;
            let waits = Cell::new(0);
            let wait = |ns: u64, done: &mut dyn FnMut() -> bool| {
                waits.set(waits.get() + ns);
                let commands = cores.each_ref().map(|core| core.0.borrow().regs[&0x20]);
                assert_eq!(commands, [0; 2]);
                done()
            };
            let mut lines = vec![];
            let print = &mut |line: fmt::Arguments<'_>| lines.push(line.to_string());
            stop_all([a, b].into_iter(), 20_000_000, &wait, print);
            let first = match (never_halts, is_gone) {
                (true, _) => "0: doesn't halt for the end: usbsts 0x00000000",
                (_, true) => "0: doesn't halt for the end: usbsts 0xffffffff",
                _ => "0: has halted for the end",
            };
            assert_eq!(lines, [first, "0: has halted for the end"]);
            assert!(!cores[1].is_running());
            assert_eq!(waits.get(), 20_000_000);
            assert_eq!([a, b].map(|behind| behind.machine.take()), [vec![], vec![]]);
        }
    }

    /// There is no process here that could sleep, as after a panic, so the wait has to look by
    /// itself.  RP1 is kept from memory whatever the controllers do, and only after they had
    /// their time to halt.
    #[test]
    fn a_kernel_that_ends_now_polls_and_keeps_rp1_from_memory() {
        for (never_halts, result, last) in [
            (false, Ok(()), "rp1 is kept from memory"),
            (true, Ok(()), "rp1 is kept from memory"),
            (true, Err("the link is down"), "rp1 may still use memory: the link is down"),
        ] {
            let core = Core::new();
            let (_started, behind) = start_core(&core);
            core.0.borrow_mut().never_halts = never_halts;
            let start = std::time::Instant::now();
            let keep = || {
                assert_eq!(core.0.borrow().regs[&0x20], 0);
                assert!(!never_halts || start.elapsed().as_millis() >= 20);
                result
            };
            let mut lines = vec![];
            stop_for(End::Now, [behind].into_iter(), keep, &mut |line| {
                lines.push(line.to_string())
            });
            assert_eq!((lines.len(), lines[1].as_str()), (2, last));
        }
        assert_eq!(End::Now.wait().0, 20_000_000);
    }

    /// The console goes on, and with it RP1's messages.
    #[test]
    fn a_kernel_that_idles_leaves_rp1_its_messages() {
        assert_eq!(End::Idle.wait().0, 100_000_000);
        let print = &mut |line: fmt::Arguments<'_>| panic!("{line}");
        let none = core::iter::empty::<&BehindCore>();
        stop_for(End::Idle, none, || panic!("rp1 was kept from memory"), print);
    }

    /// The first fails its test, the second passes, and the third can't be served.
    #[test]
    fn only_a_controller_that_passes_is_served() {
        let cores = [Core::new(), Core::new(), Core::new()];
        let started = cores.each_ref().map(start_core);
        let behinds = started.each_ref().map(|(_, behind)| *behind);
        let drivers = started.each_ref().map(|(driver, _)| driver.as_ref().unwrap());
        behinds.iter().for_each(|behind| _ = behind.machine.take());
        let is = |driver: &StartedCore, n: usize| core::ptr::eq(driver, drivers[n]);
        let registered = RefCell::new(vec![]);
        let test = |driver: &StartedCore| if is(driver, 0) { Err("no interrupt") } else { Ok(()) };
        let register = |driver: &StartedCore| {
            registered
                .borrow_mut()
                .push(drivers.iter().position(|one| core::ptr::eq(*one, driver)));
            if is(driver, 2) { Err("no room") } else { Ok(()) }
        };
        let mut lines = vec![];
        let print = &mut |line: fmt::Arguments<'_>| lines.push(line.to_string());
        test_each(drivers.into_iter().enumerate(), test, register, print);
        assert_eq!(registered.take(), [Some(1), Some(2)]);
        let cut_off = [Asked::Mask(31), Asked::Wake];
        assert_eq!(
            behinds.map(|behind| behind.machine.take()),
            [cut_off.to_vec(), vec![], cut_off.to_vec()]
        );
        assert_eq!(cores.each_ref().map(Core::is_running), [false, true, false]);
        assert_eq!(lines.len(), 4);
        assert!(lines[0].starts_with("self-test failed: controller 0: no interrupt: "));
        assert_eq!(lines[3], "controller 2 is not served to programs: no room");
    }

    /// The first was left with the memory that the second has now.
    #[test]
    fn a_controller_that_an_earlier_kernel_left_is_named() {
        for (left, is_named) in [
            (BLOCK_AT, true),
            (BLOCK_AT + BLOCK_LEN as u64 - 1, true),
            (BLOCK_AT + BLOCK_LEN as u64, false),
            (BLOCK_AT - 1, false),
            (0, false),
        ] {
            let cores = [Core::new(), Core::new()];
            let first = behind_left(&cores[0], left);
            let (_started, second) = start_core(&cores[1]);
            let mut lines = vec![];
            print_never_reset([first, second].into_iter(), &mut |line| {
                lines.push(line.to_string())
            });
            assert_eq!(lines.len(), usize::from(is_named), "{left:#x}");
            assert!(lines.iter().all(|line| line.starts_with("0: the firmware left it with 0x1")));
        }
    }

    /// The addresses are checked by literal ones too: the block's start, the third page for
    /// the events, the second for the commands, and the page after the devices' and the open
    /// endpoints' for the scratchpads' table.
    #[test]
    fn a_controller_starts_with_addresses_in_its_memory() {
        let core = Core::new();
        let (started, behind) = start_core(&core);
        assert!(started.is_ok() && core.is_running());
        let regs = &core.0.borrow().regs;
        assert_eq!((regs[&0x50], regs[&0x54]), (0x0160_0000, 0x10));
        assert_eq!((regs[&0x38], regs[&0x3c]), (0x0160_1001, 0x10));
        assert_eq!((regs[&(RUNTIME + 0x30)], regs[&(RUNTIME + 0x34)]), (0x0160_0800, 0x10));
        assert_eq!((regs[&(RUNTIME + 0x38)], regs[&(RUNTIME + 0x3c)]), (0x0160_2000, 0x10));
        let block = behind.block.get().unwrap();
        assert_eq!(block.read64(0), 0x10_0163_4000);
        let pads = [0x3_4000, 0x3_4008].map(|at| block.read64(at));
        assert_eq!(pads, [0x10_0163_5000, 0x10_0163_6000]);
    }

    /// Each register in turn reads as another address than the driver has written.
    #[test]
    fn a_controller_with_a_register_that_leads_outside_does_not_start() {
        for (reg, value) in [
            (0x50, 0x0150_0000),
            (0x50, 0x0163_7fc0),
            (0x54, 0),
            (0x54, 0x11),
            (RUNTIME + 0x28, 0),
            (RUNTIME + 0x28, 0x800),
            (RUNTIME + 0x30, 0x0163_8000),
            (RUNTIME + 0x34, 0),
            (RUNTIME + 0x38, 0x0163_8000),
            (RUNTIME + 0x3c, 0xf),
        ] {
            let core = Core::new();
            core.0.borrow_mut().spoils = Some((reg, value));
            let (started, behind) = start_core(&core);
            assert_eq!(started.err(), Some("the usb controller doesn't start"), "{reg:#x}");
            assert!(!core.is_running());
            assert!(
                !core.0.borrow().writes.iter().any(|(reg, value)| (*reg, value & 1) == (0x20, 1))
            );
            assert_eq!(behind.stage.load(Ordering::Relaxed), FAILED);
        }
    }

    /// Each address in memory in turn is changed to one just outside.
    #[test]
    fn addresses_in_memory_are_followed() {
        let core = Core::new();
        let (_started, behind) = start_core(&core);
        let block = behind.block.get().unwrap();
        assert_eq!(behind.check(), Ok(()));
        let end = BLOCK_AT + BLOCK_LEN as u64;
        for (at, value) in [
            (0x0000, end),
            (0x0000, 0),
            (0x0008, end - 0x40),
            (0x0200, BLOCK_AT - 0x40),
            (0x3_4000, end),
            (0x3_4000, BLOCK_AT + 0x3_5800),
            (0x3_4008, BLOCK_AT - 0x1000),
            (0x0800, end - 0x800),
            (0x0808, 0xffff),
            (0x0808, 0),
            (0x1ff0, end),
            (0x1ff8, 0),
        ] {
            let word = core::ptr::with_exposed_provenance_mut::<u64>(block.range.start + at);
            // SAFETY: the word is in the block, which nothing else uses now.
            let before = unsafe { word.replace(value) };
            assert!(behind.check().is_err(), "{at:#x}");
            // SAFETY: as before.
            unsafe { word.write(before) };
            assert_eq!(behind.check(), Ok(()));
        }
        for crcr in [0x0163_8001, 0x015f_f001] {
            behind.write32(0x38, crcr);
            assert!(behind.check().is_err());
        }
        behind.write32(0x38, 0x0160_1001);
        behind.write32(0x3c, 0);
        assert!(behind.check().is_err());
    }

    #[test]
    fn a_controller_without_memory_does_not_run() {
        let core = Core::new();
        let behind = behind(&core);
        behind.write32(0x20, 0b101);
        assert!(!core.is_running() && core.0.borrow().writes.is_empty());
        behind.write32(0x20, 0b10);
        assert_eq!(core.0.borrow().writes, [(0x20, 0b10)]);
    }

    /// It is told to stop at once, and is reset later, once.
    #[test]
    fn a_controller_that_fails_is_reset_in_two_steps() {
        let core = Core::new();
        let (_started, behind) = start_core(&core);
        core.0.borrow_mut().writes.clear();
        for _ in 0..2 {
            assert!(!behind.cut_off(), "it can't be sure yet");
            assert_eq!(behind.stage.load(Ordering::Relaxed), FAILED);
        }
        assert_eq!(core.0.borrow_mut().writes.split_off(0), [(0x20, 0); 2]);
        let wait = |_: u64, done: &mut dyn FnMut() -> bool| done();
        assert_eq!(behind.reset(&wait), Ok(()));
        assert_eq!(core.0.borrow().writes, [(0x20, 0b10)]);
        behind.stage.store(SETTLED, Ordering::Relaxed);
        behind.cut_off();
        assert_eq!(behind.stage.load(Ordering::Relaxed), SETTLED);
    }

    /// One that goes on running may not be given the reset, and one that is gone seems to be
    /// halted.  The limits are those that the documentation adds up.
    #[test]
    fn a_reset_that_is_not_certain_is_an_error() {
        let failures: [(fn(&mut Inner), &str, u64, usize); 3] = [
            (|inner| inner.never_halts = true, "it doesn't halt", 100_000_000, 0),
            (|inner| inner.is_gone = true, "it doesn't halt", 100_000_000, 0),
            (
                |inner| inner.never_resets = true,
                "the controller's reset doesn't finish",
                1_100_000_000,
                1,
            ),
        ];
        for (change, why, limit, resets) in failures {
            let core = Core::new();
            let (_started, behind) = start_core(&core);
            change(&mut core.0.borrow_mut());
            behind.cut_off();
            core.0.borrow_mut().writes.clear();
            let waited = Cell::new(0);
            let wait = |ns: u64, done: &mut dyn FnMut() -> bool| {
                waited.set(waited.get() + ns);
                done()
            };
            assert_eq!(behind.reset(&wait), Err(why));
            assert_eq!((waited.get(), core.0.borrow().writes.len()), (limit, resets));
        }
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
                format!("{n}: firmware left: dcbaap 0x103b400000"),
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
            lines[1..6],
            [
                "firmware left: usbcmd 0x0000040d, usbsts 0x00000000, config 0x00000000",
                "firmware left: dcbaap 0x103b400000",
                "firmware left: port 1: portsc 0x0e000603, connected, speed 1 (full), enabled",
                "firmware left: port 2: portsc 0x0e0002a0, not connected",
                "phys before: usb2 0x00002540 0x00002540, superspeed 0x010e0002",
            ]
        );
        assert_eq!(lines[6..8], ["it was running, and was stopped", "resetting"]);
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
            let (mut rp1, board) = board_with([Model::new(KEYBOARD), Model::new(NOTHING)]);
            let checks = Cell::new(0);
            let bus_error = || checks.replace(checks.get() + 1) >= first;
            let mut lines = vec![];
            let print = &mut |line: fmt::Arguments<'_>| lines.push(line.to_string());
            look(&dt, &mut rp1, &wait_on(&board), &bus_error, print);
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
