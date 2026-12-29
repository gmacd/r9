//! The driver of one controller: its start, its commands and its events.
//!
//! The machine finds the controller and gives it as a [`Host`]: its registers, and a way
//! to cut it off from memory.  Once the controller is reset the machine allocates the one
//! block of memory that it shares with the driver, and connects its interrupt to
//! [`Controller::interrupt`].  Nothing is allocated after that: the block has the rings and
//! contexts of [`DEVICES`] devices and [`PIPES`] open interrupt endpoints.
//!
//! # Locks
//!
//! Each comes before those after it, and nobody needs two of a kind at once but of gates.
//!
//! - The turn of an open interrupt endpoint, and that of the root hub's changes, are
//!   sleeping locks held by the process that reads or writes there.
//! - `resets` is a sleeping lock, which a reset of any port waits its turn at.  Who has it waits a
//!   bounded time at `unclaimed` for the device at the port that was reset last.
//! - `fresh` is a sleeping lock, held to reset a port and to give a device its address, since
//!   only one device on the whole bus may answer without one (4.5.3).  A hub is asked for the
//!   reset of its port under it, and for that of another port to be turned off.
//! - A device's `gate` is a sleeping lock, held for a control transfer and for whatever
//!   changes the device or its endpoints.  Its slot and memory don't change under a holder.
//!   Who has the gate of a device may take that of a hub which leads to it, and never the other
//!   way round.
//! - `turn` is a sleeping lock, held by the process whose command is on the ring, from
//!   before it writes the command until it has the result.  So there is one command at a
//!   time.  It also covers the input context, which is the only one, and the reset of a root
//!   port.
//! - The process table lock, of a process that goes to sleep or is woken.
//! - `state` is an interrupt-masking lock on all rings, the command that is waited for, the
//!   ports, the devices, the counts, and whether the controller has failed.  Every access
//!   to the rings is under it, and so are the registers that go with them.  It is a leaf.
//!
//! The interrupt handler takes `state` alone, for all that it does with the controller, and
//! releases it before it wakes anyone or calls the [`Host`].  Handlers on two CPUs
//! therefore take turns, and the second finds what the first left.  None of this relies on
//! there being one CPU.
//!
//! No transfer is waited for under `turn`, so a device that doesn't answer holds up only who
//! uses that device.  A hub that doesn't holds up who uses it or gives up what is behind it, and
//! under `fresh` who resets a port or adds a device.  So its requests have a short limit, and it
//! is given up after the first of the driver's own that exceeds that.  The command that gives a
//! device its address runs under `fresh` too, so a device for which it hangs, at any hub, holds up
//! a new one elsewhere for [`Limits::address_ms`] at each try: 5 s on the board.
//!
//! `fresh` is free between a reset and the message that adds the device, which is up to a program.
//! A reset at another hub would turn off the port that was just reset, so it waits for that
//! message, holding `resets` only, and no longer than the program may reasonably take.
//!
//! # A wait that nothing interrupts
//!
//! A process waits for `turn`, and for its own command, whatever happens to it.  A command
//! can't be taken back without an abort, which would harm nobody else but takes as long as
//! the command, and a process that dies needs commands to give a device's memory back.  A
//! controller that works needs microseconds, or for an address as long as the device takes,
//! which it bounds itself.  One that doesn't is given up after one command and its abort.  If
//! it stops the command, the next has its own limit; if it doesn't, it has failed, and all
//! who wait for `turn` get the error at once.  So only a broken controller holds a process
//! for long, and never without an end.
//!
//! # Waiting
//!
//! A command is written and announced in one hold of `state`, so its completion is only
//! seen by who takes `state` later.  Who does so notes the completion there and then wakes
//! the process.  The process tests for the note under the process table lock, which the
//! wakeup takes too: either it sees the note, or it is asleep when the wakeup comes.
//! Transfers and port changes work in the same way.
//!
//! No wait for a command or a control transfer is without an end.  The process looks at the
//! controller itself every [`LOOK_MS`], which finds a controller that failed without an
//! interrupt, and events whose interrupt is late or lost.  After its limit a command is
//! aborted (4.6.1.2), and if the controller doesn't stop within [`Limits::abort_ms`], it has
//! failed.  A read of an interrupt endpoint or of the hub's changes may wait for ever, as a
//! keyboard may have nothing to say.  It sleeps until something wakes it and looks at
//! nothing, so that an idle keyboard costs nothing.
//!
//! # Failure
//!
//! A controller has failed when its registers read as all ones, when it says so (HSE or
//! HCE), when it is halted, when it doesn't stop its commands, and when it finishes none
//! of many.  That is noted in `state` and never taken back.  The process that waits is
//! woken with an error, every later command gets the same error at once, and
//! [`Host::cut_off`] is called once.  Then everyone who waits for anything is woken.
//!
//! Who notes the failure calls that, with no lock held.  So on another CPU a command may
//! return its error before the controller is kept from memory.  Memory that a failed
//! controller was given may be used for something else only once
//! [`Controller::is_cut_off`] is true.  A machine that can't tell at once says it later,
//! with [`Controller::confirm_cut_off`].
//!
//! # A command that was given up
//!
//! A completion names its command by address alone, and one for a command that was given
//! up may still come, if the ring of events was full.  It must not pass for that of a
//! later command at the same place.  The controller tells of its commands in their
//! order, so once any completion is matched, none of an earlier command can follow.  Until
//! then every command is given up in turn, each starts the ring at another place, and
//! after [`STARTS`] of them the controller has failed, before a place comes round again.

use super::context::INPUT_LEN;
use super::device::{self, DEVICE_LEN, DEVICES, Device, Gate, Gone, PIPE_LEN, PIPES, Pipe, Turn};
use super::hub::{Hub, HubGate};
use super::ring::{CommandRing, EventRing, RING_LEN, STARTS, TRBS, Trb};
use super::{
    CONFIG, CONFIG_SLOTS, CRCR, CRCR_ABORT, CRCR_RUNNING, Capabilities, DBOFF, DBOFF_RESERVED,
    DCBAAP, ERDP, ERDP_BUSY, ERSTBA, ERSTSZ, ERSTSZ_SIZE, IMAN, IMAN_ENABLE, IMAN_PENDING, IMOD,
    NO_ANSWER, PAGESIZE, PORTSC_POWER, RTSOFF, RTSOFF_RESERVED, RUNTIME_LEN, USBCMD,
    USBCMD_INTERRUPTER, USBCMD_INTERRUPTS, USBCMD_RESET, USBCMD_RUN, USBSTS,
    USBSTS_CONTROLLER_ERROR, USBSTS_HALTED, USBSTS_INTERRUPT, USBSTS_MEMORY_ERROR,
    USBSTS_NOT_READY, page_size, portsc, portsc_with_power,
};
use crate::Result;
use crate::dma::{Registers, Shared};
use crate::mcslock::IrqLock;
use crate::mem::PAGE_SIZE_4K;
use crate::qlock::QLock;
use crate::sleep::Rendez;
use crate::usb::Socket;
use alloc::boxed::Box;

/// The error string for a command that the controller didn't finish in time.
pub const ERR_TIMEOUT: &str = "the usb controller didn't finish a command";

/// The error strings for a controller that failed.
pub const ERR_GONE: &str = "the usb controller doesn't answer any more";
pub const ERR_MEMORY: &str = "the usb controller failed to access memory";
pub const ERR_INTERNAL: &str = "the usb controller failed inside";
pub const ERR_HALTED: &str = "the usb controller has halted";
pub const ERR_STUCK: &str = "the usb controller doesn't stop its commands";
pub const ERR_SILENT: &str = "the usb controller finishes no commands";

/// The error string for a controller that names a slot beyond its last.
pub const ERR_SLOT: &str = "the usb controller names a slot that it doesn't have";

/// The completion code of a command that succeeded (6.4.5).
pub const SUCCESS: u8 = 1;

/// How long a process waits before it looks at the controller itself.
pub const LOOK_MS: u64 = 100;

/// The completion codes of an event ring that was full, of the ring of commands having
/// stopped, and of a command that was aborted (6.4.5).
const RING_FULL: u8 = 21;
const RING_STOPPED: u8 = 24;
const ABORTED: u8 = 25;

/// The types of TRBs (6.4.6).
const ENABLE_SLOT: u32 = 9;
const DISABLE_SLOT: u32 = 10;
const ADDRESS_DEVICE: u32 = 11;
const CONFIGURE_ENDPOINT: u32 = 12;
const EVALUATE_CONTEXT: u32 = 13;
const RESET_ENDPOINT: u32 = 14;
const STOP_ENDPOINT: u32 = 15;
const SET_DEQUEUE: u32 = 16;
const NO_OP: u32 = 23;
const TRANSFER: u32 = 32;
const COMMAND_COMPLETION: u32 = 33;
const PORT_STATUS_CHANGE: u32 = 34;
const HOST_CONTROLLER: u32 = 37;

/// Where a command has the endpoint and the slot, and the sign with Configure Endpoint that
/// all endpoints are dropped.
const ENDPOINT_SHIFT: u32 = 16;
const SLOT_SHIFT: u32 = 24;
const DROP_ALL: u32 = 1 << 9;

/// Where the parts of the shared memory are.  A page has the device contexts' addresses
/// (6.1), one for each slot after one for the scratchpads, and the one entry of the
/// segment table (6.5).  Then come the rings, the input context, the memory of the devices
/// and that of the open interrupt endpoints, and from the controller's first page after
/// them the addresses of the scratchpads (6.6), and those.
const CONTEXTS: usize = 0;
const SEGMENTS: usize = PAGE_SIZE_4K / 2;
const COMMANDS: usize = PAGE_SIZE_4K;
const EVENTS: usize = COMMANDS + RING_LEN;
pub(super) const INPUT: usize = EVENTS + RING_LEN;
const DEVICE_MEMORY: usize = INPUT + PAGE_SIZE_4K;
const PIPE_MEMORY: usize = DEVICE_MEMORY + DEVICES * DEVICE_LEN;
const SCRATCHPADS: usize = PIPE_MEMORY + PIPES * PIPE_LEN;

/// The bytes of an address in memory.
const ADDRESS_LEN: usize = 8;
const _: () = assert!(CONTEXTS + 256 * ADDRESS_LEN <= SEGMENTS && RING_LEN == PAGE_SIZE_4K);
const _: () = assert!(INPUT_LEN <= PAGE_SIZE_4K);

/// Where the memory of the device at the place `n` is, and that of an open endpoint.
pub(super) const fn device_memory(n: usize) -> usize {
    DEVICE_MEMORY + n * DEVICE_LEN
}

pub(super) const fn pipe_memory(n: usize) -> usize {
    PIPE_MEMORY + n * PIPE_LEN
}

/// The ports a controller can have, as bits.
pub(super) type PortSet = [u32; 8];

/// Waits until a condition is true, for some nanoseconds at most, and returns whether it
/// became so.
pub type Wait<'a> = dyn Fn(u64, &mut dyn FnMut() -> bool) -> bool + 'a;

/// The machine's side of a controller.
pub trait Host: Registers {
    /// Keep the controller from memory, now that it has failed.  This is called once, by
    /// an interrupt handler or a process, with no lock held that an interrupt handler takes.
    /// A process may hold the turn for commands and the gate of a device, so this may not wait
    /// for either.  Returns whether the controller is certain not to use memory any more.
    fn cut_off(&self) -> bool;
}

/// How long the machine lets a controller take.
///
/// The start waits at most five times for `start_ns`, before any process needs to run: for
/// the controller to be ready, to halt, to reset itself, to be ready again and to run.  A
/// command and its abort come on top, `command_ms` and `abort_ms`, in the process that
/// asks for them, and only there.  `address_ms` is for the command that gives a device its
/// address, which waits for the device.
#[derive(Clone, Copy)]
pub struct Limits {
    pub start_ns: u64,
    pub command_ms: u64,
    pub address_ms: u64,
    pub abort_ms: u64,
}

/// A command (6.4.3).
#[derive(Clone, Copy)]
pub struct Command(Trb);

impl Command {
    /// Does nothing but complete (4.6.2).
    pub const NO_OP: Self = Self::new(NO_OP, 0);

    /// Finds a free slot (4.6.3).  USB 2 has the slot type 0.
    pub(super) const ENABLE_SLOT: Self = Self::new(ENABLE_SLOT, 0);

    const fn new(kind: u32, parameter: u64) -> Self {
        Self(Trb { parameter, status: 0, control: Trb::control_of(kind) })
    }

    const fn with(mut self, bits: u32) -> Self {
        self.0.control |= bits;
        self
    }

    const fn of_slot(self, slot: u8) -> Self {
        self.with((slot as u32) << SLOT_SHIFT)
    }

    const fn of_endpoint(self, slot: u8, index: u8) -> Self {
        self.of_slot(slot).with((index as u32) << ENDPOINT_SHIFT)
    }

    /// Lets a slot go, after which the controller no longer uses its memory (4.6.4).
    pub(super) const fn disable_slot(slot: u8) -> Self {
        Self::new(DISABLE_SLOT, 0).of_slot(slot)
    }

    /// Gives a device its address (4.6.5), with the input context at `input`.
    pub(super) const fn address(slot: u8, input: u64) -> Self {
        Self::new(ADDRESS_DEVICE, input).of_slot(slot)
    }

    /// Adds and drops endpoints (4.6.6).
    pub(super) const fn configure(slot: u8, input: u64) -> Self {
        Self::new(CONFIGURE_ENDPOINT, input).of_slot(slot)
    }

    /// Drops all endpoints but endpoint 0.  The controller has to ignore `input` (6.4.3.5), but
    /// one that looks at it finds an address that it may use.
    pub(super) const fn deconfigure(slot: u8, input: u64) -> Self {
        Self::new(CONFIGURE_ENDPOINT, input).of_slot(slot).with(DROP_ALL)
    }

    /// Changes the packets of endpoint 0 (4.6.7).
    pub(super) const fn evaluate(slot: u8, input: u64) -> Self {
        Self::new(EVALUATE_CONTEXT, input).of_slot(slot)
    }

    /// Takes a halted endpoint to where it is stopped (4.6.8).
    pub(super) const fn reset_endpoint(slot: u8, index: u8) -> Self {
        Self::new(RESET_ENDPOINT, 0).of_endpoint(slot, index)
    }

    /// Stops a running endpoint (4.6.9).
    pub(super) const fn stop_endpoint(slot: u8, index: u8) -> Self {
        Self::new(STOP_ENDPOINT, 0).of_endpoint(slot, index)
    }

    /// Has a stopped endpoint go on at `position`, which has the cycle state in bit 0
    /// (4.6.10).
    pub(super) const fn set_dequeue(slot: u8, index: u8, position: u64) -> Self {
        Self::new(SET_DEQUEUE, position).of_endpoint(slot, index)
    }
}

/// How a command ended.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Completion {
    /// The completion code, [`SUCCESS`] or an error (6.4.5).
    pub code: u8,

    /// The slot that the controller names, no higher than it has, or 0.
    pub slot: u8,
}

/// What has happened since the start.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Counts {
    /// The calls of [`Controller::interrupt`].
    pub interrupts: usize,

    /// The commands whose completion a waiting process found before the interrupt did.
    pub found_late: usize,

    /// The events for nothing that is known, such as a command that was given up.
    pub dropped: usize,

    /// How often the ring of events was full.
    pub full: usize,
}

/// The command on the ring.
#[derive(Clone, Copy, PartialEq)]
enum Pending {
    None,

    /// The controller has it, at this address.
    Posted(u64),
    Done(Completion),
}

pub(super) struct State {
    commands: CommandRing,
    events: EventRing,
    pending: Pending,
    pub hub: Hub,

    /// The port of a hub that was reset last, if the device there has no address.  Such a root
    /// port is known by its register.
    pub unaddressed: Option<Socket>,

    /// The port that was reset last, at any hub, unless its program has gone on to another.
    pub claim: Option<Socket>,
    pub devices: Box<[Device]>,
    pub pipes: Box<[Pipe]>,
    pub counts: Counts,
    pub failure: Option<&'static str>,
    pub is_cut_off: bool,

    /// Who has to be woken once `state` is released.
    pub wakes: Wakes,

    /// The commands given up since the last completion that was matched.
    given_up: usize,
}

impl State {
    /// The controller has failed, which loses every device, and is certain not to use memory
    /// any more if `is_cut_off`.  Who said so once isn't contradicted by who says it later.
    fn has_failed(&mut self, is_cut_off: bool) {
        self.is_cut_off |= is_cut_off;
        self.lose_all();
        self.hub.has_gone_devices = true;
        self.wakes = Wakes::ALL;
    }
}

/// Who sleeps for what has happened: a bit for each device whose control transfer is over,
/// and for each open endpoint, and whether the reader of the hub's changes does.
#[derive(Clone, Copy, Default)]
pub(super) struct Wakes {
    pub devices: u32,
    pub pipes: u32,
    pub hub: bool,
}

impl Wakes {
    const ALL: Self = Self { devices: !0, pipes: !0, hub: true };
}

const _: () = assert!(DEVICES <= 32 && PIPES <= 32);

/// Where the registers are that are not the capability registers.
#[derive(Clone, Copy)]
struct Spaces {
    operational: usize,
    runtime: usize,
    doorbells: usize,
}

impl Spaces {
    /// The places that the controller gives, if they are within its `len` bytes of
    /// registers.
    fn new(regs: &impl Registers, len: usize, capabilities: &Capabilities) -> Result<Self> {
        let spaces = Self {
            operational: capabilities.operational,
            runtime: (regs.read32(RTSOFF) & !RTSOFF_RESERVED) as usize,
            doorbells: (regs.read32(DBOFF) & !DBOFF_RESERVED) as usize,
        };
        let ports_end = spaces.operational + portsc(capabilities.ports) + size_of::<u32>();
        let doorbells_end =
            spaces.doorbells + size_of::<u32>() * (usize::from(capabilities.slots) + 1);
        if spaces.runtime < spaces.operational || spaces.doorbells < spaces.operational {
            return Err("the usb controller's registers overlap");
        }
        if ports_end.max(spaces.runtime + RUNTIME_LEN).max(doorbells_end) > len {
            return Err("the usb controller has registers beyond their end");
        }
        Ok(spaces)
    }
}

/// How much memory a controller needs, all of it starting at a multiple of its page.
#[derive(Clone, Copy)]
struct Layout {
    page: usize,
    scratchpads: usize,

    /// Where the first scratchpad is.
    buffers: usize,
    len: usize,
}

impl Layout {
    fn new(pagesize: u32, scratchpads: u16) -> Result<Self> {
        let page = page_size(pagesize).ok_or("the usb controller has no page size")?;
        let scratchpads = usize::from(scratchpads);
        if scratchpads * ADDRESS_LEN > page {
            return Err("the usb controller wants too many scratchpads");
        }
        let array = SCRATCHPADS.next_multiple_of(page);
        let buffers = if scratchpads == 0 { SCRATCHPADS } else { array + page };
        Ok(Self { page, scratchpads, buffers, len: buffers + scratchpads * page })
    }

    /// Check that the controller can use the memory that the machine gave.
    fn check(&self, memory: &Shared, has_wide_addresses: bool) -> Result<()> {
        let start = memory.address(0);
        if memory.size() < self.len || !start.is_multiple_of(self.page as u64) {
            return Err("the usb controller's memory is too small or not aligned");
        }
        let end = start.checked_add(self.len as u64).ok_or("no such memory")?;
        if !has_wide_addresses && end > 1 << 32 {
            return Err("the usb controller can't address its memory");
        }
        Ok(())
    }

    /// Fill the memory for a controller that hasn't started.
    fn fill(&self, memory: &Shared) {
        memory.clear();
        let array = SCRATCHPADS.next_multiple_of(self.page);
        if self.scratchpads > 0 {
            memory.write(CONTEXTS, memory.address(array));
        }
        for n in 0..self.scratchpads {
            memory.write(array + n * ADDRESS_LEN, memory.address(self.buffers + n * self.page));
        }
        memory.write(SEGMENTS, memory.address(EVENTS));
        memory.write(SEGMENTS + ADDRESS_LEN, TRBS as u32);
    }
}

/// Write a register of 64 bits, the low half first (5.1).  A controller may take the new
/// value only when the high half is written, as QEMU's does.
fn write64(regs: &impl Registers, reg: usize, value: u64) {
    regs.write32(reg, value as u32);
    regs.write32(reg + 4, (value >> 32) as u32);
}

/// Give a controller that was just reset the ring of events: the address of the segment
/// table, which has one entry, and the `position` of the first event.
///
/// RP1's reads the table when the low half of its address is written, so the high half
/// must be there by then.  QEMU's reads it when the high half is written, and fails if the
/// address is only half there.  Neither reads it while its size is 0, as after the reset.
/// So the high half is written before the size, and again after the low half.
fn write_segment_table(regs: &impl Registers, runtime: usize, address: u64, position: u64) {
    regs.write32(runtime + ERSTBA + 4, (address >> 32) as u32);
    let sizes = regs.read32(runtime + ERSTSZ) & !ERSTSZ_SIZE;
    regs.write32(runtime + ERSTSZ, sizes | 1);
    write64(regs, runtime + ERDP, position);
    regs.barrier();
    write64(regs, runtime + ERSTBA, address);
}

/// One controller, which runs.
pub struct Controller<H> {
    pub(super) host: H,
    pub(super) memory: Shared,
    pub(super) capabilities: Capabilities,
    spaces: Spaces,
    pub(super) limits: Limits,

    /// The ports that speak USB 2.  The others are left alone.
    pub(super) usb2_ports: PortSet,

    /// The reserved bits of IMAN, which a write has to keep.
    iman_kept: u32,
    pub(super) resets: QLock<()>,
    pub(super) unclaimed: Rendez,
    pub(super) fresh: QLock<()>,
    pub(super) turn: QLock<()>,
    pub(super) state: IrqLock<State>,

    /// Where the process that has the turn sleeps.
    pub(super) done: Rendez,

    /// The locks and sleep points of the devices, the open endpoints and the root hub.
    pub(super) gates: Box<[Gate]>,
    pub(super) turns: Box<[Turn]>,
    pub(super) hub_gate: HubGate,
}

impl<H: Host> Controller<H> {
    /// Reset and start the controller behind `host`, which has `len` bytes of registers.
    ///
    /// `prepare` is called once, when the controller is reset.  It has to give the
    /// controller access to memory, and to return that many bytes of it, which are the
    /// controller's for good.  They start at a multiple of 4 KiB, or of the controller's own
    /// page size if that is larger.  After an error the controller is halted, or cut off.
    ///
    /// The controller may interrupt before this returns.  So once its interrupt leads to
    /// [`Controller::interrupt`], the machine calls that once itself.
    pub fn start(
        host: H,
        len: usize,
        limits: Limits,
        wait: &Wait<'_>,
        prepare: impl FnOnce(&H, usize) -> Result<Shared>,
    ) -> Result<Self> {
        let capabilities = Capabilities::read(|reg| host.read32(reg))?;
        if capabilities.slots == 0 || capabilities.interrupters == 0 {
            return Err("the usb controller has no slots or no interrupter");
        }
        let spaces = Spaces::new(&host, len, &capabilities)?;
        let starting = Starting { regs: &host, spaces, wait, limit_ns: limits.start_ns };
        starting.reset()?;

        let mut usb2_ports = [0; 8];
        for port in capabilities
            .protocols(len, |reg| host.read32(reg))
            .filter(|protocol| protocol.major == 2)
            .flat_map(|protocol| protocol.ports())
        {
            usb2_ports[usize::from(port / 32)] |= 1 << (port % 32);
        }
        if usb2_ports == [0; 8] {
            return Err("the usb controller names no usb 2 ports");
        }

        let pagesize = host.read32(spaces.operational + PAGESIZE);
        let layout = Layout::new(pagesize, capabilities.scratchpads)?;
        let memory = prepare(&host, layout.len)?;
        layout.check(&memory, capabilities.has_wide_addresses)?;
        layout.fill(&memory);
        let commands = CommandRing::new(&memory, COMMANDS);
        let events = EventRing::new(EVENTS);
        let iman = spaces.runtime + IMAN;
        let iman_kept = host.read32(iman) & !(IMAN_PENDING | IMAN_ENABLE);

        starting.set(CONFIG, CONFIG_SLOTS, capabilities.slots.into());
        write64(&host, spaces.operational + DCBAAP, memory.address(CONTEXTS));
        write64(&host, spaces.operational + CRCR, commands.position(&memory));
        let table = memory.address(SEGMENTS);
        write_segment_table(&host, spaces.runtime, table, events.position(&memory));
        host.write32(spaces.runtime + IMOD, 0);
        host.write32(iman, iman_kept | IMAN_ENABLE);
        if let Err(err) = starting.run() {
            host.cut_off();
            return Err(err);
        }

        let state = State {
            commands,
            events,
            pending: Pending::None,
            hub: Hub::new(),
            unaddressed: None,
            claim: None,
            devices: (0..DEVICES).map(|_| Device::new()).collect(),
            pipes: (0..PIPES).map(|_| Pipe::new()).collect(),
            wakes: Wakes::default(),
            counts: Counts::default(),
            failure: None,
            is_cut_off: false,
            given_up: 0,
        };
        let controller = Self {
            host,
            memory,
            capabilities,
            spaces,
            limits,
            usb2_ports,
            iman_kept,
            resets: QLock::new(()),
            unclaimed: Rendez::new(),
            fresh: QLock::new(()),
            turn: QLock::new(()),
            state: IrqLock::new("xhci", state),
            done: Rendez::new(),
            gates: (0..DEVICES).map(|_| Gate::new()).collect(),
            turns: (0..PIPES).map(|_| Turn::new()).collect(),
            hub_gate: HubGate::new(),
        };
        controller.power_ports();
        Ok(controller)
    }

    /// Power the USB 2 ports that the reset left without (4.19.4).
    fn power_ports(&self) {
        for port in (1..=self.capabilities.ports).filter(|port| self.is_usb2(*port)) {
            let reg = self.spaces.operational + portsc(port);
            let value = self.host.read32(reg);
            if value & PORTSC_POWER == 0 {
                self.host.write32(reg, portsc_with_power(value, true));
            }
        }
    }

    pub fn host(&self) -> &H {
        &self.host
    }

    pub fn capabilities(&self) -> &Capabilities {
        &self.capabilities
    }

    pub fn counts(&self) -> Counts {
        self.state.with_leaf(|state| state.counts)
    }

    /// Why the controller failed, if it has.
    pub fn failure(&self) -> Option<&'static str> {
        self.state.with_leaf(|state| state.failure)
    }

    /// Whether the controller has failed and is certain not to use memory any more.  What
    /// it was given may be freed only then, not as soon as a command returns an error.
    pub fn is_cut_off(&self) -> bool {
        self.state.with_leaf(|state| state.is_cut_off)
    }

    /// Take the machine's word that a controller which has failed is certain not to use
    /// memory any more, after [`Host::cut_off`] couldn't say so yet.  It may come before
    /// that has returned, on another CPU.  Does nothing for one that hasn't failed.
    ///
    /// The memory of all devices is given back here, as nobody else may use this controller
    /// again.  That waits for the gate of each device, until who used it has found out.  So only
    /// a process may call this, and never one that holds a gate or the turn, as it would wait
    /// for itself.  [`Host::cut_off`] may not call it either: that runs in an interrupt handler
    /// or in a process that may hold both.
    pub fn confirm_cut_off(&self) {
        let has_failed = self.state.with_leaf(|state| {
            let has_failed = state.failure.is_some();
            if has_failed {
                state.has_failed(true);
            }
            has_failed
        });
        if has_failed {
            self.tell(false);
            self.let_go(Gone::All);
        }
    }

    /// Give up a controller that the machine doesn't want to use, as if it had failed for
    /// `why`.  Does nothing for one that has failed already.
    pub fn stop(&self, why: &'static str) {
        let has_failed = self.state.with_leaf(|state| {
            let is_new = state.failure.is_none();
            if is_new {
                self.fail(state, why);
            }
            is_new
        });
        self.tell(has_failed);
    }

    pub(super) fn is_usb2(&self, port: u8) -> bool {
        self.usb2_ports[usize::from(port / 32)] & 1 << (port % 32) != 0
    }

    /// Where the PORTSC of `port` is, which must be one that the controller has.
    pub(super) fn portsc(&self, port: u8) -> usize {
        self.spaces.operational + portsc(port)
    }

    /// Tell the controller that an endpoint has something to do (5.6).
    pub(super) fn ring_doorbell(&self, slot: u8, index: u8) {
        self.host.barrier();
        let reg = self.spaces.doorbells + size_of::<u32>() * usize::from(slot);
        self.host.write32(reg, index.into());
    }

    /// Put the address of a slot's device context where the controller finds it, or 0.
    pub(super) fn set_context(&self, slot: u8, address: u64) {
        self.memory.write(CONTEXTS + ADDRESS_LEN * usize::from(slot), address);
    }

    /// Take the controller's interrupt.  One for nothing does no harm.
    pub fn interrupt(&self) {
        let has_failed = self.state.with_leaf(|state| {
            state.counts.interrupts += 1;
            self.look(state)
        });
        self.tell(has_failed);
    }

    /// Wake those who wait for what has happened, and cut off a controller that
    /// `has_failed` just now.  Then all are woken, after it is known whether memory can be
    /// given back.
    pub(super) fn tell(&self, has_failed: bool) {
        if has_failed {
            let is_cut_off = self.host.cut_off();
            self.state.with_leaf(|state| state.has_failed(is_cut_off));
        }
        self.done.wakeup();
        let wakes = self.state.with_leaf(|state| core::mem::take(&mut state.wakes));
        let is_in = |set: u32, n: usize| set & 1 << n != 0;
        for (_, gate) in (0..).zip(&self.gates).filter(|(n, _)| is_in(wakes.devices, *n)) {
            gate.done.wakeup();
        }
        for (_, turn) in (0..).zip(&self.turns).filter(|(n, _)| is_in(wakes.pipes, *n)) {
            turn.ready.wakeup();
        }
        if wakes.hub {
            self.hub_gate.changed.wakeup();
        }
    }

    /// Note that the controller, which hadn't failed before, has failed now.
    fn fail(&self, state: &mut State, why: &'static str) {
        state.failure = Some(why);
        if why != ERR_GONE {
            self.host.write32(self.spaces.operational + USBCMD, 0);
        }
    }

    /// Look at the controller, and take the events that there are.  Returns whether it
    /// has failed just now.
    ///
    /// The read of the status comes first.  On PCI it also has the events arrive that the
    /// controller wrote before it.  The pending bits are cleared before the events are
    /// taken, and the sign that a handler is busy after that, so that an event which comes
    /// meanwhile interrupts again (4.17.2).  If the events come faster than they are
    /// taken, the rest is left for that interrupt.  The same position isn't written twice
    /// (4.9.4), unless that is what clears the sign.
    fn look(&self, state: &mut State) -> bool {
        if state.failure.is_some() {
            return false;
        }
        let status = self.spaces.operational + USBSTS;
        if let Err(why) = check_status(self.host.read32(status)) {
            self.fail(state, why);
            return true;
        }
        self.host.write32(status, USBSTS_INTERRUPT);
        let iman = self.spaces.runtime + IMAN;
        self.host.write32(iman, self.iman_kept | IMAN_ENABLE | IMAN_PENDING);
        self.host.barrier();
        let (mut taken, mut released) = (0, 0);
        while taken < TRBS
            && let Some(event) = state.events.take(&self.host, &self.memory)
        {
            self.take_event(state, event);
            taken += 1;
            if taken == TRBS / 2 {
                self.release_events(state, 0);
                released = taken;
            }
        }
        let erdp = self.spaces.runtime + ERDP;
        if taken > released || self.host.read32(erdp) & ERDP_BUSY != 0 {
            self.release_events(state, ERDP_BUSY);
        }
        false
    }

    /// Give the controller the room of the events taken, with `flags` in the lower bits.
    fn release_events(&self, state: &State, flags: u32) {
        self.host.barrier();
        let position = state.events.position(&self.memory);
        write64(&self.host, self.spaces.runtime + ERDP, position | u64::from(flags));
    }

    /// Note what an event says.  Its fields are the controller's word, and choose nothing
    /// before they are checked.
    fn take_event(&self, state: &mut State, event: Trb) {
        let code = (event.status >> 24) as u8;
        match event.kind() {
            COMMAND_COMPLETION if code == RING_STOPPED => {}
            COMMAND_COMPLETION if state.pending == Pending::Posted(event.parameter & !0xf) => {
                let slot = (event.control >> 24) as u8;
                state.pending = Pending::Done(Completion { code, slot });
                state.given_up = 0;
            }
            PORT_STATUS_CHANGE => {
                let port = (event.parameter >> 24) as u8;
                if self.is_usb2(port) {
                    self.look_at_port(state, port);
                } else if port == 0 || port > self.capabilities.ports {
                    state.counts.dropped += 1;
                }
            }
            HOST_CONTROLLER if code == RING_FULL => {
                state.counts.full += 1;
                self.look_at_ports(state);
            }
            TRANSFER => {
                let (slot, index) = ((event.control >> 24) as u8, (event.control >> 16) as u8);
                let ended = device::Ended {
                    address: event.parameter,
                    code,
                    left: (event.status & 0xff_ffff) as usize,
                };
                if !state.end_transfer(slot, index & 0x1f, ended) {
                    state.counts.dropped += 1;
                }
            }
            _ => state.counts.dropped += 1,
        }
    }

    /// Give the controller `command`, and sleep until it has done it.  An error means that
    /// the controller has failed, or didn't finish the command in time; then it isn't
    /// known whether the command had an effect.  A process has to run.
    pub fn command(&self, command: Command) -> Result<Completion> {
        self.turn.with(|_| self.run(command, self.limits.command_ms))
    }

    /// Do `count` commands that do nothing, and check that an interrupt came for each.
    ///
    /// The process may find a completion before the interrupt does, if that is only
    /// late.  That is no error here: the check waits until the interrupt has come too.
    ///
    /// A lost interrupt can't be told from a late one but by time.  So an interrupt that
    /// comes more than [`Limits::command_ms`] after its completion was found is an error
    /// here, though nothing is wrong.  On an emulator with several CPUs that takes a host
    /// which holds up one of them, and not the others, for that long.
    pub fn test(&self, count: usize) -> Result<()> {
        self.turn.with(|_| {
            for _ in 0..count {
                let before = self.counts().interrupts;
                if self.run(Command::NO_OP, self.limits.command_ms)?.code != SUCCESS {
                    return Err("the usb controller refuses a command that does nothing");
                }
                let has_come = || self.counts().interrupts != before;
                if !self.done.tsleep(has_come, self.limits.command_ms) {
                    return Err("the usb controller finished a command without an interrupt");
                }
            }
            Ok(())
        })
    }

    /// Do as [`Controller::command`] does, with the turn taken, and with a limit of
    /// `limit_ms`.
    pub(super) fn run(&self, command: Command, limit_ms: u64) -> Result<Completion> {
        self.state.with_leaf(|state| {
            if let Some(why) = state.failure {
                return Err(why);
            }
            let address = state.commands.push(&self.host, &self.memory, command.0);
            state.pending = Pending::Posted(address);
            self.host.barrier();
            self.host.write32(self.spaces.doorbells, 0);
            Ok(())
        })?;
        let is_over =
            |state: &State| state.failure.is_some() || matches!(state.pending, Pending::Done(_));
        if !self.sleep_until(&self.done, limit_ms, is_over) {
            self.abort();
        }
        let (pending, failure) = self.state.with_leaf(|state| {
            (core::mem::replace(&mut state.pending, Pending::None), state.failure)
        });
        match pending {
            Pending::Done(Completion { code: ABORTED, .. }) => Err(ERR_TIMEOUT),
            Pending::Done(completion) if completion.slot <= self.capabilities.slots => {
                Ok(completion)
            }
            Pending::Done(_) => Err(ERR_SLOT),
            _ => Err(failure.unwrap_or(ERR_TIMEOUT)),
        }
    }

    /// Sleep at `point` until `is_over`, and look at the controller every [`LOOK_MS`]
    /// meanwhile.  Returns false if that takes more than `limit_ms`.
    pub(super) fn sleep_until(
        &self,
        point: &Rendez,
        limit_ms: u64,
        is_over: impl Fn(&State) -> bool,
    ) -> bool {
        let is_over = || self.state.with_leaf(|state| is_over(state));
        let mut left_ms = limit_ms;
        while left_ms > 0 {
            let ms = left_ms.min(LOOK_MS);
            if point.tsleep(is_over, ms) {
                return true;
            }
            self.look_late();
            left_ms -= ms;
        }
        is_over()
    }

    /// Look for what no interrupt has told of.
    pub(super) fn look_late(&self) {
        let has_failed = self.state.with_leaf(|state| {
            let was_posted = matches!(state.pending, Pending::Posted(_));
            let has_failed = self.look(state);
            let is_done = matches!(state.pending, Pending::Done(_));
            state.counts.found_late += usize::from(was_posted && is_done);
            has_failed
        });
        self.tell(has_failed);
    }

    /// Stop the ring of commands, which has one that doesn't finish, and have it start
    /// [again](CommandRing::restart) when the next is announced (4.6.1.2).
    ///
    /// The abort has no other bit or address with it: the controller ignores those while
    /// the ring runs.  If the ring has just stopped, the address that is written once it is
    /// known to have stopped puts it right.  The command may have finished in the end,
    /// and then its result is there.
    fn abort(&self) {
        let crcr = self.spaces.operational + CRCR;
        write64(&self.host, crcr, CRCR_ABORT.into());
        let has_stopped =
            |state: &State| state.failure.is_some() || self.host.read32(crcr) & CRCR_RUNNING == 0;
        let is_over = self.sleep_until(&self.done, self.limits.abort_ms, has_stopped);
        self.look_late();
        let has_failed = self.state.with_leaf(|state| {
            if state.failure.is_some() {
                return false;
            }
            if !is_over {
                self.fail(state, ERR_STUCK);
                return true;
            }
            if matches!(state.pending, Pending::Posted(_)) {
                state.given_up += 1;
                if state.given_up == STARTS {
                    self.fail(state, ERR_SILENT);
                    return true;
                }
            }
            state.commands.restart(&self.memory);
            self.host.barrier();
            write64(&self.host, crcr, state.commands.position(&self.memory));
            false
        });
        self.tell(has_failed);
    }
}

/// Whether a USBSTS is that of a controller which runs, and if not, what is wrong.
fn check_status(status: u32) -> Result<()> {
    match status {
        NO_ANSWER => Err(ERR_GONE),
        _ if status & USBSTS_MEMORY_ERROR != 0 => Err(ERR_MEMORY),
        _ if status & USBSTS_CONTROLLER_ERROR != 0 => Err(ERR_INTERNAL),
        _ if status & USBSTS_HALTED != 0 => Err(ERR_HALTED),
        _ => Ok(()),
    }
}

/// A controller that isn't running yet.
struct Starting<'a, R> {
    regs: &'a R,
    spaces: Spaces,
    wait: &'a Wait<'a>,
    limit_ns: u64,
}

impl<R: Registers> Starting<'_, R> {
    fn read(&self, reg: usize) -> u32 {
        self.regs.read32(self.spaces.operational + reg)
    }

    /// Change the bits `mask` of an operational register to `bits`.
    fn set(&self, reg: usize, mask: u32, bits: u32) {
        self.regs.write32(self.spaces.operational + reg, self.read(reg) & !mask | bits);
    }

    /// Wait until the bits `mask` of an operational register are `bits`.
    fn wait_for(&self, reg: usize, mask: u32, bits: u32, error: &'static str) -> Result<()> {
        if (self.wait)(self.limit_ns, &mut || self.read(reg) & mask == bits) {
            Ok(())
        } else {
            Err(error)
        }
    }

    /// Halt the controller, if it isn't, and reset it (4.2, 5.4.1).
    fn reset(&self) -> Result<()> {
        let ready = "the usb controller doesn't get ready";
        self.wait_for(USBSTS, USBSTS_NOT_READY, 0, ready)?;
        if self.read(USBSTS) & USBSTS_HALTED == 0 {
            self.halt()?;
        }
        self.set(USBCMD, USBCMD_RUN, USBCMD_RESET);
        self.wait_for(USBCMD, USBCMD_RESET, 0, "the usb controller's reset doesn't finish")?;
        self.wait_for(USBSTS, USBSTS_NOT_READY, 0, ready)
    }

    fn halt(&self) -> Result<()> {
        self.set(USBCMD, USBCMD_RUN | USBCMD_INTERRUPTS, 0);
        self.wait_for(USBSTS, USBSTS_HALTED, USBSTS_HALTED, "the usb controller doesn't halt")
    }

    /// Set the controller running, and check that it does.
    fn run(&self) -> Result<()> {
        self.regs.barrier();
        self.set(USBCMD, 0, USBCMD_RUN | USBCMD_INTERRUPTER);
        self.wait_for(USBSTS, USBSTS_HALTED, 0, "the usb controller doesn't start")?;
        check_status(self.read(USBSTS))
    }
}
