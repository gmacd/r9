//! Devices: their slots, their addresses, and the transfers of their endpoints.
//!
//! # A device
//!
//! A place for a device is free, or its device is being added, is there, or is gone.  It is
//! gone when its port says so, when somebody detaches it, and when a command for it failed in
//! a way that leaves open what the controller does.  Nothing brings it back.  Every wait for
//! it ends then, and every call fails.
//!
//! # Behind a hub
//!
//! A program says which device is a hub, and asks the hub for everything itself.  The driver
//! follows what it asks for: a device behind a hub is gone when the hub is, when its port is
//! reset or turned off, and when the state of the port, which some program reads, says that
//! it isn't enabled any more or has had another connection.  A device that the driver gives
//! up has its port turned off first by a request of the driver's own.  A hub that doesn't take
//! that request is given up in turn, as what is behind it may still answer at an address that
//! another device gets.
//!
//! A slow device behind a fast hub is reached through the hub's translator, which stays busy
//! with a control transfer that failed until it is told to forget it (USB 2.0, 11.17.5).
//!
//! # An endpoint
//!
//! An interrupt endpoint is made by a program, and the controller is told of it when it is
//! first opened.  An open one has a [`Pipe`], which is memory for its ring and packets.  From
//! open to close as many transfers as there is room for are queued, so that a device can
//! report while nobody reads.  A read takes the oldest packet and queues its room again.
//! One that is interrupted, or whose time is up, has taken nothing, and leaves the transfers
//! as they are.
//!
//! An endpoint that is closed is stopped, and its place in the ring is set to a TRB that is
//! never given to the controller.  So the controller keeps what the endpoint and the device
//! agree on, the data toggle, and has no pointer to a ring that is used for something else.
//! That toggle starts again when the device is given a configuration, and then the
//! controller's endpoints are dropped too.
//!
//! An endpoint halts when the device refuses a transfer, and when one fails on the bus three
//! times.  Its packets that came before can still be read.
//!
//! # Memory
//!
//! Each place for a device has its own memory, for good, and so has each [`Pipe`].  What
//! can be given back is the use of it, and nobody else gets it before the controller has let
//! go of it:
//!
//! - that of a [`Pipe`] when its endpoint was stopped and points elsewhere, both with
//!   success;
//! - all that a device has when Disable Slot succeeded;
//! - all of it when the controller is cut off.
//!
//! After any error in between, the device is gone and keeps everything.  Nobody waits for
//! memory: whoever uses the controller next tries again, through [`Controller::let_go`], and
//! the reader of the hub's changes is woken for it.
//!
//! The buffers are the driver's and never a process's.  So a process that is interrupted or
//! dies leaves nothing that the controller writes to, but a transfer that goes on.
//!
//! An Enable Slot that was given up has given no slot (4.6.3), so none is lost by it.

use super::context::{self, CONTROL, HUBS_MAX, Input, Kind, Place};
use super::driver::{
    Command, Completion, Controller, Host, INPUT, SUCCESS, State, device_memory, pipe_memory,
};
use super::hub::Hub;
use super::ring::{TRB_LEN, TransferRing, Trb};
use super::{NO_ANSWER, PORTSC_ENABLED, port_speed_id};
use crate::Result;
use crate::arch::monotonic_ns;
use crate::chan::ERR_INUSE;
use crate::dev::{ERR_BADARG, ERR_NOENT};
use crate::mem::PAGE_SIZE_4K;
use crate::proc::check_interrupted;
use crate::qlock::QLock;
use crate::sleep::{Rendez, Wait, sleep_ms_uninterrupted};
use crate::usb::{
    self as bus, Bus, CONTROL_LIMIT_MS, CONTROL_MAX, Data, DeviceInfo, ERR_BADREQUEST,
    ERR_DETACHED, ERR_NO_ANSWER, ERR_PACKET, ERR_PORT, ERR_STALLED, ERR_TIERS, ERR_TIMED_OUT,
    EndpointInfo, HubInfo, INFO_MAX, Phase, Remains, Socket, Usage,
};
use usb::{PortFeature, PortStatus, Setup, Speed};

/// The devices that a controller has room for: with a hub at one root port and a few devices
/// at it there are some left for the others.
pub const DEVICES: usize = 16;

/// The interrupt endpoints that can be open at once.
pub const PIPES: usize = 16;

/// The error strings for having no more of either, and no more slots.
pub const ERR_DEVICES: &str = "no room for another usb device";
pub const ERR_PIPES: &str = "too many usb endpoints are open";
pub const ERR_SLOTS: &str = "the usb controller has no slot left";

/// The error string for an endpoint that the bus or the controller has no room for.
pub const ERR_BANDWIDTH: &str = "no usb bandwidth for the endpoint";

/// The error string for a device whose memory the controller doesn't give back.
pub const ERR_KEPT: &str = "the usb controller doesn't let the last device at the port go";

/// The error string for a controller that says what can't be.
pub const ERR_NONSENSE: &str = "the usb controller contradicts itself";

/// The error string for a transfer that failed in another way.
pub const ERR_TRANSFER: &str = "usb transfer failed";

/// The completion codes of transfers and commands (6.4.5) that are told apart.
const BABBLE: u8 = 3;
const TRANSACTION_ERROR: u8 = 4;
const STALL: u8 = 6;
const NO_RESOURCES: u8 = 7;
const NO_BANDWIDTH: u8 = 8;
const NO_SLOTS: u8 = 9;
const SLOT_NOT_ENABLED: u8 = 11;
const SHORT_PACKET: u8 = 13;
const CONTEXT_STATE_ERROR: u8 = 19;
const STOPPED: core::ops::RangeInclusive<u8> = 26..=28;
const SECONDARY_BANDWIDTH: u8 = 35;
const SPLIT_ERROR: u8 = 36;

/// The memory of a device: the contexts that the controller writes, the ring of endpoint 0,
/// a TRB that is never given, for closed endpoints to point at, and the data of a control
/// transfer.
pub(super) const DEVICE_LEN: usize = 2 * PAGE_SIZE_4K;
const RING: usize = PAGE_SIZE_4K / 2;
const PARKED: usize = PAGE_SIZE_4K - 64;
const DATA: usize = PAGE_SIZE_4K;

/// The word of the slot context with the address that the controller gave the device.
const ADDRESS: usize = 12;
const _: () = assert!(context::CONTEXTS * 64 <= RING && DATA + CONTROL_MAX == DEVICE_LEN);

/// The memory of an open endpoint: its ring, and room for packets.
pub(super) const PIPE_LEN: usize = PAGE_SIZE_4K;
const PACKETS: usize = 64 * TRB_LEN;

/// The most transfers that an endpoint has queued, and the largest packet, of which three
/// fit.  An endpoint that sends more than one packet of that size at a time isn't served.
const MAX_QUEUED: usize = 8;
const MAX_PACKET: u16 = 1024;

/// What an endpoint has until a program says otherwise.
const DEFAULT_PACKET: u16 = 8;
const DEFAULT_INTERVAL: u8 = 10;

/// How long a hub may take for a request.  500 ms are allowed for a packet of data, and 50 for the
/// end of the request (USB 2.0, 9.2.6.4).
const HUB_LIMIT_MS: u64 = 600;

/// How long the port that was reset last is left to its program.  A hub's reset takes up to 20 ms,
/// and `usbd` waits for up to 500.
const CLAIM_MS: u64 = 1_000;
const NS_PER_MS: u64 = 1_000_000;

/// How long a device may take to recover from a reset, and from being given an address
/// (USB 2.0, 7.1.7.5 and 9.2.6.3).
const RESET_RECOVERY_MS: u64 = 10;
const ADDRESS_RECOVERY_MS: u64 = 2;

/// The bytes of a device descriptor that have the size of endpoint 0's packets, which any
/// device sends in one packet.
const DESCRIPTOR_START: u16 = 8;

/// The types of the TRBs of a transfer (6.4.6).
const NORMAL: u32 = 1;
const SETUP: u32 = 2;
const DATA_STAGE: u32 = 3;
const STATUS_STAGE: u32 = 4;

/// The control words of those: an event for a short packet and for the end, that the
/// data is in the TRB, that it goes to the host, and what kind of data a setup has after it
/// (6.4.1).
const ON_SHORT: u32 = 1 << 2;
const ON_END: u32 = 1 << 5;
const IMMEDIATE: u32 = 1 << 6;
const TO_HOST: u32 = 1 << 16;
const DATA_TO_DEVICE: u32 = 2 << 16;
const DATA_TO_HOST: u32 = 3 << 16;

/// The requests that the driver has to know, as their first two bytes (USB 2.0, 9.4).
const CLEAR_ENDPOINT_FEATURE: (u8, u8) = (0x02, 1);
const SET_ADDRESS: (u8, u8) = (0x00, 5);
const SET_CONFIGURATION: (u8, u8) = (0x00, 9);
const SET_INTERFACE: (u8, u8) = (0x01, 11);

/// Those for the port of a hub (11.24.2).
const CLEAR_PORT_FEATURE: (u8, u8) = (0x23, 1);
const SET_PORT_FEATURE: (u8, u8) = (0x23, 3);
const GET_PORT_STATUS: (u8, u8) = (0xa3, 0);

/// What an error's completion code means for a program.
fn error_of(code: u8) -> &'static str {
    match code {
        STALL => ERR_STALLED,
        BABBLE | TRANSACTION_ERROR | SPLIT_ERROR => ERR_NO_ANSWER,
        NO_RESOURCES | NO_BANDWIDTH | SECONDARY_BANDWIDTH => ERR_BANDWIDTH,
        NO_SLOTS => ERR_SLOTS,
        _ => ERR_TRANSFER,
    }
}

fn check(completion: Completion) -> Result<()> {
    if completion.code == SUCCESS { Ok(()) } else { Err(error_of(completion.code)) }
}

/// How a transfer ended, as its event says.
#[derive(Clone, Copy)]
pub(super) struct Ended {
    /// Where its TRB is.
    pub address: u64,
    pub code: u8,

    /// The bytes that were not moved.
    pub left: usize,
}

/// Whether there is a device at a place.
#[derive(Clone, Copy, PartialEq)]
enum Presence {
    Free,

    /// It has no address or no size of its packets yet, and only who adds it may use it.
    Adding,
    Here,
    Gone,
}

/// A control transfer that the controller has.
#[derive(Clone, Copy)]
struct Transfer {
    setup: u64,
    data: Option<u64>,
    status: u64,
    len: usize,

    /// The bytes of data that were not moved.
    left: usize,
    result: Option<Result<()>>,
}

/// An interrupt endpoint.
#[derive(Clone, Copy)]
struct Endpoint {
    is_made: bool,
    is_open: bool,

    /// The controller knows it.
    is_configured: bool,
    max_packet: u16,
    interval: u8,
    limit_ms: u32,
    halt: Option<&'static str>,
    pipe: Option<u8>,
}

impl Endpoint {
    const NONE: Self = Self {
        is_made: false,
        is_open: false,
        is_configured: false,
        max_packet: 0,
        interval: 0,
        limit_ms: 0,
        halt: None,
        pipe: None,
    };
}

/// The endpoints that a device can have but endpoint 0, by their index less this.
const FIRST_INDEX: u8 = 2;
const ENDPOINTS: usize = context::CONTEXTS - FIRST_INDEX as usize;

/// A place for a device.
pub(super) struct Device {
    presence: Presence,
    number: u32,
    socket: Socket,
    place: Place,

    /// What it is as a hub, if it is one.
    hub: Option<HubInfo>,

    /// Its slot, or 0 before it has one.
    slot: u8,
    has_address: bool,

    /// It is gone, and the controller refused to let it go.
    is_kept: bool,
    max_packet: u16,
    ring: TransferRing,
    transfer: Option<Transfer>,
    is_open: bool,
    limit_ms: u32,
    info: [u8; INFO_MAX],
    info_len: usize,
    endpoints: [Endpoint; ENDPOINTS],
}

impl Device {
    pub fn new() -> Self {
        Self {
            presence: Presence::Free,
            number: 0,
            socket: Socket { hub: 0, port: 0 },
            place: Place::at_root(0, Speed::Full),
            hub: None,
            slot: 0,
            has_address: false,
            is_kept: false,
            max_packet: 0,
            ring: TransferRing::none(),
            transfer: None,
            is_open: false,
            limit_ms: CONTROL_LIMIT_MS,
            info: [0; INFO_MAX],
            info_len: 0,
            endpoints: [Endpoint::NONE; ENDPOINTS],
        }
    }

    /// Take a free place for a device that is to be added.
    fn reserve(&mut self, number: u32, socket: Socket, place: Place) {
        (self.presence, self.number) = (Presence::Adding, number);
        (self.socket, self.place, self.hub) = (socket, place, None);
        (self.slot, self.has_address, self.is_kept) = (0, false, false);
        (self.transfer, self.is_open, self.limit_ms) = (None, false, CONTROL_LIMIT_MS);
        self.max_packet = match place.speed {
            Speed::Low | Speed::Full => 8,
            Speed::High => 64,
        };
        self.info_len = 0;
        self.endpoints.fill(Endpoint::NONE);
    }

    /// Take the place without a device: for one that is being added, or for one that is gone and
    /// was not let go.
    #[cfg(test)]
    pub fn occupy(&mut self, is_gone: bool) {
        self.reserve(0, Socket { hub: 0, port: 0 }, Place::at_root(0, Speed::Full));
        if is_gone {
            (self.presence, self.is_kept) = (Presence::Gone, true);
        }
    }

    fn is_usable(&self) -> bool {
        matches!(self.presence, Presence::Adding | Presence::Here)
    }

    /// The interrupt endpoint of `pipe`, if it was made.
    fn endpoint(&mut self, pipe: bus::Pipe) -> Result<&mut Endpoint> {
        let n = pipe.index().checked_sub(FIRST_INDEX).ok_or(ERR_BADARG)?;
        Some(&mut self.endpoints[usize::from(n)])
            .filter(|endpoint| endpoint.is_made)
            .ok_or(ERR_NOENT)
    }

    /// The endpoints that the controller knows, by their index.
    fn configured(&self) -> impl Iterator<Item = u8> {
        (FIRST_INDEX..).zip(&self.endpoints).filter(|(_, end)| end.is_configured).map(|(n, _)| n)
    }

    /// The last context that the controller uses if it knows `more` too.
    fn last_context(&self, more: u8) -> u8 {
        self.configured().max().unwrap_or(CONTROL).max(more)
    }
}

/// The room of an open interrupt endpoint.
///
/// Its packets go round in the order of the ring: from `first` on come those that are done,
/// and then those that the controller has.  Any after them wait for the end of a halt.
pub(super) struct Pipe {
    /// The place of the device and the index of the endpoint that has it.
    owner: Option<(u8, u8)>,
    ring: TransferRing,
    max_packet: usize,
    count: usize,
    first: usize,
    done: usize,
    queued: usize,

    /// Of each packet, where its TRB is, and how long it is once it is done.
    addresses: [u64; MAX_QUEUED],
    lengths: [u16; MAX_QUEUED],
}

impl Pipe {
    pub fn new() -> Self {
        Self {
            owner: None,
            ring: TransferRing::none(),
            max_packet: 0,
            count: 0,
            first: 0,
            done: 0,
            queued: 0,
            addresses: [0; MAX_QUEUED],
            lengths: [0; MAX_QUEUED],
        }
    }

    fn buffer(&self, pipe: usize, n: usize) -> usize {
        pipe_memory(pipe) + PACKETS + n * self.max_packet
    }

    /// Note that a packet that the controller has is over.  Returns what is wrong if the
    /// endpoint halted, or `None` if the event is for no such packet.
    ///
    /// The packets are done in their order.  An event for one that isn't the oldest means that
    /// one before it was lost.  If it is an error, the endpoint doesn't go on all the same, and
    /// otherwise nobody knows what the older packets have, so it counts as halted too.
    fn end(&mut self, ended: Ended) -> Option<Result<()>> {
        let count = self.count.max(1);
        let place = |k: usize| (self.first + self.done + k) % count;
        let k = (0..self.queued).find(|k| self.addresses[place(*k)] == ended.address)?;
        let n = place(k);
        if !matches!(ended.code, SUCCESS | SHORT_PACKET) {
            return Some(Err(error_of(ended.code)));
        }
        if k > 0 {
            return Some(Err(ERR_NONSENSE));
        }
        let Some(len) = self.max_packet.checked_sub(ended.left) else {
            return Some(Err(ERR_NONSENSE));
        };
        self.lengths[n] = len as u16;
        self.done += 1;
        self.queued -= 1;
        Some(Ok(()))
    }

    /// Forget the oldest packet, which is done.
    fn forget(&mut self) {
        self.first = (self.first + 1) % self.count;
        self.done -= 1;
    }
}

/// The lock of a device, and where the process waits that has it.
pub(super) struct Gate {
    lock: QLock<()>,
    pub done: Rendez,
}

impl Gate {
    pub const fn new() -> Self {
        Self { lock: QLock::new(()), done: Rendez::new() }
    }

    #[cfg(test)]
    pub fn hold_for_test(&self) {
        self.lock.hold_for_test();
    }

    #[cfg(test)]
    pub fn release_for_test(&self) {
        self.lock.release_for_test();
    }

    #[cfg(test)]
    pub fn is_held(&self) -> bool {
        self.lock.is_held()
    }
}

/// The turn of who reads or writes an open endpoint, and where that one waits.
pub(super) struct Turn {
    lock: QLock<()>,
    pub ready: Rendez,
}

impl Turn {
    pub const fn new() -> Self {
        Self { lock: QLock::new(()), ready: Rendez::new() }
    }
}

/// Which gone devices are to be let go.
#[derive(Clone, Copy, PartialEq)]
pub(super) enum Gone {
    /// Those that the controller hasn't refused to let go, and that nobody uses now.
    New,

    /// All, once their users have found out.
    All,
}

/// A device by its place and number, for as long as somebody holds its gate or checks both.
#[derive(Clone, Copy)]
struct Id {
    n: usize,
    number: u32,
}

impl State {
    /// Fail with the controller, if it has.
    pub(super) fn check(&self) -> Result<()> {
        self.failure.map_or(Ok(()), Err)
    }

    /// The device `id`, unless it or the controller is gone.
    fn usable(&mut self, id: Id) -> Result<&mut Device> {
        self.check()?;
        let device = &mut self.devices[id.n];
        if device.number == id.number && device.is_usable() {
            Ok(device)
        } else {
            Err(ERR_DETACHED)
        }
    }

    /// The device with `number` that programs can use.
    fn id_of(&self, number: u32) -> Result<Id> {
        self.check()?;
        let is_it = |device: &Device| device.number == number && device.presence == Presence::Here;
        let n = self.devices.iter().position(is_it).ok_or(ERR_DETACHED)?;
        Ok(Id { n, number })
    }

    /// The device at the place `n` is gone, and with it all that is behind it.  Wake whoever
    /// waits for them.
    fn lose(&mut self, n: usize) {
        if !self.devices[n].is_usable() {
            return;
        }
        let hub = self.devices[n].number;
        self.devices[n].presence = Presence::Gone;
        self.unaddressed.take_if(|unaddressed| hub != 0 && unaddressed.hub == hub);
        self.wakes.devices |= 1 << n;
        for endpoint in &self.devices[n].endpoints {
            if let Some(pipe) = endpoint.pipe {
                self.wakes.pipes |= 1 << pipe;
            }
        }
        self.wakes.hub = true;
        self.hub.has_gone_devices = true;
        self.lose_devices_behind(hub, None);
    }

    /// Lose what is at `port` of the hub `hub`, or at all of its ports.  Hubs are
    /// [`HUBS_MAX`] deep, and so is this.
    pub(super) fn lose_devices_behind(&mut self, hub: u32, port: Option<u8>) {
        for n in 0..DEVICES {
            let socket = self.devices[n].socket;
            if hub != 0 && socket.hub == hub && port.is_none_or(|port| socket.port == port) {
                self.lose(n);
            }
        }
    }

    pub(super) fn lose_all(&mut self) {
        (0..DEVICES).for_each(|n| self.lose(n));
    }

    pub(super) fn lose_devices_at(&mut self, port: u8) {
        for n in 0..DEVICES {
            if self.devices[n].place.port == port {
                self.lose(n);
            }
        }
    }

    /// Whether there is a device at `socket`, or one is being added.
    fn has_usable_at(&self, socket: Socket) -> bool {
        self.devices.iter().any(|device| device.socket == socket && device.is_usable())
    }

    /// Where a device at `socket` is, if there is such a port and it may have one that fast.
    fn place_at(&mut self, socket: Socket, speed: Speed) -> Result<Place> {
        let Socket { hub: number, port } = socket;
        if number == 0 {
            return Ok(Place::at_root(port, speed));
        }
        let id = self.id_of(number)?;
        let Device { place, slot, hub, .. } = self.devices[id.n];
        let hub = hub.ok_or(ERR_BADREQUEST)?;
        let is_too_fast = speed == Speed::High && place.speed != Speed::High;
        if port == 0 || port > hub.ports || is_too_fast {
            return Err(ERR_PORT);
        }
        Ok(place.behind(number, slot, hub, port, speed))
    }

    /// Whether the device at the place `n` is a hub behind which there is something that the
    /// controller hasn't let go and may yet.
    fn has_devices_behind(&self, n: usize) -> bool {
        let hub = self.devices[n].number;
        let is_behind = |device: &Device| device.socket.hub == hub && !device.is_kept;
        let mut devices = self.devices.iter();
        hub != 0 && devices.any(|device| device.presence != Presence::Free && is_behind(device))
    }

    /// Whether a device at `port` answers at an address of its own.
    pub(super) fn has_address_at(&self, port: u8) -> bool {
        let mut devices = self.devices.iter();
        devices.any(|device| device.place.port == port && device.is_usable() && device.has_address)
    }

    /// Whether a device that isn't let go yet was at the root port and route of `place`.
    pub(super) fn has_gone_at(&self, place: Place) -> bool {
        let is_there = |other: Place| (other.port, other.route) == (place.port, place.route);
        let mut devices = self.devices.iter();
        devices.any(|device| is_there(device.place) && device.presence == Presence::Gone)
    }

    /// Note that a transfer of the endpoint `index` of `slot` has ended.  Returns false if
    /// there is none like it.  All of this is the controller's word.
    pub(super) fn end_transfer(&mut self, slot: u8, index: u8, ended: Ended) -> bool {
        let is_it = |device: &Device| device.slot == slot && device.is_usable();
        let Some(n) = self.devices.iter().position(is_it).filter(|_| slot != 0) else {
            return false;
        };
        if STOPPED.contains(&ended.code) {
            return true;
        }
        if index == CONTROL {
            let is_known = self.devices[n]
                .transfer
                .as_mut()
                .is_some_and(|transfer| transfer.result.is_none() && transfer.end(ended));
            self.wakes.devices |= u32::from(is_known) << n;
            return is_known;
        }
        let Some(endpoint) = bus::Pipe::of_index(index).map(|pipe| self.devices[n].endpoint(pipe))
        else {
            return false;
        };
        let Ok(endpoint) = endpoint else {
            return false;
        };
        let Some(pipe) = endpoint.pipe.filter(|_| endpoint.halt.is_none()) else {
            return false;
        };
        let Some(result) = self.pipes[usize::from(pipe)].end(ended) else {
            return false;
        };
        endpoint.halt = result.err();
        self.wakes.pipes |= 1 << pipe;
        true
    }

    /// The pipe of an endpoint that is open, with the endpoint.
    fn open_pipe(&mut self, id: Id, pipe: bus::Pipe) -> Result<(&mut Endpoint, &mut Pipe, usize)> {
        self.usable(id)?;
        let endpoint = self.devices[id.n].endpoint(pipe)?;
        let n = usize::from(endpoint.pipe.filter(|_| endpoint.is_open).ok_or(ERR_DETACHED)?);
        Ok((endpoint, &mut self.pipes[n], n))
    }

    /// Free the place `n`, and all pipes that its device has.
    fn free(&mut self, n: usize) {
        for pipe in &mut self.pipes {
            if pipe.owner.is_some_and(|(owner, _)| usize::from(owner) == n) {
                pipe.owner = None;
            }
        }
        let device = &mut self.devices[n];
        (device.presence, device.slot, device.transfer) = (Presence::Free, 0, None);
        device.endpoints.fill(Endpoint::NONE);
        device.is_open = false;
    }
}

impl Transfer {
    /// Take an event of this transfer.  Returns false if it is for none of its TRBs.
    ///
    /// A short packet ends the data with an event of its own, and the status stage follows
    /// (4.10.1.1).  Its event ends the transfer, whether or not it repeats that code.
    fn end(&mut self, ended: Ended) -> bool {
        let is_good = matches!(ended.code, SUCCESS | SHORT_PACKET);
        let is_data = self.data == Some(ended.address);
        if ![Some(self.setup), Some(self.status), self.data].contains(&Some(ended.address)) {
            return false;
        }
        if !is_good {
            self.result = Some(Err(error_of(ended.code)));
        } else if is_data && ended.left > self.len {
            self.result = Some(Err(ERR_NONSENSE));
        } else if is_data {
            self.left = ended.left;
        } else if ended.address == self.status {
            self.result = Some(Ok(()));
        }
        true
    }
}

/// The TRBs of an interrupt endpoint's packet.
fn packet(address: u64, len: usize) -> Trb {
    let control = Trb::control_of(NORMAL) | ON_SHORT | ON_END;
    Trb { parameter: address, status: len as u32, control }
}

impl<H: Host> Controller<H> {
    /// Do `op` with the gate of the device `number`, unless it is gone, and then let go
    /// the devices that are.
    fn with_gate<R>(&self, wait: Wait, number: u32, op: impl FnOnce(Id) -> Result<R>) -> Result<R> {
        let id = self.state.with_leaf(|state| state.id_of(number))?;
        let result = self.gates[id.n].lock.with_as(wait, |_| {
            self.state.with_leaf(|state| state.usable(id).map(|_| ()))?;
            op(id)
        });
        self.leave(id.n);
        result
    }

    /// Let go the device at the place `n`, whose gate the caller has just given back, if it is
    /// gone.  Others that found the gate taken have left that to who had it.
    fn leave(&self, n: usize) {
        self.state.with_leaf(|state| {
            state.hub.has_gone_devices |= state.devices[n].presence == Presence::Gone;
        });
        self.let_go(Gone::New);
    }

    /// The device `id`, whose gate the caller has, is given up, though it may still be
    /// plugged in.
    ///
    /// Its port is disabled, and the reader of the hub's changes is told so, as a hub tells of
    /// a port that it disabled for an error.  Otherwise nobody would add the device again.
    /// Who is only just adding it gets the error, and need not be told.  The hub that has the
    /// port tells nobody if it isn't the root hub: who uses the device finds out.
    fn lose(&self, id: Id) {
        let socket = self.state.with_leaf(|state| state.usable(id).map(|device| device.socket));
        match socket {
            Ok(Socket { hub: 0, .. }) => {}
            Ok(socket) => return self.turn_off(socket, &|state| state.usable(id).is_ok()),
            Err(_) => return,
        }
        self.state.with_leaf(|state| {
            let Ok(&mut Device { place: Place { port, .. }, presence, .. }) = state.usable(id)
            else {
                return;
            };
            let portsc = self.look_at_port(state, port);
            let is_known = state.usable(id).is_err();
            self.disable_port(state, port, portsc);
            if presence == Presence::Here && !is_known {
                state.tell_of_disabled(port);
            }
        });
        self.tell(false);
    }

    /// Turn off a port, and lose what is there, if `is_meant` still says so when nobody else can
    /// use the port: it may have been reset for another device meanwhile.  The caller has no gate
    /// but of what is behind that hub, and not the turn.
    ///
    /// If the port isn't one of the root hub, its hub is asked.  One that doesn't do it is
    /// given up, and has its own port turned off.
    fn turn_off(&self, socket: Socket, is_meant: &dyn Fn(&mut State) -> bool) {
        let Socket { hub, port } = socket;
        if hub == 0 {
            self.state.with_leaf(|state| {
                if is_meant(state) {
                    let portsc = self.look_at_port(state, port);
                    self.disable_port(state, port, portsc);
                }
            });
        } else {
            let _ = self.with_gate(Wait::Uninterrupted, hub, |id| {
                if !self.state.with_leaf(|state| is_meant(state)) {
                    return Ok(());
                }
                if self.ask_hub(id, Setup::clear_port_feature(port, PortFeature::Enable)).is_err() {
                    self.lose(id);
                    return Ok(());
                }
                self.state.with_leaf(|state| {
                    state.lose_devices_behind(hub, Some(port));
                    state.unaddressed.take_if(|unaddressed| *unaddressed == socket);
                });
                Ok(())
            });
        }
        self.unclaimed.wakeup();
        self.tell(false);
    }

    /// Turn off the port of a hub that was reset and whose device got no address, unless it is
    /// `but`.  The caller has the lock of who may answer without one.
    pub(super) fn turn_off_unaddressed(&self, but: Option<Socket>) {
        let socket = self.state.with_leaf(|state| state.unaddressed);
        if let Some(socket) = socket.filter(|socket| Some(*socket) != but) {
            self.turn_off(socket, &|state| state.unaddressed == Some(socket));
        }
    }

    /// Do a request of the driver's own, or one that others wait for, with the hub `id`, whose
    /// gate the caller has.  A hub that lets the time for it pass is given up at once, so that
    /// nobody waits for it a second time.
    fn ask_hub(&self, id: Id, setup: Setup) -> Result<usize> {
        let start = monotonic_ns();
        let result = self.transfer(id, setup, Data::ToDevice(&[]));
        if result.is_err() && monotonic_ns() - start >= HUB_LIMIT_MS * NS_PER_MS {
            self.lose(id);
        }
        result
    }

    /// Do `reset`, which resets a port of the hub `hub`, or of the root hub if that is 0.
    ///
    /// Only one device may answer without an address, so a reset ends the chance of the one
    /// before to get one.  It waits for that if the last was at another hub, whose program is
    /// about to add the device, but no longer than [`CLAIM_MS`], as the program may have
    /// ended.  A program that goes on to another port of its own hub has given up the last.
    pub(super) fn reset_in_turn<R>(&self, hub: u32, reset: impl FnOnce() -> R) -> R {
        self.state.with_leaf(|state| _ = state.claim.take_if(|claim| claim.hub == hub));
        self.resets.with(|_| {
            let is_free = |state: &State| !self.is_claimed(state);
            self.sleep_until(&self.unclaimed, CLAIM_MS, is_free);
            self.fresh.with(|_| reset())
        })
    }

    /// Whether the device at the port that was reset last may still get its address.
    fn is_claimed(&self, state: &State) -> bool {
        let Some(socket) = state.claim else {
            return false;
        };
        let is_waiting = if socket.hub == 0 {
            let portsc = self.host.read32(self.portsc(socket.port));
            let is_on = portsc != NO_ANSWER && portsc & PORTSC_ENABLED != 0;
            is_on && !state.has_address_at(socket.port)
        } else {
            state.unaddressed == Some(socket)
        };
        is_waiting && state.failure.is_none()
    }

    /// Do the request `setup`, which has the hub `hub` reset its port `port`.
    ///
    /// The device there answers without an address from then on, like one at a root port.  So
    /// every other port with such a device is turned off first.  When this returns the reset
    /// has only begun.  What was at the port before is lost once the hub has taken the request,
    /// and if it hasn't, the port is turned off, as it may have.
    fn reset_behind(&self, hub: u32, port: u8, setup: Setup) -> Result<usize> {
        let socket = Socket { hub, port };
        self.state.with_leaf(|state| state.place_at(socket, Speed::Low).map(|_| ()))?;
        self.reset_in_turn(hub, || {
            self.turn_off_unaddressed(Some(socket));
            self.state.with_leaf(|state| self.disable_unaddressed(state, None));
            self.tell(false);
            let result = self.with_gate(Wait::Uninterrupted, hub, |id| {
                self.state.with_leaf(|state| state.unaddressed = Some(socket));
                let result = self.ask_hub(id, setup);
                if result.is_ok() {
                    self.state.with_leaf(|state| {
                        state.lose_devices_behind(hub, Some(port));
                        state.claim = Some(socket);
                    });
                    self.tell(false);
                }
                result
            });
            if result.is_err() {
                self.turn_off_unaddressed(None);
            }
            result
        })
    }

    /// Follow what the hub `id` was asked for with `setup`, and has done, with `answer` as what
    /// it sent.
    ///
    /// A new configuration or setting starts the hub anew, without its ports.  A port in reset may
    /// say that nothing is connected.
    fn follow_hub(&self, id: Id, setup: Setup, answer: &[u8]) {
        let is = |feature: PortFeature| setup.value == feature as u16;
        let port = Some(setup.index as u8);
        let status = PortStatus::parse(answer);
        let (gone, is_off) = match (setup.request_type, setup.request) {
            SET_CONFIGURATION | SET_INTERFACE => (None, true),
            CLEAR_PORT_FEATURE if is(PortFeature::Enable) || is(PortFeature::Power) => (port, true),
            GET_PORT_STATUS if status.is_ok_and(has_lost_its_device) => {
                let is_off = |now: PortStatus| !now.is_connected() && !now.is_in_reset();
                (port, status.is_ok_and(is_off))
            }
            _ => return,
        };
        self.state.with_leaf(|state| {
            state.lose_devices_behind(id.number, gone);
            state.unaddressed.take_if(|Socket { hub, port }| {
                is_off && *hub == id.number && gone.is_none_or(|gone| gone == *port)
            });
        });
        self.unclaimed.wakeup();
        self.tell(false);
    }

    /// Have the translator that a slow device behind a fast hub is reached through forget a
    /// control transfer with the device at `address` that failed.  The caller has the device's
    /// gate, and not the turn.  A hub that refuses keeps its translator busy, which nothing but
    /// its reset helps, and the next transfer fails too.
    fn clear_translator(&self, place: Place, address: u8) {
        if let Some(translator) = place.translator {
            let port = if translator.is_one_of_many { translator.port } else { 1 };
            let setup = Setup::clear_translator(address, port);
            let _ =
                self.with_gate(Wait::Uninterrupted, translator.hub, |id| self.ask_hub(id, setup));
        }
    }

    /// Do [`Controller::clear_translator`] for the device at the place `n`, with its address.
    fn clear_translator_of(&self, n: usize) {
        let place = self.state.with_leaf(|state| state.devices[n].place);
        let address: u32 = self.memory.read(device_memory(n) + ADDRESS);
        self.clear_translator(place, address as u8);
    }

    /// The device at the place `n`, whose gate the caller has, went during a control transfer.
    /// Its translator may still be busy with that, once the controller doesn't try it any more.
    fn abandon(&self, n: usize) {
        let (slot, place) =
            self.state.with_leaf(|state| (state.devices[n].slot, state.devices[n].place));
        if place.translator.is_some() {
            let _ = self.turn.with(|_| self.run_for(Command::stop_endpoint(slot, CONTROL)));
            self.clear_translator_of(n);
        }
    }

    /// Do a command for the device `id`.  The caller has its gate and the turn.  An error
    /// leaves open what the controller did.
    fn run_for(&self, command: Command) -> Result<Completion> {
        self.run(command, self.limits.command_ms)
    }

    /// Stop the endpoint `index` of `slot`, whatever it does, and have it go on at the
    /// place that `restart` gives once the controller doesn't look at its ring.
    ///
    /// An endpoint that is halted, stopped or in error can't be stopped, one that isn't
    /// halted can't be reset, and one that was may have halted just now.  So each step may
    /// find that there is nothing to do (4.6.8 to 4.6.10).
    fn move_endpoint(
        &self,
        slot: u8,
        index: u8,
        restart: impl FnOnce(&Self) -> Result<u64>,
    ) -> Result<()> {
        self.turn.with(|_| {
            let mut completion = self.run_for(Command::stop_endpoint(slot, index))?;
            if completion.code == CONTEXT_STATE_ERROR {
                completion = self.run_for(Command::reset_endpoint(slot, index))?;
            }
            if completion.code != CONTEXT_STATE_ERROR {
                check(completion)?;
            }
            let position = restart(self)?;
            self.host.barrier();
            check(self.run_for(Command::set_dequeue(slot, index, position))?)
        })
    }

    /// Do [`Controller::move_endpoint`] for the device `id`, which is gone if that fails.
    fn move_or_lose(
        &self,
        id: Id,
        index: u8,
        restart: impl FnOnce(&Self) -> Result<u64>,
    ) -> Result<()> {
        let slot = self.state.with_leaf(|state| state.usable(id).map(|device| device.slot))?;
        let result = self.move_endpoint(slot, index, restart);
        if result.is_err() {
            self.lose(id);
        }
        result
    }

    /// Let the gone devices go that `gone` says, whose memory can then be used again, and
    /// return how many are left.
    ///
    /// A device whose gate is taken isn't waited for here and not forgotten either: who has
    /// the gate [does this](Controller::leave) after giving it back.  A hub goes after what is
    /// behind it, unless the controller refuses to let that go.
    pub(super) fn let_go(&self, gone: Gone) -> usize {
        let has_some = self.state.with_leaf(|state| {
            let has_some = core::mem::take(&mut state.hub.has_gone_devices);
            has_some || gone == Gone::All
        });
        if !has_some {
            return 0;
        }
        let by_depth = (0..=HUBS_MAX).rev().flat_map(|hubs| (0..DEVICES).map(move |n| (hubs, n)));
        for (hubs, n) in by_depth {
            let gate = &self.gates[n];
            let is_wanted = |state: &State| {
                let device = &state.devices[n];
                device.presence == Presence::Gone
                    && device.place.hubs() == hubs
                    && !state.has_devices_behind(n)
                    && (gone == Gone::All || !device.is_kept || state.is_cut_off)
            };
            if !self.state.with_leaf(|state| is_wanted(state)) {
                continue;
            }
            let release = |_: &mut ()| {
                if self.state.with_leaf(|state| is_wanted(state)) {
                    self.release(n);
                }
            };
            match gone {
                Gone::New => _ = gate.lock.try_with(release),
                Gone::All => gate.lock.with(release),
            }
        }
        self.state.with_leaf(|state| {
            state.devices.iter().filter(|device| device.presence == Presence::Gone).count()
        })
    }

    /// Have the controller let the device at the place `n` go, which is gone and whose gate
    /// the caller has, and free the place.  If that isn't certain, it keeps everything.
    fn release(&self, n: usize) {
        let (slot, is_cut_off, failure) =
            self.state.with_leaf(|state| (state.devices[n].slot, state.is_cut_off, state.failure));
        if slot != 0 && !is_cut_off {
            if failure.is_some() {
                return;
            }
            // The controller may give the slot to who has the turn next.
            let disabled = self.turn.with(|_| {
                self.disable(n, slot)?;
                self.set_context(slot, 0);
                self.state.with_leaf(|state| state.devices[n].slot = 0);
                Ok::<_, &'static str>(())
            });
            if disabled.is_err() {
                self.state.with_leaf(|state| state.devices[n].is_kept = true);
                return;
            }
        } else if slot != 0 {
            self.set_context(slot, 0);
        }
        self.state.with_leaf(|state| state.free(n));
    }

    /// Stop the endpoints of the device at the place `n`, as they have to be (4.6.4), and
    /// disable its slot.  An endpoint that can't be stopped does nothing already.
    /// The caller has the turn.
    fn disable(&self, n: usize, slot: u8) -> Result<()> {
        for index in CONTROL..context::CONTEXTS as u8 {
            let is_used = index == CONTROL
                || self.state.with_leaf(|state| {
                    let endpoint = state.devices[n].endpoints[usize::from(index - FIRST_INDEX)];
                    endpoint.is_configured && endpoint.pipe.is_some()
                });
            if is_used {
                self.run_for(Command::stop_endpoint(slot, index))?;
            }
        }
        let completion = self.run_for(Command::disable_slot(slot))?;
        if completion.code == SLOT_NOT_ENABLED { Ok(()) } else { check(completion) }
    }

    /// Take a place for the device at `socket`, a root port that speaks USB 2 or a port of a
    /// hub, and add it.
    fn add_at(&self, socket: Socket, speed: Speed) -> Result<u32> {
        let place = self.state.with_leaf(|state| state.place_at(socket, speed))?;
        self.clear_port(place)?;
        let is_full =
            |state: &State| state.devices.iter().all(|device| device.presence != Presence::Free);
        if self.state.with_leaf(|state| is_full(state)) {
            self.let_go(Gone::All);
        }
        let number = bus::new_number()?;
        let added = self.fresh.with(|_| {
            let reserved = self.state.with_leaf(|state| {
                state.check()?;
                let portsc = self.look_at_port(state, place.port);
                let place = state.place_at(socket, speed)?;
                if state.has_usable_at(socket) {
                    return Err(ERR_INUSE);
                }
                let is_ready = if socket.hub == 0 {
                    portsc & PORTSC_ENABLED != 0
                        && port_speed_id(portsc) == context::speed_id(speed)
                } else {
                    state.unaddressed == Some(socket)
                };
                if !is_ready {
                    return Err(ERR_PORT);
                }
                let is_free = |device: &Device| device.presence == Presence::Free;
                let n = state.devices.iter().position(is_free).ok_or(ERR_DEVICES)?;
                state.devices[n].reserve(number, socket, place);
                Ok((Id { n, number }, place))
            });
            self.tell(false);
            let (id, place) = reserved?;
            self.add_or_lose(id, || self.add(id, place)).map(|()| (id, place))
        });
        self.unclaimed.wakeup();
        let (id, place) = added?;
        self.add_or_lose(id, || {
            sleep_ms_uninterrupted(ADDRESS_RECOVERY_MS);
            self.find_packet_size(id, place)?;
            self.state
                .with_leaf(|state| state.usable(id).map(|device| device.presence = Presence::Here))
        })?;
        Ok(number)
    }

    /// Do a part of adding the device `id` with its gate taken.  It is gone if that fails.
    fn add_or_lose(&self, id: Id, part: impl FnOnce() -> Result<()>) -> Result<()> {
        let result = self.gates[id.n].lock.with(|_| {
            let result = part();
            if result.is_err() {
                self.lose(id);
            }
            result
        });
        self.leave(id.n);
        result
    }

    /// Give the device `id` a slot and an address, with its gate taken.
    ///
    /// The turn is held while the device recovers from its reset too, so that the reset of
    /// another port, which would disable this one, waits until this device has its address.
    /// If it gets none, its slot is in the default state, where only one may be (4.6.5), and is
    /// disabled before the turn goes on.  If even that fails, [`Controller::release`] tries it
    /// again.
    fn add(&self, id: Id, place: Place) -> Result<()> {
        let mut has_failed_to_answer = false;
        let result = self.turn.with(|_| {
            sleep_ms_uninterrupted(RESET_RECOVERY_MS);
            self.state.with_leaf(|state| state.usable(id).map(|_| ()))?;
            let completion = self.run_for(Command::ENABLE_SLOT)?;
            check(completion)?;
            let slot = completion.slot;
            let memory = device_memory(id.n);
            let input = self.state.with_leaf(|state| {
                let is_taken = state.devices.iter().any(|device| device.slot == slot);
                if slot == 0 || is_taken {
                    return Err(ERR_NONSENSE);
                }
                self.memory.clear_part(memory, PAGE_SIZE_4K);
                let device = &mut state.devices[id.n];
                device.slot = slot;
                device.ring = TransferRing::new(&self.memory, memory + RING, PARKED - RING);
                let input = self.input();
                input.add_slot(place, None, CONTROL);
                input.add_endpoint(CONTROL, place.speed, self.control_endpoint(device));
                Ok(input)
            })?;
            self.set_context(slot, self.memory.address(memory));
            self.host.barrier();
            let address = Command::address(slot, input.address());
            let result = self.run(address, self.limits.address_ms).and_then(check);
            if result.is_err() && self.disable(id.n, slot).is_ok() {
                self.set_context(slot, 0);
                self.state.with_leaf(|state| state.devices[id.n].slot = 0);
            }
            has_failed_to_answer = result.is_err();
            result?;
            self.state.with_leaf(|state| {
                state.usable(id)?.has_address = true;
                if place.route != 0 {
                    state.unaddressed = None;
                }
                Ok(())
            })
        });
        if has_failed_to_answer {
            self.clear_translator(place, 0);
        }
        result
    }

    /// The input context, empty.  The caller has the turn.
    fn input(&self) -> Input<'_> {
        Input::new(&self.memory, INPUT, self.capabilities.context_size)
    }

    fn control_endpoint(&self, device: &Device) -> context::Endpoint {
        context::Endpoint {
            kind: Kind::Control,
            max_packet: device.max_packet,
            ring: device.ring.position(&self.memory),
        }
    }

    /// Read how large the packets of endpoint 0 are, and tell the controller.  Until then a
    /// device at full speed is taken to have the smallest.
    fn find_packet_size(&self, id: Id, place: Place) -> Result<()> {
        let mut start = [0; DESCRIPTOR_START as usize];
        let setup = Setup::device_descriptor(DESCRIPTOR_START);
        let len = self.transfer(id, setup, Data::ToHost(&mut start))?;
        let size = usb::max_packet_size0(&start[..len]).map_err(|_| ERR_NO_ANSWER)?;
        let size = u16::from(size);
        let is_possible = match place.speed {
            Speed::Low => size == 8,
            Speed::Full => true,
            Speed::High => size == 64,
        };
        if !is_possible {
            return Err(ERR_NO_ANSWER);
        }
        self.turn.with(|_| {
            let (slot, input) = self.state.with_leaf(|state| {
                let device = state.usable(id)?;
                if device.max_packet == size {
                    return Ok((0, self.memory.address(INPUT)));
                }
                device.max_packet = size;
                let input = self.input();
                input.add_endpoint(CONTROL, place.speed, self.control_endpoint(device));
                Ok((device.slot, input.address()))
            })?;
            if slot == 0 {
                return Ok(());
            }
            self.host.barrier();
            check(self.run_for(Command::evaluate(slot, input))?)
        })
    }

    /// Do a control transfer with the device `id`, whose gate the caller has, and return how
    /// many bytes of data were moved.
    ///
    /// It isn't interrupted, but bounded, and more tightly for a hub, as others wait for that.
    /// The controller itself waits for ever for a device that says it isn't ready, so a transfer
    /// whose time is up is taken off the ring.  Only then is the room of its data used again.
    fn transfer(&self, id: Id, setup: Setup, mut data: Data<'_>) -> Result<usize> {
        let room = device_memory(id.n) + DATA;
        let (len, sends) = match &data {
            Data::ToHost(bytes) => (bytes.len(), true),
            Data::ToDevice(bytes) => (bytes.len(), false),
        };
        if len > CONTROL_MAX || len != usize::from(setup.len) {
            return Err(ERR_BADARG);
        }
        if let Data::ToDevice(bytes) = &data {
            self.memory.copy_in(room, bytes);
        }
        let (kind, direction) = match (len, sends) {
            (0, _) => (0, 0),
            (_, true) => (DATA_TO_HOST, TO_HOST),
            (_, false) => (DATA_TO_DEVICE, 0),
        };
        let first = Trb {
            parameter: u64::from_le_bytes(setup.to_bytes()),
            status: 8,
            control: Trb::control_of(SETUP) | IMMEDIATE | kind,
        };
        let middle = Trb {
            parameter: self.memory.address(room),
            status: len as u32,
            control: Trb::control_of(DATA_STAGE) | ON_SHORT | direction,
        };
        let last = Trb {
            parameter: 0,
            status: 0,
            control: Trb::control_of(STATUS_STAGE) | ON_END | (direction ^ TO_HOST),
        };
        let limit_ms = self.state.with_leaf(|state| {
            let device = state.usable(id)?;
            let (host, memory) = (&self.host, &self.memory);
            let (setup, data, status) = if len == 0 {
                let [setup, status] = device.ring.give(host, memory, [first, last]);
                (setup, None, status)
            } else {
                let [setup, data, status] = device.ring.give(host, memory, [first, middle, last]);
                (setup, Some(data), status)
            };
            device.transfer = Some(Transfer { setup, data, status, len, left: 0, result: None });
            self.ring_doorbell(device.slot, CONTROL);
            let limit_ms = u64::from(device.limit_ms);
            Ok(if device.hub.is_some() { limit_ms.min(HUB_LIMIT_MS) } else { limit_ms })
        })?;
        self.sleep_until(&self.gates[id.n].done, limit_ms, |state| {
            let device = &state.devices[id.n];
            let is_over = device.transfer.is_none_or(|transfer| transfer.result.is_some());
            is_over || !device.is_usable() || state.failure.is_some()
        });
        let transfer = self.state.with_leaf(|state| {
            let transfer = state.devices[id.n].transfer.take();
            state.usable(id).map(|_| transfer)
        });
        if transfer.is_err() {
            self.abandon(id.n);
        }
        let transfer = transfer?;
        let (left, result) = transfer.map_or((0, None), |ended| (ended.left, ended.result));
        if let Err(err) = result.unwrap_or(Err(ERR_NO_ANSWER)) {
            let moved = self.move_or_lose(id, CONTROL, |controller| {
                controller.state.with_leaf(|state| {
                    let start = device_memory(id.n) + RING;
                    let ring = TransferRing::new(&controller.memory, start, PARKED - RING);
                    let position = ring.position(&controller.memory);
                    state.usable(id).map(|device| device.ring = ring)?;
                    Ok(position)
                })
            });
            if err != ERR_STALLED {
                self.clear_translator_of(id.n);
            }
            return Err(moved.err().unwrap_or(err));
        }
        let moved = len - left;
        if let Data::ToHost(bytes) = &mut data {
            self.memory.copy_out(room, &mut bytes[..moved]);
        }
        Ok(moved)
    }

    /// Have the controller drop all interrupt endpoints of the device `id`, whose gate the
    /// caller has, when the device has just begun a configuration.  None is open.
    fn drop_endpoints(&self, id: Id) -> Result<()> {
        let (slot, has_some) = self.state.with_leaf(|state| {
            state.usable(id).map(|device| (device.slot, device.configured().next().is_some()))
        })?;
        if has_some {
            let command = Command::deconfigure(slot, self.memory.address(INPUT));
            let result = self.turn.with(|_| check(self.run_for(command)?));
            if result.is_err() {
                self.lose(id);
            }
            result?;
        }
        self.state.with_leaf(|state| {
            for endpoint in &mut state.usable(id)?.endpoints {
                (endpoint.is_configured, endpoint.halt) = (false, None);
            }
            Ok(())
        })
    }

    /// Have the controller drop the interrupt endpoint `pipe` of the device `id`, whose gate
    /// the caller has, if it knows it.  The endpoint is stopped.
    fn drop_endpoint(&self, id: Id, pipe: bus::Pipe) -> Result<()> {
        let index = pipe.index();
        let result = self.turn.with(|_| {
            let command = self.state.with_leaf(|state| {
                let device = state.usable(id)?;
                if !device.endpoint(pipe)?.is_configured {
                    return Ok(None);
                }
                let last = device.configured().filter(|n| *n != index).max().unwrap_or(CONTROL);
                let input = self.input();
                input.add_slot(device.place, device.hub, last);
                input.drop_endpoint(index);
                Ok(Some(Command::configure(device.slot, input.address())))
            })?;
            self.host.barrier();
            command.map_or(Ok(()), |command| check(self.run_for(command)?))
        });
        if result.is_err() {
            self.lose(id);
        }
        result?;
        self.state.with_leaf(|state| {
            state.usable(id)?.endpoint(pipe)?.is_configured = false;
            Ok(())
        })
    }

    /// Make the ring of an endpoint that is open anew, and return where it starts.  The
    /// controller must not look at it.
    fn new_ring(&self, id: Id, pipe: bus::Pipe) -> Result<u64> {
        self.state.with_leaf(|state| {
            let (_, room, n) = state.open_pipe(id, pipe)?;
            room.ring = TransferRing::new(&self.memory, pipe_memory(n), PACKETS);
            room.queued = 0;
            Ok(room.ring.position(&self.memory))
        })
    }

    /// Queue the packets of an endpoint that sends, whose ring is new, but those that wait to
    /// be read.
    fn queue_packets(&self, id: Id, pipe: bus::Pipe) -> Result<()> {
        self.state.with_leaf(|state| {
            let slot = state.usable(id)?.slot;
            let (endpoint, room, n) = state.open_pipe(id, pipe)?;
            endpoint.halt = None;
            while pipe.sends() && room.done + room.queued < room.count {
                self.queue(room, n, room.max_packet);
            }
            self.ring_doorbell(slot, pipe.index());
            Ok(())
        })
    }

    /// Queue the next packet of the pipe `room`, which is at the place `n`.
    fn queue(&self, room: &mut Pipe, n: usize, len: usize) {
        let next = (room.first + room.done + room.queued) % room.count;
        let trb = packet(self.memory.address(room.buffer(n, next)), len);
        [room.addresses[next]] = room.ring.give(&self.host, &self.memory, [trb]);
        room.queued += 1;
    }

    /// Give the endpoint `pipe` of the device `id` room, and have it start.  The caller has
    /// the gate.
    fn start_endpoint(&self, id: Id, pipe: bus::Pipe) -> Result<()> {
        let is_configured = self.state.with_leaf(|state| {
            let n = state.pipes.iter().position(|room| room.owner.is_none()).ok_or(ERR_PIPES)?;
            let endpoint = state.usable(id)?.endpoint(pipe)?;
            endpoint.pipe = Some(n as u8);
            let (is_configured, size) = (endpoint.is_configured, usize::from(endpoint.max_packet));
            let room = &mut state.pipes[n];
            room.owner = Some((id.n as u8, pipe.index()));
            room.max_packet = size;
            let most = if pipe.sends() { MAX_QUEUED } else { 1 };
            room.count = ((PIPE_LEN - PACKETS) / size).min(most);
            (room.first, room.done, room.queued) = (0, 0, 0);
            Ok(is_configured)
        })?;
        if is_configured {
            self.move_or_lose(id, pipe.index(), |controller| controller.new_ring(id, pipe))?;
        } else {
            self.configure(id, pipe)?;
        }
        self.queue_packets(id, pipe)
    }

    /// Tell the controller of the endpoint `pipe`, which has room.  If it refuses, it has
    /// taken no notice of the room, which is free again.
    fn configure(&self, id: Id, pipe: bus::Pipe) -> Result<()> {
        let ring = self.new_ring(id, pipe)?;
        let index = pipe.index();
        let completion = self.turn.with(|_| {
            let command = self.state.with_leaf(|state| {
                let device = state.usable(id)?;
                let Endpoint { max_packet, interval, .. } = *device.endpoint(pipe)?;
                let kind = Kind::Interrupt { sends: pipe.sends(), interval };
                let input = self.input();
                input.add_slot(device.place, device.hub, device.last_context(index));
                let endpoint = context::Endpoint { kind, max_packet, ring };
                input.add_endpoint(index, device.place.speed, endpoint);
                Ok(Command::configure(device.slot, input.address()))
            })?;
            self.host.barrier();
            self.run_for(command)
        });
        let completion = match completion {
            Ok(completion) => completion,
            Err(err) => {
                self.lose(id);
                return Err(err);
            }
        };
        self.state.with_leaf(|state| {
            let result = check(completion);
            let endpoint = state.usable(id)?.endpoint(pipe)?;
            endpoint.is_configured = result.is_ok();
            if result.is_err()
                && let Some(n) = endpoint.pipe.take()
            {
                state.pipes[usize::from(n)].owner = None;
            }
            result
        })
    }

    /// Stop the endpoint `pipe`, which is being closed, and free its room.
    fn stop_endpoint(&self, id: Id, pipe: bus::Pipe) -> Result<()> {
        self.park(id, pipe)?;
        self.state.with_leaf(|state| {
            let endpoint = state.usable(id)?.endpoint(pipe)?;
            if let Some(n) = endpoint.pipe.take() {
                state.pipes[usize::from(n)].owner = None;
            }
            Ok(())
        })
    }

    /// End the halt of the endpoint `pipe`, which is stopped, for the device `id` and the
    /// controller, which doesn't know it any more then.
    ///
    /// The device starts its data toggle again.  A controller does so for an endpoint that is
    /// reset, but only a halted one can be, and not every error halts it.  One that is added
    /// anew always does (4.6.6).  The halt stays noted, so that nobody queues anything, until
    /// the caller is done.
    fn end_halt(&self, id: Id, pipe: bus::Pipe) -> Result<()> {
        self.drop_endpoint(id, pipe)?;
        self.transfer(id, Setup::clear_halt(pipe.address()), Data::ToDevice(&[])).map(|_| ())
    }

    /// Stop the endpoint `pipe` of the device `id`, whose gate the caller has, and point it at
    /// the TRB that is never given.  The controller doesn't look at its ring any more then.
    ///
    /// It doesn't either if it has no such endpoint, which is so for an open one if the device
    /// didn't take the end of a halt.  Then the commands would only fail.
    fn park(&self, id: Id, pipe: bus::Pipe) -> Result<()> {
        let is_configured =
            self.state.with_leaf(|state| Ok(state.usable(id)?.endpoint(pipe)?.is_configured))?;
        if !is_configured {
            return Ok(());
        }
        let parked = self.memory.address(device_memory(id.n) + PARKED) | 1;
        self.move_or_lose(id, pipe.index(), |_| Ok(parked))
    }

    /// Take turns at an open endpoint, and sleep until `take` gives something, for as long
    /// as the endpoint's limit says.  `is_ready` says that it would, or fails.
    ///
    /// With no limit the sleep ends by a packet, a halt, the end of the device or a note, and
    /// by nothing else.  A timed sleep can't be interrupted by a note, so with a limit it is
    /// cut into pieces of [`NOTE_MS`].  Whatever else ends it still does so at once.
    fn wait_at<T>(
        &self,
        number: u32,
        pipe: bus::Pipe,
        mut take: impl FnMut(&mut State, Id) -> Result<Option<T>>,
        is_ready: impl Fn(&Pipe) -> bool,
    ) -> Result<T> {
        let (id, n, limit_ms) = self.state.with_leaf(|state| {
            let id = state.id_of(number)?;
            let (endpoint, _, n) = state.open_pipe(id, pipe)?;
            Ok((id, n, u64::from(endpoint.limit_ms)))
        })?;
        let turn = &self.turns[n];
        turn.lock.with_interruptible(|_| {
            let start = monotonic_ns();
            loop {
                check_interrupted()?;
                if let Some(taken) = self.state.with_leaf(|state| take(state, id))? {
                    return Ok(taken);
                }
                let is_over = || {
                    self.state.with_leaf(|state| match state.open_pipe(id, pipe) {
                        Ok((endpoint, room, _)) => endpoint.halt.is_some() || is_ready(room),
                        Err(_) => true,
                    })
                };
                if limit_ms == 0 {
                    turn.ready.sleep(is_over)?;
                    continue;
                }
                let passed_ms = monotonic_ns().wrapping_sub(start) / 1_000_000;
                let left_ms = limit_ms.saturating_sub(passed_ms);
                if left_ms == 0 {
                    return Err(ERR_TIMED_OUT);
                }
                turn.ready.tsleep(is_over, left_ms.min(NOTE_MS));
            }
        })
    }
}

/// Whether a port of a hub has no device any more that was there when it was last looked at.
fn has_lost_its_device(port: PortStatus) -> bool {
    let mut changes = port.changes();
    let is_new =
        |change| matches!(change, PortFeature::ConnectionChange | PortFeature::EnableChange);
    !port.is_enabled() || !port.is_connected() || changes.any(is_new)
}

/// How long a note may wait for the process that reads with a limit.
const NOTE_MS: u64 = 100;

/// The largest packet at `speed` of an interrupt endpoint (USB 2.0, 5.7.3).
fn max_packet_at(speed: Speed) -> u16 {
    match speed {
        Speed::Low => 8,
        Speed::Full => 64,
        Speed::High => MAX_PACKET,
    }
}

impl<H: Host + Sync> Bus for Controller<H> {
    fn ports(&self) -> u8 {
        self.capabilities.ports
    }

    fn switches_power(&self) -> bool {
        self.capabilities.power_switches
    }

    fn port_status(&self, port: u8) -> Result<[u8; 4]> {
        Controller::port_status(self, port)
    }

    fn set_port_feature(&self, port: u8, feature: u16) -> Result<()> {
        Controller::set_port_feature(self, port, feature)
    }

    fn clear_port_feature(&self, port: u8, feature: u16) -> Result<()> {
        Controller::clear_port_feature(self, port, feature)
    }

    fn open_hub(&self, pipe: bus::Pipe) -> Result<()> {
        Controller::open_hub(self, pipe)
    }

    fn close_hub(&self, pipe: bus::Pipe) {
        Controller::close_hub(self, pipe)
    }

    fn hub_is_open(&self, pipe: bus::Pipe) -> bool {
        Controller::hub_is_open(self, pipe)
    }

    fn read_changes(&self, buf: &mut [u8]) -> Result<usize> {
        Controller::read_changes(self, buf)
    }

    /// If this fails, the port is disabled, as what is there may have no address, and then no
    /// other device may be without one.  A device that was added there before is left alone.
    /// So is a port of a hub that wasn't reset, or was turned off since for another.
    fn attach(&self, socket: Socket, speed: Speed) -> Result<u32> {
        let Socket { hub, port } = socket;
        if hub != 0 {
            let result = self.add_at(socket, speed);
            if result.is_err_and(|err| err != ERR_INUSE) {
                self.fresh.with(|_| {
                    self.turn_off(socket, &|state| state.unaddressed == Some(socket));
                });
            }
            return result;
        }
        if port == 0 || port > self.capabilities.ports || !self.is_usb2(port) {
            return Err(ERR_PORT);
        }
        let result = self.add_at(socket, speed);
        if result.is_err() {
            self.state.with_leaf(|state| {
                if state.failure.is_none() && !state.has_usable_at(socket) {
                    let portsc = self.look_at_port(state, port);
                    self.disable_port(state, port, portsc);
                }
            });
            self.tell(false);
        }
        result
    }

    /// The port is disabled first, so that nothing answers any more at an address that the
    /// controller may give to another device.
    fn detach(&self, number: u32) -> Result<()> {
        let (id, socket) = self
            .state
            .with_leaf(|state| state.id_of(number).map(|id| (id, state.devices[id.n].socket)))?;
        self.turn_off(socket, &|state| state.usable(id).is_ok());
        self.let_go(Gone::New);
        Ok(())
    }

    /// The controller is told at once, before any device can be behind the hub.
    fn set_hub(&self, number: u32, hub: HubInfo) -> Result<()> {
        let set = |id: Id| {
            let completion = self.turn.with(|_| {
                let command = self.state.with_leaf(|state| {
                    let has_devices = state.has_devices_behind(id.n);
                    let device = state.usable(id)?;
                    if device.place.speed == Speed::Low || hub.ports == 0 {
                        return Err(ERR_BADARG);
                    }
                    if device.place.hubs() == HUBS_MAX {
                        return Err(ERR_TIERS);
                    }
                    if has_devices {
                        return Err(ERR_INUSE);
                    }
                    let input = self.input();
                    input.add_slot(device.place, Some(hub), device.last_context(CONTROL));
                    Ok(Command::configure(device.slot, input.address()))
                })?;
                self.host.barrier();
                Ok(self.run_for(command))
            })?;
            if completion.is_err() {
                self.lose(id);
            }
            check(completion?)?;
            self.state.with_leaf(|state| state.usable(id).map(|device| device.hub = Some(hub)))
        };
        self.with_gate(Wait::Uninterrupted, number, set)
    }

    fn device(&self, n: usize) -> Option<DeviceInfo> {
        self.state.with_leaf(|state| {
            let device = state.devices.get(n)?;
            let Device { number, socket, place: Place { speed, .. }, .. } = *device;
            let is_here = device.presence == Presence::Here && state.failure.is_none();
            is_here.then_some(DeviceInfo { number, socket, speed })
        })
    }

    fn find(&self, number: u32) -> Option<DeviceInfo> {
        (0..DEVICES).filter_map(|n| self.device(n)).find(|device| device.number == number)
    }

    fn endpoint(&self, number: u32, pipe: bus::Pipe) -> Option<EndpointInfo> {
        self.state.with_leaf(|state| {
            let id = state.id_of(number).ok()?;
            let device = &mut state.devices[id.n];
            if pipe == bus::Pipe::CONTROL {
                let (max_packet, is_open) = (device.max_packet, device.is_open);
                let phase = Phase::Enabled;
                return Some(EndpointInfo { phase, max_packet, interval: 0, is_open });
            }
            let Endpoint { max_packet, interval, is_open, is_configured, halt, .. } =
                *device.endpoint(pipe).ok()?;
            let phase = match (halt, is_configured) {
                (Some(_), _) => Phase::Halted,
                (None, true) => Phase::Enabled,
                (None, false) => Phase::Config,
            };
            Some(EndpointInfo { phase, max_packet, interval, is_open })
        })
    }

    fn make_endpoint(&self, number: u32, pipe: bus::Pipe) -> Result<()> {
        self.with_gate(Wait::Interruptible, number, |id| {
            let is_made = self.state.with_leaf(|state| match state.usable(id)?.endpoint(pipe) {
                Ok(endpoint) if endpoint.is_open => Err(ERR_INUSE),
                Ok(_) => Ok(true),
                Err(ERR_NOENT) => Ok(false),
                Err(err) => Err(err),
            })?;
            if is_made {
                self.drop_endpoint(id, pipe)?;
            }
            self.state.with_leaf(|state| {
                let n = usize::from(pipe.index() - FIRST_INDEX);
                state.usable(id)?.endpoints[n] = Endpoint {
                    is_made: true,
                    max_packet: DEFAULT_PACKET,
                    interval: DEFAULT_INTERVAL,
                    ..Endpoint::NONE
                };
                Ok(())
            })
        })
    }

    fn set_max_packet(&self, number: u32, pipe: bus::Pipe, max_packet: u16) -> Result<()> {
        self.state.with_leaf(|state| {
            let id = state.id_of(number)?;
            let device = &mut state.devices[id.n];
            if !(1..=max_packet_at(device.place.speed)).contains(&max_packet) {
                return Err(ERR_BADARG);
            }
            let endpoint = device.endpoint(pipe)?;
            if endpoint.is_open || endpoint.is_configured {
                return Err(ERR_INUSE);
            }
            endpoint.max_packet = max_packet;
            Ok(())
        })
    }

    fn set_interval(&self, number: u32, pipe: bus::Pipe, interval: u8) -> Result<()> {
        self.state.with_leaf(|state| {
            let id = state.id_of(number)?;
            let endpoint = state.devices[id.n].endpoint(pipe)?;
            if endpoint.is_open || endpoint.is_configured {
                return Err(ERR_INUSE);
            }
            endpoint.interval = interval;
            Ok(())
        })
    }

    fn set_limit(&self, number: u32, pipe: bus::Pipe, ms: u32) -> Result<()> {
        self.state.with_leaf(|state| {
            let id = state.id_of(number)?;
            let device = &mut state.devices[id.n];
            if pipe != bus::Pipe::CONTROL {
                device.endpoint(pipe)?.limit_ms = ms;
            } else if (1..=CONTROL_LIMIT_MS).contains(&ms) {
                device.limit_ms = ms;
            } else {
                return Err(ERR_BADARG);
            }
            Ok(())
        })
    }

    fn info(&self, number: u32) -> Option<([u8; INFO_MAX], usize)> {
        self.state.with_leaf(|state| {
            let id = state.id_of(number).ok()?;
            let device = &state.devices[id.n];
            Some((device.info, device.info_len))
        })
    }

    fn set_info(&self, number: u32, info: &[u8]) -> Result<()> {
        self.state.with_leaf(|state| {
            let id = state.id_of(number)?;
            let device = &mut state.devices[id.n];
            device.info.get_mut(..info.len()).ok_or(ERR_BADARG)?.copy_from_slice(info);
            device.info_len = info.len();
            Ok(())
        })
    }

    /// The halt that an endpoint was closed with is cleared first.
    fn open(&self, number: u32, pipe: bus::Pipe) -> Result<()> {
        self.with_gate(Wait::Interruptible, number, |id| {
            let is_halted = self.state.with_leaf(|state| {
                let device = state.usable(id)?;
                let (is_open, is_halted) = if pipe == bus::Pipe::CONTROL {
                    (&mut device.is_open, false)
                } else {
                    let endpoint = device.endpoint(pipe)?;
                    (&mut endpoint.is_open, endpoint.halt.is_some())
                };
                if core::mem::replace(is_open, true) { Err(ERR_INUSE) } else { Ok(is_halted) }
            })?;
            if pipe == bus::Pipe::CONTROL {
                return Ok(());
            }
            let result = if is_halted { self.end_halt(id, pipe) } else { Ok(()) }
                .and_then(|()| self.start_endpoint(id, pipe));
            if result.is_err() {
                self.state.with_leaf(|state| {
                    if let Ok(endpoint) = state.usable(id).and_then(|device| device.endpoint(pipe))
                    {
                        endpoint.is_open = false;
                    }
                });
            }
            result
        })
    }

    /// This isn't interrupted, and may wait for a control transfer of another process with
    /// the same device, which is bounded.
    fn close(&self, number: u32, pipe: bus::Pipe) {
        let _ = self.with_gate(Wait::Uninterrupted, number, |id| {
            if pipe == bus::Pipe::CONTROL {
                return self
                    .state
                    .with_leaf(|state| state.usable(id).map(|device| device.is_open = false));
            }
            let result = self.stop_endpoint(id, pipe);
            self.state.with_leaf(|state| {
                state.usable(id)?.endpoint(pipe)?.is_open = false;
                Ok(())
            })?;
            result
        });
    }

    /// SET_ADDRESS is the controller's to send.  A new configuration has the device's
    /// endpoints start anew, so none may be open.  CLEAR_FEATURE has one do so of which the
    /// controller must be told, which [`Bus::clear_halt`] does.  The reset of a hub's port is
    /// only for a hub that the driver knows as one.  The driver itself sends such a hub requests,
    /// so a note that comes while this one waits for them doesn't fail it.
    fn control(&self, number: u32, setup: Setup, mut data: Data<'_>) -> Result<usize> {
        let request = (setup.request_type, setup.request);
        if request == SET_ADDRESS {
            return Err(ERR_BADREQUEST);
        }
        if request == SET_PORT_FEATURE && setup.value == PortFeature::Reset as u16 {
            let port = u8::try_from(setup.index).map_err(|_| ERR_BADREQUEST)?;
            return self.reset_behind(number, port, setup);
        }
        let is_hub = self.state.with_leaf(|state| {
            state.id_of(number).is_ok_and(|id| state.devices[id.n].hub.is_some())
        });
        let wait = if is_hub { Wait::Uninterrupted } else { Wait::Interruptible };
        self.with_gate(wait, number, |id| {
            let is_hub = self.state.with_leaf(|state| {
                let device = state.usable(id)?;
                if request == SET_CONFIGURATION && device.endpoints.iter().any(|end| end.is_open) {
                    return Err(ERR_INUSE);
                }
                let is_known = bus::Pipe::of_address(setup.index)
                    .is_some_and(|pipe| device.endpoint(pipe).is_ok());
                if request == CLEAR_ENDPOINT_FEATURE && is_known {
                    return Err(ERR_BADREQUEST);
                }
                Ok(device.hub.is_some())
            })?;
            let moved = self.transfer(id, setup, data.reborrow())?;
            if is_hub {
                let answer = if let Data::ToHost(bytes) = &data { &bytes[..moved] } else { &[] };
                self.follow_hub(id, setup, answer);
            }
            if request == SET_CONFIGURATION {
                self.drop_endpoints(id)?;
            }
            Ok(moved)
        })
    }

    fn read(&self, number: u32, pipe: bus::Pipe, buf: &mut [u8]) -> Result<usize> {
        if !pipe.sends() {
            return Err(ERR_BADARG);
        }
        let take = |state: &mut State, id: Id| {
            let slot = state.usable(id)?.slot;
            let (endpoint, room, n) = state.open_pipe(id, pipe)?;
            if room.done == 0 {
                return endpoint.halt.map_or(Ok(None), Err);
            }
            let len = usize::from(room.lengths[room.first]);
            let packet = buf.get_mut(..len).ok_or(ERR_PACKET)?;
            self.memory.copy_out(room.buffer(n, room.first), packet);
            room.forget();
            if endpoint.halt.is_none() {
                self.queue(room, n, room.max_packet);
                self.ring_doorbell(slot, pipe.index());
            }
            Ok(Some(len))
        };
        self.wait_at(number, pipe, take, |room| room.done > 0)
    }

    /// The packet is sent when this returns.  One that was interrupted may still send it, and
    /// then the next waits for that first.  If the endpoint halted and that was cleared before
    /// the process could see it, the packet is off the ring, and nobody knows whether it was
    /// sent.
    fn write(&self, number: u32, pipe: bus::Pipe, packet: &[u8]) -> Result<()> {
        if pipe.sends() {
            return Err(ERR_BADARG);
        }
        let mut is_queued = false;
        let step = |state: &mut State, id: Id| {
            let slot = state.usable(id)?.slot;
            let (endpoint, room, n) = state.open_pipe(id, pipe)?;
            if packet.len() > room.max_packet {
                return Err(ERR_PACKET);
            }
            if let Some(halt) = endpoint.halt {
                return Err(halt);
            }
            if room.done > 0 {
                room.forget();
                if is_queued {
                    return Ok(Some(()));
                }
            }
            if room.queued == 0 && is_queued {
                return Err(ERR_NO_ANSWER);
            }
            if room.queued == 0 {
                self.memory.copy_in(room.buffer(n, room.first), packet);
                self.queue(room, n, packet.len());
                self.ring_doorbell(slot, pipe.index());
                is_queued = true;
            }
            Ok(None)
        };
        self.wait_at(number, pipe, step, |room| room.done > 0 || room.queued == 0)
    }

    /// The controller's side of an open endpoint is stopped before the device is told, so
    /// that nothing moves until both start again.  One that isn't halted is left alone.  If the
    /// device doesn't do its part, the endpoint stays halted, and this can be tried again.  If the
    /// controller doesn't take the endpoint back, the device is gone, as an open endpoint has
    /// to have room.
    fn clear_halt(&self, number: u32, pipe: bus::Pipe) -> Result<()> {
        if pipe == bus::Pipe::CONTROL {
            return self.state.with_leaf(|state| state.id_of(number).map(|_| ()));
        }
        self.with_gate(Wait::Interruptible, number, |id| {
            let (is_halted, is_open) = self.state.with_leaf(|state| {
                let endpoint = state.usable(id)?.endpoint(pipe)?;
                Ok((endpoint.halt.is_some(), endpoint.is_open))
            })?;
            if !is_halted {
                return Ok(());
            }
            if is_open {
                self.park(id, pipe)?;
            }
            self.end_halt(id, pipe)?;
            if !is_open {
                return self.state.with_leaf(|state| {
                    state.usable(id)?.endpoint(pipe)?.halt = None;
                    Ok(())
                });
            }
            if let Err(err) = self.configure(id, pipe) {
                self.lose(id);
                return Err(err);
            }
            self.queue_packets(id, pipe)
        })
    }

    fn usage(&self) -> Usage {
        self.state.with_leaf(|state| Usage {
            devices: state
                .devices
                .iter()
                .filter(|device| device.presence != Presence::Free)
                .count(),
            open_endpoints: state.pipes.iter().filter(|pipe| pipe.owner.is_some()).count(),
            max_devices: DEVICES,
            max_open_endpoints: PIPES,
        })
    }

    fn failure(&self) -> Option<&'static str> {
        Controller::failure(self)
    }

    fn settle(&self) -> Remains {
        let open_files = self.state.with_leaf(|state| {
            let of_device = |device: &Device| {
                let open = device.endpoints.iter().filter(|endpoint| endpoint.is_open).count();
                if device.is_usable() { open + usize::from(device.is_open) } else { 0 }
            };
            let open: usize = state.devices.iter().map(of_device).sum();
            Hub::open_files(&state.hub) + open
        });
        self.state.with_leaf(|state| {
            for n in 0..DEVICES {
                let port = state.devices[n].place.port;
                if state.devices[n].is_usable() && state.failure.is_none() {
                    let portsc = self.look_at_port(state, port);
                    self.disable_port(state, port, portsc);
                }
                state.lose(n);
            }
        });
        self.tell(false);
        Remains { open_files, kept_devices: self.let_go(Gone::All) }
    }
}
