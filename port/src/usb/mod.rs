//! USB: what is the same on every machine.
//!
//! A machine starts its controllers with the driver in [`xhci`].  [`crate::devusb`] serves
//! each to programs, and knows it as a [`Bus`].

pub mod xhci;

use core::sync::atomic::{AtomicU32, Ordering};

use crate::Result;
use crate::dev::ERR_NOMEM;
use ::usb::Speed;

/// The error string for a device that was unplugged, reset or detached.
pub const ERR_DETACHED: &str = "usb device is detached";

/// The error string for a transfer that a device refused.
pub const ERR_STALLED: &str = "usb device refuses the request or has halted the endpoint";

/// The error string for a device that didn't answer, or not in a way that can be read.
pub const ERR_NO_ANSWER: &str = "crc/timeout";

/// The error string for a read of an endpoint that got nothing in the time it was given.
pub const ERR_TIMED_OUT: &str = "timed out";

/// The error string for a request that isn't for programs, or that a root hub lacks.
pub const ERR_BADREQUEST: &str = "usb request not allowed here";

/// The error string for a read with no room for a packet, or a write of more than one.
pub const ERR_PACKET: &str = "not the size of a usb packet";

/// The error string for a port that has nothing to reset or to attach.
pub const ERR_PORT: &str = "no usb device is ready at that port";

/// The error string for a hub behind five others, which USB doesn't allow.
pub const ERR_TIERS: &str = "too many usb hubs behind one another";

/// The most bytes of data that one control transfer moves.
pub const CONTROL_MAX: usize = 4096;

/// How long a control transfer may take unless it is told otherwise, and at most.
pub const CONTROL_LIMIT_MS: u32 = 5_000;

/// The most bytes of the text that a program gives a device.
pub const INFO_MAX: usize = 64;

/// A number for a new device or root hub, which none has had, so that what is left of an
/// old one never reaches another.
pub(crate) fn new_number() -> Result<u32> {
    static NEXT: AtomicU32 = AtomicU32::new(1);
    let next = |number: u32| number.checked_add(1);
    NEXT.try_update(Ordering::Relaxed, Ordering::Relaxed, next).map_err(|_| ERR_NOMEM)
}

/// An endpoint's number and direction: endpoint 0, which has both, or an interrupt
/// endpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pipe(u8);

impl Pipe {
    /// Endpoint 0.
    pub const CONTROL: Pipe = Pipe(1);

    /// The pipe of endpoint `number`, from 1 to 15, which `sends` to the host or takes.
    pub fn new(number: u8, sends: bool) -> Option<Pipe> {
        (1..=15).contains(&number).then_some(Pipe(2 * number + u8::from(sends)))
    }

    /// The pipe with the index `index`, which is xHCI's: twice the number, plus 1 if it
    /// sends to the host.
    pub fn of_index(index: u8) -> Option<Pipe> {
        (1..=31).contains(&index).then_some(Pipe(index))
    }

    pub fn index(self) -> u8 {
        self.0
    }

    pub fn number(self) -> u8 {
        self.0 / 2
    }

    /// Whether it sends to the host.  Endpoint 0 does that too.
    pub fn sends(self) -> bool {
        self.0 % 2 == 1
    }

    /// The pipe of an endpoint's address in a request, where bit 7 is its direction.
    pub fn of_address(address: u16) -> Option<Pipe> {
        Pipe::new((address & 0xf) as u8, address & 0x80 != 0)
    }

    fn address(self) -> u8 {
        self.number() | if self.sends() { 0x80 } else { 0 }
    }
}

/// How far an endpoint is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Phase {
    /// The controller doesn't know it yet, and its packets and interval can be changed.
    Config,
    Enabled,

    /// It moves nothing until its halt is cleared.
    Halted,
}

/// What a program can see of an endpoint.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EndpointInfo {
    pub phase: Phase,
    pub max_packet: u16,
    pub interval: u8,
    pub is_open: bool,
}

/// What a program can see of a device.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DeviceInfo {
    pub number: u32,
    pub socket: Socket,
    pub speed: Speed,
}

/// A port of a hub, which is the device with the number `hub`, or the root hub if that is 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Socket {
    pub hub: u32,
    pub port: u8,
}

/// What the controller has to know of a hub.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct HubInfo {
    pub ports: u8,

    /// The gap that its translator needs between transactions, in bit times of full speed: 8,
    /// 16, 24 or 32.
    pub think_time: u8,

    /// Whether each port has a translator of its own, and they are in use.
    pub has_many_translators: bool,
}

/// The data of a control transfer.
pub enum Data<'a> {
    ToHost(&'a mut [u8]),
    ToDevice(&'a [u8]),
}

impl Data<'_> {
    /// The same data, for a call after which it is still needed.
    pub(crate) fn reborrow(&mut self) -> Data<'_> {
        match self {
            Data::ToHost(bytes) => Data::ToHost(bytes),
            Data::ToDevice(bytes) => Data::ToDevice(bytes),
        }
    }
}

/// The memory for devices that a controller has, in use and in all.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Usage {
    pub devices: usize,
    pub open_endpoints: usize,
    pub max_devices: usize,
    pub max_open_endpoints: usize,
}

/// What is left once every device of a controller has been let go.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Remains {
    /// The files of its endpoints that were still open.
    pub open_files: usize,

    /// The devices whose memory the controller may still use.
    pub kept_devices: usize,
}

/// A controller, for [`crate::devusb`].
///
/// A device is known by its number and an endpoint by its [`Pipe`].  Every call checks
/// both, so one for a device that is gone fails with [`ERR_DETACHED`] and does nothing.
/// All may sleep, and are for a running process.
pub trait Bus: Sync {
    /// The number of ports.  Those that aren't for USB 2 never have anything.
    fn ports(&self) -> u8;

    /// Whether the power of each port can be switched.
    fn switches_power(&self) -> bool;

    /// The state and the changes of a port, as a hub sends them.
    fn port_status(&self, port: u8) -> Result<[u8; 4]>;

    /// Do the request SET_FEATURE of a hub's port.  One for a reset returns when that has
    /// ended.
    fn set_port_feature(&self, port: u8, feature: u16) -> Result<()>;
    fn clear_port_feature(&self, port: u8, feature: u16) -> Result<()>;

    /// Open the root hub's endpoint 0, or the one that tells of changes, which only one
    /// can have open.
    fn open_hub(&self, pipe: Pipe) -> Result<()>;
    fn close_hub(&self, pipe: Pipe);
    fn hub_is_open(&self, pipe: Pipe) -> bool;

    /// Sleep until a port has changed, and give the hub's map of those that have.
    fn read_changes(&self, buf: &mut [u8]) -> Result<usize>;

    /// Give the device at `socket`, which was just reset, an address, and return its number.
    fn attach(&self, socket: Socket, speed: Speed) -> Result<u32>;

    /// Take the device for a hub, which has been given its configuration.
    fn set_hub(&self, number: u32, hub: HubInfo) -> Result<()>;

    /// Let a device go, whoever uses it, and what is behind it if it is a hub.
    fn detach(&self, number: u32) -> Result<()>;

    /// The device at the place `n`, or `None` if there is none now.  There are as many
    /// places as [`Usage::max_devices`].
    fn device(&self, n: usize) -> Option<DeviceInfo>;
    fn find(&self, number: u32) -> Option<DeviceInfo>;
    fn endpoint(&self, number: u32, pipe: Pipe) -> Option<EndpointInfo>;

    /// Make an interrupt endpoint, or make it anew.
    fn make_endpoint(&self, number: u32, pipe: Pipe) -> Result<()>;
    fn set_max_packet(&self, number: u32, pipe: Pipe, max_packet: u16) -> Result<()>;
    fn set_interval(&self, number: u32, pipe: Pipe, interval: u8) -> Result<()>;

    /// Bound a control transfer, or a read or write of an interrupt endpoint, where 0 is no
    /// limit.
    fn set_limit(&self, number: u32, pipe: Pipe, ms: u32) -> Result<()>;
    fn info(&self, number: u32) -> Option<([u8; INFO_MAX], usize)>;
    fn set_info(&self, number: u32, info: &[u8]) -> Result<()>;

    fn open(&self, number: u32, pipe: Pipe) -> Result<()>;
    fn close(&self, number: u32, pipe: Pipe);

    /// Do a control transfer, and return how many bytes of data were moved.
    fn control(&self, number: u32, setup: ::usb::Setup, data: Data<'_>) -> Result<usize>;

    /// Take the oldest packet from an interrupt endpoint that is open.
    fn read(&self, number: u32, pipe: Pipe, buf: &mut [u8]) -> Result<usize>;

    /// Send one packet to an interrupt endpoint that is open.
    fn write(&self, number: u32, pipe: Pipe, packet: &[u8]) -> Result<()>;
    fn clear_halt(&self, number: u32, pipe: Pipe) -> Result<()>;

    fn usage(&self) -> Usage;

    /// Why the controller failed, if it has.
    fn failure(&self) -> Option<&'static str>;

    /// Let every device go, when no process uses any.
    fn settle(&self) -> Remains;
}
