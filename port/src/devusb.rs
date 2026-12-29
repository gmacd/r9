//! The USB device `#u`: a directory `usb` with a directory for each endpoint, after Plan 9's
//! `usb(3)`.  Programs find out what is plugged in and drive it.  The kernel only moves data.
//!
//! `ep1.0` is endpoint 0 of device 1, and `ep1.1` an endpoint that sends to the host.  One
//! that takes from it has a `w` after its number, as `ep1.1w`.  Every device and every root
//! hub has a number of its own, which is never used again.  So a name or an open file of a
//! device that is gone never reaches another.
//!
//! # `ctl` in an endpoint's directory
//!
//! Its first line says what the endpoint is, in words with a blank between them:
//!
//! ```text
//! enabled interrupt r speed full maxpkt 8 pollival 10 hub 1 port 2 busy
//! ```
//!
//! - `config` until the endpoint is opened, and again after a new configuration, or a
//!   `clrhalt` while it is closed; then `enabled`, `halted` while it moves nothing until
//!   `clrhalt`, and `detached` for a root hub whose controller failed;
//! - `control` or `interrupt`, and `r`, `w` or `rw`;
//! - the speed, the largest packet, and the interval as the endpoint's descriptor has it;
//! - the number of the hub that it is at and its port there, both 0 for a root hub;
//! - `busy` while `data` is open and else `idle`.
//!
//! The second line is the text that a program gave the device, or says what is wrong with a
//! root hub's controller.  After them a hub has a line `port 2 device 5` for each device that is
//! plugged into it.
//!
//! A write is one message.  Those of endpoint 0 are for the whole device:
//!
//! | Message | At | What it does |
//! |---|---|---|
//! | `hub 4 8 one` | endpoint 0 | has the kernel know the device as a hub with 4 ports, a translator that needs 8 bit times between transactions (8, 16, 24 or 32), and `one` translator or, if its setting for that was chosen, `many` |
//! | `newdev full 2` | a hub | gives the device at port 2 an address, and makes its endpoint 0; if it fails, the port has to be reset again, but not after `file is in use`: the device that was added there works, and a reset would let it go |
//! | `new 1 intr r` | endpoint 0 | makes endpoint 1, or makes it anew; `w` for one that takes |
//! | `info text` | endpoint 0 | keeps up to 64 bytes for the second line, none a control character; `info` alone, without a blank after it, is refused |
//! | `detach` | any but a root hub's | lets the whole device go, with all that is behind it if it is a hub, and has its port disabled |
//! | `maxpkt 8` | an endpoint in `config` | the bytes of a packet: at most 8 at low, 64 at full and 1024 at high speed, without the bits 12:11 of `wMaxPacketSize` |
//! | `pollival 10` | an endpoint in `config` | its descriptor's `bInterval` |
//! | `clrhalt` | any but a root hub's | ends the halt, at the device too; if that fails it can be tried again |
//! | `timeout 500` | any but a root hub's | bounds each read and write, in ms: 1 to 5000 at endpoint 0, and at others 0 for no limit |
//!
//! `/dev/usb/ctl` is only read.  It has the first line of every endpoint, after its name, and
//! for each root hub how much of its controller's memory is in use:
//!
//! ```text
//! usage 1 devices 1 of 16 endpoints 1 of 16
//! ```
//!
//! That is what there is room for: 16 devices, and 16 interrupt endpoints open at a time, for
//! each controller.  With no room `newdev` or the open fails, and nothing is left half made.
//!
//! # `data`
//!
//! One program at a time has it open.
//!
//! At endpoint 0 a write is a request: the 8 bytes of a setup packet, and after them the data
//! that goes to the device, up to 4096 bytes.  If the request is for data, nothing is sent yet.
//! The next read sends it, for no more bytes than the read has room for, and gives the answer.
//! A request takes 5 s at most, or what `timeout` says if that is less.  A note doesn't end
//! one that has begun.
//!
//! At an interrupt endpoint a read waits for a packet and gives one, which may be empty.  A
//! report that is longer than a packet comes in several, the last of which is shorter than
//! the others or ends it by length.  While nobody reads, 3 to 8 packets are taken from the
//! device, fewer the larger they are, and then it keeps its own.  A read that is interrupted,
//! or that got nothing in the time set with `timeout`, has taken nothing and stops nothing.  A
//! write sends one packet and waits until it was sent.  One that is interrupted, or whose time
//! is up, leaves the packet to be sent.
//!
//! # A root hub
//!
//! `data` of its endpoint 0 answers the requests of a hub (USB 2.0, 11.24.2) that are for the
//! hub's descriptor, its status and its ports, and no others.  A reset has ended when the
//! request for it returns.  It turns off any other port that was reset and had no `newdev`
//! since, as only one device may be without an address: one port is done after the other.  To
//! wait until a new connection is steady, 100 ms (USB 2.0, 7.1.7.3), is for the program.  A
//! read of endpoint 1 waits until a port has a change and gives the map of those that have
//! one, for as long as they do: it is for the program to clear them.  Once the controller has
//! failed, the read fails.
//!
//! If the controller can't go on with a device, the kernel gives that device up.  It has the
//! controller disable the port, and the port tells of a change of that, `C_PORT_ENABLE`, as a
//! hub does for an error.  There still is something connected then, and a reset and `newdev`
//! add it anew.  A program goes by that change and not by the bit for an enabled port: some
//! controllers, as that of QEMU, leave the port enabled.  A program that sends `detach`, or
//! whose `newdev` fails, knows that itself, and no change is told.
//!
//! A program that opens endpoint 1 is told of every port with a device as if that had just
//! been plugged in.  So one that starts after another has died does with each what it
//! always does: it resets the port, which lets go of the device that was there, and adds the
//! device anew.  It takes nothing over, as it can't know how far the other had come.
//!
//! # Another hub
//!
//! A hub that is plugged in is a device like any other, and a program drives it through its
//! endpoint 0 and the one that tells of changes, with the requests that a root hub takes too.
//! There are up to 5 behind one another.  The program gives the hub its configuration, says
//! `hub`, and powers the ports.  Then for each device it sends the port's reset, waits until the
//! port's status says that this is over, and says `newdev` at the hub.  A reset is refused
//! before `hub`, as the kernel has to know of it: it turns off any port of any hub that was
//! reset and had no `newdev` since, and `newdev` fails at a port that is off.  So that the
//! programs of several hubs don't do that to one another, a reset at another hub waits for the
//! `newdev`, for up to a second.  A `newdev` whose device takes no address holds up the resets and
//! `newdev`s at all hubs for about 5 s.
//!
//! A hub has 600 ms for a request, whatever the limit of its endpoint 0 is, as others may
//! wait for it.  A program had better send one that failed once more, as nothing behind a hub
//! outlasts its program.
//!
//! The kernel sends a hub two requests by itself.  It turns off the port of a device that it
//! lets go, and gives up a hub that doesn't do that or doesn't answer.  And after a transfer that
//! failed it has the translator of a fast hub forget it.
//!
//! What is behind a hub goes when the hub does.  A single device goes when its port is reset or
//! turned off, or when a program reads the port's status and that says that the device was
//! unplugged or the port is off.  So a program clears what a reset has
//! changed before it says `newdev`.
//! If the kernel gives up a device behind a hub, the hub tells of no change.  Who uses the
//! device finds out, and the hub's `ctl` has no line for it any more.
//!
//! # Differences from `usb(3)`
//!
//! - A stall is an error and not a count of 0, which is an empty packet or answer.
//! - A request for data is sent by the read, so an interrupted program leaves no answer that
//!   the next one could take for its own.
//! - `pollival` is what the descriptor has, both when it is written and read.  Only who has
//!   read the descriptor sets it.
//! - An endpoint has one direction, as in USB.
//! - `hub` says what the controller has to know of a hub.
//! - Messages for bulk and isochronous endpoints, `samplesz`, `hz` and `ntds`, aren't there, nor
//!   are these.
//! - `address`, `name` and `debug` aren't there.  The kernel gives the address, and nothing
//!   needed the others.
//! - The files of a device vanish when it goes, though some are open.  What is done with
//!   those fails.
//!
//! # What a program can't do
//!
//! Requests go to the device as they are, but a few.  SET_ADDRESS is refused, because the
//! controller sends it.  So is the reset of a port by a device that the kernel doesn't know as a
//! hub.  SET_CONFIGURATION is while an interrupt endpoint is open, and so is
//! CLEAR_FEATURE for the halt of an endpoint that was made: the controller has to follow both.
//! After SET_INTERFACE a program has to make the endpoints of that interface anew, with `new`.
//! And it uses `new` for an endpoint that has moved data only after SET_INTERFACE or
//! SET_CONFIGURATION.  A SET_CONFIGURATION that failed may have been heard, so it is sent
//! again before endpoints are opened.  Otherwise the two sides may disagree on the next
//! packet, and it is lost.  No request reaches memory but a buffer of the driver's.
//!
//! # Locks
//!
//! There are none here.  [`Bus`] has the state of all but the request that waits for its
//! read, which is a leaf.

use core::fmt::Write;

use alloc::sync::Arc;

use crate::chan::{Chan, Node, Private, QTDIR, Qid};
use crate::dev::{
    self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_INTERRUPTED, ERR_NOENT, ERR_NOMEM, ERR_UNSUPPORTED,
    Text,
};
use crate::mcslock::IrqLock;
use crate::once::Once;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};
use crate::usb::{
    Bus, CONTROL_MAX, Data, DeviceInfo, ERR_BADREQUEST, ERR_DETACHED, EndpointInfo, HubInfo, Phase,
    Pipe, Remains, Socket, Usage, new_number,
};
use usb::{Setup, Speed};

/// The controllers that there is room for.
pub const MAX_BUSES: usize = 4;

/// The most bytes that a line of a `ctl` takes.
const LINE_MAX: usize = 160;

/// The most bytes that the name of a file takes.
const NAME_MAX: usize = "ep4294967295.15w".len();

/// The bytes of a setup packet.
const SETUP_LEN: usize = 8;

/// The descriptor of a hub without its map of ports, and its type (USB 2.0, 11.23.2.1).
const HUB_DESCRIPTOR_LEN: usize = 7;
const HUB_DESCRIPTOR: u16 = 0x29 << 8;

/// What it says of the ports' power, which is switched for each or not at all, and of
/// overcurrent, which is told for each.
const POWER_OF_EACH: u8 = 1;
const POWER_ALWAYS: u8 = 2;
const OVERCURRENT_OF_EACH: u8 = 1 << 3;

/// How long a port takes to have good power, in units of 2 ms (xHCI, 5.4.8).
const POWER_GOOD: u8 = 10;

/// The request to an open endpoint 0 whose answer hasn't been read.
pub struct Asked(IrqLock<Option<Setup>>);

/// A root hub: a controller, and the number that stands for it.
struct Root {
    number: u32,
    bus: &'static dyn Bus,
}

/// The USB device, and the controllers that it serves.
pub struct Usb([Once<Root>; MAX_BUSES]);

/// The machine's USB controllers, which the device serves.
pub static USB: Usb = Usb::new();

/// What a file is of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum File {
    Root,

    /// The directory `usb`, and the `ctl` in it.
    Usb,
    UsbCtl,

    /// An endpoint's directory, and the two files in that, by the device's number.
    Directory(u32, Pipe),
    Data(u32, Pipe),
    Ctl(u32, Pipe),
}

/// Where a qid's path has the kind of an endpoint's file, the index of its pipe and the
/// number of the device.
const INDEX_SHIFT: u32 = 4;
const NUMBER_SHIFT: u32 = 16;

impl File {
    fn qid(self) -> Qid {
        let of = |kind: u64, number: u32, pipe: Pipe| {
            u64::from(number) << NUMBER_SHIFT | u64::from(pipe.index()) << INDEX_SHIFT | kind
        };
        let (path, ty) = match self {
            File::Root => (0, QTDIR),
            File::Usb => (1, QTDIR),
            File::UsbCtl => (2, 0),
            File::Directory(number, pipe) => (of(3, number, pipe), QTDIR),
            File::Data(number, pipe) => (of(4, number, pipe), 0),
            File::Ctl(number, pipe) => (of(5, number, pipe), 0),
        };
        Qid { path, version: 0, ty }
    }

    fn of(qid: Qid) -> File {
        let number = (qid.path >> NUMBER_SHIFT) as u32;
        let pipe = Pipe::of_index((qid.path >> INDEX_SHIFT & 0x1f) as u8);
        match (qid.path & 0xf, pipe) {
            (1, _) => File::Usb,
            (2, _) => File::UsbCtl,
            (3, Some(pipe)) => File::Directory(number, pipe),
            (4, Some(pipe)) => File::Data(number, pipe),
            (5, Some(pipe)) => File::Ctl(number, pipe),
            _ => File::Root,
        }
    }

    fn name(self) -> Text<NAME_MAX> {
        match self {
            File::Root | File::Usb => Text::format(format_args!("usb")),
            File::UsbCtl | File::Ctl(..) => Text::format(format_args!("ctl")),
            File::Data(..) => Text::format(format_args!("data")),
            File::Directory(number, pipe) => name(number, pipe),
        }
    }
}

/// The name of an endpoint's directory.
fn name(number: u32, pipe: Pipe) -> Text<NAME_MAX> {
    let suffix = if pipe.sends() { "" } else { "w" };
    Text::format(format_args!("ep{number}.{}{suffix}", pipe.number()))
}

/// The endpoint whose directory has the name `text`.
fn parse_name(text: &[u8]) -> Option<(u32, Pipe)> {
    let (device, endpoint) =
        core::str::from_utf8(text).ok()?.strip_prefix("ep")?.split_once('.')?;
    let (endpoint, sends) = match endpoint.strip_suffix('w') {
        Some(endpoint) => (endpoint, false),
        None => (endpoint, true),
    };
    let number = device.parse().ok()?;
    let pipe = match endpoint.parse().ok()? {
        0 => Pipe::CONTROL,
        endpoint => Pipe::new(endpoint, sends)?,
    };
    (name(number, pipe).as_bytes() == text).then_some((number, pipe))
}

fn speed_name(speed: Speed) -> &'static str {
    match speed {
        Speed::Low => "low",
        Speed::Full => "full",
        Speed::High => "high",
    }
}

fn parse_speed(word: &str) -> Option<Speed> {
    [Speed::Low, Speed::Full, Speed::High].into_iter().find(|speed| speed_name(*speed) == word)
}

fn setup_of(bytes: &[u8; SETUP_LEN]) -> Setup {
    let word = |n: usize| u16::from_le_bytes([bytes[n], bytes[n + 1]]);
    Setup {
        request_type: bytes[0],
        request: bytes[1],
        value: word(2),
        index: word(4),
        len: word(6),
    }
}

/// The endpoint 1 of a root hub.
fn changes_pipe() -> Option<Pipe> {
    Pipe::new(1, true)
}

/// Puts lines after one another into the part of a file that a read is for.
struct Lines<'a> {
    offset: u64,
    buf: &'a mut [u8],

    /// The bytes of the file before the next line, and those that are in `buf`.
    before: u64,
    done: usize,
}

impl<'a> Lines<'a> {
    fn new(offset: u64, buf: &'a mut [u8]) -> Self {
        Self { offset, buf, before: 0, done: 0 }
    }

    fn add(&mut self, line: Text<LINE_MAX>) {
        let skip = self.offset.saturating_add(self.done as u64).saturating_sub(self.before);
        self.done += line.read_at(skip, &mut self.buf[self.done..]);
        self.before += line.as_bytes().len() as u64;
    }
}

/// What the first line of an endpoint's `ctl` has.
struct Line<'a> {
    phase: &'a str,
    pipe: Pipe,
    speed: Speed,
    max_packet: u16,
    interval: u8,
    hub: u32,
    port: u8,
    is_open: bool,
}

impl Line<'_> {
    /// The line, after `start`.
    fn text(&self, start: core::fmt::Arguments<'_>) -> Text<LINE_MAX> {
        let (kind, mode) = match (self.pipe, self.pipe.sends()) {
            (Pipe::CONTROL, _) => ("control", "rw"),
            (_, true) => ("interrupt", "r"),
            (_, false) => ("interrupt", "w"),
        };
        let Line { phase, max_packet, interval, hub, port, .. } = self;
        let (speed, usage) = (speed_name(self.speed), if self.is_open { "busy" } else { "idle" });
        let mut text = Text::format(start);
        let _ = writeln!(
            text,
            "{phase} {kind} {mode} speed {speed} maxpkt {max_packet} pollival {interval} hub {hub} port {port} {usage}"
        );
        text
    }
}

impl Root {
    fn has(&self, pipe: Pipe) -> bool {
        pipe == Pipe::CONTROL || Some(pipe) == changes_pipe()
    }

    /// The bytes of a map of the ports, with a bit for the hub.
    fn map_len(&self) -> usize {
        usize::from(self.bus.ports()) / 8 + 1
    }

    fn line(&self, pipe: Pipe) -> Line<'static> {
        let is_control = pipe == Pipe::CONTROL;
        Line {
            phase: if self.bus.failure().is_some() { "detached" } else { "enabled" },
            pipe,
            speed: Speed::High,
            max_packet: if is_control { 64 } else { self.map_len() as u16 },
            interval: u8::from(!is_control),
            hub: 0,
            port: 0,
            is_open: self.bus.hub_is_open(pipe),
        }
    }

    fn device_line(&self, device: &DeviceInfo, pipe: Pipe, info: &EndpointInfo) -> Line<'static> {
        Line {
            phase: match info.phase {
                Phase::Config => "config",
                Phase::Enabled => "enabled",
                Phase::Halted => "halted",
            },
            pipe,
            speed: device.speed,
            max_packet: info.max_packet,
            interval: info.interval,
            hub: self.number_of(device.socket),
            port: device.socket.port,
            is_open: info.is_open,
        }
    }

    fn devices(&self) -> impl Iterator<Item = DeviceInfo> {
        (0..self.bus.usage().max_devices).filter_map(|n| self.bus.device(n))
    }

    /// The number of the hub that has `socket`.
    fn number_of(&self, socket: Socket) -> u32 {
        if socket.hub == 0 { self.number } else { socket.hub }
    }

    /// Add a line for each device at a port of the hub `hub`.
    fn add_ports(&self, hub: u32, lines: &mut Lines<'_>) {
        for DeviceInfo { number, socket, .. } in self.devices() {
            if self.number_of(socket) == hub {
                lines.add(Text::format(format_args!("port {} device {number}\n", socket.port)));
            }
        }
    }

    /// The endpoints that the device `number` has.
    fn endpoints(&self, number: u32) -> impl Iterator<Item = (Pipe, EndpointInfo)> {
        (1..=31).filter_map(move |index| {
            let pipe = Pipe::of_index(index)?;
            Some((pipe, self.bus.endpoint(number, pipe)?))
        })
    }

    /// The pipes of the hub itself.
    fn own_pipes(&self) -> impl Iterator<Item = Pipe> {
        [Some(Pipe::CONTROL), changes_pipe()].into_iter().flatten()
    }

    /// Every endpoint, by its device's number.
    fn pipes(&self) -> impl Iterator<Item = (u32, Pipe)> {
        let own = self.own_pipes().map(|pipe| (self.number, pipe));
        own.chain(self.devices().flat_map(|DeviceInfo { number, .. }| {
            self.endpoints(number).map(move |(pipe, _)| (number, pipe))
        }))
    }

    /// Add the lines for `/dev/usb/ctl`.
    fn add_all(&self, lines: &mut Lines<'_>) {
        for pipe in self.own_pipes() {
            lines.add(self.line(pipe).text(format_args!("{} ", name(self.number, pipe).as_ref())));
        }
        for device in self.devices() {
            for (pipe, info) in self.endpoints(device.number) {
                let line = self.device_line(&device, pipe, &info);
                lines.add(line.text(format_args!("{} ", name(device.number, pipe).as_ref())));
            }
        }
        let Usage { devices, open_endpoints, max_devices, max_open_endpoints } = self.bus.usage();
        lines.add(Text::format(format_args!(
            "usage {} devices {devices} of {max_devices} endpoints {open_endpoints} of {max_open_endpoints}\n",
            self.number
        )));
    }

    /// Add the lines for the hub's own `ctl`.
    fn add_own(&self, pipe: Pipe, lines: &mut Lines<'_>) {
        lines.add(self.line(pipe).text(format_args!("")));
        let ports = self.bus.ports();
        lines.add(match self.bus.failure() {
            Some(failure) => Text::format(format_args!("{failure}\n")),
            None => Text::format(format_args!("root hub with {ports} ports\n")),
        });
        self.add_ports(self.number, lines);
    }

    /// Answer a request for data to the hub, and return how long the answer is.
    fn answer(&self, setup: Setup, buf: &mut [u8]) -> crate::Result<usize> {
        let mut answer = [0; HUB_DESCRIPTOR_LEN + 2 * 32];
        let len = match (setup.request_type, setup.request, setup.value) {
            (0xa0, 6, HUB_DESCRIPTOR) => {
                let len = HUB_DESCRIPTOR_LEN + 2 * self.map_len();
                let power = if self.bus.switches_power() { POWER_OF_EACH } else { POWER_ALWAYS };
                let kind = (HUB_DESCRIPTOR >> 8) as u8;
                answer[..6].copy_from_slice(&[
                    len as u8,
                    kind,
                    self.bus.ports(),
                    power | OVERCURRENT_OF_EACH,
                    0,
                    POWER_GOOD,
                ]);
                answer[HUB_DESCRIPTOR_LEN + self.map_len()..len].fill(0xff);
                len
            }
            (0xa0, 0, 0) => 4,
            (0xa3, 0, 0) => {
                let port = u8::try_from(setup.index).map_err(|_| ERR_BADARG)?;
                answer[..4].copy_from_slice(&self.bus.port_status(port)?);
                4
            }
            _ => return Err(ERR_BADREQUEST),
        };
        let len = len.min(buf.len()).min(usize::from(setup.len));
        buf[..len].copy_from_slice(&answer[..len]);
        Ok(len)
    }

    /// Do a request without data that is for the hub.
    fn request(&self, setup: Setup) -> crate::Result<()> {
        let port = u8::try_from(setup.index).map_err(|_| ERR_BADARG)?;
        match (setup.request_type, setup.request, setup.value) {
            (0x20, 1, 0 | 1) => Ok(()),
            (0x23, 3, feature) => self.bus.set_port_feature(port, feature),
            (0x23, 1, feature) => self.bus.clear_port_feature(port, feature),
            _ => Err(ERR_BADREQUEST),
        }
    }

    /// Do the message `words`, written to a `ctl` of the hub.
    fn control(&self, pipe: Pipe, words: &[Option<&str>; WORDS]) -> crate::Result<()> {
        match words {
            [Some("newdev"), Some(speed), Some(port), None, ..] if pipe == Pipe::CONTROL => {
                attach(self.bus, 0, speed, port)
            }
            _ => Err(ERR_BADARG),
        }
    }
}

/// Add the device at `port` of the hub `hub`, or of the root hub if that is 0.
fn attach(bus: &dyn Bus, hub: u32, speed: &str, port: &str) -> crate::Result<()> {
    let speed = parse_speed(speed).ok_or(ERR_BADARG)?;
    let port = port.parse().map_err(|_| ERR_BADARG)?;
    bus.attach(Socket { hub, port }, speed).map(|_| ())
}

/// The words that a message can have, and one more to see that there are no more.
const WORDS: usize = 5;

/// Do the message `message`, written to a `ctl` of the device `number`.
fn control(bus: &dyn Bus, number: u32, pipe: Pipe, message: &str) -> crate::Result<()> {
    if let Some(info) = message.strip_prefix("info ")
        && pipe == Pipe::CONTROL
    {
        if info.chars().any(char::is_control) {
            return Err(ERR_BADARG);
        }
        return bus.set_info(number, info.as_bytes());
    }
    fn number_of<T: core::str::FromStr>(word: &str) -> crate::Result<T> {
        word.parse().map_err(|_| ERR_BADARG)
    }
    match words_of(message) {
        [Some("detach"), None, ..] => bus.detach(number),
        [Some("clrhalt"), None, ..] => bus.clear_halt(number, pipe),
        [Some("timeout"), Some(ms), None, ..] => bus.set_limit(number, pipe, number_of(ms)?),
        [Some("maxpkt"), Some(size), None, ..] => {
            bus.set_max_packet(number, pipe, number_of(size)?)
        }
        [Some("pollival"), Some(interval), None, ..] => {
            bus.set_interval(number, pipe, number_of(interval)?)
        }
        [Some("new"), Some(endpoint), Some("intr"), Some(mode @ ("r" | "w")), None]
            if pipe == Pipe::CONTROL =>
        {
            let made = Pipe::new(number_of(endpoint)?, mode == "r").ok_or(ERR_BADARG)?;
            bus.make_endpoint(number, made)
        }
        [Some("newdev"), Some(speed), Some(port), None, ..] if pipe == Pipe::CONTROL => {
            attach(bus, number, speed, port)
        }
        [
            Some("hub"),
            Some(ports),
            Some(think_time),
            Some(translators @ ("one" | "many")),
            None,
        ] if pipe == Pipe::CONTROL => {
            let think_time = number_of(think_time)?;
            if !matches!(think_time, 8 | 16 | 24 | 32) {
                return Err(ERR_BADARG);
            }
            let has_many_translators = translators == "many";
            bus.set_hub(
                number,
                HubInfo { ports: number_of(ports)?, think_time, has_many_translators },
            )
        }
        _ => Err(ERR_BADARG),
    }
}

fn words_of(message: &str) -> [Option<&str>; WORDS] {
    let mut words = message.split_ascii_whitespace();
    core::array::from_fn(|_| words.next())
}

impl Usb {
    pub(crate) const fn new() -> Usb {
        Usb([const { Once::new() }; MAX_BUSES])
    }

    /// Serve the controller `bus`, and give the number of its root hub.  Fails when there are
    /// [`MAX_BUSES`] already.
    pub fn register(&self, bus: &'static dyn Bus) -> crate::Result<u32> {
        let number = new_number()?;
        let place = self.0.iter().find(|place| place.set(Root { number, bus }).is_ok());
        place.map(|_| number).ok_or(ERR_NOMEM)
    }

    /// Let every device of every controller go, when the programs have ended, and call `tell`
    /// with what is left of each.
    pub fn settle(&self, mut tell: impl FnMut(Remains)) {
        self.roots().for_each(|root| tell(root.bus.settle()));
    }

    fn roots(&self) -> impl Iterator<Item = &Root> {
        self.0.iter().filter_map(Once::get)
    }

    /// The root hub that has the number `number`, and `None`, or the one whose device has it,
    /// and that.
    fn find(&self, number: u32) -> crate::Result<(&Root, Option<DeviceInfo>)> {
        self.roots()
            .find_map(|root| {
                if root.number == number {
                    return Some((root, None));
                }
                root.bus.find(number).map(|device| (root, Some(device)))
            })
            .ok_or(ERR_DETACHED)
    }

    /// Whether the endpoint is there.
    fn has(&self, number: u32, pipe: Pipe) -> bool {
        self.find(number).is_ok_and(|(root, device)| match device {
            None => root.has(pipe),
            Some(_) => root.bus.endpoint(number, pipe).is_some(),
        })
    }

    fn open_data(&self, number: u32, pipe: Pipe) -> crate::Result<()> {
        match self.find(number)? {
            (root, None) => root.bus.open_hub(pipe),
            (root, Some(_)) => root.bus.open(number, pipe),
        }
    }

    /// Close an endpoint.  A device that is gone has nothing to close.
    fn close_data(&self, number: u32, pipe: Pipe) {
        match self.find(number) {
            Ok((root, None)) => root.bus.close_hub(pipe),
            Ok((root, Some(_))) => root.bus.close(number, pipe),
            Err(_) => {}
        }
    }

    /// Read the answer to the request that `asked` has.  A read that is interrupted before the
    /// request is sent leaves it there.
    fn read_answer(&self, number: u32, asked: &Asked, buf: &mut [u8]) -> crate::Result<usize> {
        let setup = asked.0.with_leaf(Option::take).ok_or(ERR_BADREQUEST)?;
        let len = usize::from(setup.len).min(buf.len()).min(CONTROL_MAX);
        let result = match self.find(number)? {
            (root, None) => root.answer(setup, buf),
            (root, Some(_)) => {
                let shorter = Setup { len: len as u16, ..setup };
                root.bus.control(number, shorter, Data::ToHost(&mut buf[..len]))
            }
        };
        if result == Err(ERR_INTERRUPTED) {
            asked.0.with_leaf(|place| *place = Some(setup));
        }
        result
    }

    /// Do the request in `buf`, or keep it for the read of its answer.  A new one takes the
    /// place of one whose answer nobody read.
    fn write_request(&self, number: u32, asked: &Asked, buf: &[u8]) -> crate::Result<()> {
        let (setup, data) = buf.split_first_chunk().ok_or(ERR_BADARG)?;
        let setup = setup_of(setup);
        let (root, device) = self.find(number)?;
        asked.0.with_leaf(|place| *place = None);
        if setup.is_to_host() && setup.len > 0 {
            if !data.is_empty() {
                return Err(ERR_BADARG);
            }
            asked.0.with_leaf(|place| *place = Some(setup));
            return Ok(());
        }
        if data.len() != usize::from(setup.len) || data.len() > CONTROL_MAX {
            return Err(ERR_BADARG);
        }
        match device {
            None => root.request(setup),
            Some(_) => root.bus.control(number, setup, Data::ToDevice(data)).map(|_| ()),
        }
    }

    fn read_ctl(&self, number: u32, pipe: Pipe, lines: &mut Lines<'_>) -> crate::Result<()> {
        let (root, device) = self.find(number)?;
        let Some(device) = device else {
            root.add_own(pipe, lines);
            return Ok(());
        };
        let info = root.bus.endpoint(number, pipe).ok_or(ERR_DETACHED)?;
        lines.add(root.device_line(&device, pipe, &info).text(format_args!("")));
        let (text, len) = root.bus.info(number).ok_or(ERR_DETACHED)?;
        let text = core::str::from_utf8(&text[..len]).unwrap_or("");
        lines.add(Text::format(format_args!("{text}\n")));
        root.add_ports(number, lines);
        Ok(())
    }

    fn write_ctl(&self, number: u32, pipe: Pipe, message: &[u8]) -> crate::Result<()> {
        let message = core::str::from_utf8(message).map_err(|_| ERR_BADARG)?;
        let message = message.strip_suffix('\n').unwrap_or(message);
        match self.find(number)? {
            (root, None) => root.control(pipe, &words_of(message)),
            (root, Some(_)) => control(root.bus, number, pipe, message),
        }
    }
}

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    File::Root.qid()
}

impl Dev for Usb {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let found = match (File::of(dir.qid()), elem) {
            (File::Root, b"usb") => Some(File::Usb),
            (File::Usb, b"ctl") => Some(File::UsbCtl),
            (File::Usb, elem) => parse_name(elem)
                .filter(|(number, pipe)| self.has(*number, *pipe))
                .map(|(number, pipe)| File::Directory(number, pipe)),
            (File::Directory(number, pipe), b"data") => Some(File::Data(number, pipe)),
            (File::Directory(number, pipe), b"ctl") => Some(File::Ctl(number, pipe)),
            _ => None,
        };
        found.map(|file| file.qid().into()).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let file = File::of(chan.qid());
        if file == File::Root {
            let name = crate::devroot::last_component(chan.name());
            let name = core::str::from_utf8(name).map_err(|_| ERR_NOENT)?;
            return dev::record_of(dev::USB, chan.qid(), name).encode(buf);
        }
        dev::record_of(dev::USB, chan.qid(), file.name().as_ref()).encode(buf)
    }

    fn perm(&self, qid: Qid) -> u32 {
        match File::of(qid) {
            File::Root | File::Usb | File::Directory(..) => 0o555,
            File::UsbCtl => 0o444,
            File::Data(_, Pipe::CONTROL) => 0o600 | ninep::DMEXCL,
            File::Data(_, pipe) if pipe.sends() => 0o400 | ninep::DMEXCL,
            File::Data(..) => 0o200 | ninep::DMEXCL,
            File::Ctl(..) => 0o660,
        }
    }

    /// `OTRUNC` does nothing, as no file here has a length.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        let mode = mode & !OTRUNC;
        match File::of(chan.qid()) {
            File::Root | File::Usb | File::Directory(..) => dev::open_directory(mode)?,
            File::UsbCtl if mode == OREAD => {}
            File::Ctl(..) if matches!(mode, OREAD | OWRITE | ORDWR) => {}
            File::Data(number, Pipe::CONTROL) if matches!(mode, OREAD | OWRITE | ORDWR) => {
                let asked = Asked(IrqLock::new("usb request", None));
                let asked = Arc::try_new(asked).map_err(|_| ERR_NOMEM)?;
                self.open_data(number, Pipe::CONTROL)?;
                chan.set_private(Private::Usb(asked));
            }
            File::Data(number, pipe) if mode == if pipe.sends() { OREAD } else { OWRITE } => {
                self.open_data(number, pipe)?;
            }
            _ => return Err(ERR_BADARG),
        }
        Ok(chan)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if let File::Data(number, pipe) = File::of(chan.qid()) {
            self.close_data(number, pipe);
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        match File::of(chan.qid()) {
            File::Root => dev::read_records(dev::USB, offset, buf, &[(File::Usb.qid(), "usb")]),
            File::Usb => {
                let directory = |(number, pipe)| File::Directory(number, pipe);
                let all = self.roots().flat_map(Root::pipes).map(directory);
                let children = core::iter::once(File::UsbCtl).chain(all);
                let children = children.map(|file| (file.qid(), file.name(), 0));
                dev::read_records_with_len(dev::USB, offset, buf, children)
            }
            File::Directory(number, pipe) => {
                let children = [File::Data(number, pipe), File::Ctl(number, pipe)];
                let children = children.into_iter().map(|file| (file.qid(), file.name(), 0));
                dev::read_records_with_len(dev::USB, offset, buf, children)
            }
            File::UsbCtl => {
                let mut lines = Lines::new(offset, buf);
                self.roots().for_each(|root| root.add_all(&mut lines));
                Ok(lines.done)
            }
            File::Ctl(number, pipe) => {
                let mut lines = Lines::new(offset, buf);
                self.read_ctl(number, pipe, &mut lines)?;
                Ok(lines.done)
            }
            File::Data(..) if buf.is_empty() => Ok(0),
            File::Data(number, pipe) => {
                if let Private::Usb(asked) = chan.private() {
                    return self.read_answer(number, &asked, buf);
                }
                match self.find(number)? {
                    (root, None) => root.bus.read_changes(buf),
                    (root, Some(_)) => root.bus.read(number, pipe, buf),
                }
            }
        }
    }

    /// The offset means nothing.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        match File::of(chan.qid()) {
            File::Ctl(number, pipe) => self.write_ctl(number, pipe, buf)?,
            File::Data(number, pipe) => match chan.private() {
                Private::Usb(asked) => self.write_request(number, &asked, buf)?,
                _ => match self.find(number)? {
                    (_, None) => return Err(ERR_UNSUPPORTED),
                    (root, Some(_)) => root.bus.write(number, pipe, buf)?,
                },
            },
            _ => return Err(ERR_UNSUPPORTED),
        }
        Ok(buf.len())
    }
}
