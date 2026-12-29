//! A keyboard or a mouse: its reports become messages for the input device.
//!
//! Each interface with keys or a pointer has a process that only reads it, and writes the
//! reports to a pipe.  The device's own process takes them from there, as what is held on one
//! interface changes what another's keys mean.  An alarm interrupts it when a key that is held is
//! to be typed again.

use alloc::{format, vec::Vec};
use core::sync::atomic::{AtomicBool, Ordering};

use libr9::{Error, File, Forked};
use usb::{
    Axis, CLASS_HID, CLASS_HUB, Configuration, Interface, Layout, PACKET_MAX, Packets, Pointer,
    Protocol, ReportMap, SOURCES_MAX, Setup, Typist,
};

use crate::device::Device;
use crate::{NO_ANSWER, USB};

/// How long a key is held before it repeats, and how long between two repeats, in milliseconds.
const REPEAT_DELAY_MS: u64 = 400;
const REPEAT_PERIOD_MS: u64 = 33;

const NS_PER_MS: i64 = 1_000_000;

/// How many reads in a row may fail before a device is set up anew, and the pause after one, in
/// milliseconds.
const FAILURES_MAX: usize = 8;
const FAILURE_PAUSE_MS: u64 = 100;

/// How often a device that fails is set up anew, and the first pause before that, in milliseconds.
/// Each is twice the last.  A device that has worked for [`LONG_ENOUGH_MS`] starts from the first.
const RESTARTS: u32 = 5;
const RESTART_PAUSE_MS: u64 = 500;
const LONG_ENOUGH_MS: i64 = 60_000;

/// How often a device is asked what it is before it counts as silent, with [`RESTART_PAUSE_MS`]
/// between two.
const QUESTIONS: usize = 3;

/// The pause before an interface that is left out is tried again, in milliseconds.  It grows by
/// itself up to the longest.
const SLOW_PAUSE_MS: u64 = 10_000;
const SLOW_PAUSE_MAX_MS: u64 = 30_000;

/// The error of an interface that was left out and works again, for which the device is set up
/// anew.
const IS_BACK: &str = "it works again";

/// The most clicks of the wheel that one report passes on.
const CLICKS_MAX: u32 = 16;

/// The bytes of messages that go to the keyboard's file in one write, which the kernel
/// takes whole.
const WRITE_MAX: usize = 4096;

const BAD_CONFIGURATION: &str = "bad configuration";

/// Why a device was not driven any more.
struct Failure {
    err: Error,
    /// The interface that failed, if it was one.
    interface: Option<u8>,
    /// When the device had been set up, if it had.
    since: Option<i64>,
}

impl From<Error> for Failure {
    fn from(err: Error) -> Failure {
        Failure { err, interface: None, since: None }
    }
}

impl From<&'static str> for Failure {
    fn from(err: &'static str) -> Failure {
        Error::from(err).into()
    }
}

/// Drive the device called `name` until it is gone, or nothing of it works any more.  An interface
/// that fails again and again is left out until it works again, and the others go on.  An error
/// asks for a reset: at once for a device that doesn't even say what it is, and else after the
/// restarts.  One that is no keyboard or mouse is no error.
pub fn drive(name: &str) -> Result<(), Error> {
    let mut left_out = Vec::new();
    let mut result = Ok(());
    let mut restarts = 0;
    loop {
        let Err(failure) = drive_once(name, &left_out) else { return result };
        let Failure { err, interface, since } = failure;
        if Device::is_gone(name) {
            return Err(err);
        }
        if err == IS_BACK {
            left_out.retain(|number| Some(*number) != interface);
            restarts = RESTARTS;
            continue;
        }
        if is_silent(name) {
            return Err(NO_ANSWER.into());
        }
        if since.is_some_and(|since| libr9::nsec() - since > LONG_ENOUGH_MS * NS_PER_MS) {
            restarts = 0;
        }
        if restarts == RESTARTS {
            let Some(interface) = interface else { return Err(err) };
            libr9::report(&format!("{name} interface {interface}, left out"), err);
            left_out.push(interface);
            result = Err(err);
            restarts = 0;
        }
        libr9::sleep(RESTART_PAUSE_MS << restarts);
        restarts += 1;
    }
}

/// Whether the device called `name` doesn't even say what it is, which any device has to.  One
/// that refuses to does answer.
fn is_silent(name: &str) -> bool {
    (0..QUESTIONS).all(|n| {
        if n > 0 {
            libr9::sleep(RESTART_PAUSE_MS);
        }
        let answer = Device::open(name).and_then(|device| device.ask(Setup::device_descriptor(18)));
        answer.is_err_and(|err| err == NO_ANSWER)
    })
}

/// Set the device up, without the interfaces that are `left_out`, and drive it.  Returns when it
/// fails or an interface is back, or at once if there is nothing of use.
fn drive_once(name: &str, left_out: &[u8]) -> Result<(), Failure> {
    let device = Device::open(name)?;
    let descriptor = device.ask(Setup::device_descriptor(18))?;
    crate::print_descriptor(name, "device", &descriptor);
    let descriptor = usb::Device::parse(&descriptor).map_err(|_| "bad device descriptor")?;
    let (mut sources, mut missing) = (Vec::new(), Vec::new());
    if descriptor.class != CLASS_HUB {
        (sources, missing) = open_sources(&device, left_out)?;
    }
    if sources.is_empty() {
        if left_out.is_empty() {
            let (vendor, product) = (descriptor.vendor, descriptor.product);
            libr9::eprintln!("usbd: {name}: {vendor:04x}:{product:04x} is no keyboard or mouse");
        }
        return Ok(());
    }
    let has_keys = sources.iter().any(|source| source.map.has_keys());
    device.control(if has_keys { "info keyboard" } else { "info mouse" })?;
    drop(device);
    pass_on(name, sources, &missing)
}

/// The bytes of the configuration of `device`.
fn ask_configuration(device: &Device) -> Result<Vec<u8>, Error> {
    let start = device.ask(Setup::configuration_descriptor(0, 9))?;
    let len = Configuration::total_len(&start).map_err(|_| BAD_CONFIGURATION)?;
    device.ask(Setup::configuration_descriptor(0, len))
}

/// The interfaces that may have keys or a pointer.
fn inputs<'a>(configuration: &Configuration<'a>) -> impl Iterator<Item = Interface<'a>> {
    let is_input = |interface: &Interface| interface.class == CLASS_HID && interface.alternate == 0;
    configuration.interfaces().filter(is_input)
}

/// Configure `device` and open those of its interfaces that have keys or a pointer and aren't
/// `left_out`.  Returns them, and the numbers of those that are left out or failed.  It is an error
/// if there are none because they failed.
fn open_sources(device: &Device, left_out: &[u8]) -> Result<(Vec<Source>, Vec<u8>), Failure> {
    let all = ask_configuration(device)?;
    crate::print_descriptor(&device.name, "configuration", &all);
    let configuration = Configuration::parse(&all).map_err(|_| BAD_CONFIGURATION)?;
    let mut missing = left_out.to_vec();
    let mut inputs =
        inputs(&configuration).filter(|interface| !left_out.contains(&interface.number)).peekable();
    if inputs.peek().is_none() {
        return Ok((Vec::new(), missing));
    }
    device.ask(Setup::set_configuration(configuration.value))?;
    let mut sources = Vec::new();
    let mut failure = None;
    for interface in inputs {
        if sources.len() == SOURCES_MAX {
            break;
        }
        match Source::open(device, &interface) {
            Ok(source) => sources.extend(source),
            Err(err) if Device::is_gone(&device.name) => return Err(err.into()),
            Err(err) => {
                let number = interface.number;
                libr9::report(&format!("{} interface {number}", device.name), err);
                failure = Some(Failure { err, interface: Some(number), since: None });
                missing.push(number);
            }
        }
    }
    match failure {
        Some(failure) if sources.is_empty() => Err(failure),
        _ => Ok((sources, missing)),
    }
}

/// What the reports of `interface` mean, or nothing if it is no use to us.  One of the boot
/// protocol is told to use that if it doesn't describe its own.
fn report_map(device: &Device, interface: &Interface) -> Result<Option<ReportMap>, Error> {
    let boot = if interface.is_boot_keyboard() {
        Some(ReportMap::boot_keyboard())
    } else {
        interface.is_boot_mouse().then(ReportMap::boot_mouse)
    };
    let is_useful = |map: &ReportMap| map.has_keys() || map.has_pointer();
    match describe(device, interface) {
        Ok(own) if is_useful(&own) => {
            if boot.is_some() {
                // It is what a device starts with, so one may refuse to be told.
                let _ = device.ask(Setup::set_protocol(interface.number, Protocol::Report));
            }
            Ok(Some(own))
        }
        Err(err) if boot.is_none() => Err(err),
        _ => {
            if boot.is_some() {
                device.ask(Setup::set_protocol(interface.number, Protocol::Boot))?;
            }
            Ok(boot)
        }
    }
}

/// What `interface` says of its own reports.
fn describe(device: &Device, interface: &Interface) -> Result<ReportMap, Error> {
    let bad = "bad report descriptor";
    let hid = interface.hid().map_err(|_| bad)?.ok_or(bad)?;
    let len = hid.report_descriptor_len;
    let descriptor = device.ask(Setup::report_descriptor(interface.number, len))?;
    let what = format!("interface {} report", interface.number);
    crate::print_descriptor(&device.name, &what, &descriptor);
    ReportMap::parse(&descriptor).map_err(|_| bad.into())
}

/// An endpoint that reports keys or a pointer.
struct Source {
    interface: u8,
    map: ReportMap,
    data: File,
    ctl: File,
    max_packet_size: u16,
}

/// A message on the pipe: the number of the source, what the message says, the length of what
/// follows in 2 bytes, the low one first, and then that.
const HEADER_LEN: usize = 4;

/// A report follows.
const REPORT: u8 = 0;
/// A read has failed, so what was let go of may not have been told.
const LOST: u8 = 1;
/// The source has failed for good, and its error follows.
const FAILED: u8 = 2;
/// An interface that was missing works again.  Its own number is in place of a source's.
const BACK: u8 = 3;

/// Write a message in one piece.
fn send(pipe: &File, number: u8, what: u8, bytes: &[u8]) -> Result<(), Error> {
    let [low, high] = (bytes.len() as u16).to_le_bytes();
    pipe.write(&[&[number, what, low, high], bytes].concat())
}

impl Source {
    /// Open `interface`, if it has keys or a pointer.
    fn open(device: &Device, interface: &Interface) -> Result<Option<Source>, Error> {
        let Some(endpoint) = interface.interrupt_in() else { return Ok(None) };
        let Some(map) = report_map(device, interface)? else { return Ok(None) };
        // Only changes are reported, unless the device refuses that.
        let _ = device.ask(Setup::set_idle(interface.number, 0, 0));
        device.control(&format!("new {} intr r", endpoint.number))?;
        let name = format!("{}.{}", device.name, endpoint.number);
        let ctl = File::open(&format!("{USB}/{name}/ctl"), libr9::OWRITE)?;
        ctl.write(format!("maxpkt {}", endpoint.max_packet_size).as_bytes())?;
        ctl.write(format!("pollival {}", endpoint.interval).as_bytes())?;
        let data = File::open(&format!("{USB}/{name}/data"), libr9::OREAD)?;
        let max_packet_size = endpoint.max_packet_size;
        Ok(Some(Source { interface: interface.number, map, data, ctl, max_packet_size }))
    }

    /// Write what is reported to `pipe`, as from the source `number`, until that fails.
    fn read_to(&self, pipe: &File, number: u8) -> Result<(), Error> {
        let mut packets = Packets::new(self.max_packet_size);
        let mut failures = 0;
        loop {
            match self.data.read(packets.room()) {
                Ok(len) => {
                    failures = 0;
                    if let Some(report) = packets.add(&self.map, len) {
                        send(pipe, number, REPORT, report)?;
                    }
                }
                Err(err) if err == "interrupted" => {}
                Err(err) if err == crate::DETACHED => return Err(err),
                Err(err) => {
                    send(pipe, number, LOST, &[])?;
                    failures += 1;
                    if failures == FAILURES_MAX {
                        return Err(err);
                    }
                    packets.clear();
                    libr9::sleep(FAILURE_PAUSE_MS);
                    let _ = self.ctl.write(b"clrhalt");
                }
            }
        }
    }
}

/// Return once the interface `number` of the device called `name`, which is missing, can be opened
/// and has sent something.  It is tried at a slow pace, and nothing else of the device is touched.
fn wait_until_back(name: &str, number: u8) {
    let open = || {
        let device = Device::open(name)?;
        let all = ask_configuration(&device)?;
        let configuration = Configuration::parse(&all).map_err(|_| BAD_CONFIGURATION)?;
        let interface = inputs(&configuration).find(|interface| interface.number == number);
        interface.map_or(Ok(None), |interface| Source::open(&device, &interface))
    };
    let mut source = None;
    let mut pause = SLOW_PAUSE_MS;
    loop {
        libr9::sleep(pause);
        pause = SLOW_PAUSE_MAX_MS.min(pause + SLOW_PAUSE_MS);
        source = source.or_else(|| open().ok().flatten());
        if let Some(Source { data, ctl, .. }) = &source {
            let _ = ctl.write(b"clrhalt");
            if data.read(&mut [0; PACKET_MAX]).is_ok() {
                return;
            }
        }
    }
}

/// The processes that read the sources.  They end with this.
struct Readers(Vec<u64>);

impl Drop for Readers {
    fn drop(&mut self) {
        for pid in &self.0 {
            // One that has ended has no file.
            let ctl = File::open(&format!("#p/{pid}/ctl"), libr9::OWRITE);
            let _ = ctl.and_then(|ctl| ctl.write(b"kill"));
        }
        while !self.0.is_empty() {
            match libr9::wait() {
                Ok(ended) => self.0.retain(|pid| *pid != ended.pid),
                Err(err) if err == "interrupted" => {}
                Err(_) => return,
            }
        }
    }
}

/// Pass on what `sources` of the device called `name` report, until one fails or one of the
/// interfaces that are `missing` is back.
fn pass_on(name: &str, mut sources: Vec<Source>, missing: &[u8]) -> Result<(), Failure> {
    let (ours, theirs) = File::pipe()?;
    let mut readers = Readers(Vec::new());
    for number in 0..sources.len() {
        match libr9::fork(libr9::RFPROC | libr9::RFFDG)? {
            Forked::Child => {
                // Another's endpoint would stay open with this process.
                let source = sources.swap_remove(number);
                sources.clear();
                let _ = ours.close();
                let Err(err) = source.read_to(&theirs, number as u8) else { libr9::exits("") };
                let _ = send(&theirs, number as u8, FAILED, err.as_str().as_bytes());
                libr9::exits(err.as_str())
            }
            Forked::Parent(pid) => readers.0.push(pid),
        }
    }
    for &number in missing {
        match libr9::fork(libr9::RFPROC | libr9::RFFDG)? {
            Forked::Child => {
                sources.clear();
                let _ = ours.close();
                wait_until_back(name, number);
                let _ = send(&theirs, number, BACK, &[]);
                libr9::exits("")
            }
            Forked::Parent(pid) => readers.0.push(pid),
        }
    }
    drop(theirs);
    let sources: Vec<_> =
        sources.into_iter().map(|source| (source.interface, source.map)).collect();
    // The files close before the readers end, which lets all keys and buttons go at once.  They are
    // opened only for what the device has, as that happens to the other devices' too.
    let has = |is_there: fn(&ReportMap) -> bool| sources.iter().any(|(_, map)| is_there(map));
    let mut keys = has(ReportMap::has_keys).then(Keys::open).transpose()?;
    let mut mouse = has(ReportMap::has_pointer).then(Mouse::open).transpose()?;
    let since = Some(libr9::nsec());
    let result = take_reports(&ours, &sources, &mut keys, &mut mouse);
    set_alarm(None);
    result.map_err(|failure| Failure { since, ..failure })
}

/// Pass on what comes from `sources`, each with the number of its interface.
fn take_reports(
    pipe: &File,
    sources: &[(u8, ReportMap)],
    keys: &mut Option<Keys>,
    mouse: &mut Option<Mouse>,
) -> Result<(), Failure> {
    let mut waiting = Vec::new();
    let mut buf = [0; 1024];
    loop {
        match pipe.read(&mut buf) {
            Ok(0) => return Err("the readers of the device have ended".into()),
            Ok(len) => waiting.extend_from_slice(&buf[..len]),
            Err(err) if err == "interrupted" => {}
            Err(err) => return Err(err.into()),
        }
        let mut rest = &waiting[..];
        while let Some((&[number, what, low, high], after)) = rest.split_first_chunk::<HEADER_LEN>()
        {
            let len = u16::from_le_bytes([low, high]).into();
            let Some((bytes, after)) = after.split_at_checked(len) else { break };
            rest = after;
            if what == BACK {
                let err = IS_BACK.into();
                return Err(Failure { err, interface: Some(number), since: None });
            }
            let number = usize::from(number);
            let (interface, map) = &sources[number];
            if what == FAILED {
                let err = Error::from(core::str::from_utf8(bytes).unwrap_or("failed"));
                return Err(Failure { err, interface: Some(*interface), since: None });
            }
            let report = (what == REPORT).then_some(bytes);
            if let Some(keys) = keys.as_mut().filter(|_| map.has_keys()) {
                keys.take(number, map, report)?;
            }
            if let Some(mouse) = mouse.as_mut().filter(|_| map.has_pointer()) {
                match report.map(|report| map.pointer(report)) {
                    Some(Ok(Some(pointer))) => mouse.report(number, pointer)?,
                    Some(_) => {}
                    None => mouse.release(number)?,
                }
            }
        }
        let taken = waiting.len() - rest.len();
        waiting.drain(..taken);
        if let Some(keys) = keys {
            keys.repeat()?;
        }
    }
}

/// Whether the alarm is to come again and again.
static IS_REPEATING: AtomicBool = AtomicBool::new(false);

/// Have reads interrupted in `ms` milliseconds and then again at every repeat, so that one which
/// starts just after the alarm doesn't miss it; or never.
pub fn set_alarm(ms: Option<u64>) {
    IS_REPEATING.store(ms.is_some(), Ordering::Relaxed);
    libr9::alarm(ms.unwrap_or(0));
}

/// Handles the note of the alarm.
pub fn on_alarm(note: &str) -> bool {
    if note == "alarm" && IS_REPEATING.load(Ordering::Relaxed) {
        libr9::alarm(REPEAT_PERIOD_MS);
    }
    note == "alarm"
}

/// The keys of a device.
struct Keys {
    kbdin: File,
    typist: Typist,

    /// When the key that is held is typed again, in nanoseconds.
    repeat_at: Option<i64>,
}

impl Keys {
    fn open() -> Result<Keys, Error> {
        let kbdin = File::open("#i/kbdin", libr9::OWRITE)?;
        Ok(Keys { kbdin, typist: Typist::new(Layout::Uk), repeat_at: None })
    }

    /// Take a report of `source`, or without one let its keys go.
    fn take(&mut self, source: usize, map: &ReportMap, report: Option<&[u8]>) -> Result<(), Error> {
        let before = self.typist.held();
        let mut messages = Messages::new(&self.kbdin);
        let mut tell = |message: &[u8]| messages.add(message);
        match report {
            // After one that makes no sense no key is down, and the next is as good as any.
            Some(report) => {
                let _ = self.typist.report(source, map, report, &mut tell);
            }
            None => self.typist.release(source, &mut tell),
        }
        messages.finish()?;
        let held = self.typist.held();
        if held != before {
            let ms = held.map(|_| REPEAT_DELAY_MS);
            self.repeat_at = ms.map(|ms| libr9::nsec() + ms as i64 * NS_PER_MS);
            set_alarm(ms);
        }
        Ok(())
    }

    /// Type the key that is held again, if it is time.
    fn repeat(&mut self) -> Result<(), Error> {
        // An alarm may be a little early for the time that was worked out here.
        let now = libr9::nsec() + NS_PER_MS;
        if self.repeat_at.is_none_or(|at| at > now) {
            return Ok(());
        }
        self.repeat_at = Some(now + (REPEAT_PERIOD_MS as i64 - 2) * NS_PER_MS);
        let mut messages = Messages::new(&self.kbdin);
        self.typist.repeat(&mut |message| messages.add(message));
        messages.finish()
    }
}

/// Messages on their way to a file, as many as fit in one write.
struct Messages<'a> {
    file: &'a File,
    waiting: Vec<u8>,
    result: Result<(), Error>,
}

impl Messages<'_> {
    fn new(file: &File) -> Messages<'_> {
        Messages { file, waiting: Vec::new(), result: Ok(()) }
    }

    fn add(&mut self, message: &[u8]) {
        if self.waiting.len() + message.len() > WRITE_MAX {
            self.write();
        }
        self.waiting.extend_from_slice(message);
    }

    fn write(&mut self) {
        if self.result.is_ok() && !self.waiting.is_empty() {
            self.result = self.file.write(&self.waiting);
        }
        self.waiting.clear();
    }

    fn finish(mut self) -> Result<(), Error> {
        self.write();
        self.result
    }
}

/// The pointer of a device.
struct Mouse {
    mousein: File,
    /// The buttons that are down, by the source that says so.
    buttons: [u32; SOURCES_MAX],
}

impl Mouse {
    fn open() -> Result<Mouse, Error> {
        let mousein = File::open("#i/mousein", libr9::OWRITE)?;
        Ok(Mouse { mousein, buttons: [0; SOURCES_MAX] })
    }

    fn all_buttons(&self) -> u32 {
        self.buttons.iter().fold(0, |all, buttons| all | buttons)
    }

    fn report(&mut self, source: usize, pointer: Pointer) -> Result<(), Error> {
        let moved = |axis| match axis {
            Axis::Relative(by) => Some(by),
            Axis::Unchanged => Some(0),
            Axis::Absolute { .. } => None,
        };
        let (Some(x), Some(y)) = (moved(pointer.x), moved(pointer.y)) else { return Ok(()) };
        let before = self.all_buttons();
        if let Some(down) = pointer.buttons {
            // The device's second button is the right one, which `#i` has third.
            self.buttons[source] = down & 1 | (down & 2) << 1 | (down & 4) >> 1;
        }
        let buttons = self.all_buttons();
        if (x, y) != (0, 0) || buttons != before {
            self.tell(x, y, buttons)?;
        }
        let click = if pointer.wheel > 0 { 8 } else { 16 };
        for _ in 0..pointer.wheel.unsigned_abs().min(CLICKS_MAX) {
            self.tell(0, 0, buttons | click)?;
        }
        Ok(())
    }

    /// Let go of the buttons of `source`.
    fn release(&mut self, source: usize) -> Result<(), Error> {
        let before = self.all_buttons();
        self.buttons[source] = 0;
        let buttons = self.all_buttons();
        if buttons == before { Ok(()) } else { self.tell(0, 0, buttons) }
    }

    fn tell(&self, x: i32, y: i32, buttons: u32) -> Result<(), Error> {
        self.mousein.write(format!("m {x} {y} {buttons}").as_bytes())
    }
}
