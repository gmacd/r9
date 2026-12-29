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
    Axis, CLASS_HID, CLASS_HUB, Configuration, Interface, Layout, Packets, Pointer, Protocol,
    ReportMap, SOURCES_MAX, Setup, Typist,
};

use crate::USB;
use crate::device::Device;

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

/// The most clicks of the wheel that one report passes on.
const CLICKS_MAX: u32 = 16;

/// The bytes of messages that go to the keyboard's file in one write, which the kernel
/// takes whole.
const WRITE_MAX: usize = 4096;

/// Drive the device called `name` until it is gone, or doesn't work any more.
pub fn drive(name: &str) -> Result<(), Error> {
    let mut restarts = 0;
    loop {
        let start = libr9::nsec();
        let Err(err) = drive_once(name) else { return Ok(()) };
        if libr9::nsec() - start > LONG_ENOUGH_MS * NS_PER_MS {
            restarts = 0;
        }
        if restarts == RESTARTS || Device::is_gone(name) {
            return Err(err);
        }
        libr9::sleep(RESTART_PAUSE_MS << restarts);
        restarts += 1;
    }
}

/// Set the device up and drive it.  Returns when it fails, or at once if it is of no use.
fn drive_once(name: &str) -> Result<(), Error> {
    let device = Device::open(name)?;
    let descriptor = device.ask(Setup::device_descriptor(18))?;
    crate::print_descriptor(name, "device", &descriptor);
    let descriptor = usb::Device::parse(&descriptor).map_err(|_| "bad device descriptor")?;
    let mut sources = Vec::new();
    if descriptor.class != CLASS_HUB {
        sources = open_sources(&device)?;
    }
    if sources.is_empty() {
        let (vendor, product) = (descriptor.vendor, descriptor.product);
        libr9::eprintln!("usbd: {name}: {vendor:04x}:{product:04x} is no keyboard or mouse");
        return Ok(());
    }
    let has_keys = sources.iter().any(|source| source.map.has_keys());
    device.control(if has_keys { "info keyboard" } else { "info mouse" })?;
    drop(device);
    pass_on(sources)
}

/// Configure `device` and open those of its interfaces that have keys or a pointer.
fn open_sources(device: &Device) -> Result<Vec<Source>, Error> {
    let bad = "bad configuration";
    let start = device.ask(Setup::configuration_descriptor(0, 9))?;
    let len = Configuration::total_len(&start).map_err(|_| bad)?;
    let all = device.ask(Setup::configuration_descriptor(0, len))?;
    crate::print_descriptor(&device.name, "configuration", &all);
    let configuration = Configuration::parse(&all).map_err(|_| bad)?;
    let mut inputs = configuration
        .interfaces()
        .filter(|interface| interface.class == CLASS_HID && interface.alternate == 0)
        .peekable();
    if inputs.peek().is_none() {
        return Ok(Vec::new());
    }
    device.ask(Setup::set_configuration(configuration.value))?;
    let mut sources = Vec::new();
    for interface in inputs {
        if sources.len() == SOURCES_MAX {
            break;
        }
        match Source::open(device, &interface) {
            Ok(source) => sources.extend(source),
            Err(err) if Device::is_gone(&device.name) => return Err(err),
            Err(err) => {
                libr9::report(&format!("{} interface {}", device.name, interface.number), err);
            }
        }
    }
    Ok(sources)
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
    map: ReportMap,
    data: File,
    ctl: File,
    max_packet_size: u16,
}

/// A message on the pipe: the number of the source, the length of the report in 2 bytes, the low
/// one first, and the report.  A length of 0 says that the source has failed.
const HEADER_LEN: usize = 3;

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
        Ok(Some(Source { map, data, ctl, max_packet_size: endpoint.max_packet_size }))
    }

    /// Write what is reported to `pipe`, as from the source `number`, until that fails.
    fn read_to(&self, pipe: &File, number: u8) -> Result<(), Error> {
        let mut packets = Packets::new(self.max_packet_size);
        let mut message = Vec::new();
        let mut failures = 0;
        loop {
            match self.data.read(packets.room()) {
                Ok(len) => {
                    failures = 0;
                    let Some(report) = packets.add(&self.map, len) else { continue };
                    let [low, high] = (report.len() as u16).to_le_bytes();
                    message.clear();
                    message.extend([number, low, high]);
                    message.extend(report);
                    pipe.write(&message)?;
                }
                Err(err) if err == "interrupted" => {}
                Err(err) if err == crate::DETACHED => return Err(err),
                Err(err) => {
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

/// Pass on what `sources` report, until one fails.
fn pass_on(mut sources: Vec<Source>) -> Result<(), Error> {
    let mut keys = Keys::open()?;
    let mut mouse = Mouse::open()?;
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
                let _ = theirs.write(&[number as u8, 0, 0]);
                libr9::exits(err.as_str())
            }
            Forked::Parent(pid) => readers.0.push(pid),
        }
    }
    let maps: Vec<ReportMap> = sources.into_iter().map(|source| source.map).collect();
    drop(theirs);
    let result = take_reports(&ours, &maps, &mut keys, &mut mouse);
    set_alarm(None);
    result
}

fn take_reports(
    pipe: &File,
    maps: &[ReportMap],
    keys: &mut Keys,
    mouse: &mut Mouse,
) -> Result<(), Error> {
    let failed = "a usb endpoint has failed";
    let mut waiting = Vec::new();
    let mut buf = [0; 1024];
    loop {
        match pipe.read(&mut buf) {
            Ok(0) => return Err(failed.into()),
            Ok(len) => waiting.extend_from_slice(&buf[..len]),
            Err(err) if err == "interrupted" => {}
            Err(err) => return Err(err),
        }
        let mut rest = &waiting[..];
        while let Some((&[source, low, high], after)) = rest.split_first_chunk::<HEADER_LEN>() {
            let len = u16::from_le_bytes([low, high]).into();
            let Some((report, after)) = after.split_at_checked(len) else { break };
            if report.is_empty() {
                return Err(failed.into());
            }
            rest = after;
            let source = usize::from(source);
            let map = &maps[source];
            if map.has_keys() {
                keys.report(source, map, report)?;
            }
            if let Ok(Some(pointer)) = map.pointer(report) {
                mouse.report(source, pointer)?;
            }
        }
        let taken = waiting.len() - rest.len();
        waiting.drain(..taken);
        keys.repeat()?;
    }
}

/// Whether the alarm is to come again and again.
static IS_REPEATING: AtomicBool = AtomicBool::new(false);

/// Have reads interrupted in `ms` milliseconds and then again at every repeat, so that one which
/// starts just after the alarm doesn't miss it; or never.
fn set_alarm(ms: Option<u64>) {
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

    fn report(&mut self, source: usize, map: &ReportMap, report: &[u8]) -> Result<(), Error> {
        let before = self.typist.held();
        let mut messages = Messages::new(&self.kbdin);
        // After a report that makes no sense no key is down, and the next is as good as any.
        let _ = self.typist.report(source, map, report, &mut |message| messages.add(message));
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

    fn tell(&self, x: i32, y: i32, buttons: u32) -> Result<(), Error> {
        self.mousein.write(format!("m {x} {y} {buttons}").as_bytes())
    }
}
