//! A keyboard or a mouse: its reports become messages for the input device.

use alloc::{format, vec, vec::Vec};

use libr9::{Error, File, Forked};
use usb::{
    Axis, CLASS_HID, CLASS_HUB, Configuration, Interface, Layout, Pointer, Protocol, ReportMap,
    Setup, Typist,
};

use crate::device::Device;
use crate::{DETACHED, USB};

/// How long a key is held before it repeats, and how long between two repeats, in nanoseconds.
const REPEAT_DELAY: i64 = 400_000_000;
const REPEAT_PERIOD: i64 = 33_000_000;

/// How many reads in a row may fail before a device is given up, and the pause after one, in
/// milliseconds.
const FAILURES_MAX: usize = 8;
const FAILURE_PAUSE_MS: u64 = 100;

/// The most clicks of the wheel that one report passes on.
const CLICKS_MAX: u32 = 16;

/// Drive the device called `name` until it is gone, with a process for each of its interfaces
/// that has keys or a pointer.
pub fn drive(name: &str) -> Result<(), Error> {
    let device = Device::open(name)?;
    let descriptor = device.ask(Setup::device_descriptor(18))?;
    let descriptor = usb::Device::parse(&descriptor).map_err(|_| "bad device descriptor")?;
    let mut sources = Vec::new();
    if descriptor.class != CLASS_HUB {
        sources = open_sources(&device)?;
    }
    let Some(last) = sources.pop() else {
        let (vendor, product) = (descriptor.vendor, descriptor.product);
        libr9::eprintln!("usbd: {name}: {vendor:04x}:{product:04x} is no keyboard or mouse");
        return Ok(());
    };
    let is_mouse = !last.map.has_keys() && sources.iter().all(|source| !source.map.has_keys());
    device.control(if is_mouse { "info mouse" } else { "info keyboard" })?;
    drop(device);
    for source in sources {
        if let Forked::Child = libr9::fork(libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT)? {
            return source.run();
        }
    }
    last.run()
}

/// Configure `device` and open those of its interfaces that have keys or a pointer.
fn open_sources(device: &Device) -> Result<Vec<Source>, Error> {
    let bad = "bad configuration";
    let start = device.ask(Setup::configuration_descriptor(0, 9))?;
    let len = Configuration::total_len(&start).map_err(|_| bad)?;
    let all = device.ask(Setup::configuration_descriptor(0, len))?;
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
        match Source::open(device, &interface) {
            Ok(source) => sources.extend(source),
            Err(err) if err == DETACHED => return Err(err),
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
    let describe = || -> Option<ReportMap> {
        let len = interface.hid().ok()??.report_descriptor_len;
        let descriptor = device.ask(Setup::report_descriptor(interface.number, len)).ok()?;
        ReportMap::parse(&descriptor).ok()
    };
    let boot = if interface.is_boot_keyboard() {
        Some(ReportMap::boot_keyboard())
    } else {
        interface.is_boot_mouse().then(ReportMap::boot_mouse)
    };
    let own = describe();
    if boot.is_none() {
        return Ok(own.filter(|map| map.has_keys() || map.has_pointer()));
    }
    if let Some(own) = own.filter(|map| map.has_keys() || map.has_pointer()) {
        // It is what a device starts with, so one may refuse to be told.
        let _ = device.ask(Setup::set_protocol(interface.number, Protocol::Report));
        return Ok(Some(own));
    }
    device.ask(Setup::set_protocol(interface.number, Protocol::Boot))?;
    Ok(boot)
}

/// An endpoint that reports keys or a pointer.
struct Source {
    map: ReportMap,
    data: File,
    ctl: File,
    max_packet_size: usize,

    /// The limit of a read, in milliseconds, or 0.
    limit: i64,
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
        let max_packet_size = endpoint.max_packet_size.into();
        Ok(Some(Source { map, data, ctl, max_packet_size, limit: 0 }))
    }

    /// Pass on what is reported, until the device is gone.
    fn run(mut self) -> Result<(), Error> {
        let mut keys = self.map.has_keys().then(Keys::open).transpose()?;
        let mut mouse = self.map.has_pointer().then(Mouse::open).transpose()?;
        let mut report = vec![0; self.map.report_len() + self.max_packet_size];
        let mut len = 0;
        let mut failures = 0;
        loop {
            self.set_limit(keys.as_ref().and_then(|keys| keys.repeat_at))?;
            let packet = match self.data.read(&mut report[len..]) {
                Ok(packet) => packet,
                Err(err) if err == "timed out" => {
                    keys.as_mut().map_or(Ok(()), Keys::repeat)?;
                    continue;
                }
                Err(err) if err == "interrupted" => continue,
                Err(err) if err == DETACHED => return Err(err),
                Err(err) => {
                    failures += 1;
                    if failures == FAILURES_MAX {
                        return Err(err);
                    }
                    len = 0;
                    keys.as_mut().map_or(Ok(()), Keys::release)?;
                    libr9::sleep(FAILURE_PAUSE_MS);
                    self.ctl.write(b"clrhalt")?;
                    continue;
                }
            };
            failures = 0;
            len += packet;
            if packet == self.max_packet_size && len < self.map.report_len() {
                continue;
            }
            let whole = &report[..core::mem::take(&mut len)];
            if whole.is_empty() {
                continue;
            }
            if let Some(keys) = &mut keys {
                keys.report(&self.map, whole)?;
            }
            if let (Some(mouse), Ok(Some(pointer))) = (&mut mouse, self.map.pointer(whole)) {
                mouse.report(pointer)?;
            }
        }
    }

    /// Have the next read end at the time `end`, if there is one.
    fn set_limit(&mut self, end: Option<i64>) -> Result<(), Error> {
        let ms = end.map_or(0, |end| ((end - libr9::nsec()) / 1_000_000).max(1));
        if ms != self.limit {
            self.ctl.write(format!("timeout {ms}").as_bytes())?;
            self.limit = ms;
        }
        Ok(())
    }
}

/// The keys of a source.
struct Keys {
    kbdin: File,
    typist: Typist,

    /// When the key that is held is typed again.
    repeat_at: Option<i64>,
}

impl Keys {
    fn open() -> Result<Keys, Error> {
        let kbdin = File::open("#i/kbdin", libr9::OWRITE)?;
        Ok(Keys { kbdin, typist: Typist::new(Layout::Uk), repeat_at: None })
    }

    /// Pass on what `change` does to the keys, all in one write.
    fn tell(&self, change: impl FnOnce(&mut dyn FnMut(&[u8]))) -> Result<(), Error> {
        let mut messages = Vec::new();
        change(&mut |message| messages.extend_from_slice(message));
        if messages.is_empty() { Ok(()) } else { self.kbdin.write(&messages) }
    }

    fn change(
        &mut self,
        change: impl FnOnce(&mut Typist, &mut dyn FnMut(&[u8])),
    ) -> Result<(), Error> {
        let mut typist = self.typist.clone();
        let before = typist.held();
        let result = self.tell(|tell| change(&mut typist, tell));
        self.typist = typist;
        match self.typist.held() {
            None => self.repeat_at = None,
            held if held != before => self.repeat_at = Some(libr9::nsec() + REPEAT_DELAY),
            _ => {}
        }
        result
    }

    fn report(&mut self, map: &ReportMap, report: &[u8]) -> Result<(), Error> {
        // After a report that makes no sense no key is down, and the next is as good as any.
        self.change(|typist, tell| {
            let _ = typist.report(map, report, tell);
        })
    }

    fn release(&mut self) -> Result<(), Error> {
        self.change(|typist, tell| typist.release(tell))
    }

    /// Type the key that is held again, if it is time.
    fn repeat(&mut self) -> Result<(), Error> {
        let now = libr9::nsec();
        if self.repeat_at.is_some_and(|at| at <= now) {
            self.repeat_at = Some(now + REPEAT_PERIOD);
            self.tell(|tell| self.typist.repeat(tell))?;
        }
        Ok(())
    }
}

/// The pointer of a source.
struct Mouse {
    mousein: File,
    buttons: u32,
}

impl Mouse {
    fn open() -> Result<Mouse, Error> {
        Ok(Mouse { mousein: File::open("#i/mousein", libr9::OWRITE)?, buttons: 0 })
    }

    fn report(&mut self, pointer: Pointer) -> Result<(), Error> {
        let moved = |axis| if let Axis::Relative(by) = axis { by } else { 0 };
        let (x, y) = (moved(pointer.x), moved(pointer.y));
        // The device's second button is the right one, which `#i` has third.
        let buttons = pointer
            .buttons
            .map_or(self.buttons, |down| down & 1 | (down & 2) << 1 | (down & 4) >> 1);
        if (x, y) != (0, 0) || buttons != self.buttons {
            self.buttons = buttons;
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
