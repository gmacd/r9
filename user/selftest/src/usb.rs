//! The checks of the USB device, on a machine that has a controller with a keyboard: what is
//! there is found and described, a report is waited for, and nothing is left of a keyboard
//! that is unplugged while it is read.

use alloc::{format, string::String, vec, vec::Vec};

use super::harness::{expect, read_file};
use super::interrupt::wait_asleep;
use super::notes::{child, collect, send};
use super::write_ctl;
use ::usb::{Configuration, Device, HubDescriptor, PortFeature, PortStatus, Setup, Speed, changes};
use libr9::File;

/// The argument with which selftest checks a keyboard that comes and goes, which somebody has
/// to unplug and plug as it says.
pub const UNPLUG: &str = "unplug";

/// The argument with which selftest checks what `usbd` makes of a keyboard and a mouse, whose
/// keys somebody has to press as it says.
pub const INPUT: &str = "input";

/// How often the keyboard is unplugged.
const UNPLUGS: usize = 200;

/// Run the checks that need nobody to unplug anything.
pub fn check() {
    let hubs = hubs();
    if hubs.is_empty() {
        libr9::println!("usb: no controller");
        return;
    }
    let before = usage();
    for hub in hubs {
        let hub = Hub::open(&hub);
        let ports = hub.wait_for_change();
        for port in ports {
            hub.clear_changes(port);
            if let Some(device) = hub.attach(port) {
                check_device(&device);
                device.control("detach");
                expect(File::open(&device.path("ctl"), libr9::OREAD).is_err(), "it is still there");
            }
        }
        check_hub(&hub);
    }
    expect(usage() == before, "a device left something behind");
    libr9::println!("usb: ok");
}

/// Have a keyboard unplugged many times while it is read.  The lines that this prints tell
/// what to do, and it waits for that for as long as it takes.
pub fn check_unplugs() {
    let hubs = hubs();
    let hub = Hub::open(hubs.first().unwrap_or_else(|| libr9::exits("no usb controller")));
    let mut keyboard = None;
    while keyboard.is_none() {
        for port in hub.wait_for_change() {
            hub.clear_changes(port);
            let device = hub.attach(port);
            keyboard = keyboard.or(device.filter(|device| device.find_keyboard().is_some()));
        }
    }
    let mut keyboard = keyboard.unwrap_or_else(|| libr9::exits("no keyboard"));
    let before = usage();
    for n in 1..=UNPLUGS {
        let reports = keyboard.start_keyboard();
        let pid = child(0, || {
            let result = reports.read(&mut [0; 64]);
            expect(result.is_err_and(|err| err == "usb device is detached"), "a read went on");
            libr9::exits("detached")
        });
        wait_asleep(pid);
        libr9::println!("usb: unplug {n}");
        collect("detached");
        hub.wait_until_empty(keyboard.port);
        expect(keyboard.ask(Setup::device_descriptor(18)).is_err(), "it still answers");
        drop((reports, keyboard));
        let speed = if n % 2 == 0 { "high" } else { "full" };
        libr9::println!("usb: plug {n} {speed}");
        let port = hub.wait_for_new();
        keyboard = hub.attach(port).unwrap_or_else(|| libr9::exits("no keyboard at the port"));
        expect((keyboard.speed == Speed::High) == (n % 2 == 0), "it has the wrong speed");
        expect(usage() == before, "an unplugged keyboard left something behind");
    }
    libr9::println!("usb: {UNPLUGS} unplugs ok");
}

/// End `usbd`, and let its devices go, so that the checks can have them.
pub fn stop_driver() {
    let find = || {
        let all = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        all.into_iter().filter(|process| process.name == "usbd").collect::<Vec<_>>()
    };
    while let drivers = find()
        && !drivers.is_empty()
    {
        for driver in drivers {
            let _ = write_ctl(driver.pid, b"kill");
        }
        libr9::sleep(10);
    }
    let all = String::from_utf8_lossy(&read_file("/dev/usb/ctl")).into_owned();
    let is_device = |line: &&str| line.contains(" control ") && !line.contains(" hub 0 ");
    for name in all.lines().filter(is_device).filter_map(|line| line.split(' ').next()) {
        let ctl = File::open(&format!("/dev/usb/{name}/ctl"), libr9::OWRITE);
        // It may have been unplugged since.
        let _ = ctl.and_then(|ctl| ctl.write(b"detach"));
    }
}

/// Start `usbd` again.
pub fn start_driver() {
    let pid = child(0, || {
        libr9::exec("/boot/bin/usbd", &[]);
        libr9::exits("no usbd")
    });
    let ended = libr9::wait().unwrap_or_else(|err| libr9::fail("wait", err));
    expect(ended.pid == pid && ended.status.is_empty(), "usbd didn't start");
}

/// The characters of Up, Shift and Ctrl in the keyboard's messages.
const UP: char = '\u{f00e}';
const SHIFT: char = '\u{f016}';
const CTRL: char = '\u{f017}';

/// Read the keyboard and the mouse while somebody does what the lines that this prints say.
pub fn check_input() {
    wait_for_input();
    let kbd = open("/dev/kbd", libr9::OREAD);
    let mut messages = Vec::new();
    let mut wait_for = |is_it: &dyn Fn(&str) -> bool| {
        let mut count = 0;
        loop {
            while messages.is_empty() {
                let mut buf = [0; 512];
                let len = kbd.read(&mut buf).unwrap_or_else(|err| libr9::fail("kbd", err));
                let text = String::from_utf8_lossy(&buf[..len]).into_owned();
                messages.extend(text.split_terminator('\0').map(String::from));
            }
            let message = messages.remove(0);
            count += usize::from(message.starts_with('c'));
            if is_it(&message) {
                return count;
            }
        }
    };
    let has_all = |message: &str| {
        message.starts_with('k') && [UP, SHIFT, CTRL].iter().all(|key| message.contains(*key))
    };
    libr9::println!("usb: keys ctrl-shift-up");
    expect(wait_for(&has_all) == 0, "a key that types nothing typed");
    expect(wait_for(&|message| message == "K") == 0, "a key that types nothing typed");

    libr9::println!("usb: hold x");
    expect(wait_for(&|message| message == "K") >= 10, "a held key doesn't repeat");

    // The keyboard goes while a key is down, which lets go of it.
    libr9::println!("usb: hold y");
    wait_for(&|message| message == "ky");
    libr9::println!("usb: unplug held");
    wait_for(&|message| message == "K");
    libr9::println!("usb: plug full");
    wait_for_input();
    libr9::println!("usb: keys z");
    wait_for(&|message| message == "cz");
    wait_for(&|message| message == "K");

    let mouse = open("/dev/mouse", libr9::OREAD);
    let mouse_is = |is_it: &dyn Fn(&[i64]) -> bool| {
        loop {
            let mut buf = [0; 49];
            mouse.read(&mut buf).unwrap_or_else(|err| libr9::fail("mouse", err));
            let text = String::from_utf8_lossy(&buf[1..]).into_owned();
            let numbers: Vec<i64> =
                text.split_whitespace().filter_map(|word| word.parse().ok()).collect();
            if is_it(&numbers) {
                return;
            }
        }
    };
    libr9::println!("usb: mouse_move 30 20");
    mouse_is(&|at| at[0] >= 30 && at[1] >= 20 && at[2] == 0);
    // QEMU's monitor has the right button as 2 and the middle one as 4, as USB does.
    for (theirs, ours) in [(1, 1), (2, 4), (4, 2), (0, 0)] {
        libr9::println!("usb: mouse_button {theirs}");
        mouse_is(&|at| at[2] == ours);
    }
    libr9::println!("usb: input ok");
}

/// Wait until `usbd` reads both a keyboard and a mouse.
fn wait_for_input() {
    let is_read = |line: &&str| {
        line.contains(" interrupt ") && !line.contains(" hub 0 ") && line.ends_with(" busy")
    };
    while String::from_utf8_lossy(&read_file("/dev/usb/ctl")).lines().filter(is_read).count() < 2 {
        libr9::sleep(10);
    }
}

/// The names of the root hubs' endpoints 0.
fn hubs() -> Vec<String> {
    let all = String::from_utf8_lossy(&read_file("/dev/usb/ctl")).into_owned();
    let is_hub = |line: &&str| line.contains(" control ") && line.contains(" hub 0 ");
    let name = |line: &str| line.split(' ').next().map(String::from);
    all.lines().filter(is_hub).filter_map(name).collect()
}

/// What `/dev/usb/ctl` says of the memory in use.
fn usage() -> Vec<String> {
    let all = String::from_utf8_lossy(&read_file("/dev/usb/ctl")).into_owned();
    all.lines().filter(|line| line.starts_with("usage ")).map(String::from).collect()
}

fn open(path: &str, mode: u64) -> File {
    File::open(path, mode).unwrap_or_else(|err| libr9::fail(path, err))
}

/// An endpoint 0 whose `data` and `ctl` are open.
struct Control {
    /// The name without the endpoint's number.
    name: String,
    data: File,
    ctl: File,
}

impl Control {
    fn open(name: &str) -> Control {
        let file = |file| open(&format!("/dev/usb/{name}/{file}"), libr9::ORDWR);
        let device = name.strip_suffix(".0").unwrap_or(name);
        Control { name: device.into(), data: file("data"), ctl: file("ctl") }
    }

    /// Send a request, with an answer if it is for data.
    fn try_ask(&self, setup: Setup) -> Result<Vec<u8>, libr9::Error> {
        self.data.write(&setup.to_bytes())?;
        if !setup.is_to_host() {
            return Ok(Vec::new());
        }
        let mut answer = vec![0; setup.len.into()];
        let len = self.data.read(&mut answer)?;
        answer.truncate(len);
        Ok(answer)
    }

    #[track_caller]
    fn ask(&self, setup: Setup) -> Vec<u8> {
        self.try_ask(setup).unwrap_or_else(|err| libr9::fail(&format!("{setup:?}"), err))
    }

    /// Write a message to `ctl`.
    fn control(&self, message: &str) {
        self.ctl.write(message.as_bytes()).unwrap_or_else(|err| libr9::fail(message, err));
    }

    /// What `ctl` reads.
    fn lines(&self) -> String {
        String::from_utf8_lossy(&read_file(&format!("/dev/usb/{}.0/ctl", self.name))).into_owned()
    }
}

/// A root hub whose files are open.
struct Hub {
    control: Control,
    changes: File,
    ports: u8,
}

impl Hub {
    fn open(name: &str) -> Hub {
        let control = Control::open(name);
        let answer = control.ask(Setup::hub_descriptor(71));
        let descriptor = HubDescriptor::parse(&answer);
        let ports = descriptor.unwrap_or_else(|_| libr9::exits("no hub descriptor")).ports;
        let changes = open(&format!("/dev/usb/{}.1/data", control.name), libr9::OREAD);
        Hub { control, changes, ports }
    }

    /// Wait until a port has changed, and give those that have.
    fn wait_for_change(&self) -> Vec<u8> {
        let mut map = [0; 32];
        let len = self.changes.read(&mut map).unwrap_or_else(|err| libr9::fail("changes", err));
        changes(&map[..len], self.ports).collect()
    }

    fn status(&self, port: u8) -> PortStatus {
        let answer = self.control.ask(Setup::port_status(port));
        PortStatus::parse(&answer).unwrap_or_else(|_| libr9::exits("no port status"))
    }

    fn clear_changes(&self, port: u8) {
        for change in self.status(port).changes() {
            self.control.ask(Setup::clear_port_feature(port, change));
        }
    }

    fn clear_all_changes(&self) {
        self.wait_for_change().into_iter().for_each(|port| self.clear_changes(port));
    }

    /// Wait until nothing is at `port`.
    fn wait_until_empty(&self, port: u8) {
        while self.status(port).is_connected() {
            self.clear_all_changes();
        }
    }

    /// Wait until something is at a port that wasn't reset since, and give the port, which
    /// need not be where the last thing was.
    fn wait_for_new(&self) -> u8 {
        let is_new = |port: &u8| {
            let status = self.status(*port);
            status.is_connected() && !status.is_enabled()
        };
        loop {
            if let Some(port) = (1..=self.ports).find(is_new) {
                return port;
            }
            self.clear_all_changes();
        }
    }

    /// Reset `port` and add the device there, or give nothing if there is none.
    fn attach(&self, port: u8) -> Option<Attached> {
        if !self.status(port).is_connected() {
            return None;
        }
        self.control.ask(Setup::set_port_feature(port, PortFeature::Reset));
        let speed = self.status(port).speed().unwrap_or_else(|| libr9::exits("no speed"));
        let name = match speed {
            Speed::Low => "low",
            Speed::Full => "full",
            Speed::High => "high",
        };
        self.control.control(&format!("newdev {name} {port}"));
        let lines = self.control.lines();
        let prefix = format!("port {port} device ");
        let number = lines.lines().find_map(|line| line.strip_prefix(prefix.as_str()));
        let number = number.unwrap_or_else(|| libr9::exits("the new device isn't named"));
        Some(Attached { control: Control::open(&format!("ep{number}.0")), port, speed })
    }
}

/// A device that has an address, with its endpoint 0 open.
struct Attached {
    control: Control,
    port: u8,
    speed: Speed,
}

/// What a keyboard has to be told and asked.
struct Keyboard {
    configuration: u8,
    endpoint: ::usb::Endpoint,
}

impl Attached {
    fn path(&self, file: &str) -> String {
        format!("/dev/usb/{}.0/{file}", self.control.name)
    }

    fn control(&self, message: &str) {
        self.control.control(message);
    }

    fn ask(&self, setup: Setup) -> Result<Vec<u8>, libr9::Error> {
        self.control.try_ask(setup)
    }

    /// The endpoint for its keys, if it is a keyboard.
    fn find_keyboard(&self) -> Option<Keyboard> {
        let start = self.control.ask(Setup::configuration_descriptor(0, 9));
        let len = Configuration::total_len(&start).unwrap_or_else(|_| libr9::exits("no length"));
        let all = self.control.ask(Setup::configuration_descriptor(0, len));
        let configuration =
            Configuration::parse(&all).unwrap_or_else(|_| libr9::exits("no configuration"));
        let interface = configuration.interfaces().find(|one| one.is_boot_keyboard())?;
        let endpoint = interface.interrupt_in()?;
        Some(Keyboard { configuration: configuration.value, endpoint })
    }

    /// Configure the keyboard, and open the endpoint for its keys.
    fn start_keyboard(&self) -> File {
        let found = self.find_keyboard().unwrap_or_else(|| libr9::exits("not a keyboard"));
        let Keyboard { configuration, endpoint } = found;
        self.control.ask(Setup::set_configuration(configuration));
        let number = endpoint.address() & 0xf;
        self.control(&format!("new {number} intr r"));
        let directory = format!("/dev/usb/{}.{number}", self.control.name);
        let ctl = open(&format!("{directory}/ctl"), libr9::OWRITE);
        for message in [
            format!("maxpkt {}", endpoint.max_packet_size),
            format!("pollival {}", endpoint.interval),
        ] {
            ctl.write(message.as_bytes()).unwrap_or_else(|err| libr9::fail(&message, err));
        }
        open(&format!("{directory}/data"), libr9::OREAD)
    }
}

/// The device describes itself, and requests that are refused harm nothing.  A keyboard's
/// report is waited for.
fn check_device(device: &Attached) {
    let describe = || {
        let answer = device.control.ask(Setup::device_descriptor(18));
        expect(Device::parse(&answer).is_ok(), "no device descriptor");
        answer
    };
    let descriptor = describe();
    let unknown = Setup { value: 0xff00, ..Setup::device_descriptor(18) };
    let refusal = "usb device refuses the request or has halted the endpoint";
    expect(device.ask(unknown).is_err_and(|err| err == refusal), "no such descriptor was refused");
    let address = Setup { request_type: 0, request: 5, value: 1, index: 0, len: 0 };
    expect(device.ask(address).is_err(), "a program gave the device an address");
    expect(describe() == descriptor, "the device describes itself otherwise");
    let second = File::open(&device.path("data"), libr9::ORDWR);
    expect(second.is_err_and(|err| err == "file is in use"), "endpoint 0 was opened twice");
    device.control("info a device of the selftest");
    expect(device.control.lines().contains("\na device of the selftest\n"), "it has no text");
    if let Some(keyboard) = device.find_keyboard() {
        check_reports(device, &keyboard);
    }
}

/// A read of a report ends when its time is up, by a note and by a kill, and takes nothing.
/// Closing the endpoint and opening it again works.
fn check_reports(device: &Attached, keyboard: &Keyboard) {
    let number = keyboard.endpoint.address() & 0xf;
    let mut reports = device.start_keyboard();
    let directory = format!("/dev/usb/{}.{number}", device.control.name);
    let ctl = open(&format!("{directory}/ctl"), libr9::ORDWR);
    for _ in 0..3 {
        let second = File::open(&format!("{directory}/data"), libr9::OREAD);
        expect(second.is_err_and(|err| err == "file is in use"), "an endpoint was opened twice");
        let pid = child(0, || {
            let _ = reports.read(&mut [0; 64]);
        });
        wait_asleep(pid);
        expect(write_ctl(pid, b"kill"), "a kill failed");
        collect("killed");
        let limit = |ms: &str| ctl.write(ms.as_bytes()).unwrap_or_else(|err| libr9::fail(ms, err));
        limit("timeout 20");
        expect(reports.read(&mut [0; 64]).is_err_and(|err| err == "timed out"), "no limit");
        limit("timeout 0");
        let pid = child(0, || {
            expect(libr9::on_note(|note| note == "look"), "no room for a handler");
            let result = reports.read(&mut [0; 64]);
            expect(result.is_err_and(|err| err == "interrupted"), "a note ended no read");
            libr9::exits("interrupted")
        });
        wait_asleep(pid);
        send(pid, "note", "look");
        collect("interrupted");
        drop(reports);
        reports = open(&format!("{directory}/data"), libr9::OREAD);
    }
}

/// The hub refuses what it doesn't have.
fn check_hub(hub: &Hub) {
    let refused = [
        Setup::device_descriptor(18),
        Setup::port_status(hub.ports + 1),
        Setup::set_port_feature(1, PortFeature::Suspend),
        Setup::set_port_feature(0, PortFeature::Reset),
    ];
    for setup in refused {
        expect(hub.control.try_ask(setup).is_err(), "a root hub took a request that it lacks");
    }
    for message in ["detach", "newdev full 0", "newdev fast 1", "new 1 intr r", "\n"] {
        let result = hub.control.ctl.write(message.as_bytes());
        expect(result.is_err(), "a root hub took a message that is wrong");
    }
}
