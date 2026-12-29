//! The files of `#u`, with the driver and the model behind them.

use std::string::{String, ToString};
use std::vec::Vec;

use super::devices::{FULL, HIGH, Machine, again, as_other, at_switch, count_up, keyboard};
use super::model::{Gadget, Report};
use super::*;
use crate::chan::{Chan, ERR_INUSE};
use crate::dev::{self, Dev, ERR_BADARG, ERR_INTERRUPTED, ERR_NOENT, ERR_UNSUPPORTED};
use crate::devusb::{Usb, root_qid};
use crate::proc::kill_for_test;
use crate::syscall::{ORDWR, OREAD, OWRITE};
use crate::usb::{
    Bus, Data, ERR_BADREQUEST, ERR_DETACHED, ERR_NO_ANSWER, ERR_PORT, ERR_STALLED, ERR_TIMED_OUT,
};
use usb::{HubDescriptor, PortFeature, PortStatus, Setup, Speed};

/// Machines that live for ever, as `#u` has them.
static ALL: Mutex<Vec<(&'static Driver, &'static Usb)>> = Mutex::new(Vec::new());

struct Files {
    machine: Machine,
    usb: &'static Usb,
    hub: u32,
}

impl Files {
    fn new() -> Files {
        let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
        let driver: &'static Driver = Box::leak(Box::new(Arc::clone(&machine.driver)));
        let usb: &'static Usb = Box::leak(Box::new(Usb::new()));
        ALL.lock().unwrap().push((driver, usb));
        let bus: &'static dyn Bus = &**driver;
        let hub = usb.register(bus).unwrap();
        Files { machine, usb, hub }
    }

    fn walk(&self, path: &str) -> crate::Result<Arc<Chan>> {
        let mut chan = Chan::new(dev::USB, root_qid(), b"/dev")?;
        for elem in path.split('/') {
            let node = self.usb.walk(&chan, elem.as_bytes())?;
            chan = Chan::new(dev::USB, node.qid, elem.as_bytes())?;
        }
        Ok(chan)
    }

    fn open(&self, path: &str, mode: u64) -> crate::Result<File<'_>> {
        let chan = self.walk(path)?;
        let chan = self.machine.run(|_| self.usb.open(chan, mode))?;
        Ok(File { files: self, chan })
    }

    fn text(&self, path: &str) -> crate::Result<String> {
        self.open(path, OREAD)?.text()
    }

    /// Write a message to the `ctl` of the endpoint `name`.
    fn say(&self, name: &str, message: &str) -> crate::Result<usize> {
        self.open(&std::format!("usb/{name}/ctl"), OWRITE)?.write(message.as_bytes())
    }

    fn hub_file(&self, rest: &str) -> String {
        std::format!("usb/ep{}.{rest}", self.hub)
    }

    /// Plug `gadget` in at port 1, and give its device's number.
    fn attach(&self, gadget: Gadget) -> u32 {
        let speed = if gadget.speed == HIGH { "high" } else { "full" };
        self.machine.device.plug(1, gadget);
        let control = self.open(&self.hub_file("0/data"), ORDWR).unwrap();
        control.request(Setup::set_port_feature(1, PortFeature::Reset), &[]).unwrap();
        let hub = std::format!("ep{}.0", self.hub);
        self.say(&hub, &std::format!("newdev {speed} 1\n")).unwrap();
        let lines = self.text(&self.hub_file("0/ctl")).unwrap();
        lines.lines().last().unwrap().strip_prefix("port 1 device ").unwrap().parse().unwrap()
    }

    fn finish(self) {
        let mut remains = Vec::new();
        self.machine
            .run(|_| self.usb.settle(|one| remains.push((one.open_files, one.kept_devices))));
        assert_eq!(remains, [(0, 0)]);
        self.machine.finish();
    }
}

/// An open file, which is closed as the kernel does it.
struct File<'a> {
    files: &'a Files,
    chan: Arc<Chan>,
}

impl Drop for File<'_> {
    fn drop(&mut self) {
        self.files.machine.run(|_| self.files.usb.close(&self.chan)).unwrap();
    }
}

impl File<'_> {
    fn read(&self, len: usize) -> crate::Result<Vec<u8>> {
        let mut buf = std::vec![0; len];
        let len = self.files.machine.run(|_| self.files.usb.read(&self.chan, 0, &mut buf))?;
        buf.truncate(len);
        Ok(buf)
    }

    /// All of it, a few bytes at a time.
    fn text(&self) -> crate::Result<String> {
        let mut all = Vec::new();
        loop {
            let mut buf = [0; 7];
            let len = self.files.usb.read(&self.chan, all.len() as u64, &mut buf)?;
            all.extend_from_slice(&buf[..len]);
            if len == 0 {
                return Ok(String::from_utf8(all).unwrap());
            }
        }
    }

    fn write(&self, bytes: &[u8]) -> crate::Result<usize> {
        self.files.machine.run(|_| self.files.usb.write(&self.chan, 0, bytes))
    }

    fn request(&self, setup: Setup, data: &[u8]) -> crate::Result<usize> {
        self.write(&[&setup.to_bytes(), data].concat())
    }

    fn ask(&self, setup: Setup, len: usize) -> crate::Result<Vec<u8>> {
        self.request(setup, &[])?;
        self.read(len)
    }
}

/// The names in the directory at `path`.
fn names(files: &Files, path: &str) -> Vec<String> {
    let file = files.open(path, OREAD).unwrap();
    let (mut names, mut offset, mut buf) = (Vec::new(), 0, [0; 100]);
    loop {
        let len = files.usb.read(&file.chan, offset, &mut buf).unwrap();
        if len == 0 {
            return names;
        }
        offset += len as u64;
        let mut rest = &buf[..len];
        while !rest.is_empty() {
            let (record, more) =
                rest.split_at(2 + usize::from(u16::from_le_bytes([rest[0], rest[1]])));
            names.push(ninep::Stat::decode(record).unwrap().name.to_string());
            rest = more;
        }
    }
}

#[test]
fn a_device_has_its_directories() {
    let files = Files::new();
    let hub = files.hub;
    let own = [String::from("ctl"), std::format!("ep{hub}.0"), std::format!("ep{hub}.1")];
    assert_eq!(names(&files, "usb"), own);
    let n = files.attach(keyboard());
    let name = std::format!("ep{n}.0");
    files.say(&name, "new 1 intr r").unwrap();
    files.say(&name, "new 2 intr w").unwrap();
    let new = [name.clone(), std::format!("ep{n}.1"), std::format!("ep{n}.2w")];
    assert_eq!(names(&files, "usb"), [&own[..], &new].concat());
    assert_eq!(names(&files, &std::format!("usb/{name}")), ["data", "ctl"]);
    for wrong in [
        "ep",
        "ep0.0",
        "ep1",
        "ep.0",
        "ep1.",
        "epx.0",
        "ep-1.0",
        "ep4294967296.0",
        "ep1.0w",
        "data",
        "ep99999.0",
        "..",
        "",
    ] {
        assert_eq!(files.walk(&std::format!("usb/{wrong}")).err(), Some(ERR_NOENT), "{wrong}");
    }
    for wrong in ["0w", "00", "01", "+1", "1w", "2", "3", "16", "257", "0.0"] {
        let path = std::format!("usb/ep{n}.{wrong}");
        assert_eq!(files.walk(&path).err(), Some(ERR_NOENT), "{wrong}");
    }
    let control = files.walk(&std::format!("usb/{name}/ctl")).unwrap();
    files.say(&name, "detach").unwrap();
    assert_eq!(names(&files, "usb"), own);
    let mut buf = [0; 10];
    assert_eq!(files.usb.read(&control, 0, &mut buf), Err(ERR_DETACHED));
    assert_eq!(files.usb.write(&control, 0, b"detach"), Err(ERR_DETACHED));
    files.finish();
}

#[test]
fn ctl_says_what_an_endpoint_is() {
    let files = Files::new();
    let (hub, n) = (files.hub, files.attach(Gadget::new(FULL, 16)));
    let control = std::format!("ep{n}.0");
    let first =
        std::format!("enabled control rw speed full maxpkt 16 pollival 0 hub {hub} port 1 ");
    let text = |name: &str| files.text(&std::format!("usb/{name}/ctl")).unwrap();
    assert_eq!(text(&control), std::format!("{first}idle\n\n"));
    files.say(&control, "info ").unwrap();
    files.say(&control, "info a keyboard, 2 €\n").unwrap();
    files.say(&control, "new 1 intr r").unwrap();
    let keys = std::format!("ep{n}.1");
    files.say(&keys, "maxpkt 8").unwrap();
    files.say(&keys, "pollival 7").unwrap();
    let line = std::format!("interrupt r speed full maxpkt 8 pollival 7 hub {hub} port 1 ");
    assert_eq!(text(&keys), std::format!("config {line}idle\na keyboard, 2 €\n"));
    let data = files.open(&std::format!("usb/{keys}/data"), OREAD).unwrap();
    assert_eq!(text(&keys), std::format!("enabled {line}busy\na keyboard, 2 €\n"));
    files.machine.device.with_gadget(1, |gadget| gadget.reports = [Report::Stall].into());
    assert_eq!(data.read(8), Err(ERR_STALLED));
    assert_eq!(text(&keys), std::format!("halted {line}busy\na keyboard, 2 €\n"));

    let own = |kind: &str, size, interval| {
        std::format!(
            "enabled {kind} speed high maxpkt {size} pollival {interval} hub 0 port 0 idle\n"
        )
    };
    let hub_lines =
        std::format!("{}root hub with 4 ports\nport 1 device {n}\n", own("control rw", 64, 0));
    assert_eq!(text(&std::format!("ep{hub}.0")), hub_lines);
    let all = std::format!(
        "ep{hub}.0 {}ep{hub}.1 {}{control} {first}idle\n{keys} halted {line}busy\n\
         usage {hub} devices 1 of 16 endpoints 1 of 16\n",
        own("control rw", 64, 0),
        own("interrupt r", 1, 1),
    );
    assert_eq!(files.text("usb/ctl").unwrap(), all);
    drop(data);
    files.finish();
}

/// Messages that are wrong change nothing.
#[test]
fn wrong_messages_are_refused() {
    let files = Files::new();
    let n = files.attach(keyboard());
    let (control, keys) = (std::format!("ep{n}.0"), std::format!("ep{n}.1"));
    files.say(&control, "new 1 intr r").unwrap();
    let before = files.text("usb/ctl").unwrap();
    let long = std::format!("info {}", "x".repeat(65));
    for message in [
        "",
        "\n",
        "info",
        "new",
        "new 1",
        "new 1 intr",
        "new 0 intr r",
        "new 16 intr r",
        "new 1 bulk r",
        "new 1 intr rw",
        "new 1 intr r more",
        "new -1 intr r",
        "detach now",
        "Detach",
        "timeout",
        "timeout 0",
        "timeout 5001",
        "timeout x",
        "timeout 4294967296",
        "info a\tb",
        "info a\nb",
        "maxpkt 8",
        "pollival 8",
        "newdev full 1",
        &long,
    ] {
        assert!(files.say(&control, message).is_err(), "{message}");
    }
    for message in
        ["new 2 intr r", "info x", "maxpkt 0", "maxpkt 65", "maxpkt 65536", "pollival 256"]
    {
        assert!(files.say(&keys, message).is_err(), "{message}");
    }
    let hub = std::format!("ep{}.0", files.hub);
    for message in [
        "detach",
        "newdev",
        "newdev full",
        "newdev fast 1",
        "newdev full 0",
        "newdev full 256",
        "newdev full 1 1",
        "new 1 intr r",
    ] {
        assert!(files.say(&hub, message).is_err(), "{message}");
    }
    assert_eq!(files.text("usb/ctl").unwrap(), before);
    let ctl = files.open(&std::format!("usb/{control}/ctl"), OWRITE).unwrap();
    assert_eq!(ctl.write(&[0xff, 0xfe]), Err(ERR_BADARG));
    drop(ctl);
    files.finish();
}

/// Who may open what, and that only one has `data`.
#[test]
fn data_is_open_once() {
    let files = Files::new();
    let n = files.attach(keyboard());
    let control = std::format!("ep{n}.0");
    files.say(&control, "new 1 intr r").unwrap();
    files.say(&control, "new 2 intr w").unwrap();
    let ends = [
        (std::format!("usb/{control}/data"), ORDWR),
        (std::format!("usb/ep{n}.1/data"), OREAD),
        (std::format!("usb/ep{n}.2w/data"), OWRITE),
        (files.hub_file("0/data"), ORDWR),
        (files.hub_file("1/data"), OREAD),
    ];
    for (path, mode) in &ends {
        let first = files.open(path, *mode).unwrap();
        assert_eq!(files.open(path, *mode).err(), Some(ERR_INUSE), "{path}");
        drop(first);
        drop(files.open(path, *mode).unwrap());
        for wrong in [OREAD, OWRITE, ORDWR].into_iter().filter(|other| other != mode) {
            if *mode != ORDWR {
                assert_eq!(files.open(path, wrong).err(), Some(ERR_BADARG), "{path}");
            }
        }
    }
    assert_eq!(files.open("usb/ctl", OWRITE).err(), Some(ERR_BADARG));
    assert!(files.open("usb", OWRITE).is_err());
    let written = files.open(&files.hub_file("1/data"), OREAD).unwrap().write(b"x");
    assert_eq!(written, Err(ERR_UNSUPPORTED));
    files.finish();
}

#[test]
fn endpoint_0_does_requests() {
    let files = Files::new();
    let n = files.attach(keyboard());
    let data = files.open(&std::format!("usb/ep{n}.0/data"), ORDWR).unwrap();
    let get = |len| Setup { request_type: 0xc0, request: 1, value: 0, index: 0, len };
    let put = |len| Setup { request_type: 0x40, ..get(len) };
    assert_eq!(data.read(9), Err(ERR_BADREQUEST), "nothing was asked");
    assert_eq!(data.ask(get(50), 200), Ok(count_up(50)));
    assert_eq!(data.read(9), Err(ERR_BADREQUEST), "an answer was given twice");
    assert_eq!(data.ask(get(50), 20), Ok(count_up(20)));
    assert_eq!(data.ask(get(u16::MAX), 10_000), Ok(count_up(4096)));
    assert_eq!(data.request(put(3), b"abc"), Ok(11));
    assert_eq!(data.request(put(4096), &count_up(4096)), Ok(4104));
    for (setup, bytes) in [
        (put(3), &b"ab"[..]),
        (put(3), b"abcd"),
        (put(0), b"a"),
        (put(4097), &count_up(4097)),
        (get(3), b"a"),
    ] {
        assert_eq!(data.request(setup, bytes), Err(ERR_BADARG));
        assert_eq!(data.read(9), Err(ERR_BADREQUEST));
    }
    assert_eq!(data.write(&[0x80; 7]), Err(ERR_BADARG));
    data.request(get(5), &[]).unwrap();
    data.request(put(0), &[]).unwrap();
    assert_eq!(data.read(9), Err(ERR_BADREQUEST), "the answer to an old request");
    assert_eq!(data.ask(Setup::string_descriptor(1, 0, 9), 9), Err(ERR_STALLED));

    data.request(get(5), &[]).unwrap();
    files.machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
    let b = kproc("b", |_| {}, 0);
    let (device, driver) = (Arc::clone(&files.machine.device), Arc::clone(&files.machine.driver));
    let (usb, chan) = (files.usb, Arc::clone(&data.chan));
    let is_interrupted = Rc::new(Cell::new(false));
    let its_result = Rc::clone(&is_interrupted);
    let more = move |now: u64| {
        if now.is_multiple_of(1_000) && !its_result.get() {
            let kill = move |_| kill_for_test(b);
            let read = || usb.read(&chan, 0, &mut [0; 5]);
            let result = as_other(b, || during(&device, &driver, kill, read));
            its_result.set(result == Err(ERR_INTERRUPTED));
        }
    };
    let clear = |driver: &Driver| driver.control(n, put(0), Data::ToDevice(&[]));
    assert_eq!(files.machine.run_with(more, clear), Err(ERR_NO_ANSWER));
    assert!(is_interrupted.get());
    files.machine.device.with_gadget(1, |gadget| gadget.is_silent = false);
    assert_eq!(data.read(5), Ok(count_up(5)), "the request was lost");

    files.say(&std::format!("ep{n}.0"), "timeout 100").unwrap();
    files.machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
    assert_eq!(data.ask(get(5), 5), Err(ERR_NO_ANSWER));
    files.machine.device.unplug(1, true);
    assert_eq!(data.request(put(0), &[]), Err(ERR_DETACHED));
    drop(data);
    files.finish();
}

/// What `usbd` does: it finds a keyboard at a port, sets it up and reads its keys.  After it
/// died, another one finds the keyboard again.
#[test]
fn a_program_finds_a_keyboard_and_reads_it() {
    let files = Files::new();
    files.machine.device.plug(2, Gadget::new(FULL, 8));
    let mut last = 0;
    for _ in 0..3 {
        let hub = files.open(&files.hub_file("0/data"), ORDWR).unwrap();
        let changes = files.open(&files.hub_file("1/data"), OREAD).unwrap();
        let descriptor = hub.ask(Setup::hub_descriptor(71), 71).unwrap();
        assert_eq!(HubDescriptor::parse(&descriptor).unwrap().ports, 4);
        assert_eq!(hub.ask(Setup::hub_status(), 4), Ok(std::vec![0; 4]));
        let map = changes.read(32).unwrap();
        assert_eq!(usb::changes(&map, 4).collect::<Vec<u8>>(), [2]);
        let status =
            |port| PortStatus::parse(&hub.ask(Setup::port_status(port), 4).unwrap()).unwrap();
        status(2).changes().for_each(|change| {
            hub.request(Setup::clear_port_feature(2, change), &[]).unwrap();
        });
        assert!(status(2).is_connected() && status(2).changes().next().is_none());
        hub.request(Setup::set_port_feature(2, PortFeature::Reset), &[]).unwrap();
        assert!(status(2).speed().is_some());
        files.say(&std::format!("ep{}.0", files.hub), "newdev full 2").unwrap();
        let lines = files.text(&files.hub_file("0/ctl")).unwrap();
        let number = lines.lines().last().unwrap().strip_prefix("port 2 device ").unwrap();
        let number: u32 = number.parse().unwrap();
        assert!(number > last && files.machine.driver.usage().devices == 1);
        last = number;
        let control = files.open(&std::format!("usb/ep{number}.0/data"), ORDWR).unwrap();
        control.request(Setup::set_configuration(1), &[]).unwrap();
        files.say(&std::format!("ep{number}.0"), "new 1 intr r").unwrap();
        let keys = files.open(&std::format!("usb/ep{number}.1/data"), OREAD).unwrap();
        files.machine.device.report(2, b"key");
        assert_eq!(keys.read(8), Ok(b"key".to_vec()));
        files.say(&std::format!("ep{number}.1"), "timeout 30").unwrap();
        assert_eq!(keys.read(8), Err(ERR_TIMED_OUT));
    }
    files.finish();
}

/// What a program does with a hub: it says what kind it is, and adds what is at its ports, at
/// the hub itself.  Each hub lists its own devices.
#[test]
fn a_program_adds_what_is_at_a_hub() {
    let files = Files::new();
    let hub = files.attach(Gadget::new_hub(HIGH, 4));
    let control = std::format!("ep{hub}.0");
    files.machine.device.plug_at(1, 3, Gadget::new(FULL, 8));
    let data = files.open(&std::format!("usb/{control}/data"), ORDWR).unwrap();
    let reset = Setup::set_port_feature(3, PortFeature::Reset);
    data.request(Setup::set_configuration(1), &[]).unwrap();
    assert_eq!(data.request(reset, &[]), Err(ERR_BADREQUEST));
    for message in [
        "hub",
        "hub 4",
        "hub 4 24",
        "hub 4 24 two",
        "hub 4 7 one",
        "hub 0 8 one",
        "hub 256 8 one",
        "hub 4 24 one more",
        "newdev full 3",
    ] {
        assert!(files.say(&control, message).is_err(), "{message}");
    }
    let root = std::format!("ep{}.0", files.hub);
    assert!(files.say(&root, "hub 4 24 one").is_err());
    files.say(&control, "hub 4 24 one\n").unwrap();
    data.request(Setup::set_port_feature(3, PortFeature::Power), &[]).unwrap();
    let status = || PortStatus::parse(&data.ask(Setup::port_status(3), 4).unwrap()).unwrap();
    status().changes().for_each(|change| {
        data.request(Setup::clear_port_feature(3, change), &[]).unwrap();
    });
    data.request(reset, &[]).unwrap();
    assert!(status().is_in_reset() && status().speed() == Some(Speed::Full));
    for message in ["newdev full", "newdev full 0", "newdev full 5", "newdev full 3 3"] {
        assert!(files.say(&control, message).is_err(), "{message}");
    }
    files.say(&control, "newdev full 3").unwrap();
    let lines = files.text(&std::format!("usb/{control}/ctl")).unwrap();
    let number = lines.lines().last().unwrap().strip_prefix("port 3 device ").unwrap();
    let first = files.text(&std::format!("usb/ep{number}.0/ctl")).unwrap();
    assert!(first.contains(&std::format!(" hub {hub} port 3 ")), "{first}");
    let of_root = files.text(&files.hub_file("0/ctl")).unwrap();
    assert_eq!(of_root.lines().filter(|line| line.starts_with("port ")).count(), 1);
    files.say(&control, "detach").unwrap();
    assert_eq!(files.machine.driver.usage().devices, 0);
    drop(data);
    files.finish();
}

#[test]
fn a_root_hub_refuses_what_it_lacks() {
    let files = Files::new();
    let hub = files.open(&files.hub_file("0/data"), ORDWR).unwrap();
    for setup in [
        Setup::device_descriptor(18),
        Setup::port_status(5),
        Setup::port_status(0),
        Setup { index: 256, ..Setup::port_status(1) },
        Setup { value: 1, ..Setup::port_status(1) },
    ] {
        assert!(hub.ask(setup, 100).is_err(), "{setup:?}");
    }
    for setup in [
        Setup::set_port_feature(0, PortFeature::Reset),
        Setup::set_port_feature(5, PortFeature::Reset),
        Setup::set_port_feature(3, PortFeature::Reset),
        Setup::set_port_feature(1, PortFeature::Suspend),
        Setup::set_port_feature(1, PortFeature::Enable),
        Setup::set_configuration(1),
        Setup { value: 21, ..Setup::set_port_feature(1, PortFeature::Reset) },
        Setup { index: 0x101, ..Setup::set_port_feature(1, PortFeature::Reset) },
    ] {
        assert!(hub.request(setup, &[]).is_err(), "{setup:?}");
    }
    let nothing = hub.request(Setup::set_port_feature(1, PortFeature::Reset), &[]);
    assert_eq!(nothing, Err(ERR_PORT));
    let clear = Setup::clear_port_feature(1, PortFeature::ConnectionChange);
    assert_eq!(hub.request(clear, b"more"), Err(ERR_BADARG));
    assert_eq!(hub.request(clear, &[]), Ok(8));
    let whole = hub.ask(Setup::hub_descriptor(71), 71).unwrap();
    assert_eq!((&whole[..3], &whole[4..]), (&[9, 0x29, 4][..], &[0, 10, 0, 0, 0xff][..]));
    let short = hub.ask(Setup::hub_descriptor(7), 3).unwrap();
    assert_eq!(short, [9, 0x29, 4]);
    drop(hub);
    files.finish();
}

/// Any bytes, written to any file at any time, do no harm.
#[test]
fn a_program_may_write_anything() {
    let words = [
        "new", "newdev", "detach", "clrhalt", "timeout", "maxpkt", "pollival", "info", "full",
        "high", "low", "intr", "r", "w", "0", "1", "2", "8", "64", "1024", "65535", "x",
    ];
    for seed in 1..if cfg!(miri) { 4 } else { 300 } {
        let mut random = super::devices::Random::new(seed);
        let files = Files::new();
        let mut open: Vec<File<'_>> = Vec::new();
        files.machine.device.plug(1, keyboard());
        files.machine.device.plug(2, Gadget::new(FULL, 8));
        for _ in 0..60 {
            let names = names(&files, "usb");
            let name = names[random.below(names.len() as u64) as usize].clone();
            let leaf = ["ctl", "data"][random.below(2) as usize];
            let mode = [OREAD, OWRITE, ORDWR][random.below(3) as usize];
            if let Ok(file) = files.open(&std::format!("usb/{name}/{leaf}"), mode) {
                open.push(file);
            }
            match random.below(12) {
                0 => files.machine.device.plug(1, keyboard()),
                1 => _ = files.machine.device.unplug(1 + random.below(2) as usize, true),
                2 => open.clear(),
                _ => {}
            }
            let Some(file) = open.last() else {
                continue;
            };
            let mut setup: [u8; 8] = core::array::from_fn(|_| random.next() as u8);
            if random.below(2) == 0 {
                setup = Setup::set_port_feature(1 + random.below(2) as u8, PortFeature::Reset)
                    .to_bytes();
            }
            setup[7] &= 0x1f;
            let message: Vec<&str> =
                (0..random.below(6)).map(|_| words[random.below(22) as usize]).collect();
            let len = random.below(40) as usize;
            let _ = match random.below(4) {
                0 => file.write(&setup),
                1 => file.write(&count_up(len)),
                2 if random.below(2) == 0 => file.write(b"newdev full 1"),
                _ => file.write(message.join(" ").as_bytes()),
            };
            at_switch(3, || kill_for_test(A));
            let _ = file.read(len);
            AT_SWITCH.take();
            again();
        }
        drop(open);
        files.finish();
    }
}
