//! What the driver does with devices: with those that work, those that don't, and those that
//! go in the middle of something.

use std::vec::Vec;

use super::model::{Gadget, Report, Slot, SlotState, Stage};
use super::*;
use crate::chan::ERR_INUSE;
use crate::dev::{ERR_BADARG, ERR_INTERRUPTED};
use crate::proc::kill_for_test;
use crate::usb::xhci::device::{
    DEVICES, ERR_BANDWIDTH, ERR_DEVICES, ERR_KEPT, ERR_NONSENSE, ERR_PIPES, ERR_SLOTS,
    ERR_TRANSFER, Gone, PIPES,
};
use crate::usb::{
    Bus as _, CONTROL_MAX, Data, ERR_BADREQUEST, ERR_DETACHED, ERR_NO_ANSWER, ERR_PACKET, ERR_PORT,
    ERR_STALLED, ERR_TIMED_OUT, Phase, Pipe, Socket,
};
use usb::{PortFeature, Setup, Speed};

pub(super) const FULL: u32 = 1;
pub(super) const LOW: u32 = 2;
pub(super) const HIGH: u32 = 3;

/// Reads `len` bytes that count up, and writes as many.
pub(super) fn get(len: u16) -> Setup {
    Setup { request_type: 0xc0, request: 1, value: 0, index: 0, len }
}

pub(super) fn put(len: u16) -> Setup {
    Setup { request_type: 0x40, ..get(len) }
}

pub(super) fn keys() -> Pipe {
    Pipe::new(1, true).unwrap()
}

fn lights() -> Pipe {
    Pipe::new(2, false).unwrap()
}

pub(super) struct Machine {
    _guard: MutexGuard<'static, ()>,
    pub device: Arc<Device>,
    pub driver: Driver,
}

impl Machine {
    pub fn new(change: impl FnOnce(&mut Inner)) -> Machine {
        let (guard, device, driver) = started(change);
        Machine { _guard: guard, device, driver }
    }

    /// A machine with a device of the usual kind at port 1, and its number.
    fn with_keyboard() -> (Machine, u32) {
        let machine = Machine::new(|_| {});
        machine.device.plug(1, Gadget::new(FULL, 8));
        let number = machine.attach(1).unwrap();
        (machine, number)
    }

    pub fn run<T>(&self, op: impl FnOnce(&Driver) -> T) -> T {
        self.run_with(|_| {}, op)
    }

    pub fn run_with<T>(&self, more: impl FnMut(u64) + 'static, op: impl FnOnce(&Driver) -> T) -> T {
        let result = during(&self.device, &self.driver, more, || op(&self.driver));
        take_messages(&self.device, &self.driver);
        self.device.verify(&self.device.inner());
        result
    }

    pub fn attach(&self, port: u8) -> crate::Result<u32> {
        self.run(|driver| attach(driver, port))
    }

    pub fn get(&self, number: u32, len: u16) -> crate::Result<Vec<u8>> {
        self.run(|driver| ask(driver, number, get(len)))
    }

    pub fn put(&self, number: u32, bytes: &[u8]) -> crate::Result<usize> {
        let setup = put(bytes.len() as u16);
        self.run(|driver| driver.control(number, setup, Data::ToDevice(bytes)))
    }

    /// Make an endpoint and open it.
    pub fn open(&self, number: u32, pipe: Pipe, max_packet: u16) -> crate::Result<()> {
        self.run(|driver| open(driver, number, pipe, max_packet))
    }

    pub fn read(&self, number: u32, pipe: Pipe) -> crate::Result<Vec<u8>> {
        self.run(|driver| read(driver, number, pipe))
    }

    /// Everything ends, and nothing is left: neither here nor in the controller.
    pub fn finish(self) {
        let remains = self.run(|driver| driver.settle());
        assert_eq!(remains.kept_devices, 0);
        let usage = self.driver.usage();
        assert_eq!((usage.devices, usage.open_endpoints), (0, 0));
        let inner = self.device.inner();
        assert_eq!(inner.bus.enabled, inner.bus.disabled, "slots");
        assert!(inner.bus.slots.iter().all(|slot| slot.state == SlotState::Off));
        let mut entries = (1..=u64::from(inner.slots())).map(|n| inner.dcbaap + 8 * n);
        assert!(entries.all(|at| self.device.load64(&inner, at) == 0), "a context is left");
    }
}

/// The step from one case to the next, which is `step` where each takes long.
pub(super) fn every(step: usize) -> usize {
    if cfg!(miri) { step } else { 1 }
}

/// A root port.
pub(super) fn at_root(port: u8) -> Socket {
    Socket { hub: 0, port }
}

fn attach(driver: &Driver, port: u8) -> crate::Result<u32> {
    driver.set_port_feature(port, PortFeature::Reset as u16)?;
    let status = driver.port_status(port)?;
    let speed = ::usb::PortStatus::parse(&status).unwrap().speed().ok_or(ERR_PORT)?;
    driver.attach(at_root(port), speed)
}

pub(super) fn ask(driver: &Driver, number: u32, setup: Setup) -> crate::Result<Vec<u8>> {
    let mut answer = std::vec![0xee; setup.len.into()];
    let len = driver.control(number, setup, Data::ToHost(&mut answer))?;
    assert!(answer[len..].iter().all(|byte| *byte == 0xee), "more than the answer");
    answer.truncate(len);
    Ok(answer)
}

pub(super) fn open(driver: &Driver, number: u32, pipe: Pipe, max_packet: u16) -> crate::Result<()> {
    driver.make_endpoint(number, pipe)?;
    driver.set_max_packet(number, pipe, max_packet)?;
    driver.open(number, pipe)
}

pub(super) fn read(driver: &Driver, number: u32, pipe: Pipe) -> crate::Result<Vec<u8>> {
    let mut packet = std::vec![0xee; 1024];
    let len = driver.read(number, pipe, &mut packet)?;
    packet.truncate(len);
    Ok(packet)
}

pub(super) fn count_up(len: usize) -> Vec<u8> {
    (0..len).map(|n| n as u8).collect()
}

/// The size of endpoint 0 is found at every speed, with contexts of both sizes.
#[test]
fn devices_of_every_speed_get_an_address() {
    for context in [0, 1 << 2] {
        for (speed, size) in [(LOW, 8), (FULL, 8), (FULL, 16), (FULL, 32), (FULL, 64), (HIGH, 64)] {
            let machine = Machine::new(|inner| inner.cparams1 = inner.cparams1 & !4 | context);
            machine.device.plug(2, Gadget::new(speed, size));
            let number = machine.attach(2).unwrap();
            assert_eq!(machine.get(number, 200), Ok(count_up(200)));
            let info = machine.driver.endpoint(number, Pipe::CONTROL).unwrap();
            assert_eq!((info.max_packet, info.phase), (size.into(), Phase::Enabled));
            assert_eq!(machine.driver.find(number).map(|device| device.socket), Some(at_root(2)));
            machine.finish();
        }
    }
}

/// A controller like those of RP1, which has 64 slots, larger contexts and scratchpads, and is
/// given addresses that aren't the CPU's.
#[test]
fn a_controller_like_rp1s_serves_a_keyboard() {
    let machine = Machine::new(|inner| {
        (inner.version, inner.params1) = (0x0110, 3 << 24 | 4 << 8 | 64);
        (inner.params2, inner.cparams1) = (2 << 27, inner.cparams1 | 1 << 3 | 1 << 2);
        (inner.reads_table_early, inner.keeps_pending) = (true, true);
    });
    machine.device.plug(2, keyboard());
    assert_eq!(machine.run(|driver| session(driver, 2)), Ok(()));
    machine.finish();
}

/// The machine doesn't want a controller that works.  Its devices are lost at once, a process
/// that reads is woken with the reason, and memory is given back once the machine says so.
#[test]
fn a_controller_can_be_stopped_with_devices() {
    let machine = Machine::new(|inner| inner.stays_on = true);
    machine.device.plug(1, Gadget::new(FULL, 8));
    let number = machine.attach(1).unwrap();
    machine.open(number, keys(), 8).unwrap();
    let driver = Arc::clone(&machine.driver);
    let start = NOW_MS.get();
    let stop = move |now| {
        if now == start + 50 {
            driver.stop("not wanted");
            driver.stop("again");
        }
    };
    let result = machine.run_with(stop, |driver| read(driver, number, keys()));
    assert_eq!(result, Err("not wanted"));
    let inner = machine.device.inner();
    assert_eq!((inner.cut_off, inner.usbcmd & 1), (1, 0));
    drop(inner);
    assert_eq!(machine.driver.usage().devices, 1);
    machine.run(|driver| driver.confirm_cut_off());
    assert_eq!(machine.driver.usage().devices, 0);
}

/// What a device says of itself may be nonsense.  Then it isn't added, its port is off, and
/// a good one works there next.
#[test]
fn a_device_that_makes_no_sense_is_refused() {
    for (speed, size) in [(FULL, 0), (FULL, 9), (FULL, 255), (LOW, 64), (HIGH, 8), (HIGH, 9)] {
        let machine = Machine::new(|_| {});
        machine.device.plug(1, Gadget::new(speed, size));
        assert_eq!(machine.attach(1), Err(ERR_NO_ANSWER), "{speed} {size}");
        assert_eq!(machine.device.inner().portsc[0] & 2, 0, "its port is on");
        machine.device.unplug(1, true);
        machine.device.plug(1, Gadget::new(FULL, 8));
        assert!(machine.attach(1).is_ok());
        machine.finish();
    }
}

#[test]
fn a_device_that_answers_nothing_is_given_up() {
    let machine = Machine::new(|_| {});
    let mut gadget = Gadget::new(FULL, 8);
    gadget.is_silent = true;
    machine.device.plug(1, gadget);
    assert_eq!(machine.attach(1), Err(ERR_NO_ANSWER));
    assert_eq!(machine.attach(3), Err(ERR_PORT), "a port of another protocol");
    assert_eq!(machine.attach(0), Err(ERR_PORT));
    assert_eq!(machine.attach(200), Err(ERR_PORT));
    machine.finish();
}

/// Control transfers of all lengths, for longer than their ring.
#[test]
fn control_transfers_move_their_data() {
    let (machine, number) = Machine::with_keyboard();
    let rounds = if cfg!(miri) { 5 } else { 60 };
    for round in 0..rounds {
        for len in [0, 1, 8, 9, CONTROL_MAX - 1, CONTROL_MAX] {
            assert_eq!(machine.put(number, &count_up(len)), Ok(len), "{round}");
            if len > 0 {
                assert_eq!(machine.get(number, len as u16), Ok(count_up(len)), "{round}");
            }
        }
    }
    let received = machine.device.with_gadget(1, |gadget| gadget.received.clone());
    assert_eq!(received.len(), 6 * rounds);
    assert!(received.iter().all(|bytes| *bytes == count_up(bytes.len())));
    assert_eq!(machine.put(number, &count_up(CONTROL_MAX + 1)), Err(ERR_BADARG));
    let short = machine.run(|driver| ask(driver, number, Setup::device_descriptor(200)));
    assert_eq!(short.map(|answer| answer.len()), Ok(18));
    machine.finish();
}

/// A control transfer fails at each stage, in every way, and the next one works.
#[test]
fn control_transfers_recover() {
    let (machine, number) = Machine::with_keyboard();
    for stage in [Stage::Setup, Stage::Data, Stage::Status] {
        for code in (0..=255).step_by(every(51)).filter(|code| !matches!(code, 1 | 13 | 26..=28)) {
            machine.device.with_gadget(1, |gadget| gadget.fails = Some((stage, code)));
            let result = machine.get(number, 20);
            let want = match code {
                6 => ERR_STALLED,
                3 | 4 | 36 => ERR_NO_ANSWER,
                7 | 8 | 35 => ERR_BANDWIDTH,
                9 => ERR_SLOTS,
                _ => ERR_TRANSFER,
            };
            assert_eq!(result, Err(want), "{stage:?} {code}");
            machine.device.with_gadget(1, |gadget| gadget.fails = None);
            assert_eq!(machine.get(number, 20), Ok(count_up(20)), "after {stage:?} {code}");
        }
    }
    for left in [21, 0xff_ffff] {
        machine.device.with_gadget(1, |gadget| gadget.claims_left = Some(left));
        assert_eq!(machine.get(number, 20), Err(ERR_NONSENSE));
        machine.device.with_gadget(1, |gadget| gadget.claims_left = None);
        assert_eq!(machine.get(number, 20), Ok(count_up(20)));
    }
    machine.finish();
}

/// A device that doesn't answer holds a request for as long as it is allowed, and no other
/// device.
#[test]
fn a_silent_device_times_out_and_can_come_back() {
    let (machine, number) = Machine::with_keyboard();
    machine.device.plug(2, Gadget::new(HIGH, 64));
    let other = machine.attach(2).unwrap();
    machine.driver.set_limit(number, Pipe::CONTROL, 250).unwrap();
    assert_eq!(machine.driver.set_limit(number, Pipe::CONTROL, 0), Err(ERR_BADARG));
    assert_eq!(machine.driver.set_limit(number, Pipe::CONTROL, 5001), Err(ERR_BADARG));
    for _ in 0..3 {
        machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
        let start = NOW_MS.get();
        assert_eq!(machine.get(number, 8), Err(ERR_NO_ANSWER));
        assert_eq!(NOW_MS.get() - start, 250);
        assert_eq!(machine.put(number, &[1; 100]), Err(ERR_NO_ANSWER));
        assert_eq!(machine.get(other, 8), Ok(count_up(8)));
        machine.device.with_gadget(1, |gadget| gadget.is_silent = false);
        assert_eq!(machine.get(number, 8), Ok(count_up(8)));
    }
    machine.finish();
}

/// While one process waits for a device that doesn't answer, another uses its neighbour.
#[test]
fn a_silent_device_holds_up_no_other() {
    let (machine, number) = Machine::with_keyboard();
    machine.device.plug(2, Gadget::new(HIGH, 64));
    let other = machine.attach(2).unwrap();
    machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
    let b = kproc("b", |_| {}, 0);
    let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
    let done = Rc::new(Cell::new(false));
    let its_done = Rc::clone(&done);
    let start = NOW_MS.get();
    let more = move |now: u64| {
        if now == start + 50 {
            let answer =
                as_other(b, || during(&device, &driver, |_| {}, || ask(&driver, other, get(9))));
            its_done.set(answer == Ok(count_up(9)));
        }
    };
    let result = machine.run_with(more, |driver| ask(driver, number, get(8)));
    assert_eq!(result, Err(ERR_NO_ANSWER));
    assert!(done.get());
    machine.finish();
}

/// Run `op` as the process `pid` while [`A`] sleeps.
pub(super) fn as_other<T>(pid: Pid, op: impl FnOnce() -> T) -> T {
    WHO.set(pid);
    set_running(pid);
    let result = op();
    WHO.set(A);
    result
}

/// Reports are kept while nobody reads, come in their order, and are not lost when the
/// endpoint is closed and opened.
#[test]
fn reports_are_read_in_their_order() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, keys(), 8).unwrap();
    let mut next = 0..;
    for round in 0..40 {
        let reports: Vec<Vec<u8>> =
            next.by_ref().take(1 + round % 13).map(|n: usize| std::vec![n as u8; n % 9]).collect();
        reports.iter().for_each(|report| machine.device.report(1, report));
        for report in reports {
            assert_eq!(machine.read(number, keys()), Ok(report), "{round}");
        }
        if round % 5 == 4 {
            machine.run(|driver| driver.close(number, keys()));
            assert_eq!(machine.driver.usage().open_endpoints, 0);
            let info = machine.driver.endpoint(number, keys()).unwrap();
            assert_eq!(info.phase, Phase::Enabled, "a stop was taken for an error");
            machine.run(|driver| driver.open(number, keys())).unwrap();
        }
    }
    assert_eq!(machine.device.with_gadget(1, |gadget| gadget.lost), 0, "the toggles differ");
    machine.finish();
}

/// A read that waits is woken by the report, and by nothing before.
#[test]
fn a_report_wakes_its_reader() {
    for speed in [LOW, FULL, HIGH] {
        let machine = Machine::new(|_| {});
        machine.device.plug(1, Gadget::new(speed, if speed == HIGH { 64 } else { 8 }));
        let number = machine.attach(1).unwrap();
        let size = if speed == HIGH { 1024 } else { 8 };
        machine.open(number, keys(), size).unwrap();
        let (device, start) = (Arc::clone(&machine.device), NOW_MS.get());
        let more = move |now: u64| {
            if now == start + 700 {
                device.report(1, b"hello");
            }
        };
        let packet = machine.run_with(more, |driver| read(driver, number, keys()));
        assert_eq!(packet, Ok(b"hello".to_vec()));
        assert_eq!(NOW_MS.get(), start + 700);
        machine.finish();
    }
}

#[test]
fn a_program_sends_packets() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, lights(), 8).unwrap();
    let count = if cfg!(miri) { 70 } else { 200 };
    for n in 0..count {
        let packet = std::vec![n as u8; n % 9];
        machine.run(|driver| driver.write(number, lights(), &packet)).unwrap();
    }
    let long = machine.run(|driver| driver.write(number, lights(), &[0; 9]));
    assert_eq!(long, Err(ERR_PACKET));
    let (received, lost) =
        machine.device.with_gadget(1, |gadget| (gadget.received.clone(), gadget.lost));
    assert!((0..count).map(|n| std::vec![n as u8; n % 9]).eq(received));
    assert_eq!(lost, 0);
    assert_eq!(machine.read(number, lights()), Err(ERR_BADARG));
    machine.finish();
}

/// A write that a note ended leaves its packet to be sent, and the next waits for that.
#[test]
fn an_interrupted_write_is_sent_whole() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, lights(), 8).unwrap();
    machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
    at_switch(0, || kill_for_test(A));
    let result = machine.run(|driver| driver.write(number, lights(), b"first"));
    assert_eq!(result, Err(ERR_INTERRUPTED));
    again();
    let device = Arc::clone(&machine.device);
    at_switch(0, move || device.with_gadget(1, |gadget| gadget.is_silent = false));
    machine.run(|driver| driver.write(number, lights(), b"next")).unwrap();
    let received = machine.device.with_gadget(1, |gadget| gadget.received.clone());
    assert_eq!(received, [&b"first"[..], b"next"]);
    machine.finish();
}

pub(super) fn at_switch(after: usize, look: impl FnOnce() + 'static) {
    AT_SWITCH.set(Some((after, Box::new(look))));
}

/// Let [`A`] live again after it was killed.
pub(super) fn again() {
    crate::proc::revive_for_test(A);
}

/// The reports before a halt can be read.  Then the read fails until the halt is cleared,
/// with the endpoint open or closed, and nothing is lost after it.
#[test]
fn an_endpoint_recovers_from_a_halt() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, keys(), 8).unwrap();
    for code in (0..=255).step_by(every(51)).filter(|code| !matches!(code, 1 | 13 | 26..=28)) {
        for is_closed in [false, true] {
            machine.device.report(1, b"one");
            machine.device.report(1, b"two");
            let report = if code == 6 { Report::Stall } else { Report::Event(code, 8) };
            machine.device.with_gadget(1, |gadget| gadget.reports.push_back(report));
            assert_eq!(machine.read(number, keys()), Ok(b"one".to_vec()));
            if is_closed {
                machine.run(|driver| driver.close(number, keys()));
                machine.run(|driver| driver.open(number, keys())).unwrap();
            } else {
                assert_eq!(machine.read(number, keys()), Ok(b"two".to_vec()));
                let error = machine.read(number, keys()).unwrap_err();
                assert_eq!(error == ERR_STALLED, code == 6);
                assert_eq!(machine.read(number, keys()), Err(error));
                let phase = machine.driver.endpoint(number, keys()).unwrap().phase;
                assert_eq!(phase, Phase::Halted);
                machine.run(|driver| driver.clear_halt(number, keys())).unwrap();
            }
            machine.device.report(1, b"three");
            assert_eq!(machine.read(number, keys()), Ok(b"three".to_vec()), "{code}");
        }
    }
    assert_eq!(machine.device.with_gadget(1, |gadget| gadget.lost), 0, "the toggles differ");
    machine.finish();
}

/// The controller says that it moved less than nothing.
#[test]
fn a_length_that_cannot_be_is_an_error() {
    for (code, left) in [(1, 9), (13, 9), (13, 0xff_ffff), (1, 0xff_ffff)] {
        let (machine, number) = Machine::with_keyboard();
        machine.open(number, keys(), 8).unwrap();
        machine.device.with_gadget(1, |gadget| {
            gadget.reports.push_back(Report::Event(code, left));
        });
        assert_eq!(machine.read(number, keys()), Err(ERR_NONSENSE));
        machine.finish();
    }
}

/// A read killed at any point has taken nothing, and the report is there for the next.
#[test]
fn a_killed_read_takes_nothing() {
    for after in 0.. {
        let (machine, number) = Machine::with_keyboard();
        machine.open(number, keys(), 8).unwrap();
        let mut packet = [0; 8];
        let mut op = || machine.driver.read(number, keys(), &mut packet);
        let (result, was_cut) = preempt_after(after, || kill_for_test(A), &mut op);
        assert_eq!(result, Err(ERR_INTERRUPTED));
        machine.device.report(1, b"kept");
        take_messages(&machine.device, &machine.driver);
        run_a();
        assert_eq!(op(), Err(ERR_INTERRUPTED), "a killed process reads on");
        again();
        assert_eq!(machine.read(number, keys()), Ok(b"kept".to_vec()));
        machine.finish();
        if !was_cut {
            assert!(after > 3);
            break;
        }
    }
}

#[test]
fn a_read_with_a_limit_ends_in_time() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, keys(), 8).unwrap();
    for ms in [10, 100, 250] {
        machine.driver.set_limit(number, keys(), ms).unwrap();
        let start = NOW_MS.get();
        assert_eq!(machine.read(number, keys()), Err(ERR_TIMED_OUT));
        assert_eq!(NOW_MS.get() - start, ms.into());
        machine.device.report(1, b"late");
        assert_eq!(machine.read(number, keys()), Ok(b"late".to_vec()));
    }
    at_switch(1, || kill_for_test(A));
    let start = NOW_MS.get();
    assert_eq!(machine.read(number, keys()), Err(ERR_INTERRUPTED));
    assert!(NOW_MS.get() - start <= 200);
    again();
    machine.finish();
}

/// What a program may not do with an endpoint, and in what order.
#[test]
fn endpoints_are_used_in_their_order() {
    let (machine, number) = Machine::with_keyboard();
    let driver = &machine.driver;
    assert_eq!(machine.run(|driver| driver.open(number, keys())), Err(crate::dev::ERR_NOENT));
    machine.run(|driver| driver.make_endpoint(number, keys())).unwrap();
    for size in [0, 65, 1024, u16::MAX] {
        assert_eq!(driver.set_max_packet(number, keys(), size), Err(ERR_BADARG));
    }
    driver.set_interval(number, keys(), 0).unwrap();
    machine.run(|driver| driver.open(number, keys())).unwrap();
    let is_in_use = |result| assert_eq!(result, Err(ERR_INUSE));
    is_in_use(machine.run(|driver| driver.open(number, keys())));
    is_in_use(machine.run(|driver| driver.make_endpoint(number, keys())));
    is_in_use(driver.set_max_packet(number, keys(), 8));
    is_in_use(driver.set_interval(number, keys(), 8));
    let configure = Setup::set_configuration(1);
    let none = || Data::ToDevice(&[]);
    is_in_use(machine.run(|driver| driver.control(number, configure, none()).map(|_| ())));
    let halt = Setup::clear_halt(0x81);
    let refused = [halt, Setup { request_type: 0, request: 5, ..put(0) }];
    for setup in refused {
        let result = machine.run(|driver| driver.control(number, setup, none()));
        assert_eq!(result, Err(ERR_BADREQUEST));
    }
    machine.run(|driver| driver.close(number, keys()));
    is_in_use(driver.set_max_packet(number, keys(), 8));
    machine.run(|driver| driver.control(number, configure, none())).unwrap();
    driver.set_max_packet(number, keys(), 16).unwrap();
    machine.run(|driver| driver.open(number, keys())).unwrap();
    machine.device.report(1, &[7; 16]);
    assert_eq!(machine.read(number, keys()), Ok(std::vec![7; 16]));
    machine.run(|driver| driver.close(number, keys()));
    machine.run(|driver| driver.make_endpoint(number, keys())).unwrap();
    assert_eq!(driver.endpoint(number, keys()).unwrap().phase, Phase::Config);
    machine.run(|driver| driver.open(number, Pipe::CONTROL)).unwrap();
    is_in_use(machine.run(|driver| driver.open(number, Pipe::CONTROL)));
    machine.run(|driver| driver.close(number, Pipe::CONTROL));
    machine.finish();
}

/// With no room left an open fails, and one after a close works.
#[test]
fn open_endpoints_are_bounded() {
    let (machine, number) = Machine::with_keyboard();
    let pipe = |n: usize| Pipe::new((n / 2 + 1) as u8, n.is_multiple_of(2)).unwrap();
    for n in 0..PIPES {
        machine.open(number, pipe(n), 64).unwrap();
    }
    assert_eq!(machine.open(number, pipe(PIPES), 64), Err(ERR_PIPES));
    assert!(!machine.driver.endpoint(number, pipe(PIPES)).unwrap().is_open);
    assert_eq!(machine.driver.usage().open_endpoints, PIPES);
    machine.run(|driver| driver.close(number, pipe(3)));
    machine.run(|driver| driver.open(number, pipe(PIPES))).unwrap();
    machine.finish();
}

/// With no slot left nothing is added, and one that is given back is used again.
#[test]
fn slots_are_bounded() {
    let machine = Machine::new(|inner| inner.params1 = inner.params1 & !0xff | 1);
    machine.device.plug(1, Gadget::new(FULL, 8));
    machine.device.plug(2, Gadget::new(FULL, 8));
    let number = machine.attach(1).unwrap();
    assert_eq!(machine.attach(2), Err(ERR_SLOTS));
    assert_eq!(machine.driver.usage().devices, 1);
    machine.run(|driver| driver.detach(number)).unwrap();
    assert!(machine.attach(2).is_ok());
    machine.finish();
}

/// A second process attaches a device wherever the first is after it had a slot disabled, but
/// for where it would wait for the turn or for the place in memory.  It gets the slot that was free just before.
#[test]
fn a_slot_is_forgotten_before_the_turn_goes_on() {
    /// The commands that let a device go which has no endpoint open.
    const COMMANDS: usize = 2;
    let mut count = 0;
    for after in 0..12 {
        let (machine, number) = Machine::with_keyboard();
        machine.device.plug(2, Gadget::new(FULL, 8));
        let b = kproc("b", |_| {}, 0);
        let result = Rc::new(Cell::new(None));
        let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
        let its_result = Rc::clone(&result);
        let other = move || {
            let waits_for_place = driver.usage().devices == 0;
            if !driver.turn.is_held() && !waits_for_place {
                let attach = || during(&device, &driver, |_| {}, || attach(&driver, 2));
                its_result.set(Some(as_other(b, attach)));
                set_running(A);
            }
        };
        AFTER_SWITCH.set(Some((COMMANDS, after, Box::new(other))));
        machine.run(|driver| driver.detach(number)).unwrap();
        AFTER_SWITCH.set(None);
        if let Some(result) = result.take() {
            assert!(result.is_ok(), "{after}: {result:?}");
            count += 1;
        }
        machine.finish();
    }
    assert!(count > 0, "the second process never ran");
}

/// Only one device at a time answers without an address.  The model checks it.
#[test]
fn a_reset_turns_off_who_has_no_address() {
    let machine = Machine::new(|_| {});
    machine.device.plug(1, Gadget::new(FULL, 8));
    machine.device.plug(2, Gadget::new(LOW, 8));
    let reset = |port| machine.run(|driver| driver.set_port_feature(port, 4));
    reset(1).unwrap();
    reset(2).unwrap();
    assert_eq!(machine.run(|driver| driver.attach(at_root(1), Speed::Full)), Err(ERR_PORT));
    assert_eq!(machine.run(|driver| driver.attach(at_root(2), Speed::Full)), Err(ERR_PORT));
    reset(2).unwrap();
    let low = machine.run(|driver| driver.attach(at_root(2), Speed::Low)).unwrap();
    assert_eq!(machine.run(|driver| driver.attach(at_root(2), Speed::Low)), Err(ERR_INUSE));
    machine.attach(1).unwrap();
    assert_eq!(machine.get(low, 9), Ok(count_up(9)));
    assert_eq!(reset(3), Err(ERR_PORT));
    machine.finish();
}

#[test]
fn a_reset_that_does_not_end_is_given_up() {
    let machine = Machine::new(|inner| inner.bus.never_resets = true);
    machine.device.plug(1, Gadget::new(FULL, 8));
    assert_eq!(machine.attach(1), Err(crate::usb::xhci::hub::ERR_RESET));
    assert_eq!(NOW_MS.get(), crate::usb::xhci::hub::RESET_MS);
    machine.finish();
}

fn changes(driver: &Driver) -> crate::Result<u8> {
    let mut map = [0; 1];
    driver.read_changes(&mut map).map(|_| map[0])
}

/// A port that changes wakes the reader, and is told of until a program clears it, however
/// often it changes meanwhile.  Who opens the endpoint is told of every device.
#[test]
fn the_reader_of_the_hub_is_told_of_every_change() {
    let machine = Machine::new(|_| {});
    let changed = keys();
    machine.run(|driver| driver.open_hub(changed)).unwrap();
    assert_eq!(machine.driver.open_hub(changed), Err(ERR_INUSE));
    let clear = |port| {
        for feature in 16..=20 {
            machine.run(|driver| driver.clear_port_feature(port, feature)).unwrap();
        }
    };
    [1, 2].into_iter().for_each(clear);
    for round in 0..4 {
        let device = Arc::clone(&machine.device);
        let (start, port) = (NOW_MS.get(), 1 + round % 2);
        let more = move |now: u64| {
            if now == start + 500 {
                if round < 2 {
                    device.plug(port, Gadget::new(FULL, 8));
                } else {
                    device.unplug(port, true);
                }
            }
        };
        assert_eq!(machine.run_with(more, changes), Ok(1 << port));
        assert_eq!(NOW_MS.get(), start + 500);
        assert_eq!(machine.run(changes), Ok(1 << port), "a change was forgotten");
        clear(port as u8);
    }
    machine.device.plug(2, Gadget::new(FULL, 8));
    machine.run(changes).unwrap();
    clear(2);
    machine.driver.close_hub(changed);
    machine.run(|driver| driver.open_hub(changed)).unwrap();
    assert_eq!(machine.run(changes), Ok(1 << 2));
    clear(2);
    at_switch(0, || kill_for_test(A));
    assert_eq!(machine.run(changes), Err(ERR_INTERRUPTED));
    again();
    machine.driver.close_hub(changed);
    machine.finish();
}

/// All that a program does with a keyboard, up to the first error.
fn session(driver: &Driver, port: u8) -> crate::Result<()> {
    let number = attach(driver, port)?;
    let result = use_device(driver, number);
    [keys(), lights(), Pipe::CONTROL].into_iter().for_each(|pipe| {
        if driver.endpoint(number, pipe).is_some_and(|endpoint| endpoint.is_open) {
            driver.close(number, pipe);
        }
    });
    result
}

pub(super) fn use_device(driver: &Driver, number: u32) -> crate::Result<()> {
    use_device_but_detach(driver, number)?;
    driver.detach(number)
}

pub(super) fn use_device_but_detach(driver: &Driver, number: u32) -> crate::Result<()> {
    driver.open(number, Pipe::CONTROL)?;
    ask(driver, number, Setup::device_descriptor(18))?;
    driver.control(number, Setup::set_configuration(1), Data::ToDevice(&[]))?;
    open(driver, number, keys(), 8)?;
    assert_eq!(read(driver, number, keys())?, b"key");
    open(driver, number, lights(), 8)?;
    driver.write(number, lights(), b"on")?;
    if read(driver, number, keys()) == Err(ERR_STALLED) {
        driver.clear_halt(number, keys())?;
    }
    driver.close(number, keys());
    driver.make_endpoint(number, keys())?;
    driver.open(number, keys())?;
    driver.close(number, keys());
    driver.control(number, put(3), Data::ToDevice(b"end")).map(|_| ())
}

pub(super) fn keyboard() -> Gadget {
    let mut gadget = Gadget::new(FULL, 16);
    gadget.reports.extend([Report::Packet(b"key".to_vec()), Report::Stall]);
    gadget
}

#[test]
fn a_session_works() {
    let machine = Machine::new(|_| {});
    machine.device.plug(1, keyboard());
    assert_eq!(machine.run(|driver| session(driver, 1)), Ok(()));
    let kinds = machine.device.inner().bus.log.clone();
    assert!((9..=16).all(|kind| kinds.contains(&kind)), "{kinds:?}");
    machine.finish();
}

/// The device is unplugged at each access to the registers in turn.  Whatever was going on
/// ends with an error at once, and nothing is left of the device.
#[test]
fn a_device_may_go_at_any_time() {
    for tells in [true, false] {
        for at in (1..).step_by(every(97)) {
            let machine = Machine::new(|_| {});
            machine.device.plug(1, keyboard());
            let at = machine.device.inner().accesses + at;
            machine.device.inner().bus.unplugs_at = Some((at, 1, 0, tells));
            let result = machine.run(|driver| session(driver, 1));
            assert!(NOW_MS.get() < 100, "{result:?} took {} ms", NOW_MS.get());
            let is_over = machine.device.inner().bus.unplugs_at.is_some();
            assert_eq!(is_over, result.is_ok() && is_over, "{at} {result:?}");
            machine.device.inner().bus.unplugs_at = None;
            machine.device.plug(1, keyboard());
            assert_eq!(machine.run(|driver| session(driver, 1)), Ok(()), "{at}");
            machine.finish();
            if is_over {
                assert!(at > 100);
                break;
            }
        }
    }
}

/// Another process unplugs the device by a message while a read waits.
#[test]
fn a_detached_device_ends_the_read() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, keys(), 8).unwrap();
    let b = kproc("b", |_| {}, 0);
    let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
    let more = move |now: u64| {
        if now == 200 {
            let detach = || during(&device, &driver, |_| {}, || driver.detach(number));
            assert_eq!(as_other(b, detach), Ok(()));
            assert_eq!(driver.usage().devices, 0);
        }
    };
    let result = machine.run_with(more, |driver| read(driver, number, keys()));
    assert_eq!((result, NOW_MS.get()), (Err(ERR_DETACHED), 200));
    assert_eq!(machine.get(number, 1), Err(ERR_DETACHED));
    machine.run(|driver| driver.close(number, keys()));
    machine.finish();
}

/// The process is killed each time it sleeps.  What it began is finished or given back.
#[test]
fn a_process_may_die_at_any_time() {
    for at in (0..).step_by(every(9)) {
        let machine = Machine::new(|_| {});
        machine.device.plug(1, keyboard());
        at_switch(at, || kill_for_test(A));
        let result = machine.run(|driver| session(driver, 1));
        let is_over = AT_SWITCH.take().is_some();
        again();
        if is_over {
            assert_eq!(result, Ok(()));
            assert!(at > 10, "{at}");
            break;
        }
        machine.finish();
    }
}

/// Each command fails, in many ways, whether or not it did what it is for.  What the
/// controller may still use is kept, and the model fails if it is not.
#[test]
fn a_command_may_fail() {
    for kind in (9..=16).step_by(every(3)) {
        for code in [19, 0, 4, 5, 6, 8, 11, 12, 17, 33, 255].into_iter().step_by(every(11)) {
            for is_done in [false, true] {
                let says_it_was_off = (kind, code) == (10, 11);
                let times =
                    if says_it_was_off && !is_done { 0 } else { 3_usize.div_ceil(every(3)) };
                for nth in 0..times {
                    let machine = Machine::new(|_| {});
                    machine.device.plug(1, keyboard());
                    let refusals = core::iter::repeat_n((kind, 1, true), nth);
                    let refusals = refusals.chain([(kind, code, is_done)]).collect();
                    machine.device.inner().bus.refusals = refusals;
                    let _ = machine.run(|driver| session(driver, 1));
                    machine.device.inner().bus.refusals.clear();
                    machine.device.plug(1, keyboard());
                    let result = machine.run(|driver| session(driver, 1));
                    assert_ne!(result, Err(ERR_KEPT), "{kind} {code} {is_done}");
                    let remains = machine.run(|driver| driver.settle());
                    let inner = machine.device.inner();
                    let lost = inner.bus.enabled - inner.bus.disabled;
                    let is_enable = kind == 9 && is_done;
                    assert!(remains.kept_devices == 0 && lost <= usize::from(is_enable));
                }
            }
        }
    }
}

/// The controller never lets a device go.  Its memory is kept, the port says why nothing is
/// added there, and all works again when it does.
#[test]
fn a_device_that_is_not_let_go_keeps_its_memory() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, keys(), 8).unwrap();
    let refuse = |times| {
        machine.device.inner().bus.refusals = std::vec![(10, 19, false); times];
    };
    refuse(100);
    machine.device.unplug(1, false);
    machine.device.plug(1, Gadget::new(FULL, 8));
    assert_eq!(machine.attach(1), Err(ERR_KEPT));
    let usage = machine.driver.usage();
    assert_eq!((usage.devices, usage.open_endpoints), (1, 1));
    assert_eq!(machine.run(|driver| driver.settle()).kept_devices, 1);
    refuse(0);
    assert!(machine.attach(1).is_ok());
    machine.finish();
}

/// The controller gives a slot that it can't have.
#[test]
fn a_slot_that_cannot_be_is_refused() {
    for slot in [0, 1, 9, 255] {
        let (machine, number) = Machine::with_keyboard();
        machine.device.plug(2, Gadget::new(FULL, 8));
        machine.device.inner().bus.claims_slot = Some(slot);
        assert!([ERR_NONSENSE, ERR_SLOT].map(Err).contains(&machine.attach(2)), "{slot}");
        assert_eq!(machine.get(number, 5), Ok(count_up(5)));
        assert_eq!(machine.run(|driver| driver.settle()).kept_devices, 0);
    }
}

/// Each command of a session hangs in turn, and is aborted.
#[test]
fn a_command_may_hang() {
    for nth in (2..).step_by(every(9)) {
        let machine = Machine::new(|_| {});
        machine.device.plug(1, keyboard());
        let at = machine.device.inner().commands + nth;
        machine.device.inner().hangs_on = Some(at);
        let result = machine.run(|driver| session(driver, 1));
        let is_over = machine.device.inner().aborts == 0;
        machine.device.inner().hangs_on = None;
        assert!(NOW_MS.get() <= 2 * (LIMITS.address_ms + LIMITS.abort_ms), "{} ms", NOW_MS.get());
        assert!(nth != 2 || NOW_MS.get() >= LIMITS.address_ms, "an address has its own limit");
        assert_eq!(machine.driver.failure(), None);
        machine.device.plug(1, keyboard());
        assert_eq!(machine.run(|driver| session(driver, 1)), Ok(()), "{nth}: {result:?}");
        assert_eq!(machine.run(|driver| driver.settle()).kept_devices, 0);
        if is_over {
            assert!(nth > 15, "{nth}");
            break;
        }
    }
}

/// The controller dies at each access in turn.  Nothing waits for it once somebody has looked
/// at it, and everything is given back once it is cut off, and nothing before.
#[test]
fn a_controller_may_die_with_devices() {
    for stays_on in [false, true] {
        for (death, _) in DEATHS {
            for at in (1..).step_by(3 * every(199)) {
                let machine = Machine::new(|inner| inner.stays_on = stays_on);
                machine.device.plug(1, keyboard());
                let at = machine.device.inner().accesses + at;
                machine.device.inner().dies_at = Some((at, death));
                let driver = Arc::clone(&machine.driver);
                let look = move |_| driver.look_late();
                let _ = machine.run_with(look, |driver| session(driver, 1));
                let is_over = !machine.device.inner().is_dead();
                assert!(NOW_MS.get() < 1_000, "{death:?} at {at}: {} ms", NOW_MS.get());
                let kept = machine.run(|driver| driver.settle()).kept_devices;
                if is_over {
                    assert!(at > 100);
                    break;
                }
                if !stays_on && machine.driver.failure().is_some() {
                    assert_eq!(kept, 0, "{death:?} at {at}");
                    assert_eq!(machine.driver.usage().open_endpoints, 0);
                } else if machine.driver.failure().is_some() {
                    let has_memory = |slot: &&Slot| slot.state >= SlotState::Default;
                    let held = machine.device.inner().bus.slots.iter().filter(has_memory).count();
                    assert!(kept >= held, "{death:?} at {at}: memory in use was given back");
                    machine.run(|driver| driver.confirm_cut_off());
                    let usage = machine.driver.usage();
                    assert_eq!((usage.devices, usage.open_endpoints), (0, 0), "{death:?} at {at}");
                }
            }
        }
    }
}

pub(super) struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random(0x9e37_79b9_7f4a_7c15_u64.wrapping_mul(seed))
    }

    pub fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    pub fn below(&mut self, n: u64) -> u64 {
        self.next() % n
    }

    /// Any code, often one that means something.
    fn code(&mut self) -> u8 {
        if self.below(2) == 0 { self.below(40) as u8 } else { self.next() as u8 }
    }
}

/// Devices that send whatever they like, and a controller that tells of transfers that nobody
/// asked for.
#[test]
fn a_device_may_send_anything() {
    let rounds = if cfg!(miri) { 2 } else { 400 };
    for seed in 1..=rounds {
        let mut random = Random::new(seed);
        let machine = Machine::new(|_| {});
        for _ in 0..4 {
            let mut gadget = keyboard();
            gadget.speed = 1 + random.below(3) as u32;
            if random.below(3) == 0 {
                gadget.descriptor = core::array::from_fn(|_| random.next() as u8);
            } else {
                gadget.descriptor[7] = if gadget.speed == HIGH { 64 } else { 8 };
            }
            for _ in 0..random.below(8) {
                gadget.reports.push_front(match random.below(4) {
                    0 => Report::Stall,
                    1 => Report::Event(random.code(), random.next() as u32),
                    _ => Report::Packet(count_up(random.below(9) as usize)),
                });
            }
            let stage = [Stage::Setup, Stage::Data, Stage::Status][random.below(3) as usize];
            let code = random.code();
            if random.below(4) == 0 && !matches!(code, 1 | 13 | 26..=28) {
                gadget.fails = Some((stage, code));
            }
            if random.below(4) == 0 {
                gadget.claims_left = Some(random.next() as u32 & 0xff_ffff);
            }
            machine.device.plug(1, gadget);
            for _ in 0..random.below(30) {
                let kind = if random.below(4) == 0 { random.next() as u32 & 0x3f } else { 32 };
                let control = random.next() as u32 & 0xff1f_0000 | kind << 10;
                let kind_is_whole = matches!(kind, 33 | 37);
                if !kind_is_whole {
                    machine.device.inject([
                        random.next() as u32 | 1,
                        random.next() as u32,
                        random.next() as u32,
                        control,
                    ]);
                }
            }
            take_messages(&machine.device, &machine.driver);
            let _ = machine.run(|driver| session_of_any(driver, 1));
            machine.device.unplug(1, random.below(2) == 0);
        }
        assert_eq!(machine.driver.failure(), None);
        assert_eq!(machine.run(|driver| driver.settle()).kept_devices, 0, "{seed}");
    }
}

/// A session with a device that may send anything, so that no read may wait for ever.
fn session_of_any(driver: &Driver, port: u8) -> crate::Result<()> {
    let number = attach(driver, port)?;
    let _ = ask(driver, number, get(64));
    let _ = driver.control(number, Setup::set_configuration(1), Data::ToDevice(&[]));
    if open(driver, number, keys(), 8).is_ok() {
        driver.set_limit(number, keys(), 20)?;
        for _ in 0..10 {
            if read(driver, number, keys()).is_err() {
                let _ = driver.clear_halt(number, keys());
            }
        }
        driver.close(number, keys());
    }
    driver.detach(number)
}

/// A write waits while the endpoint halts, and another process ends the halt before it can
/// look.  Nobody knows whether the packet was sent, so it fails.
#[test]
fn a_write_does_not_wait_for_what_was_taken_away() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, lights(), 8).unwrap();
    machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
    let b = kproc("b", |_| {}, 0);
    let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
    let start = NOW_MS.get();
    let more = move |now: u64| {
        if now == start + 50 {
            device.with_gadget(1, |gadget| {
                (gadget.is_silent, gadget.halted) = (false, std::vec![2]);
            });
            take_messages(&device, &driver);
            let clear = || during(&device, &driver, |_| {}, || driver.clear_halt(number, lights()));
            assert_eq!(as_other(b, clear), Ok(()));
        }
    };
    let result = machine.run_with(more, |driver| driver.write(number, lights(), b"on"));
    assert_eq!(result, Err(ERR_NO_ANSWER));
    machine.run(|driver| driver.write(number, lights(), b"on")).unwrap();
    machine.finish();
}

/// Another process unplugs the device by a message while a request waits, whose process then
/// lets the device go, as the other one couldn't.
#[test]
fn a_detached_device_ends_the_request() {
    let (machine, number) = Machine::with_keyboard();
    machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
    let b = kproc("b", |_| {}, 0);
    let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
    let more = move |now: u64| {
        if now == 200 {
            let detach = || during(&device, &driver, |_| {}, || driver.detach(number));
            assert_eq!(as_other(b, detach), Ok(()));
            assert_eq!(driver.usage().devices, 1);
        }
    };
    let result = machine.run_with(more, |driver| ask(driver, number, get(8)));
    assert_eq!((result, NOW_MS.get()), (Err(ERR_DETACHED), 200));
    assert_eq!(machine.driver.usage().devices, 0, "nobody let it go");
    machine.finish();
}

/// An endpoint that the controller has no bandwidth for is as it was, and works when there is
/// some.
#[test]
fn a_refused_endpoint_leaves_nothing_behind() {
    let (machine, number) = Machine::with_keyboard();
    machine.device.inner().bus.refusals = std::vec![(12, 8, false)];
    assert_eq!(machine.open(number, keys(), 8), Err(ERR_BANDWIDTH));
    assert_eq!(machine.driver.usage().open_endpoints, 0);
    let info = machine.driver.endpoint(number, keys()).unwrap();
    assert_eq!((info.phase, info.is_open), (Phase::Config, false));
    machine.run(|driver| driver.open(number, keys())).unwrap();
    machine.device.report(1, b"key");
    assert_eq!(machine.read(number, keys()), Ok(b"key".to_vec()));
    machine.finish();
}

/// The device refuses to end a halt, or doesn't answer.  The endpoint stays halted, and the
/// device stays: the next try works, and so do a close and an open.
#[test]
fn a_halt_that_does_not_end_can_be_tried_again() {
    for is_silent in [false, true] {
        for is_closed in [false, true] {
            let (machine, number) = Machine::with_keyboard();
            machine.driver.set_limit(number, Pipe::CONTROL, 100).unwrap();
            machine.open(number, keys(), 8).unwrap();
            machine.device.report(1, b"one");
            machine.device.with_gadget(1, |gadget| gadget.reports.push_back(Report::Stall));
            assert_eq!(machine.read(number, keys()), Ok(b"one".to_vec()));
            assert_eq!(machine.read(number, keys()), Err(ERR_STALLED));
            let set = |is_bad: bool| {
                machine.device.with_gadget(1, |gadget| {
                    (gadget.stays_halted, gadget.is_silent) = (is_bad, is_bad && is_silent);
                });
            };
            set(true);
            let error = if is_silent { ERR_NO_ANSWER } else { ERR_STALLED };
            for _ in 0..3 {
                let clear = machine.run(|driver| driver.clear_halt(number, keys()));
                assert_eq!(clear, Err(error));
                let info = machine.driver.endpoint(number, keys()).unwrap();
                assert_eq!((info.phase, info.is_open), (Phase::Halted, true));
                assert_eq!(machine.read(number, keys()), Err(ERR_STALLED));
            }
            if is_closed {
                machine.run(|driver| driver.close(number, keys()));
                assert_eq!(machine.driver.usage().open_endpoints, 0);
                assert_eq!(machine.run(|driver| driver.open(number, keys())), Err(error));
                assert_eq!(machine.driver.usage().open_endpoints, 0);
            }
            set(false);
            if is_closed {
                machine.run(|driver| driver.open(number, keys())).unwrap();
            } else {
                machine.run(|driver| driver.clear_halt(number, keys())).unwrap();
            }
            machine.device.report(1, b"two");
            assert_eq!(machine.read(number, keys()), Ok(b"two".to_vec()));
            assert_eq!(machine.device.with_gadget(1, |gadget| gadget.lost), 0);
            machine.finish();
        }
    }
}

/// Clear all changes of `port`.
fn clear_changes(machine: &Machine, port: u8) {
    for feature in 16..=20 {
        machine.run(|driver| driver.clear_port_feature(port, feature)).unwrap();
    }
}

/// Each command that may have the driver give a device up fails.  Whenever the device is gone,
/// the reader of the hub is woken and told that the port is off, and can add it again.
#[test]
fn the_reader_of_the_hub_is_told_of_a_device_given_up() {
    let mut given_up = 0;
    for kind in [12, 14, 15, 16] {
        for nth in (0..4).step_by(every(4)) {
            let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
            machine.device.plug(1, keyboard());
            let number = machine.attach(1).unwrap();
            machine.run(|driver| driver.open_hub(keys())).unwrap();
            [1, 2].into_iter().for_each(|port| clear_changes(&machine, port));
            let refusals = core::iter::repeat_n((kind, 1, true), nth).chain([(kind, 17, false)]);
            machine.device.inner().bus.refusals = refusals.collect();
            let _ = machine.run(|driver| use_device_but_detach(driver, number));
            machine.device.inner().bus.refusals.clear();
            if machine.driver.find(number).is_some() {
                assert_eq!(machine.driver.port_status(1), Ok([3, 1, 0, 0]));
                machine.finish();
                continue;
            }
            given_up += 1;
            assert_eq!(machine.run(changes), Ok(1 << 1), "{kind} {nth}");
            assert_eq!(machine.driver.port_status(1), Ok([1, 1, 2, 0]), "{kind} {nth}");
            clear_changes(&machine, 1);
            assert!(machine.attach(1).is_ok());
            machine.finish();
        }
    }
    assert!(given_up > if cfg!(miri) { 0 } else { 5 }, "{given_up}");
}

/// Its own process asked for these, or gets an error for them.
#[test]
fn the_reader_of_the_hub_is_not_told_of_what_a_program_did() {
    let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
    machine.device.plug(1, Gadget::new(FULL, 8));
    let number = machine.attach(1).unwrap();
    clear_changes(&machine, 1);
    machine.run(|driver| driver.detach(number)).unwrap();
    assert_eq!(machine.driver.port_status(1), Ok([1, 1, 0, 0]));
    machine.device.plug(1, Gadget::new(FULL, 9));
    assert_eq!(machine.attach(1), Err(ERR_NO_ANSWER));
    clear_changes(&machine, 1);
    machine.device.with_gadget(1, |gadget| gadget.fails = Some((Stage::Data, 4)));
    for refusals in [std::vec![], std::vec![(16, 17, false)]] {
        machine.device.inner().bus.refusals = refusals;
        assert!(machine.attach(1).is_err());
        assert!(machine.device.inner().bus.refusals.is_empty());
        let status = machine.driver.port_status(1).unwrap();
        assert_eq!(status[2] & 2, 0, "{status:?}");
    }
    machine.finish();
}

/// A controller fails while a port has a change that nobody cleared.  The read tells of the
/// failure, as nobody can clear the change any more, and one that waits is woken.
#[test]
fn a_failed_controller_ends_the_reads_of_the_hub() {
    for has_change in [false, true] {
        for (death, why) in DEATHS {
            let machine = Machine::new(|inner| inner.portsc[0] = 0x2a0);
            machine.run(|driver| driver.open_hub(keys())).unwrap();
            [1, 2].into_iter().for_each(|port| clear_changes(&machine, port));
            if has_change {
                machine.device.plug(1, Gadget::new(FULL, 8));
                assert_eq!(machine.run(changes), Ok(1 << 1));
                machine.device.kill(death);
                machine.driver.look_late();
            } else {
                let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
                at_switch(0, move || {
                    device.kill(death);
                    driver.look_late();
                });
            }
            for _ in 0..3 {
                assert_eq!(machine.run(changes), Err(why));
            }
            assert_eq!(machine.driver.port_status(1), Err(why));
            assert_eq!(machine.driver.clear_port_feature(1, 16), Err(why));
        }
    }
}

/// `attach` fails before it has begun, and the port is off all the same.  A device that is
/// there already isn't harmed by another try.
#[test]
fn a_port_is_off_after_any_failed_attach() {
    let machine = Machine::new(|_| {});
    machine.device.plug(1, Gadget::new(FULL, 8));
    let is_enabled = || machine.device.inner().portsc[0] & 2 != 0;
    machine.run(|driver| driver.set_port_feature(1, 4)).unwrap();
    assert_eq!(machine.run(|driver| driver.attach(at_root(1), Speed::High)), Err(ERR_PORT));
    assert!(!is_enabled());
    let number = machine.attach(1).unwrap();
    assert_eq!(machine.run(|driver| driver.attach(at_root(1), Speed::Full)), Err(ERR_INUSE));
    assert!(is_enabled());
    assert_eq!(machine.get(number, 3), Ok(count_up(3)));

    machine.device.inner().bus.refusals = std::vec![(10, 19, false); 9];
    machine.device.unplug(1, true);
    machine.device.plug(1, Gadget::new(FULL, 8));
    assert_eq!(machine.attach(1), Err(ERR_KEPT));
    assert!(!is_enabled());
    machine.device.inner().bus.refusals.clear();
    machine.finish();
}

/// Another process resets the other port while a device recovers from its reset.  It waits, and
/// both devices work.
#[test]
fn a_reset_waits_until_the_other_device_has_its_address() {
    let (machine, _) = Machine::with_keyboard();
    machine.device.plug(2, Gadget::new(FULL, 8));
    machine.run(|driver| driver.set_port_feature(2, 4)).unwrap();
    let driver = Arc::clone(&machine.driver);
    let was_held = Rc::new(Cell::new(false));
    let its_look = Rc::clone(&was_held);
    at_switch(0, move || its_look.set(driver.turn.is_held()));
    let number = machine.run(|driver| driver.attach(at_root(2), Speed::Full)).unwrap();
    assert!(was_held.get(), "a reset could come between");
    assert_eq!(machine.get(number, 3), Ok(count_up(3)));
    machine.finish();
}

/// The machine is only later certain that a dead controller doesn't use memory any more, or
/// even earlier than the driver has asked.  Either way everything is given back, though nobody
/// uses the controller any more.
///
/// The early call comes from within `cut_off`, where a machine may not make it.  It stands for
/// a process on another CPU at that moment, and nothing waits for itself here only because the
/// failure is found by a look from outside, with no gate and no turn taken.
#[test]
fn memory_goes_back_when_the_cut_off_is_confirmed() {
    for is_early in [false, true] {
        let machine = Machine::new(|inner| inner.stays_on = true);
        machine.device.plug(1, Gadget::new(FULL, 8));
        let number = machine.attach(1).unwrap();
        machine.open(number, keys(), 8).unwrap();
        machine.run(|driver| driver.confirm_cut_off());
        assert!(!machine.driver.is_cut_off() && machine.driver.find(number).is_some());
        machine.device.kill(Death::MemoryError);
        if is_early {
            let driver = Arc::clone(&machine.driver);
            AT_CUT_OFF.set(Some(Box::new(move || driver.confirm_cut_off())));
        }
        machine.driver.look_late();
        if !is_early {
            assert_eq!(machine.run(|driver| driver.settle()).kept_devices, 1);
            machine.run(|driver| driver.confirm_cut_off());
        }
        assert!(machine.driver.is_cut_off());
        let usage = machine.driver.usage();
        assert_eq!((usage.devices, usage.open_endpoints), (0, 0));
        assert_eq!(machine.device.inner().cut_off, 1);
    }
}

/// The event of a packet is lost, and one for the next comes, with an error or without.  The
/// endpoint counts as halted, and works after that.
#[test]
fn an_event_out_of_order_halts_the_endpoint() {
    for (code, error) in [(6, ERR_STALLED), (4, ERR_NO_ANSWER), (1, ERR_NONSENSE)] {
        let (machine, number) = Machine::with_keyboard();
        machine.open(number, keys(), 8).unwrap();
        {
            let mut inner = machine.device.inner();
            let slot = inner.bus.slots.iter().position(|slot| slot.ends.contains_key(&3)).unwrap();
            let at = inner.bus.slots[slot].ends[&3].seen[1].0;
            machine.device.transfer_event(&mut inner, slot, 3, at, code, 0);
        }
        assert_eq!(machine.read(number, keys()), Err(error));
        machine.run(|driver| driver.clear_halt(number, keys())).unwrap();
        machine.device.report(1, b"key");
        assert_eq!(machine.read(number, keys()), Ok(b"key".to_vec()));
        machine.finish();
    }
}

/// A read with too little room fails, and leaves the packet for the next.
#[test]
fn a_packet_is_never_cut_short() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, keys(), 8).unwrap();
    machine.device.report(1, b"report");
    let short = machine.run(|driver| driver.read(number, keys(), &mut [0; 5]));
    assert_eq!(short, Err(ERR_PACKET));
    assert_eq!(machine.read(number, keys()), Ok(b"report".to_vec()));
    machine.finish();
}

/// With every place taken nothing is added and the port is off.  Places of devices that are
/// gone, but were not let go at first, are used again.
#[test]
fn places_for_devices_are_bounded() {
    for is_gone in [false, true] {
        let machine = Machine::new(|_| {});
        machine.device.plug(1, Gadget::new(FULL, 8));
        machine.driver.state.with_leaf(|state| {
            state.devices.iter_mut().for_each(|device| device.occupy(is_gone));
        });
        assert_eq!(machine.driver.usage().devices, DEVICES);
        let result = machine.attach(1);
        if is_gone {
            assert_eq!(machine.get(result.unwrap(), 3), Ok(count_up(3)));
            machine.finish();
        } else {
            assert_eq!(result, Err(ERR_DEVICES));
            assert_eq!(machine.device.inner().portsc[0] & 2, 0);
            assert_eq!(machine.device.inner().bus.enabled, 0);
        }
    }
}

/// The reader of the hub lets go what is gone, though it is told of nothing: a device whose
/// port another process disables, and one that is unplugged.
#[test]
fn the_reader_of_the_hub_lets_devices_go() {
    let (machine, _) = Machine::with_keyboard();
    machine.run(|driver| driver.open_hub(keys())).unwrap();
    [1, 2].into_iter().for_each(|port| clear_changes(&machine, port));
    let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
    let start = NOW_MS.get();
    let more = move |now: u64| match now - start {
        100 => {
            driver.clear_port_feature(1, PortFeature::Enable as u16).unwrap();
            assert_eq!(driver.usage().devices, 1);
        }
        200 => {
            assert_eq!(driver.usage().devices, 0, "the reader has not been woken");
            device.plug(2, Gadget::new(FULL, 8));
        }
        _ => {}
    };
    assert_eq!(machine.run_with(more, changes), Ok(1 << 2));
    machine.attach(1).unwrap();
    [1, 2].into_iter().for_each(|port| clear_changes(&machine, port));
    let device = Arc::clone(&machine.device);
    at_switch(0, move || _ = device.unplug(1, true));
    assert_eq!(machine.run(changes), Ok(1 << 1));
    assert_eq!(machine.driver.usage().devices, 0, "the reader has not let it go");
    machine.finish();
}

#[test]
fn a_port_without_power_has_no_device() {
    let (machine, number) = Machine::with_keyboard();
    let power = PortFeature::Power as u16;
    machine.driver.clear_port_feature(1, power).unwrap();
    assert_eq!(machine.driver.find(number), None);
    assert_eq!(machine.driver.port_status(1).unwrap()[1] & 1, 0);
    machine.driver.set_port_feature(1, power).unwrap();
    assert!(machine.attach(1).is_ok());
    machine.finish();
}

/// The controller fails while a process waits for a device.  That process lets everything go,
/// also a device that the controller had refused to.
#[test]
fn a_failure_loses_all_devices() {
    let (machine, _) = Machine::with_keyboard();
    machine.device.plug(2, Gadget::new(FULL, 8));
    machine.device.inner().bus.refusals = std::vec![(10, 19, false); 9];
    let second = machine.attach(2).unwrap();
    machine.device.unplug(1, true);
    take_messages(&machine.device, &machine.driver);
    assert_eq!(machine.run(|driver| driver.let_go(Gone::New)), 1);
    assert_eq!(machine.driver.usage().devices, 2);
    machine.device.with_gadget(2, |gadget| gadget.is_silent = true);
    let (device, driver) = (Arc::clone(&machine.device), Arc::clone(&machine.driver));
    at_switch(0, move || {
        device.kill(Death::MemoryError);
        driver.look_late();
    });
    assert_eq!(machine.get(second, 4), Err(ERR_MEMORY));
    assert_eq!(machine.driver.usage().devices, 0);
}

/// A device is unplugged, which the driver finds out only as it gives it up.  The port tells of
/// the connection and of nothing else.
#[test]
fn an_unplug_is_told_once() {
    let (machine, number) = Machine::with_keyboard();
    machine.open(number, keys(), 8).unwrap();
    clear_changes(&machine, 1);
    {
        let mut inner = machine.device.inner();
        inner.portsc[0] = 0x2a0 | 1 << 17;
        inner.bus.refusals = std::vec![(15, 17, false)];
    }
    machine.run(|driver| driver.close(number, keys()));
    assert_eq!(machine.driver.find(number), None);
    assert_eq!(machine.driver.port_status(1), Ok([0, 1, 1, 0]));
    machine.finish();
}

/// A device that doesn't take its address leaves a slot in the default state.  It is disabled
/// at once, before another may be addressed, and again with the device if that was refused.
/// It is never disabled again after that worked, as another device may have its number then.
#[test]
fn a_slot_without_an_address_is_disabled_at_once() {
    for refusals in [std::vec![], std::vec![(10, 19, false)]] {
        let tries = 1 + refusals.len();
        let machine = Machine::new(|_| {});
        machine.device.plug(1, Gadget::new(FULL, 8));
        machine.device.with_gadget(1, |gadget| gadget.is_silent = true);
        machine.device.inner().bus.refusals = refusals;
        assert!(machine.attach(1).is_err());
        assert!(machine.device.inner().bus.refusals.is_empty());
        assert_eq!(machine.driver.usage().devices, 0, "it was tried only once");
        let disabled = machine.device.inner().bus.log.iter().filter(|kind| **kind == 10).count();
        assert_eq!(disabled, tries, "a slot was disabled that may be another's");
        machine.device.with_gadget(1, |gadget| gadget.is_silent = false);
        machine.attach(1).unwrap();
        machine.finish();
    }
}
