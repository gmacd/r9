//! The driver against a controller and a card in memory, which fail the test when the driver
//! breaks a rule of theirs.

use std::cell::Cell;
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard, OnceLock};

use super::{Card, Registers};
use crate::arch::{at_next_switch, preempt_after, set_test_monotonic_ns};
use crate::dev::ERR_INTERRUPTED;
use crate::devsd::{Disk, ERR_IO, ERR_PAST_END, Geometry};
use crate::mach::mach;
use crate::proc::{Pid, State, kill_for_test, kproc, lock_for_test, reset_for_test, with_table};
use core::sync::atomic::Ordering;

const SECTORS: usize = 1024;
const RCA: u32 = 0x4567 << 16;

/// The kinds of card.
#[derive(Clone, Copy, PartialEq)]
enum Kind {
    Absent,
    /// Version 1, which knows no CMD8 and counts bytes.
    Old,
    /// Version 2, which counts bytes.
    Standard,
    High,
}

/// What goes wrong with a data command, once.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Fault {
    /// The controller reports a bad CRC at the block.
    Crc(usize),
    /// Nothing more happens at the block.
    Stuck(usize),
    /// The card's status says that programming failed.
    Program,
    /// The card says these bits as it stops, and not in its status.
    Stop(u32),
    /// The card's answer has an error.
    Refused,
}

struct Inner {
    kind: Kind,
    is_protected: bool,
    base_mhz: u32,
    /// The rate of the clock, which is what the controller says unless that is 0.
    real_hertz: u32,
    /// How many times ACMD41 says that the card is busy, and CMD13 that it programs.
    busy: usize,
    programming: usize,
    fault: Option<Fault>,
    /// The answer to an automatic stop is there only when the next command begins.
    stops_late: bool,
    late_stop: Option<u32>,
    /// The answer to the next CMD13 has a bad CRC.
    has_bad_status: bool,

    regs: [u32; 64],
    now: u64,
    status: u32,
    /// How often the clock was looked at since it was set, which is stable at the second time.
    looks: u32,
    is_app: bool,
    /// The card sends or takes blocks, and does so until it is told to stop.
    is_in_data: bool,
    /// It was told what it can't do now, which its next status says.
    is_illegal: bool,
    /// It says that it was out of range in its next answer, not as it stops.
    is_late: bool,
    is_out_of_range: bool,
    /// How many times it does not hear that it is to stop.
    deaf: usize,
    is_selected: bool,
    has_width: bool,
    write_error: bool,
    /// The transfer: whether it is a read, where it is, and the blocks and words left.
    transfer: Option<(bool, usize, usize, usize)>,
    disk: Vec<u8>,
    commands: Vec<u32>,
}

struct Device(Mutex<Inner>);

impl Device {
    fn new(change: impl FnOnce(&mut Inner)) -> Arc<Device> {
        let mut inner = Inner {
            kind: Kind::High,
            is_protected: false,
            base_mhz: 52,
            real_hertz: 52_000_000,
            busy: 2,
            programming: 0,
            fault: None,
            stops_late: false,
            late_stop: None,
            has_bad_status: false,
            regs: [0; 64],
            now: 0,
            status: 0,
            looks: 0,
            is_app: false,
            is_in_data: false,
            is_illegal: false,
            is_late: false,
            is_out_of_range: false,
            deaf: 0,
            is_selected: false,
            has_width: false,
            write_error: false,
            transfer: None,
            disk: fresh_disk().to_vec(),
            commands: Vec::new(),
        };
        change(&mut inner);
        Arc::new(Device(Mutex::new(inner)))
    }

    fn inner(&self) -> MutexGuard<'_, Inner> {
        self.0.lock().unwrap()
    }
}

/// What each disk begins with: bytes that tell places in a sector apart, and the sector's number in
/// each 64 of them.  It is made once and copied, which is quick under Miri.
fn fresh_disk() -> &'static [u8] {
    static DISK: OnceLock<Vec<u8>> = OnceLock::new();
    DISK.get_or_init(|| {
        let mut sector: Vec<u8> = (0..512).map(|at| (at % 251) as u8).collect();
        let mut disk = Vec::with_capacity(SECTORS * 512);
        for n in 0..SECTORS as u16 {
            for part in sector.chunks_mut(64) {
                part[..2].copy_from_slice(&n.to_le_bytes());
            }
            disk.extend_from_slice(&sector);
        }
        disk
    })
}

impl Inner {
    fn pass(&mut self, ns: u64) {
        self.now += ns;
        set_test_monotonic_ns(self.now);
    }

    fn hertz(&self) -> u32 {
        let clock = self.regs[0x2c / 4];
        let half = clock >> 8 & 0xff | (clock >> 6 & 3) << 8;
        self.real_hertz / (2 * half).max(1)
    }

    fn command(&mut self, value: u32) {
        let (index, argument) = (value >> 24 & 0x3f, self.regs[2]);
        let clock = self.regs[0x2c / 4];
        assert_eq!(clock & 5, 5, "a command without a clock");
        assert_eq!(self.regs[0x28 / 4] >> 8 & 0xf, 0xf, "a command without power");
        assert!(self.hertz() <= if self.has_width { 25_000_000 } else { 400_000 });
        assert_eq!(self.status, 0, "a command with events left");
        assert!(self.transfer.is_none() || index == 12, "a command in a transfer");
        let flags = match index {
            0 => 0,
            2 | 9 => 0x09,
            41 => 0x02,
            7 | 12 => 0x1b,
            17 | 18 | 24 | 25 => 0x3a,
            _ => 0x1a,
        };
        assert_eq!(value >> 16 & 0x3f, flags, "command {index}");
        let is_app = std::mem::take(&mut self.is_app);
        self.commands.push(index);
        if let Some(answer) = self.late_stop.take() {
            self.regs[7] = answer;
        }
        if index == 13 && std::mem::take(&mut self.has_bad_status) {
            self.raise(1 << 17);
            return;
        }

        let was_illegal = if index == 13 { std::mem::take(&mut self.is_illegal) } else { false };
        let answer = match (index, is_app) {
            (0, _) => Some(0),
            _ if self.kind == Kind::Absent => None,
            _ if self.is_in_data && !matches!(index, 12 | 13) => {
                self.is_illegal = true;
                None
            }
            (8, _) => (self.kind != Kind::Old).then_some(argument & 0xfff),
            (55, _) => {
                self.is_app = true;
                assert_eq!(argument, if self.is_selected { RCA } else { 0 });
                Some(0x920)
            }
            (41, true) => {
                assert!(argument & 0x30_0000 != 0, "no voltage in common");
                assert_eq!(argument >> 30 & 1 == 1, self.kind != Kind::Old);
                let is_ready = self.busy == 0;
                self.busy = self.busy.saturating_sub(1);
                let high = u32::from(self.kind == Kind::High) << 30;
                Some(0xff_8000 | if is_ready { 1 << 31 | high } else { 0 })
            }
            (2, _) => Some(0),
            (3, _) => Some(RCA | 0x500),
            (9, _) => {
                assert_eq!(argument, RCA);
                let csd = self.csd() >> 8;
                (1..4).for_each(|n| self.regs[4 + n] = (csd >> (32 * n)) as u32);
                Some(csd as u32)
            }
            (7, _) => {
                assert_eq!(argument, RCA);
                self.is_selected = true;
                Some(0x700)
            }
            (6, true) => {
                assert_eq!(argument, 2);
                self.has_width = true;
                Some(0x920)
            }
            (16, _) => {
                assert_eq!(argument, 512);
                Some(0x900)
            }
            (13, _) => {
                assert_eq!(argument, RCA);
                let busy = self.programming;
                self.programming = busy.saturating_sub(1);
                let state = match busy {
                    _ if self.is_in_data => 5 << 9,
                    0 => 0x900,
                    _ if busy % 2 == 1 => 7 << 9 | 0x100,
                    _ => 4 << 9,
                };
                let write_error = std::mem::take(&mut self.write_error);
                let is_out_of_range = std::mem::take(&mut self.is_out_of_range);
                Some(
                    state
                        | u32::from(write_error) << 19
                        | u32::from(was_illegal) << 22
                        | u32::from(is_out_of_range) << 31,
                )
            }
            (12, _) => {
                assert_eq!(value >> 22 & 3, 3, "a stop that is no abort");
                assert!(self.transfer.is_none(), "a stop while the controller has the lines");
                self.is_illegal |= !self.is_in_data;
                let hears = self.deaf == 0;
                self.deaf = self.deaf.saturating_sub(1);
                (hears && std::mem::take(&mut self.is_in_data)).then_some(0xb00)
            }
            (17 | 18 | 24 | 25, _) => Some(self.begin(index, argument, value)),
            _ => panic!("command {index} is not known"),
        };
        match answer {
            Some(answer) => {
                self.regs[4] = answer;
                self.raise(if value >> 16 & 3 == 3 { 3 } else { 1 });
            }
            None => self.raise(1 << 16),
        }
    }

    /// Have the events or errors `bits`, those of them that are enabled.
    fn raise(&mut self, bits: u32) {
        let bits = bits & self.regs[0x34 / 4];
        self.status |= bits | u32::from(bits >> 16 != 0) << 15;
    }

    /// Whether the line of the interrupt is high.
    fn interrupts(&self) -> bool {
        self.status & self.regs[0x38 / 4] != 0
    }

    /// Begin a transfer, and give the card's answer.
    fn begin(&mut self, index: u32, argument: u32, value: u32) -> u32 {
        assert!(self.has_width && self.regs[0x28 / 4] & 2 != 0, "not four lines");
        let (blocks, len) = (self.regs[1] >> 16, self.regs[1] & 0xfff);
        let is_many = matches!(index, 18 | 25);
        let is_read = matches!(index, 17 | 18);
        assert_eq!(len, 512);
        assert_eq!(is_many, blocks > 1);
        assert_eq!(value & 0x3f, if is_many { 0x26 } else { 0 } | u32::from(is_read) << 4);
        if self.fault == Some(Fault::Refused) {
            self.fault = None;
            return 0x900 | 1 << 31;
        }
        if std::mem::take(&mut self.is_out_of_range) {
            return 0x900 | 1 << 31;
        }
        self.is_in_data = true;
        let at = argument as usize * if self.kind == Kind::High { 512 } else { 1 };
        assert!(at % 512 == 0 && at + blocks as usize * 512 <= self.disk.len());
        self.transfer = Some((is_read, at, blocks as usize, 128));
        self.offer(0);
        0x900
    }

    /// Have the buffer ready for the block `n` of the transfer, unless that is to fail.
    fn offer(&mut self, n: usize) {
        let (is_read, ..) = self.transfer.unwrap();
        match self.fault {
            Some(Fault::Crc(at)) if at == n => self.raise(1 << 21),
            Some(Fault::Stuck(at)) if at == n => {}
            _ => {
                self.raise(if is_read { 1 << 5 } else { 1 << 4 });
                return;
            }
        }
        self.fault = None;
    }

    /// Move a word through the port.
    fn port(&mut self, is_read: bool, value: u32) -> u32 {
        let (reads, at, blocks, words) = self.transfer.expect("the port without a transfer");
        assert_eq!(reads, is_read);
        assert_eq!(self.status & 0x30, 0, "a block moved before its event was cleared");
        let bytes = &mut self.disk[at..at + 4];
        let word = u32::from_le_bytes((&*bytes).try_into().unwrap());
        if !is_read {
            bytes.copy_from_slice(&value.to_le_bytes());
        }
        self.transfer = Some((reads, at + 4, blocks, words - 1));
        if words == 1 && blocks == 1 {
            self.transfer = None;
            self.is_in_data = false;
            self.raise(2);
            if self.regs[1] >> 16 > 1 {
                let is_at_end = is_read && at + 4 == self.disk.len();
                let error = if let Some(Fault::Stop(error)) = self.fault { error } else { 0 };
                self.is_out_of_range = is_at_end && self.is_late;
                let answer = 0xb00 | u32::from(is_at_end && !self.is_late) << 31 | error;
                if self.stops_late {
                    self.late_stop = Some(answer);
                } else {
                    self.regs[7] = answer;
                }
            }
            if self.fault == Some(Fault::Program) {
                self.fault = None;
                self.write_error = true;
            }
        } else if words == 1 {
            self.transfer = Some((reads, at + 4, blocks - 1, 128));
            let total = (self.regs[1] >> 16) as usize;
            self.offer(total - (blocks - 1));
        }
        word
    }

    /// The register of a card of blocks of 512 bytes, or one of 1024 in groups of 4.
    fn csd(&self) -> u128 {
        let protected = u128::from(self.is_protected) << 12;
        match self.kind {
            Kind::High => 1 << 126 | (SECTORS as u128 / 1024 - 1) << 48 | protected,
            _ => 10 << 80 | (SECTORS as u128 / 8 - 1) << 62 | protected,
        }
    }
}

/// Time passes with each read, so that a wait without interrupts ends.
impl Registers for Arc<Device> {
    fn read32(&self, offset: usize) -> u32 {
        let mut inner = self.inner();
        inner.pass(100_000);
        match offset {
            0x20 => inner.port(true, 0),
            0x24 => 0x1fa_0000 | u32::from(inner.transfer.is_some()) << 1,
            0x30 => inner.status,
            0x40 => inner.base_mhz << 8,
            0xfc => 0x2402_0000,
            0x2c => {
                inner.looks += 1;
                inner.regs[0x2c / 4] | u32::from(inner.looks > 1) << 1
            }
            0x04..0x40 => inner.regs[offset / 4],
            _ => panic!("a read at {offset:#x}"),
        }
    }

    fn write32(&self, offset: usize, value: u32) {
        let mut inner = self.inner();
        let old = std::mem::replace(&mut inner.regs[offset / 4], value);
        match offset {
            0x04 | 0x08 | 0x28 | 0x34 | 0x38 => {}
            0x0c => inner.command(value),
            0x20 => {
                inner.port(false, value);
            }
            0x2c => {
                if value >> 24 & 7 != 0 {
                    inner.transfer = None;
                    inner.status = 0;
                }
                if (old ^ value) & 0xffc1 != 0 {
                    inner.looks = 0;
                }
                assert!(value & 4 == 0 || inner.looks > 1, "the clock is not stable");
                inner.regs[0x2c / 4] = value & 0xff_fffd;
            }
            0x30 => {
                inner.status &= !value;
                if inner.status >> 16 == 0 {
                    inner.status &= !(1 << 15);
                }
            }
            _ => panic!("a write at {offset:#x}"),
        }
    }
}

type Driver = Arc<Card<Arc<Device>>>;

fn start(device: &Arc<Device>) -> crate::Result<Option<Driver>> {
    Ok(Card::start(Arc::clone(device), None)?.map(Arc::new))
}

/// A device with a card, and its driver once it has interrupts.
fn started(change: impl FnOnce(&mut Inner)) -> (Arc<Device>, Driver) {
    let device = Device::new(change);
    let driver = start(&device).unwrap().expect("there is a card");
    driver.go_live();
    device.inner().commands.clear();
    (device, driver)
}

const A: Pid = 1;
const B: Pid = 2;

fn setup() -> MutexGuard<'static, ()> {
    let guard = lock_for_test();
    fresh_processes();
    guard
}

fn fresh_processes() {
    reset_for_test();
    assert_eq!(kproc("a", |_| {}, 0), A);
    assert_eq!(kproc("b", |_| {}, 0), B);
    run(A);
}

/// Make `pid` this CPU's running process.
fn run(pid: Pid) {
    with_table(|table| {
        let idx = table.slot_of(pid).unwrap();
        table.procs[idx].state = State::Running;
    });
    mach().current.store(pid, Ordering::Relaxed);
}

/// Until `is_over`, take interrupts at each switch, and let time pass when there is none, until
/// [`A`] is awake.
fn serve(device: Arc<Device>, driver: Driver, is_over: Rc<Cell<bool>>) {
    if is_over.get() {
        return;
    }
    while is_asleep(A) {
        let interrupts = device.inner().interrupts();
        if interrupts {
            driver.interrupt();
        } else {
            device.inner().pass(50_000_000);
            crate::sleep::timer_tick();
        }
    }
    run(A);
    at_next_switch(move || serve(device, driver, is_over));
}

fn is_asleep(pid: Pid) -> bool {
    with_table(|table| table.procs[table.slot_of(pid).unwrap()].state == State::Sleeping)
}

/// Run `op` as [`A`] while the device is served.
fn served<T>(device: &Arc<Device>, driver: &Driver, op: impl FnOnce() -> T) -> T {
    fresh_processes();
    let is_over = Rc::new(Cell::new(false));
    let (device, driver, over) = (Arc::clone(device), Arc::clone(driver), Rc::clone(&is_over));
    let op = || {
        let result = op();
        is_over.set(true);
        result
    };
    preempt_after(usize::MAX, move || serve(device, driver, over), op).0
}

fn disk_bytes(at: usize, len: usize) -> &'static [u8] {
    &fresh_disk()[at..at + len]
}

#[test]
fn a_card_of_each_kind_is_started() {
    let _guard = setup();
    for kind in [Kind::Old, Kind::Standard, Kind::High] {
        let device = Device::new(|inner| inner.kind = kind);
        let driver = start(&device).unwrap().expect("there is a card");
        let want = Geometry { sectors: SECTORS as u64, sector_size: 512, is_read_only: false };
        assert_eq!(driver.geometry(), want);
        let mut commands = vec![0, 8, 55, 41, 55, 41, 55, 41, 2, 3, 9, 7, 55, 6];
        if kind != Kind::High {
            commands.push(16);
        }
        assert_eq!(device.inner().commands, commands);
        assert_eq!(device.inner().hertz(), 52_000_000 / 4);
        assert_eq!(device.inner().regs[0x38 / 4], 0, "an interrupt before the driver is live");
    }
}

#[test]
fn a_place_without_a_card_is_no_error() {
    let _guard = setup();
    assert!(start(&Device::new(|inner| inner.kind = Kind::Absent)).unwrap().is_none());
}

#[test]
fn a_card_that_cannot_be_used_is_given_up() {
    let _guard = setup();
    let error = |change: fn(&mut Inner)| start(&Device::new(change)).err();
    assert_eq!(error(|inner| inner.busy = usize::MAX), Some("the card does not get ready"));
    assert_eq!(error(|inner| inner.base_mhz = 0), Some("the controller does not say its clock"));
}

/// The clock from elsewhere counts only when the controller says none.
#[test]
fn a_clock_can_come_from_elsewhere() {
    let _guard = setup();
    for (base_mhz, clock, want) in [(0, 200_000_000, 25_000_000), (52, 200_000_000, 13_000_000)] {
        let device = Device::new(|inner| inner.base_mhz = base_mhz);
        device.inner().real_hertz = if base_mhz == 0 { clock } else { base_mhz * 1_000_000 };
        assert!(Card::start(Arc::clone(&device), Some(clock)).unwrap().is_some());
        assert_eq!(device.inner().hertz(), want);
    }
    let device = Device::new(|inner| inner.base_mhz = 0);
    assert!(Card::start(device, Some(0)).is_err());
}

#[test]
fn a_protected_card_is_read_only() {
    let _guard = setup();
    let (device, driver) = started(|inner| inner.is_protected = true);
    assert!(driver.geometry().is_read_only);
    device.inner().commands.clear();
    assert_eq!(driver.write(0, &[0; 512]), Err(crate::dev::ERR_PERM));
    assert!(device.inner().commands.is_empty());
}

#[test]
fn a_read_gives_the_bytes_asked_for() {
    let _guard = setup();
    for kind in [Kind::Old, Kind::Standard, Kind::High] {
        let (device, driver) = started(|inner| inner.kind = kind);
        for (sector, skip, len) in [
            (0, 0, 512),
            (5, 0, 4096),
            (1023, 0, 512),
            (1016, 0, 4096),
            (7, 3, 100),
            (7, 511, 2),
            (9, 700, 1000),
        ] {
            let mut buf = vec![0; len];
            served(&device, &driver, || driver.read(sector, skip, &mut buf)).unwrap();
            assert_eq!(buf, disk_bytes(sector as usize * 512 + skip, len), "{sector} {skip} {len}");
        }
        assert_eq!(device.inner().commands, [17, 18, 17, 18, 13, 17, 18, 18]);
    }
}

#[test]
fn a_write_changes_its_sectors_and_waits_for_the_card() {
    let _guard = setup();
    for kind in [Kind::Standard, Kind::High] {
        for blocks in [1, 8] {
            let (device, driver) = started(|inner| inner.kind = kind);
            device.inner().programming = 3;
            let data: Vec<u8> = (0..blocks * 512).map(|i| (i % 251) as u8 ^ 0x5a).collect();
            served(&device, &driver, || driver.write(20, &data)).unwrap();
            let inner = device.inner();
            assert_eq!(inner.programming, 0, "the write did not wait");
            let end = (20 + blocks) * 512;
            assert_eq!(inner.disk[20 * 512..end], data);
            assert_eq!(&inner.disk[..20 * 512], disk_bytes(0, 20 * 512));
            assert_eq!(&inner.disk[end..], disk_bytes(end, SECTORS * 512 - end));
            let write = if blocks == 1 { 24 } else { 25 };
            assert_eq!(inner.commands, [write, 13, 13, 13, 13]);
        }
    }
}

#[test]
fn a_request_past_the_end_reaches_no_card() {
    let _guard = setup();
    let (device, driver) = started(|_| {});
    assert_eq!(driver.read(1023, 0, &mut [0; 1024]), Err(ERR_PAST_END));
    assert_eq!(driver.write(1024, &[0; 512]), Err(ERR_PAST_END));
    assert!(device.inner().commands.is_empty());
}

#[test]
fn after_a_failure_the_next_request_works() {
    let _guard = setup();
    let faults = [Fault::Crc(0), Fault::Crc(3), Fault::Stuck(0), Fault::Stuck(7), Fault::Refused];
    for fault in faults {
        for is_read in [true, false] {
            let (device, driver) = started(|_| {});
            device.inner().fault = Some(fault);
            let began = device.inner().now;
            let mut buf = [0; 4096];
            let result = served(&device, &driver, || match is_read {
                true => driver.read(8, 0, &mut buf),
                false => driver.write(8, disk_bytes(8 * 512, 4096)),
            });
            assert_eq!(result, Err(ERR_IO));
            let is_quick = device.inner().now - began < 1_000_000_000;
            assert_eq!(is_quick, !matches!(fault, Fault::Stuck(_)), "{fault:?}");
            assert!(!device.inner().is_in_data, "the card was left in its transfer");
            assert!(!device.inner().is_illegal, "an error was left for the next status");
            served(&device, &driver, || driver.read(8, 0, &mut buf)).unwrap();
            assert_eq!(&buf[..], disk_bytes(8 * 512, 4096));
        }
    }
}

#[test]
fn a_write_that_the_card_could_not_program_fails() {
    let _guard = setup();
    let (device, driver) = started(|_| {});
    device.inner().fault = Some(Fault::Program);
    assert_eq!(served(&device, &driver, || driver.write(8, &[1; 512])), Err(ERR_IO));
    assert_eq!(served(&device, &driver, || driver.write(8, &[1; 512])), Ok(()));
}

/// What a card says of a write of many blocks comes only as it stops.
#[test]
fn a_write_that_fails_as_the_card_stops_fails() {
    let _guard = setup();
    let (device, driver) = started(|_| {});
    let last = SECTORS as u64 - 8;
    let write = |sector| served(&device, &driver, || driver.write(sector, &[1; 4096]));
    let read = |sector| served(&device, &driver, || driver.read(sector, 0, &mut [0; 4096]));
    for error in [1 << 19, 1 << 31] {
        device.inner().fault = Some(Fault::Stop(error));
        assert_eq!([write(8), write(last), read(8)], [Err(ERR_IO); 3], "{error:#x}");
    }
    device.inner().fault = Some(Fault::Stop(1 << 19));
    assert_eq!(read(last), Err(ERR_IO));
    device.inner().fault = None;
    assert_eq!([write(8), write(last), read(8), read(last)], [Ok(()); 4]);
}

/// The controller may end a transfer before it has the card's answer to the stop.
#[test]
fn a_late_answer_to_the_stop_belongs_to_its_write() {
    let _guard = setup();
    let (device, driver) = started(|inner| inner.stops_late = true);
    let write = || served(&device, &driver, || driver.write(8, &[1; 4096]));
    assert_eq!(write(), Ok(()));
    device.inner().fault = Some(Fault::Stop(1 << 19));
    assert_eq!(write(), Err(ERR_IO));
    device.inner().fault = None;
    assert_eq!(write(), Ok(()));
}

/// A card that programs still does so after an error that is not its own.
#[test]
fn a_card_that_programs_is_waited_for_after_an_error() {
    let _guard = setup();
    let (device, driver) = started(|_| {});
    device.inner().programming = 8;
    device.inner().has_bad_status = true;
    assert_eq!(served(&device, &driver, || driver.write(8, &[1; 512])), Err(ERR_IO));
    assert_eq!(device.inner().programming, 0);
    assert!(!device.inner().is_illegal, "an error was left for the next status");
    assert_eq!(served(&device, &driver, || driver.write(8, &[1; 512])), Ok(()));
}

/// After the last block a card says that it is out of range, some with the next answer.
#[test]
fn a_read_of_the_end_does_not_fail_what_follows() {
    let _guard = setup();
    for is_late in [false, true] {
        let (device, driver) = started(|inner| inner.is_late = is_late);
        for _ in 0..2 {
            let read = || driver.read(SECTORS as u64 - 8, 0, &mut [0; 4096]);
            assert_eq!(served(&device, &driver, read), Ok(()));
        }
        assert_eq!(served(&device, &driver, || driver.write(8, &[1; 4096])), Ok(()));
    }
}

#[test]
fn a_card_is_told_twice_to_stop() {
    let _guard = setup();
    let (device, driver) = started(|_| {});
    device.inner().fault = Some(Fault::Crc(3));
    device.inner().deaf = 1;
    assert_eq!(served(&device, &driver, || driver.read(8, 0, &mut [0; 4096])), Err(ERR_IO));
    assert!(!device.inner().is_in_data);
}

#[test]
fn a_silent_controller_does_not_interrupt() {
    let device = Device::new(|inner| inner.regs[0x38 / 4] = 0x33);
    super::silence(&device);
    assert_eq!(device.inner().regs[0x38 / 4], 0);
}

/// Registers of cards of 2, 64 and 512 GB, and one that is protected until it has no power.
#[test]
fn the_size_of_a_card_is_in_its_register() {
    let of = |csd: u128| super::geometry(csd >> 8).unwrap();
    assert_eq!(of(10 << 80 | 0xeff << 62 | 7 << 47).sectors, 0xf00 * 512 * 2);
    for size in [0x1d_ca7f, 0x00_ffff, 0x3f_ffff, 0x20_0001] {
        assert_eq!(of(1 << 126 | size << 48).sectors, (size as u64 + 1) * 1024);
    }
    assert!(of(1 << 126 | 1 << 9).is_read_only);
    assert!(super::geometry(2 << 118).is_err());
}

#[test]
fn a_killed_process_ends_what_it_began() {
    let _guard = setup();
    let (device, driver) = started(|_| {});
    let data = [7; 4096];
    let result = served(&device, &driver, || {
        kill_for_test(A);
        driver.turn.with(|_| driver.transfer(8, super::Data::Write(&data)))
    });
    assert_eq!(result, Ok(()));
    assert_eq!(device.inner().disk[8 * 512..16 * 512], data);
}

#[test]
fn a_killed_process_does_not_wait_for_its_turn() {
    let _guard = setup();
    let (device, driver) = started(|_| {});
    driver.turn.with(|_| {
        run(B);
        kill_for_test(B);
        assert_eq!(driver.write(8, &[1; 512]), Err(ERR_INTERRUPTED));
        run(A);
    });
    assert!(device.inner().commands.is_empty());
}
