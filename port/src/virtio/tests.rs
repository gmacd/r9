//! The driver against a device in memory, which does the other side of the specification
//! and fails the test when the driver breaks a rule of it.

use std::cell::{Cell, UnsafeCell};
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard};

use super::blk::{Block, ERR_UNKNOWN, SHARED_LEN, SLOTS};
use super::queue::Shared;
use super::{BLOCK_DEVICE, Registers, device_id};
use crate::arch::{at_next_switch, preempt_after};
use crate::dev::ERR_INTERRUPTED;
use crate::devsd::{Disk, ERR_IO, ERR_PAST_END, Geometry};
use crate::mach::mach;
use crate::mem::{PhysAddr, VirtRange};
use crate::proc::{Pid, State, kill_for_test, kproc, lock_for_test, reset_for_test, with_table};
use core::sync::atomic::Ordering;

/// How far what the device calls an address is from the kernel's.
const APART: u64 = 0x70_0000_0000;

/// The sectors of the disk.
const SECTORS: usize = 64;

const VERSION_1: u64 = 1 << 32;
const RO: u64 = 1 << 5;
const BLK_SIZE: u64 = 1 << 6;
const FLUSH: u64 = 1 << 9;

/// What a device usually offers: some features the driver doesn't know too.
const OFFERED: u64 = VERSION_1 | BLK_SIZE | FLUSH | 1 << 1 | 1 << 2 | 1 << 12 | 1 << 28 | 1 << 29;

#[repr(align(4096))]
struct Memory(UnsafeCell<[u8; SHARED_LEN]>);

// SAFETY: a test has one thread.
unsafe impl Sync for Memory {}
unsafe impl Send for Memory {}

/// The state of a device.
struct Inner {
    version: u32,
    id: u32,
    offered: u64,
    refuses: bool,
    num_max: u32,
    block_size: u32,
    capacity: u64,

    status: u32,
    statuses: Vec<u32>,
    accepted: u64,
    device_sel: u32,
    driver_sel: u32,
    num: u32,
    ready: u32,
    queue: [u64; 3],
    events: u32,

    /// The chains taken from the available ring and not used yet, and how far the device
    /// is in the two rings.
    taken: VecDeque<u16>,
    available: u16,
    used: u16,
    disk: Vec<u8>,
    flushes: usize,
    notified: usize,

    /// The line rose and the driver was not interrupted for it yet.
    has_risen: bool,

    /// Finish a request, or have the configuration change, as the driver acknowledges an
    /// interrupt, just before that arrives.
    finishes_at_ack: bool,
    changes_at_ack: bool,
}

impl Inner {
    /// Have an event, for which the line is high until the driver acknowledges it.
    fn raise(&mut self, event: u32) {
        self.has_risen |= self.events == 0;
        self.events |= event;
    }
}

struct Device {
    inner: Mutex<Inner>,
    memory: Memory,
}

impl Device {
    fn new(change: impl FnOnce(&mut Inner)) -> Arc<Device> {
        let mut inner = Inner {
            version: 2,
            id: 2,
            offered: OFFERED,
            refuses: false,
            num_max: 1024,
            block_size: 512,
            capacity: SECTORS as u64,
            status: 0xf,
            statuses: Vec::new(),
            accepted: 0,
            device_sel: 9,
            driver_sel: 9,
            num: 0,
            ready: 0,
            queue: [0; 3],
            events: 0,
            taken: VecDeque::new(),
            available: 0,
            used: 0,
            disk: (0..SECTORS * 512).map(|i| (i / 512 + i % 7) as u8).collect(),
            flushes: 0,
            notified: 0,
            has_risen: false,
            finishes_at_ack: false,
            changes_at_ack: false,
        };
        change(&mut inner);
        let memory = Memory(UnsafeCell::new([0xa5; SHARED_LEN]));
        Arc::new(Device { inner: Mutex::new(inner), memory })
    }

    fn inner(&self) -> MutexGuard<'_, Inner> {
        self.inner.lock().unwrap()
    }

    fn start_of_memory(&self) -> usize {
        self.memory.0.get().expose_provenance()
    }

    /// The memory for the driver.
    fn shared(&self) -> Shared {
        let start = self.start_of_memory();
        // SAFETY: the device keeps the memory for as long as the driver has the device.
        unsafe {
            Shared::new(VirtRange::with_len(start, SHARED_LEN), PhysAddr::new(start as u64 + APART))
        }
    }

    /// The bytes at the device's address `address`.
    fn at(&self, address: u64, len: usize) -> *mut u8 {
        let offset = (address - APART) as usize - self.start_of_memory();
        assert!(offset + len <= SHARED_LEN, "the device was sent outside the memory");
        self.memory.0.get().cast::<u8>().wrapping_add(offset)
    }

    fn load(&self, address: u64, len: usize) -> Vec<u8> {
        let at = self.at(address, len);
        // SAFETY: the bytes are in the memory, which one thread uses.
        (0..len).map(|n| unsafe { at.add(n).read() }).collect()
    }

    fn store(&self, address: u64, bytes: &[u8]) {
        let at = self.at(address, bytes.len());
        for (n, byte) in bytes.iter().enumerate() {
            // SAFETY: as for `load`.
            unsafe { at.add(n).write(*byte) };
        }
    }

    fn number(&self, address: u64, len: usize) -> u64 {
        let mut bytes = [0; 8];
        bytes[..len].copy_from_slice(&self.load(address, len));
        u64::from_le_bytes(bytes)
    }

    /// Take the chains that the driver has offered since.
    fn look(&self) {
        let mut inner = self.inner();
        assert_eq!(inner.status, 0xf, "a notification before the device is live");
        let [_, driver, _] = inner.queue;
        while inner.available != self.number(driver + 2, 2) as u16 {
            let entry = u64::from(inner.available) % u64::from(inner.num);
            let head = self.number(driver + 4 + 2 * entry, 2) as u16;
            assert!(!inner.taken.contains(&head), "a chain was offered twice");
            inner.taken.push_back(head);
            inner.available = inner.available.wrapping_add(1);
        }
    }

    /// The buffers of the chain at `head`: those to read, then those to write.
    fn chain(&self, inner: &Inner, head: u16) -> [Vec<(u64, usize)>; 2] {
        let mut buffers = [Vec::new(), Vec::new()];
        let mut n = u64::from(head);
        for _ in 0..inner.num {
            assert!(n < inner.num.into(), "a descriptor is outside the table");
            let at = inner.queue[0] + 16 * n;
            let flags = self.number(at + 12, 2);
            let is_written = flags & 2 != 0;
            assert!(is_written || buffers[1].is_empty(), "a buffer to read is after one to write");
            buffers[usize::from(is_written)]
                .push((self.number(at, 8), self.number(at + 8, 4) as usize));
            if flags & 1 == 0 {
                return buffers;
            }
            n = self.number(at + 14, 2);
        }
        panic!("a chain without an end");
    }

    /// Do the request that is `n`th of those taken, or fail it with the status `failure`,
    /// and say that it is used.
    fn finish_as(&self, n: usize, failure: Option<u8>) {
        self.look();
        let mut inner = self.inner();
        let head = inner.taken.remove(n).expect("the driver asked for it");
        let [to_read, to_write] = self.chain(&inner, head);
        let sent: Vec<u8> = to_read.iter().flat_map(|&(at, len)| self.load(at, len)).collect();
        let room: usize = to_write.iter().map(|(_, len)| len).sum();
        let kind = u32::from_le_bytes(sent[..4].try_into().unwrap());
        assert_eq!(sent[4..8], [0; 4]);
        let sector = u64::from_le_bytes(sent[8..16].try_into().unwrap()) as usize;
        let data = &sent[16..];

        let from = sector * 512;
        let mut answer = vec![0u8; if kind == 0 { room - 1 } else { 0 }];
        match kind {
            _ if failure.is_some() => answer.clear(),
            0 => {
                assert!(room % 512 == 1 && room > 1 && data.is_empty());
                answer.copy_from_slice(&inner.disk[from..from + room - 1]);
            }
            1 => {
                assert!(data.len().is_multiple_of(512) && !data.is_empty() && room == 1);
                inner.disk[from..from + data.len()].copy_from_slice(data);
            }
            4 => {
                assert!(data.is_empty() && room == 1 && sector == 0);
                inner.flushes += 1;
            }
            _ => panic!("a request of type {kind}"),
        }
        let (status_at, status_len) = *to_write.last().unwrap();
        self.store(status_at + status_len as u64 - 1, &[failure.unwrap_or(0)]);
        if kind == 0 {
            self.store(to_write[0].0, &answer);
        }
        self.put_used(&mut inner, head.into(), answer.len() as u32 + 1);
    }

    /// Put an entry in the used ring, and interrupt.
    fn put_used(&self, inner: &mut Inner, id: u32, len: u32) {
        let device = inner.queue[2];
        let entry = device + 4 + 8 * (u64::from(inner.used) % u64::from(inner.num));
        self.store(entry, &id.to_le_bytes());
        self.store(entry + 4, &len.to_le_bytes());
        inner.used = inner.used.wrapping_add(1);
        self.store(device + 2, &inner.used.to_le_bytes());
        inner.raise(1);
    }

    /// Interrupt the driver if the line has risen, as an interrupt controller that takes
    /// edges does: a line that stays high is no interrupt.
    fn signal(&self, driver: &Driver) {
        while core::mem::take(&mut self.inner().has_risen) {
            driver.interrupt();
        }
    }

    fn finish(&self, n: usize) {
        self.finish_as(n, None);
    }

    /// Have the indexes of the rings begin at `index`.
    fn set_indexes(&self, index: u16) {
        let mut inner = self.inner();
        (inner.available, inner.used) = (index, index);
        let [_, driver, device] = inner.queue;
        self.store(driver + 2, &index.to_le_bytes());
        self.store(device + 2, &index.to_le_bytes());
    }
}

impl Registers for Arc<Device> {
    fn read32(&self, offset: usize) -> u32 {
        let inner = self.inner();
        match offset {
            0x000 => 0x7472_6976,
            0x004 => inner.version,
            0x008 => inner.id,
            0x010 => (inner.offered >> (32 * inner.device_sel)) as u32,
            0x034 => inner.num_max,
            0x044 => inner.ready,
            0x060 => inner.events,
            0x070 => inner.status,
            0x0fc => 7,
            0x100 => inner.capacity as u32,
            0x104 => (inner.capacity >> 32) as u32,
            0x114 => inner.block_size,
            _ => panic!("a read of {offset:#x}"),
        }
    }

    fn write32(&self, offset: usize, value: u32) {
        let mut inner = self.inner();
        match offset {
            0x014 => inner.device_sel = value,
            0x020 => {
                assert_eq!(inner.status, 3, "features at the wrong time");
                inner.accepted |= u64::from(value) << (32 * inner.driver_sel);
            }
            0x024 => inner.driver_sel = value,
            0x030 => assert_eq!(value, 0),
            0x038 => {
                assert!(value.is_power_of_two() && value <= inner.num_max);
                inner.num = value;
            }
            0x044 => {
                assert_eq!(inner.status, 0xb, "the queue at the wrong time");
                assert_ne!(inner.num, 0);
                inner.ready = value;
            }
            0x050 => {
                assert_eq!(value, 0);
                inner.notified += 1;
                drop(inner);
                self.look();
            }
            0x064 => {
                assert_eq!(value & !3, 0);
                if core::mem::take(&mut inner.finishes_at_ack) {
                    drop(inner);
                    self.finish(0);
                    inner = self.inner();
                }
                if core::mem::take(&mut inner.changes_at_ack) {
                    inner.raise(2);
                }
                inner.events &= !value;
            }
            0x070 if value == 0 => (inner.status, inner.accepted) = (0, 0),
            0x070 => {
                assert_eq!(value & inner.status, inner.status, "a status bit was cleared");
                inner.statuses.push(value);
                inner.status = value;
                if inner.refuses {
                    inner.status &= !8;
                }
            }
            0x080..0x0a8 => {
                let (part, half) = ((offset - 0x80) / 16, (offset / 4 % 4) as u32);
                assert_eq!((inner.ready, half / 2), (0, 0));
                inner.queue[part] |= u64::from(value) << (32 * half);
            }
            _ => panic!("a write of {value:#x} to {offset:#x}"),
        }
    }

    fn barrier(&self) {
        core::sync::atomic::fence(Ordering::SeqCst);
    }
}

type Driver = Arc<Block<Arc<Device>>>;

fn start(device: &Arc<Device>) -> crate::Result<Driver> {
    Block::start(Arc::clone(device), || Ok(device.shared())).map(Arc::new)
}

/// A device that is started, and its driver.
fn started() -> (Arc<Device>, Driver) {
    let device = Device::new(|_| {});
    let driver = start(&device).expect("the device starts");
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

fn is_asleep(pid: Pid) -> bool {
    with_table(|table| table.procs[table.slot_of(pid).unwrap()].state == State::Sleeping)
}

/// Run `op` as [`A`], and have the device finish its request and interrupt when [`A`] next
/// switches.  The processes are new ones.
fn answered<T>(device: &Arc<Device>, driver: &Driver, op: impl FnOnce() -> T) -> T {
    answered_as(None, device, driver, op)
}

fn answered_as<T>(
    failure: Option<u8>,
    device: &Arc<Device>,
    driver: &Driver,
    op: impl FnOnce() -> T,
) -> T {
    fresh_processes();
    let (device, driver) = (Arc::clone(device), Arc::clone(driver));
    let other = move || {
        device.finish_as(0, failure);
        device.signal(&driver);
        assert!(!is_asleep(A), "the wakeup was lost");
    };
    preempt_after(usize::MAX, other, op).0
}

/// The bytes the disk begins with in each sector.
fn byte(sector: usize, at: usize) -> u8 {
    ((sector * 512 + at) / 512 + (sector * 512 + at) % 7) as u8
}

#[test]
fn a_device_is_started_in_order() {
    let (device, driver) = started();
    let inner = device.inner();
    assert_eq!(inner.statuses, [1, 3, 0xb, 0xf]);
    assert_eq!(inner.accepted, VERSION_1 | BLK_SIZE | FLUSH);
    assert_eq!((inner.num, inner.ready), (32, 1));
    assert!(inner.queue.iter().zip([16, 2, 4]).all(|(at, align)| at % align == 0));
    let want = Geometry { sectors: SECTORS as u64, sector_size: 512, is_read_only: false };
    assert_eq!(driver.geometry(), want);
    assert_eq!(driver.slots(), SLOTS);
}

#[test]
fn an_empty_place_and_a_wrong_device_are_told_apart() {
    let id = |change: fn(&mut Inner)| device_id(&Device::new(change));
    assert_eq!(id(|_| {}), Ok(Some(BLOCK_DEVICE)));
    assert_eq!(id(|device| device.id = 0), Ok(None));
    assert_eq!(id(|device| (device.id, device.version) = (0, 1)), Ok(None));
    assert!(id(|device| device.version = 1).is_err());
}

#[test]
fn a_device_that_cannot_be_used_is_given_up() {
    let failures: [fn(&mut Inner); 6] = [
        |device| device.offered &= !VERSION_1,
        |device| device.refuses = true,
        |device| device.num_max = 2,
        |device| device.ready = 1,
        |device| device.block_size = 8192,
        |device| device.capacity = u64::MAX,
    ];
    for change in failures {
        let device = Device::new(change);
        let started = Block::start(Arc::clone(&device), || panic!("memory for nothing"));
        assert!(started.is_err());
        let status = device.inner().status;
        assert_eq!(status & 0x84, 0x80, "the status is {status:#x}");
    }
    let device = Device::new(|_| {});
    assert!(Block::start(Arc::clone(&device), || Err("no memory")).is_err());
    assert_eq!(device.inner().status & 0x84, 0x80);
}

#[test]
fn a_short_queue_has_fewer_slots() {
    for (num_max, size, slots) in [(4, 4, 1), (16, 16, 5), (31, 16, 5), (32, 32, 10)] {
        let device = Device::new(|device| device.num_max = num_max);
        let driver = start(&device).unwrap();
        assert_eq!((device.inner().num, driver.slots()), (size, slots));
    }
    for num_max in 0..4 {
        let device = Device::new(|device| device.num_max = num_max);
        assert_eq!(start(&device).err(), Some("the device's queue is too short"));
        assert_eq!(device.inner().status & 0x84, 0x80);
    }
}

#[test]
fn sectors_are_written_and_read() {
    let _guard = setup();
    let (device, driver) = started();
    let mut buf = [0; 700];
    assert_eq!(answered(&device, &driver, || driver.read(3, 100, &mut buf)), Ok(()));
    assert!(buf.iter().enumerate().all(|(n, &got)| got == byte(3, 100 + n)));

    let data: [u8; 1024] = core::array::from_fn(|n| (n * 3) as u8);
    assert_eq!(answered(&device, &driver, || driver.write(62, &data)), Ok(()));
    assert_eq!(device.inner().disk[62 * 512..], data);
    assert_eq!(device.inner().disk[62 * 512 - 1], byte(61, 511));

    assert_eq!(answered(&device, &driver, || driver.flush()), Ok(()));
    assert_eq!(device.inner().flushes, 1);
    assert_eq!(driver.busy(), 0);
}

#[test]
fn larger_blocks_are_counted_in_units_of_512() {
    let _guard = setup();
    let device = Device::new(|device| device.block_size = 4096);
    let driver = start(&device).unwrap();
    let want = Geometry { sectors: 8, sector_size: 4096, is_read_only: false };
    assert_eq!(driver.geometry(), want);
    let mut buf = [0; 10];
    assert_eq!(answered(&device, &driver, || driver.read(2, 600, &mut buf)), Ok(()));
    assert!(buf.iter().enumerate().all(|(n, &got)| got == byte(16, 600 + n)));
    assert!(driver.write(1, &[0; 512]).is_err());
}

#[test]
fn a_read_only_device_and_one_without_flush() {
    let device = Device::new(|device| device.offered = VERSION_1 | RO);
    let driver = start(&device).unwrap();
    assert!(driver.geometry().is_read_only);
    assert_eq!(driver.flush(), Ok(()));
    assert_eq!(device.inner().notified, 0);
}

#[test]
fn nothing_past_the_end_is_asked_for() {
    let _guard = setup();
    let (device, driver) = started();
    let end = SECTORS as u64;
    for sector in [end, end - 1, u64::MAX] {
        assert_eq!(driver.write(sector, &[0; 1024]), Err(ERR_PAST_END));
        assert_eq!(driver.read(sector, 511, &mut [0; 2]), Err(ERR_PAST_END));
    }
    assert_eq!(device.inner().notified, 0);
}

#[test]
fn errors_of_the_device_come_back() {
    let _guard = setup();
    let (device, driver) = started();
    for (status, want) in [(1, ERR_IO), (2, ERR_UNKNOWN), (0xff, ERR_IO), (0, ERR_IO)] {
        let mut buf = [0x11; 512];
        let read = || driver.read(0, 0, &mut buf);
        assert_eq!(answered_as(Some(status), &device, &driver, read), Err(want));
        assert_eq!(buf, [0x11; 512]);
        assert_eq!(driver.busy(), 0);
    }
    let write = || driver.write(0, &[9; 512]);
    assert_eq!(answered_as(Some(1), &device, &driver, write), Err(ERR_IO));
    assert_eq!(answered(&device, &driver, || driver.read(0, 0, &mut [0; 512])), Ok(()));
}

#[test]
fn the_indexes_wrap() {
    let _guard = setup();
    let (device, driver) = started();
    driver.set_indexes(65530);
    device.set_indexes(65530);
    for n in 0..40u8 {
        let sector = u64::from(n) % 60;
        assert_eq!(answered(&device, &driver, || driver.write(sector, &[n; 512])), Ok(()));
        let mut buf = [0; 512];
        assert_eq!(answered(&device, &driver, || driver.read(sector, 0, &mut buf)), Ok(()));
        assert_eq!(buf, [n; 512]);
    }
    let inner = device.inner();
    assert_eq!((inner.available, inner.used), (74, 74));
}

/// A buffer that is used as the driver acknowledges an earlier one has no interrupt of
/// its own.
#[test]
fn an_answer_during_an_interrupt_is_not_missed() {
    let _guard = setup();
    let (device, driver) = started();
    let other = {
        let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
        move || {
            (device.inner().events, device.inner().finishes_at_ack) = (1, true);
            driver.interrupt();
            assert_eq!(device.inner().events, 0);
            assert!(!is_asleep(A), "the wakeup was lost");
        }
    };
    let read = || driver.read(5, 0, &mut [0; 512]);
    assert_eq!(preempt_after(usize::MAX, other, read).0, Ok(()));
}

/// The line falls whatever happens while the driver acknowledges, or before its interrupt
/// was enabled, so the next answer raises it and reaches who waits.
#[test]
fn the_line_falls_after_each_interrupt() {
    let _guard = setup();
    let read = |device: &Arc<Device>, driver: &Driver| {
        assert_eq!(answered(device, driver, || driver.read(5, 0, &mut [0; 512])), Ok(()));
    };

    let (device, driver) = started();
    device.inner().changes_at_ack = true;
    read(&device, &driver);
    read(&device, &driver);

    let (device, driver) = started();
    fresh_processes();
    let other = {
        let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
        move || {
            device.inner().finishes_at_ack = true;
            device.inner().raise(2);
            device.signal(&driver);
            assert!(!is_asleep(A), "the wakeup was lost");
        }
    };
    let first = || driver.read(5, 0, &mut [0; 512]);
    assert_eq!(preempt_after(usize::MAX, other, first).0, Ok(()));
    read(&device, &driver);

    let (device, driver) = started();
    device.inner().raise(2);
    device.inner().has_risen = false;
    driver.interrupt();
    read(&device, &driver);
}

/// The console is told of a device that needs a reset and of one whose used index is out
/// of range, which gives no answers.
#[test]
fn a_broken_device_is_told_of() {
    let _lock = lock_for_test();
    let (device, driver) = started();
    device.inner().raise(2);
    device.signal(&driver);
    assert_eq!(driver.told(), (false, false));
    device.inner().status |= 64;
    device.inner().raise(2);
    device.signal(&driver);
    assert_eq!(driver.told(), (true, false));

    let (device, driver) = started();
    let used = device.inner().queue[2];
    device.store(used + 2, &33u16.to_le_bytes());
    device.inner().raise(1);
    device.signal(&driver);
    assert_eq!(driver.told(), (false, true));
    assert_eq!(driver.busy(), 0);
}

/// The device answers at every point where an interrupt can come between the request and
/// the sleep, and after it.  Nothing would wake a process that slept after the answer.
#[test]
fn an_answer_before_the_sleep_is_not_missed() {
    let _guard = setup();
    let mut early = 0;
    for after in 0.. {
        fresh_processes();
        let (device, driver) = started();
        let has_returned = Rc::new(Cell::new(false));
        let answer = {
            let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
            let has_returned = Rc::clone(&has_returned);
            move || {
                device.look();
                if device.inner().taken.is_empty() {
                    let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
                    return at_next_switch(move || {
                        device.finish(0);
                        device.signal(&driver);
                    });
                }
                device.finish(0);
                device.signal(&driver);
                at_next_switch(move || {
                    let is_well = has_returned.get() || !is_asleep(A);
                    assert!(is_well, "asleep after the answer");
                });
            }
        };
        let mut buf = [0; 512];
        let read = || {
            let result = driver.read(5, 0, &mut buf);
            has_returned.set(true);
            result
        };
        let (result, was_cut) = preempt_after(after, answer, read);
        assert_eq!(result, Ok(()));
        assert_eq!(buf[..], (0..512).map(|n| byte(5, n)).collect::<Vec<_>>()[..]);
        assert_eq!(driver.busy(), 0);
        if !was_cut {
            break;
        }
        early += 1;
    }
    assert!(early > 3, "the request was hardly cut");
}

/// Two processes ask, and the device does the second one's request first: that wakes
/// neither the first nor gives it the other's data.
#[test]
fn answers_out_of_order_go_to_those_who_asked() {
    let _guard = setup();
    let (device, driver) = started();
    let mut buf = [0; 512];
    let other = {
        let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
        move || {
            run(B);
            let second = {
                let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
                move || {
                    device.finish(1);
                    device.signal(&driver);
                    assert!(is_asleep(A), "the wrong one was woken");
                    assert!(!is_asleep(B), "the right one was not woken");
                }
            };
            at_next_switch(second);
            let mut buf = [0; 512];
            assert_eq!(driver.read(9, 0, &mut buf), Ok(()));
            assert_eq!(buf[1], byte(9, 1));
            device.finish(0);
            device.signal(&driver);
            assert!(!is_asleep(A));
            mach().current.store(A, Ordering::Relaxed);
        }
    };
    let result = preempt_after(usize::MAX, other, || driver.read(4, 0, &mut buf)).0;
    assert_eq!((result, buf[1]), (Ok(()), byte(4, 1)));
    assert_eq!(driver.busy(), 0);
}

#[test]
fn an_interrupt_for_nothing_does_nothing() {
    let _guard = setup();
    let (device, driver) = started();
    driver.interrupt();
    device.inner().events = 3;
    driver.interrupt();
    assert_eq!(device.inner().events, 0);

    let strange = {
        let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
        move || {
            for id in [1, 3, 30, 31, u32::MAX] {
                let mut inner = device.inner();
                device.put_used(&mut inner, id, 1);
                drop(inner);
                driver.interrupt();
                assert!(is_asleep(A), "woken by a chain that is not its own");
            }
            device.finish(0);
            device.signal(&driver);
        }
    };
    let read = || driver.read(0, 0, &mut [0; 512]);
    assert_eq!(preempt_after(usize::MAX, strange, read).0, Ok(()));
}

/// A killed process sleeps on until the device has answered, with its slot, and then
/// gives it back.
#[test]
fn a_kill_does_not_take_a_slot_from_the_device() {
    let _guard = setup();
    let (device, driver) = started();
    let other = {
        let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
        move || {
            kill_for_test(A);
            assert!(is_asleep(A), "a killed process left its request");
            assert_eq!(driver.busy(), 1);
            device.finish(0);
            device.signal(&driver);
            assert!(!is_asleep(A));
        }
    };
    let mut buf = [0; 512];
    assert_eq!(preempt_after(usize::MAX, other, || driver.read(2, 0, &mut buf)).0, Ok(()));
    assert_eq!(driver.busy(), 0);
    run(B);
    let (next, waker) = (Arc::clone(&device), Arc::clone(&driver));
    let other = move || {
        next.finish(0);
        next.signal(&waker);
    };
    assert_eq!(preempt_after(usize::MAX, other, || driver.read(2, 0, &mut buf)).0, Ok(()));
}

/// Fill the only slot of a device with a request of [`A`], and run `other` as [`B`] then.
fn with_a_full_device(other: impl FnOnce(&Arc<Device>, &Driver) + 'static) {
    let device = Device::new(|device| device.num_max = 4);
    let driver = start(&device).unwrap();
    let as_b = {
        let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
        move || {
            run(B);
            other(&device, &driver);
            mach().current.store(A, Ordering::Relaxed);
        }
    };
    assert_eq!(preempt_after(usize::MAX, as_b, || driver.read(1, 0, &mut [0; 512])).0, Ok(()));
    assert_eq!(driver.busy(), 0);
}

/// The process that waits for a slot gets the one that is given back.
#[test]
fn a_slot_given_back_goes_to_who_waits() {
    let _guard = setup();
    let (device, driver) = started();
    driver.take_all();
    let other = {
        let (device, driver) = (Arc::clone(&device), Arc::clone(&driver));
        move || {
            assert!(is_asleep(A));
            driver.give(7);
            assert!(!is_asleep(A), "the wakeup was lost");
            run(A);
            at_next_switch(move || {
                device.finish(0);
                device.signal(&driver);
            });
        }
    };
    let read = || driver.read(5, 0, &mut [0; 512]);
    assert_eq!(preempt_after(usize::MAX, other, read).0, Ok(()));
    assert_eq!(driver.busy(), SLOTS - 1);
}

#[test]
fn a_wait_for_a_slot_ends_with_a_kill() {
    let _guard = setup();
    with_a_full_device(|device, driver| {
        at_next_switch(|| {
            assert!(is_asleep(B));
            kill_for_test(B);
            assert!(!is_asleep(B));
        });
        assert_eq!(driver.read(1, 0, &mut [0; 512]), Err(ERR_INTERRUPTED));
        assert_eq!((driver.busy(), device.inner().notified), (1, 1));
        device.finish(0);
        device.signal(&driver);
    });
}
