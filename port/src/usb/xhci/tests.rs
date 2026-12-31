//! The driver against a controller in memory, which does the other side of the
//! specification and fails the test when the driver breaks a rule of it.

mod devices;
mod files;
mod hubs;
mod model;

use std::alloc::{Layout, alloc, dealloc};
use std::boxed::Box;
use std::cell::{Cell, RefCell};
use std::collections::VecDeque;
use std::rc::Rc;
use std::sync::{Arc, Mutex, MutexGuard};

use super::driver::*;
use super::ring::{RING_LEN, STARTS, TRBS};
use crate::arch::{at_next_switch, preempt_after, preempt_next, set_test_monotonic_ns};
use crate::dma::{Registers, Shared};
use crate::mem::{PhysAddr, VirtRange};
use crate::proc::tests::{pop_ready, set_running};
use crate::proc::{Pid, State, kproc, lock_for_test, reset_for_test, with_table};
use crate::sleep::timer_tick;
use core::sync::atomic::{AtomicUsize, Ordering};

/// Where the registers of the model are.
const LEN: usize = 0x3000;
const OPERATIONAL: usize = 0x40;
const RUNTIME: usize = 0x1000;
const DOORBELLS: usize = 0x2000;
const PROTOCOLS: usize = 0x500;

const SLOTS: u32 = 8;
const PORTS: usize = 4;
const TICK_MS: u64 = 10;
const LIMITS: Limits = Limits { start_ns: 1_000, command_ms: 500, address_ms: 700, abort_ms: 300 };

/// The way a controller is lost.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Death {
    Gone,
    MemoryError,
    ControllerError,
    Halted,
}

const DEATHS: [(Death, &str); 4] = [
    (Death::Gone, ERR_GONE),
    (Death::MemoryError, ERR_MEMORY),
    (Death::ControllerError, ERR_INTERNAL),
    (Death::Halted, ERR_HALTED),
];

/// The model: what the controller is, how it behaves, and then its state.
#[derive(Default)]
struct Inner {
    version: u32,
    params1: u32,
    params2: u32,
    cparams1: u32,
    pagesize: u32,
    offsets: [u32; 2],
    protocol_major: u32,
    apart: u64,
    is_short_of_memory: bool,

    reads_table_early: bool,
    never_ready: bool,
    never_resets: bool,
    never_halts: bool,
    never_starts: bool,
    never_stops: bool,
    is_deaf: bool,
    is_mute: bool,

    /// Can't be kept from memory.
    stays_on: bool,
    hangs_on: Option<usize>,
    answers_at_abort: bool,
    code: u8,
    slot: u8,
    dies_at: Option<(usize, Death)>,

    /// Takes every new address of the ring of commands with a cycle state of 1.
    ignores_cycle: bool,

    /// Pending stays set until the driver clears it, as without MSI.
    keeps_pending: bool,

    /// Tells nothing of a command that it aborts.
    aborts_silently: bool,
    dies_at_start: Option<Death>,

    accesses: usize,
    death: Option<Death>,
    running: bool,
    resetting: u32,
    not_ready: u32,
    resets: usize,
    usbcmd: u32,
    config: u32,
    eint: bool,
    dcbaap: u64,
    crcr: u64,
    command_at: u64,
    command_cycle: u32,
    commands_run: bool,
    hanging: Option<u64>,
    aborts: usize,
    commands: usize,
    erstsz: u32,
    erstba: u64,
    erdp: u64,
    busy: bool,
    pending: bool,
    enabled: bool,
    imod: u32,
    table: u64,
    segment: u64,
    event_at: usize,
    event_cycle: u32,
    held: VecDeque<[u32; 4]>,
    is_full: bool,
    portsc: [u32; PORTS],
    messages: usize,
    cut_off: usize,
    wrote_same_erdp: usize,
    bus: model::Bus,
}

/// The memory that the driver and the model share, aligned to 64 KiB.
struct Memory(*mut u8, usize);

// SAFETY: the driver's lock and the model's order the accesses of threads.
unsafe impl Send for Memory {}
unsafe impl Sync for Memory {}

const MEMORY_LEN: usize = 0x6_0000;

impl Memory {
    fn layout() -> Layout {
        Layout::from_size_align(MEMORY_LEN, 0x1_0000).unwrap()
    }
}

impl Drop for Memory {
    fn drop(&mut self) {
        // SAFETY: `Device::new` allocated it with this layout.
        unsafe { dealloc(self.0, Self::layout()) };
    }
}

struct Device {
    inner: Mutex<Inner>,
    memory: Memory,

    /// How much of the memory the driver has been given.  The rest is out of bounds.
    given: AtomicUsize,
}

impl Device {
    fn new(change: impl FnOnce(&mut Inner)) -> Arc<Device> {
        let mut inner = Inner {
            version: 0x0100,
            params1: (PORTS as u32) << 24 | 2 << 8 | SLOTS,
            params2: 0x1800_0000,
            cparams1: (PROTOCOLS as u32 / 4) << 16 | 1,
            pagesize: 1,
            offsets: [DOORBELLS as u32, RUNTIME as u32],
            protocol_major: 2,
            apart: 0x70_0000_0000,
            code: 1,
            running: true,
            not_ready: 2,
            portsc: [0x2e1, 0x2a0, 0x2a0, 0x2a0],
            ..Inner::default()
        };
        change(&mut inner);
        inner.bus.slots = std::vec![model::Slot::default(); inner.slots() as usize + 1];
        // SAFETY: the layout has a size.
        let memory = Memory(unsafe { alloc(Memory::layout()) }, MEMORY_LEN);
        assert!(!memory.0.is_null());
        // SAFETY: the memory was just allocated with this size.
        unsafe { memory.0.write_bytes(0xa5, MEMORY_LEN) };
        Arc::new(Device { inner: Mutex::new(inner), memory, given: AtomicUsize::new(0) })
    }

    fn inner(&self) -> MutexGuard<'_, Inner> {
        self.inner.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
    }

    fn shared(&self, len: usize) -> Shared {
        assert!(len <= MEMORY_LEN, "the driver wants more memory than there is");
        let start = self.memory.0.expose_provenance();
        let physical = PhysAddr::new(self.inner().address(start, 0));
        self.given.store(len, Ordering::Relaxed);
        // SAFETY: the device keeps the memory for as long as the driver has the device.
        unsafe { Shared::new(VirtRange::with_len(start, len), physical) }
    }

    /// The word at the controller's address `address`.
    fn at(&self, inner: &Inner, address: u64) -> *mut u32 {
        let start = inner.address(self.memory.0.addr(), 0);
        let offset = address.checked_sub(start).expect("an address below the memory") as usize;
        assert!(offset + 4 <= self.given.load(Ordering::Relaxed), "an address above the memory");
        self.memory.0.wrapping_add(offset).cast()
    }

    fn load(&self, inner: &Inner, address: u64) -> u32 {
        // SAFETY: `at` gives a word of the memory, which nobody else uses now.
        unsafe { self.at(inner, address).read_volatile() }
    }

    fn load64(&self, inner: &Inner, address: u64) -> u64 {
        u64::from(self.load(inner, address + 4)) << 32 | u64::from(self.load(inner, address))
    }

    fn store(&self, inner: &Inner, address: u64, word: u32) {
        // SAFETY: as for `load`.
        unsafe { self.at(inner, address).write_volatile(word) };
    }

    /// Put an event in the ring, or hold it while that is full.
    fn event(&self, inner: &mut Inner, event: [u32; 4]) {
        let unread = inner.unread();
        if unread >= TRBS - 1 || !inner.held.is_empty() {
            inner.held.push_back(event);
            return;
        }
        if unread == TRBS - 2 {
            inner.held.push_back(event);
            inner.is_full = true;
            self.put(inner, [0, 0, 21 << 24, 37 << 10]);
        } else {
            self.put(inner, event);
        }
    }

    fn put(&self, inner: &mut Inner, [low, high, status, control]: [u32; 4]) {
        let at = inner.segment + 16 * inner.event_at as u64;
        for (n, word) in (0..).zip([low, high, status, control | inner.event_cycle]) {
            self.store(inner, at + 4 * n, word);
        }
        inner.event_at += 1;
        if inner.event_at == TRBS {
            inner.event_at = 0;
            inner.event_cycle ^= 1;
        }
        inner.signal();
    }

    fn command_event(&self, inner: &mut Inner, at: u64, code: u8, slot: u8) {
        let event = [at as u32, (at >> 32) as u32, u32::from(code) << 24, 33 << 10];
        let [low, high, status, control] = event;
        self.event(inner, [low, high, status, control | u32::from(slot) << 24]);
    }

    fn port_event(&self, port: u8) {
        self.event(&mut self.inner(), [u32::from(port) << 24, 0, 1 << 24, 34 << 10]);
    }

    fn inject(&self, event: [u32; 4]) {
        self.event(&mut self.inner(), event);
    }

    /// Do the commands on the ring.
    fn run_commands(&self, inner: &mut Inner) {
        while inner.hanging.is_none() && !inner.is_full {
            let at = inner.command_at;
            let words: [u32; 4] = core::array::from_fn(|n| self.load(inner, at + 4 * n as u64));
            if words[3] & 1 != inner.command_cycle {
                return;
            }
            let kind = words[3] >> 10 & 0x3f;
            match kind {
                6 => {
                    assert_eq!(words[3] & 2, 2, "the link doesn't turn the cycle over");
                    inner.command_at = u64::from(words[1]) << 32 | u64::from(words[0]);
                    inner.command_cycle ^= 1;
                    continue;
                }
                23 => {
                    assert_eq!((words[0], words[1], words[2], words[3] & !1), (0, 0, 0, 23 << 10))
                }
                _ => {}
            }
            inner.command_at += 16;
            inner.commands += 1;
            if inner.hangs_on == Some(inner.commands) {
                inner.hanging = Some(at);
                if matches!(kind, 11..=13) {
                    let input = u64::from(words[1]) << 32 | u64::from(words[0]);
                    let words = (0..33 * 16).map(|n| self.load(inner, input + 4 * n)).collect();
                    inner.bus.reading = Some((input, words));
                }
                return;
            }
            let (code, slot) = match kind {
                23 => (inner.code, inner.slot),
                _ => self.slot_command(inner, words),
            };
            self.command_event(inner, at, code, slot);
        }
    }

    /// Finish the command that hangs.
    fn finish_command(&self, code: u8) {
        let mut inner = self.inner();
        inner.bus.reading = None;
        let at = inner.hanging.take().expect("a command hangs");
        self.command_event(&mut inner, at, code, 0);
    }

    fn take_message(&self) -> bool {
        let mut inner = self.inner();
        let has_one = inner.messages > 0;
        inner.messages -= usize::from(has_one);
        has_one
    }

    fn kill(&self, death: Death) {
        self.inner().death = Some(death);
    }
}

impl Inner {
    fn address(&self, start: usize, offset: usize) -> u64 {
        if self.is_short_of_memory {
            return 0xffff_f000;
        }
        (start + offset) as u64 + self.apart
    }

    fn slots(&self) -> u32 {
        self.params1 & 0xff
    }

    /// The events that the driver hasn't released.
    fn unread(&self) -> usize {
        let read = (self.erdp - self.segment) as usize / 16;
        assert!(read < TRBS, "erdp is outside the ring");
        (self.event_at + TRBS - read) % TRBS
    }

    /// Interrupt, if the driver has allowed it.  The message goes when pending gets set.
    fn signal(&mut self) {
        if self.busy || !self.enabled || self.usbcmd & 4 == 0 || self.unread() == 0 {
            return;
        }
        assert_eq!(self.imod, 0);
        let is_edge = !self.pending;
        (self.busy, self.pending, self.eint) = (true, self.keeps_pending, true);
        self.messages += usize::from(is_edge && !self.is_mute);
    }

    /// Count an access, and die at the right one.
    fn count(&mut self) {
        self.accesses += 1;
        if let Some((at, death)) = self.dies_at
            && self.accesses == at
        {
            self.death = Some(death);
        }
    }

    fn status(&self) -> u32 {
        let halted = !self.running && !self.never_halts || self.death == Some(Death::Halted);
        u32::from(halted)
            | u32::from(self.death == Some(Death::MemoryError)) << 2
            | u32::from(self.death == Some(Death::ControllerError)) << 12
            | u32::from(self.eint) << 3
            | u32::from(self.never_ready || self.resetting + self.not_ready > 0) << 11
    }

    fn is_dead(&self) -> bool {
        self.death.is_some()
    }
}

impl Registers for Arc<Device> {
    fn read32(&self, reg: usize) -> u32 {
        assert!(reg.is_multiple_of(4) && reg < LEN, "a read of {reg:#x}");
        let mut inner = self.inner();
        inner.count();
        if inner.death == Some(Death::Gone) {
            return !0;
        }
        if inner.resetting > 0 && !inner.never_resets {
            inner.resetting -= 1;
        }
        const PORTSC_END: usize = OPERATIONAL + 0x400 + 16 * PORTS;
        match reg {
            0x00 => inner.version << 16 | OPERATIONAL as u32,
            0x04 => inner.params1,
            0x08 => inner.params2,
            0x10 => inner.cparams1,
            0x14 => inner.offsets[0] | 0b11,
            0x18 => inner.offsets[1] | 0b1_1111,
            0x500 => inner.protocol_major << 24 | 4 << 8 | 2,
            0x510 => 3 << 24 | 2,
            0x504 | 0x514 => 0x2042_5355,
            0x508 => 0x0201,
            0x518 => ((inner.params1 >> 24) - 2) << 8 | 3,
            0x40 => inner.usbcmd | u32::from(inner.resetting > 0) << 1,
            0x44 => {
                let status = inner.status();
                inner.not_ready -= u32::from(inner.not_ready > 0 && inner.resetting == 0);
                status
            }
            0x48 => inner.pagesize,
            0x58 => u32::from(inner.commands_run) << 3,
            0x78 => inner.config,
            0x440..PORTSC_END => inner.portsc[(reg - 0x440) / 16],
            0x1020 => 0x5550 | u32::from(inner.enabled) << 1 | u32::from(inner.pending),
            0x1028 => 0x00aa_0000 | inner.erstsz,
            0x1038 => inner.erdp as u32 | u32::from(inner.busy) << 3,
            _ => panic!("a read of {reg:#x}"),
        }
    }

    fn write32(&self, reg: usize, value: u32) {
        assert!(reg.is_multiple_of(4) && reg < LEN, "a write to {reg:#x}");
        let mut inner = self.inner();
        inner.count();
        if inner.is_dead() {
            return;
        }
        assert!(inner.resetting == 0 || inner.never_resets, "a write during the reset");
        assert_eq!(inner.not_ready, 0, "a write before the controller is ready");
        self.verify(&inner);
        if let Some((at, port, route, tells)) = inner.bus.unplugs_at
            && inner.accesses >= at
        {
            (inner.bus.unplugs_at, inner.bus.has_unplugged) = (None, true);
            self.unplug_from(&mut inner, port, route, tells);
        }
        let is_running = inner.running;
        let halves = |old: u64, low: usize| {
            if reg == low {
                old & !0xffff_ffff | u64::from(value)
            } else {
                old & 0xffff_ffff | u64::from(value) << 32
            }
        };
        match reg {
            0x40 if value & 2 != 0 => {
                assert!(!is_running && value & 1 == 0, "a reset while it runs");
                *inner = Inner {
                    resetting: 3,
                    not_ready: 2,
                    erstba: 0,
                    erstsz: 0,
                    resets: inner.resets + 1,
                    usbcmd: 0,
                    config: 0,
                    busy: false,
                    pending: false,
                    enabled: false,
                    eint: false,
                    imod: 4000,
                    ..core::mem::take(&mut *inner)
                };
            }
            0x40 => {
                assert_eq!(value & !(5 | inner.usbcmd), 0);
                inner.usbcmd = value;
                if value & 1 == 0 {
                    (inner.running, inner.commands_run) = (false, false);
                } else if !is_running && !inner.never_starts {
                    assert!(inner.resets == 1 && inner.enabled && inner.erstsz == 1);
                    assert_eq!(inner.config, 0xab00 | inner.slots());
                    let table = inner.table;
                    assert_eq!(table % 64, 0);
                    inner.segment = self.load64(&inner, table);
                    assert_eq!(self.load(&inner, table + 8), TRBS as u32);
                    assert_eq!(inner.segment % 0x1000, 0);
                    (inner.event_at, inner.event_cycle) = (0, 1);
                    assert_eq!(inner.erdp, inner.segment);
                    self.check_memory(&inner);
                    inner.running = true;
                    inner.death = inner.dies_at_start;
                    inner.command_at = inner.crcr & !0x3f;
                    inner.command_cycle = inner.crcr as u32 & 1;
                    for port in 1..=PORTS {
                        if inner.portsc[port - 1] & 1 != 0 {
                            let event = [(port as u32) << 24, 0, 1 << 24, 34 << 10];
                            self.event(&mut inner, event);
                        }
                    }
                }
            }
            0x44 => {
                assert_eq!(value, 8, "only this bit of the status is the driver's to clear");
                assert!(is_running);
                inner.eint = false;
            }
            0x5c if inner.commands_run => assert_eq!(value, 0),
            0x58 if inner.commands_run => {
                assert_eq!(value, 4, "only an abort while the ring runs");
                if inner.never_stops {
                    return;
                }
                inner.aborts += 1;
                inner.bus.reading = None;
                if let Some(at) = inner.hanging.take()
                    && !inner.aborts_silently
                {
                    let code = if inner.answers_at_abort { 1 } else { 25 };
                    self.command_event(&mut inner, at, code, 0);
                }
                inner.commands_run = false;
                let at = inner.command_at;
                self.command_event(&mut inner, at, 24, 0);
            }
            0x58 | 0x5c => {
                inner.crcr = halves(inner.crcr, 0x58);
                if reg == 0x58 {
                    assert_eq!(value & 0x3a, 0, "crcr holds no such address");
                } else {
                    inner.command_at = inner.crcr & !0x3f;
                    inner.command_cycle = inner.crcr as u32 & 1 | u32::from(inner.ignores_cycle);
                }
            }
            0x70 | 0x74 => {
                assert!(!is_running);
                inner.dcbaap = halves(inner.dcbaap, 0x70);
            }
            0x78 => {
                assert!(!is_running);
                inner.config = value | 0xab00;
            }
            0x440..0x480 => {
                assert!(is_running, "a port is written while the controller is halted");
                self.write_port(&mut inner, (reg - 0x440) / 16 + 1, value);
            }
            0x1020 => {
                assert_eq!(value & !3, 0x5550, "reserved bits of iman were changed");
                inner.enabled = value & 2 != 0;
                inner.pending &= value & 1 == 0;
            }
            0x1024 => inner.imod = value,
            0x1028 => {
                assert_eq!(value & !0xffff, 0x00aa_0000, "reserved bits of erstsz were changed");
                inner.erstsz = value & 0xffff;
            }
            0x1030 | 0x1034 => {
                assert!(!is_running);
                inner.erstba = halves(inner.erstba, 0x1030);
                if inner.erstsz > 0 && (reg == 0x1030) == inner.reads_table_early {
                    inner.table = inner.erstba;
                    let start = inner.address(self.memory.0.addr(), 0);
                    if !(start..start + self.memory.1 as u64).contains(&inner.table) {
                        inner.death = Some(Death::ControllerError);
                    }
                }
            }
            0x1038 | 0x103c => {
                let old = inner.erdp;
                inner.erdp = halves(old, 0x1038) & !0xf;
                if reg == 0x103c || !is_running {
                    return;
                }
                let clears = value & 8 != 0;
                let does_nothing = old == inner.erdp && !(inner.busy && clears);
                inner.wrote_same_erdp += usize::from(does_nothing);
                inner.busy &= !clears;
                inner.is_full = inner.unread() >= TRBS - 1;
                while !inner.is_full
                    && let Some(event) = inner.held.pop_front()
                {
                    let rest = core::mem::take(&mut inner.held);
                    self.event(&mut inner, event);
                    inner.held.extend(rest);
                }
                inner.signal();
                if inner.commands_run {
                    self.run_commands(&mut inner);
                }
            }
            DOORBELLS => {
                assert!(is_running && value == 0);
                if !inner.is_deaf {
                    inner.commands_run = true;
                    self.run_commands(&mut inner);
                }
            }
            0x2004..=0x2400 => {
                assert!(is_running && value & !0x1f == 0);
                self.ring(&mut inner, (reg - DOORBELLS) / 4, value);
            }
            _ => panic!("a write of {value:#x} to {reg:#x}"),
        }
    }

    fn barrier(&self) {
        core::sync::atomic::fence(Ordering::SeqCst);
        self.fence();
    }
}

impl Device {
    /// Check what the driver has put in memory when it starts the controller.
    fn check_memory(&self, inner: &Inner) {
        let count = (inner.params2 >> 21 & 0x1f) << 5 | inner.params2 >> 27;
        let page = 0x1000u64 << inner.pagesize.trailing_zeros();
        let array = self.load64(inner, inner.dcbaap);
        assert_eq!((inner.dcbaap % 64, array % 64), (0, 0));
        assert_eq!(array == 0, count == 0);
        let mut last = array;
        for n in 0..u64::from(count) {
            let buffer = self.load64(inner, array + 8 * n);
            assert!(buffer.is_multiple_of(page) && buffer >= last + page, "{buffer:#x}");
            assert!((0..page / 4).all(|word| self.load(inner, buffer + 4 * word) == 0));
            last = buffer;
        }
        assert!(
            (1..=u64::from(inner.slots())).all(|n| self.load64(inner, inner.dcbaap + 8 * n) == 0)
        );
        assert_eq!(inner.crcr & 0x3f, 1);
    }
}

impl Host for Arc<Device> {
    fn cut_off(&self) -> bool {
        self.inner().cut_off += 1;
        if let Some(look) = AT_CUT_OFF.take() {
            look();
        }
        !self.inner().stays_on
    }
}

std::thread_local! {
    /// What to do while the controller is being cut off.
    static AT_CUT_OFF: Cell<Option<Box<dyn FnOnce()>>> = const { Cell::new(None) };
}

type Driver = Arc<Controller<Arc<Device>>>;

/// Looks a few times, and doesn't wait.
fn wait(_: u64, done: &mut dyn FnMut() -> bool) -> bool {
    (0..10).any(|_| done())
}

fn start(device: &Arc<Device>) -> crate::Result<Driver> {
    let prepare = |device: &Arc<Device>, len| {
        let inner = device.inner();
        assert!(inner.is_dead() || !inner.running && inner.resets == 1);
        drop(inner);
        Ok(device.shared(len))
    };
    Controller::start(Arc::clone(device), LEN, LIMITS, &wait, prepare).map(Arc::new)
}

const A: Pid = 1;

/// A controller that runs, whose first events are taken, and process [`A`].
fn started(change: impl FnOnce(&mut Inner)) -> (MutexGuard<'static, ()>, Arc<Device>, Driver) {
    let guard = lock_for_test();
    fresh_process();
    let device = Device::new(change);
    let driver = start(&device).expect("the controller starts");
    take_messages(&device, &driver);
    (guard, device, driver)
}

fn fresh_process() {
    reset_for_test();
    set_test_monotonic_ns(0);
    NOW_MS.set(0);
    assert_eq!(kproc("a", |_| {}, 0), A);
    run_a();
}

/// Make [`A`], or who runs for it, this CPU's running process.
fn run_a() {
    while pop_ready().is_some() {}
    set_running(WHO.get());
}

fn is_asleep() -> bool {
    with_table(|table| table.procs[table.slot_of(WHO.get()).unwrap()].state == State::Sleeping)
}

type Hook = Option<(usize, Box<dyn FnOnce()>)>;
type LateHook = Option<(usize, usize, Box<dyn FnOnce()>)>;

std::thread_local! {
    /// What to do when [`A`] sleeps, after it has slept so many times.
    static AT_SWITCH: RefCell<Hook> = const { RefCell::new(None) };

    /// What to do once [`A`] has slept so many times and interrupts then came back on so
    /// often.
    static AFTER_SWITCH: Cell<LateHook> = const { Cell::new(None) };

    /// The process that runs, which is [`A`] but for a while.
    static WHO: Cell<Pid> = const { Cell::new(A) };
    static NOW_MS: Cell<u64> = const { Cell::new(0) };
}

fn take_messages(device: &Device, driver: &Driver) {
    while device.take_message() {
        driver.interrupt();
    }
}

/// What the machine does while [`A`] sleeps, until it is awake: the controller's interrupts
/// arrive, and time passes.  `more` has a turn at each tick.
fn pass_time(device: &Arc<Device>, driver: &Driver, more: &Rc<RefCell<dyn FnMut(u64)>>) {
    if let Some(look) = AT_SWITCH.with_borrow_mut(|hook| match hook {
        Some((0, _)) => hook.take().map(|(_, look)| look),
        Some((left, _)) => {
            *left -= 1;
            None
        }
        None => None,
    }) {
        look();
    }
    for _ in 0..2_000 {
        take_messages(device, driver);
        if !is_asleep() {
            break;
        }
        NOW_MS.set(NOW_MS.get() + TICK_MS);
        set_test_monotonic_ns(NOW_MS.get() * 1_000_000);
        device.end_resets();
        more.borrow_mut()(NOW_MS.get());
        timer_tick();
    }
    assert!(!is_asleep(), "nothing wakes the process");
    run_a();
    let (device, driver, more) = (Arc::clone(device), Arc::clone(driver), Rc::clone(more));
    let next = move || pass_time(&device, &driver, &more);
    match AFTER_SWITCH.take() {
        Some((1, after, other)) => preempt_next(after, || {
            other();
            at_next_switch(next);
        }),
        later => {
            AFTER_SWITCH.set(later.map(|(left, after, other)| (left - 1, after, other)));
            at_next_switch(next);
        }
    }
}

/// Run `op` as [`A`] in such a machine.
fn during<T>(
    device: &Arc<Device>,
    driver: &Driver,
    more: impl FnMut(u64) + 'static,
    op: impl FnOnce() -> T,
) -> T {
    let more: Rc<RefCell<dyn FnMut(u64)>> = Rc::new(RefCell::new(more));
    let (at_switch, its_driver) = (Arc::clone(device), Arc::clone(driver));
    at_next_switch(move || pass_time(&at_switch, &its_driver, &more));
    let result = op();
    at_next_switch(|| {});
    result
}

fn no_op(device: &Arc<Device>, driver: &Driver) -> crate::Result<Completion> {
    during(device, driver, |_| {}, || driver.command(Command::NO_OP))
}

const DONE: crate::Result<Completion> = Ok(Completion { code: SUCCESS, slot: 0 });

#[test]
fn a_controller_starts() {
    let device = Device::new(|_| {});
    let driver = start(&device).unwrap();
    assert!(device.inner().running);
    assert_eq!(device.inner().messages, 1);
    assert_eq!(driver.capabilities().slots, 8);
    driver.interrupt();
    assert_eq!(driver.counts(), Counts { interrupts: 1, ..Counts::default() });
    assert_eq!(driver.failure(), None);
}

/// Also one that is halted already, and one that reads the segment table as soon as it has
/// the low half of the address.
#[test]
fn other_controllers_start_too() {
    for change in [
        |inner: &mut Inner| inner.running = false,
        |inner: &mut Inner| inner.reads_table_early = true,
    ] {
        let device = Device::new(change);
        assert!(start(&device).is_ok());
    }
}

/// What a controller of RP1 says of itself on a Pi 500+, as the firmware leaves it: it runs,
/// and has a keyboard at its second port.
#[test]
fn a_controller_like_rp1s_starts_and_works() {
    let (_guard, device, driver) = started(|inner| {
        (inner.version, inner.params1) = (0x0110, 3 << 24 | 4 << 8 | 64);
        (inner.params2, inner.cparams1) = (2 << 27, inner.cparams1 | 1 << 3 | 1 << 2);
        (inner.usbcmd, inner.config) = (0xd, 0x1f);
        inner.portsc = [0x2a0, 0x0002_06e1, 0x2a0, 0];
        (inner.reads_table_early, inner.keeps_pending) = (true, true);
    });
    let capabilities = driver.capabilities();
    assert_eq!((capabilities.version, capabilities.context_size), (0x0110, 64));
    assert_eq!((capabilities.slots, capabilities.scratchpads), (64, 2));
    assert_eq!(during(&device, &driver, |_| {}, || driver.test(2 * TRBS)), Ok(()));
    assert_eq!((driver.counts().found_late, driver.counts().dropped), (0, 0));
}

#[test]
fn scratchpads_of_any_page_size_are_given() {
    for (params2, pagesize) in [(0, 1), (5 << 27, 1), (3 << 27, 0b10), (1 << 27, 0b100), (0, 4)] {
        let device = Device::new(|inner| (inner.params2, inner.pagesize) = (params2, pagesize));
        assert!(start(&device).is_ok(), "{params2:#x} {pagesize}");
    }
    let device = Device::new(|inner| inner.params2 = 0x1f << 21 | 0x1f << 27);
    assert!(start(&device).is_err_and(|err| err.contains("scratchpads")));
}

#[test]
fn a_controller_that_cannot_be_used_is_refused() {
    type Change = fn(&mut Inner);
    let changes: [(Change, &str); 14] = [
        (|inner| inner.never_ready = true, "get ready"),
        (|inner| inner.never_halts = true, "halt"),
        (|inner| inner.never_resets = true, "reset"),
        (|inner| inner.never_starts = true, "start"),
        (|inner| inner.protocol_major = 3, "usb 2 ports"),
        (|inner| inner.cparams1 = 1, "usb 2 ports"),
        (|inner| inner.pagesize = 0, "page size"),
        (|inner| inner.offsets[0] = LEN as u32 - 32, "beyond"),
        (|inner| inner.offsets[1] = LEN as u32 - 32, "beyond"),
        (|inner| inner.offsets = [0xffff_fffc; 2], "beyond"),
        (|inner| inner.offsets[0] = 0, "overlap"),
        (|inner| inner.offsets[1] = 0, "overlap"),
        (|inner| inner.death = Some(Death::Gone), "length"),
        (|inner| inner.cparams1 &= !1, "address"),
    ];
    for (change, why) in changes {
        let device = Device::new(change);
        let err = start(&device).err().expect(why);
        assert!(err.contains(why), "{err} is not of {why}");
        let inner = device.inner();
        assert_eq!(inner.cut_off, usize::from(inner.never_starts), "{why}");
        assert!(!inner.running || inner.never_ready || inner.never_halts || inner.resets == 0);
    }
    let low = Device::new(|inner| (inner.cparams1, inner.is_short_of_memory) = (0x140 << 16, true));
    assert!(start(&low).is_err_and(|err| err.contains("address")));
    assert!(start_with_len(&Device::new(|_| {}), 0x400).is_err_and(|err| err.contains("beyond")));
}

fn start_with_len(device: &Arc<Device>, len: usize) -> crate::Result<()> {
    let prepare = |_: &Arc<Device>, _| panic!("memory for a controller that can't be used");
    Controller::start(Arc::clone(device), len, LIMITS, &wait, prepare).map(|_| ())
}

/// The machine fails in the one step that is its own, or gives memory that won't do.
#[test]
fn a_failed_allocation_leaves_the_controller_halted() {
    type Prepare = fn(&Arc<Device>, usize) -> crate::Result<Shared>;
    let starts: [Prepare; 3] = [
        |_, _| Err("no memory"),
        |device, len| Ok(device.shared(len - 1)),
        |device, len| {
            device.inner().apart += 0x800;
            Ok(device.shared(len))
        },
    ];
    for prepare in starts {
        let device = Device::new(|_| {});
        let result = Controller::start(Arc::clone(&device), LEN, LIMITS, &wait, prepare);
        assert!(result.is_err());
        let inner = device.inner();
        assert!(!inner.running && !inner.enabled && inner.dcbaap == 0 && inner.crcr == 0);
    }
}

#[test]
fn ports_without_power_get_it() {
    let device = Device::new(|inner| inner.portsc = [0xa0, 0x002a_02a1, 0xa0, 0xa0]);
    start(&device).unwrap();
    assert_eq!(device.inner().portsc, [0x2a0, 0x002a_02a1, 0xa0, 0xa0]);
}

#[test]
fn commands_complete_by_interrupt_round_the_rings() {
    let (_guard, device, driver) = started(|_| {});
    let count = if cfg!(miri) { 600 } else { 10_000 };
    let before = driver.counts();
    assert_eq!(during(&device, &driver, |_| {}, || driver.test(count)), Ok(()));
    let expected = Counts { interrupts: before.interrupts + count, ..before };
    assert_eq!(driver.counts(), expected);
    assert_eq!((device.inner().commands, NOW_MS.get()), (count, 0));
    assert_eq!(device.inner().wrote_same_erdp, 0);
}

/// The interrupt comes wherever interrupts come back on, from before the command's
/// process has gone to sleep to after that.
#[test]
fn a_completion_is_not_missed_wherever_the_interrupt_comes() {
    let (_guard, device, driver) = started(|_| {});
    let mut early = 0;
    for after in 0..12 {
        let (at_switch, its_driver) = (Arc::clone(&device), Arc::clone(&driver));
        let other = move || {
            take_messages(&at_switch, &its_driver);
            if is_asleep() {
                panic!("the wakeup was lost");
            }
            let none: Rc<RefCell<dyn FnMut(u64)>> = Rc::new(RefCell::new(|_| {}));
            run_a();
            at_next_switch(move || pass_time(&at_switch, &its_driver, &none));
        };
        let (result, was_early) = preempt_after(after, other, || driver.command(Command::NO_OP));
        at_next_switch(|| {});
        take_messages(&device, &driver);
        assert_eq!(result, DONE, "{after}");
        early += usize::from(was_early);
    }
    assert!(early > 2);
    assert_eq!((driver.counts().found_late, NOW_MS.get()), (0, 0));
}

/// The errors of a command come back with it, and a slot that isn't there is refused.
#[test]
fn a_command_gives_what_the_controller_says() {
    let (_guard, device, driver) = started(|_| {});
    for (code, slot) in [(9, 0), (1, 8), (5, 3)] {
        (device.inner().code, device.inner().slot) = (code, slot);
        assert_eq!(no_op(&device, &driver), Ok(Completion { code, slot }));
    }
    assert!(driver.test(0).is_ok());
    let refused = during(&device, &driver, |_| {}, || driver.test(1));
    assert!(refused.is_err_and(|err| err.contains("refuses")));
    device.inner().slot = 9;
    assert!(no_op(&device, &driver).is_err_and(|err| err.contains("slot")));
}

/// Interrupts for nothing do nothing, and a position isn't told twice.
#[test]
fn spurious_interrupts_do_nothing() {
    let (_guard, device, driver) = started(|_| {});
    let before = driver.counts();
    for _ in 0..5 {
        driver.interrupt();
    }
    assert_eq!(driver.counts(), Counts { interrupts: before.interrupts + 5, ..before });
    assert_eq!(device.inner().wrote_same_erdp, 0);
    assert_eq!(no_op(&device, &driver), DONE);
}

/// The controller interrupts for an event that was found and released just before.  It
/// waits for the driver to say that it is done, or it never interrupts again.
#[test]
fn an_interrupt_for_an_event_already_taken_does_not_block_the_next() {
    let (_guard, device, driver) = started(|_| {});
    device.inner().busy = true;
    driver.interrupt();
    assert_eq!(no_op(&device, &driver), DONE);
    assert_eq!((NOW_MS.get(), driver.counts().found_late), (0, 0));
}

/// A message that never comes delays the command until the process looks itself.
#[test]
fn a_lost_interrupt_only_delays() {
    let (_guard, device, driver) = started(|_| {});
    device.inner().is_mute = true;
    for n in 1..=3 {
        assert_eq!(no_op(&device, &driver), DONE);
        assert_eq!((driver.counts().found_late, NOW_MS.get()), (n, n as u64 * LOOK_MS));
    }
    let result = during(&device, &driver, |_| {}, || driver.test(1));
    assert!(result.is_err_and(|err| err.contains("without an interrupt")));
}

/// An interrupt that is only late is waited for, however late it is.
#[test]
fn a_late_interrupt_is_no_error_of_the_test() {
    let (_guard, device, driver) = started(|_| {});
    device.inner().is_mute = true;
    let its_driver = Arc::clone(&driver);
    let late = move |now: u64| {
        if now.is_multiple_of(LOOK_MS + 70) {
            its_driver.interrupt();
        }
    };
    assert_eq!(during(&device, &driver, late, || driver.test(3)), Ok(()));
    assert!(driver.counts().found_late > 0);
}

/// The driver hears nothing while the ring fills up, and the controller waits for room.
#[test]
fn a_full_event_ring_loses_nothing() {
    let (_guard, device, driver) = started(|_| {});
    for _ in 0..2 * TRBS {
        device.inject([0, 0, 0, 32 << 10]);
    }
    device.port_event(1);
    assert_eq!(device.inner().unread(), TRBS - 1);
    device.inner().portsc[1] |= 1 << 17;
    let its_device = Arc::clone(&device);
    assert_eq!(no_op(&its_device, &driver), DONE);
    let counts = driver.counts();
    assert_eq!(counts.dropped, 2 * TRBS);
    assert!(counts.full >= 1);
    assert!(device.inner().held.is_empty());
    let mut map = [0];
    let read = || driver.read_changes(&mut map);
    assert_eq!(during(&device, &driver, |_| {}, read), Ok(1));
    assert_eq!(map, [1 << 2], "a full ring may have lost the event of any port");
    assert_eq!(no_op(&device, &driver), DONE);
}

/// Events that name nothing the driver has, with every field at its worst.
#[test]
fn events_for_what_is_gone_are_dropped_and_counted() {
    let (_guard, device, driver) = started(|_| {});
    let events = [
        [!0, !0, !0, 32 << 10 | 0xffff_0000],
        [!0, !0, 1 << 24, 33 << 10 | 0xffff_0000],
        [0, 0, 1 << 24, 33 << 10],
        [0, 0, !0, 33 << 10],
        [0xff00_0000, 0, 1 << 24, 34 << 10],
        [0, 0, 1 << 24, 34 << 10],
        [5 << 24, 0, 1 << 24, 34 << 10],
        [!0, !0, !0, 37 << 10],
        [!0, !0, !0, 0x3f << 10],
        [0, 0, 0, 0],
    ];
    for event in events {
        device.inject(event);
    }
    take_messages(&device, &driver);
    assert_eq!(driver.counts().dropped, events.len());
    assert_eq!(changed(&driver), []);
    let old = {
        assert_eq!(no_op(&device, &driver), DONE);
        device.inner().command_at - 16
    };
    device.command_event(&mut device.inner(), old, 1, 0);
    take_messages(&device, &driver);
    assert_eq!(driver.counts().dropped, events.len() + 1);
    assert_eq!(no_op(&device, &driver), DONE);
}

/// The completion of an old command comes while another one waits.
#[test]
fn a_completion_for_another_command_ends_no_wait() {
    let (_guard, device, driver) = started(|inner| inner.hangs_on = Some(2));
    assert_eq!(no_op(&device, &driver), DONE);
    let its_device = Arc::clone(&device);
    let answer = move |now| {
        let mut inner = its_device.inner();
        let old = inner.command_at - 32;
        if now == TICK_MS {
            its_device.command_event(&mut inner, old, 5, 0);
        }
        drop(inner);
        if now == 3 * TICK_MS {
            its_device.finish_command(1);
        }
    };
    assert_eq!(during(&device, &driver, answer, || driver.command(Command::NO_OP)), DONE);
    assert_eq!((NOW_MS.get(), driver.counts().dropped), (3 * TICK_MS, 1));
}

/// The ports that have changes, without waiting.
fn changed(driver: &Driver) -> std::vec::Vec<u8> {
    let has_changed = |port: &u8| driver.port_status(*port).is_ok_and(|status| status[2] != 0);
    (1..=PORTS as u8).filter(has_changed).collect()
}

/// Wherever in the ring it happens, and also where the next command is round the end.
#[test]
fn a_command_that_hangs_is_aborted_and_the_next_one_works() {
    for before in [0, 1, 2, 3, 4, TRBS - 6, TRBS - 5, TRBS - 4, TRBS - 3, TRBS - 2, TRBS - 1, TRBS]
    {
        let (_guard, device, driver) = started(|_| {});
        for _ in 0..before {
            assert_eq!(no_op(&device, &driver), DONE);
        }
        device.inner().hangs_on = Some(before + 1);
        assert_eq!(no_op(&device, &driver), Err(ERR_TIMEOUT));
        assert_eq!(NOW_MS.get(), LIMITS.command_ms, "{before}");
        assert_eq!(no_op(&device, &driver), DONE, "{before}");
        assert_eq!((device.inner().commands, driver.failure()), (before + 2, None));
        assert_eq!(driver.counts().dropped, 0);
    }
}

/// Neither the abort's own event nor its interrupt comes.
#[test]
fn an_abort_without_an_interrupt_works() {
    let (_guard, device, driver) = started(|inner| inner.hangs_on = Some(1));
    device.inner().is_mute = true;
    assert_eq!(no_op(&device, &driver), Err(ERR_TIMEOUT));
    device.inner().is_mute = false;
    assert_eq!(no_op(&device, &driver), DONE);
}

/// The controller never hears the doorbell, so its ring of commands isn't running, and the
/// abort finds nothing to stop.
#[test]
fn a_command_that_was_not_heard_is_not_done_later() {
    let (_guard, device, driver) = started(|inner| inner.is_deaf = true);
    assert_eq!(no_op(&device, &driver), Err(ERR_TIMEOUT));
    device.inner().is_deaf = false;
    assert_eq!(no_op(&device, &driver), DONE);
    assert_eq!(device.inner().commands, 1);
}

#[test]
fn a_command_that_finishes_as_it_is_aborted_has_worked() {
    let change = |inner: &mut Inner| (inner.hangs_on, inner.answers_at_abort) = (Some(1), true);
    let (_guard, device, driver) = started(change);
    assert_eq!(no_op(&device, &driver), DONE);
    assert_eq!(no_op(&device, &driver), DONE);
}

#[test]
fn a_command_may_finish_just_in_time() {
    let (_guard, device, driver) = started(|inner| inner.hangs_on = Some(1));
    let its_device = Arc::clone(&device);
    let finish = move |now| {
        if now == LIMITS.command_ms - TICK_MS {
            its_device.finish_command(1);
        }
    };
    assert_eq!(during(&device, &driver, finish, || driver.command(Command::NO_OP)), DONE);
    assert_eq!(driver.counts().found_late, 0);
}

#[test]
fn a_controller_that_does_not_stop_its_commands_has_failed() {
    let change = |inner: &mut Inner| (inner.hangs_on, inner.never_stops) = (Some(1), true);
    let (_guard, device, driver) = started(change);
    assert_eq!(no_op(&device, &driver), Err(ERR_STUCK));
    assert_eq!(NOW_MS.get(), LIMITS.command_ms + LIMITS.abort_ms);
    assert_eq!(device.inner().cut_off, 1);
    assert!(!device.inner().running);
    assert_eq!(no_op(&device, &driver), Err(ERR_STUCK));
    assert_eq!(NOW_MS.get(), LIMITS.command_ms + LIMITS.abort_ms);
}

/// It dies while a command waits, and is noticed with an interrupt and without one.
#[test]
fn a_dead_controller_fails_who_waits_and_stays_failed() {
    for (death, why) in DEATHS {
        for has_interrupt in [false, true] {
            let (_guard, device, driver) = started(|inner| inner.hangs_on = Some(1));
            let (its_device, its_driver) = (Arc::clone(&device), Arc::clone(&driver));
            let kill = move |now| {
                if now == TICK_MS {
                    its_device.kill(death);
                    if has_interrupt {
                        its_driver.interrupt();
                    }
                }
            };
            let result = during(&device, &driver, kill, || driver.command(Command::NO_OP));
            assert_eq!(result, Err(why));
            assert_eq!(NOW_MS.get(), if has_interrupt { TICK_MS } else { LOOK_MS });
            assert_eq!(device.inner().cut_off, 1);

            let accesses = device.inner().accesses;
            device.inner().death = None;
            driver.interrupt();
            assert_eq!(no_op(&device, &driver), Err(why));
            assert_eq!((driver.failure(), device.inner().cut_off), (Some(why), 1));
            assert_eq!(device.inner().accesses, accesses, "a dead controller was touched");
        }
    }
}

/// It dies at each access in turn, from the first of its start to the last of two
/// commands, of which one is aborted.  Everything ends, in an error or in a success that
/// came first.
#[test]
fn a_controller_may_die_at_any_access() {
    let _guard = lock_for_test();
    for (death, _) in DEATHS {
        let mut at = 1;
        loop {
            fresh_process();
            let device = Device::new(|inner| {
                (inner.hangs_on, inner.dies_at) = (Some(1), Some((at, death)));
            });
            if let Ok(driver) = start(&device) {
                let results = [(); 3].map(|()| no_op(&device, &driver));
                let limit = LIMITS.command_ms + LIMITS.abort_ms + 3 * LOOK_MS;
                assert!(NOW_MS.get() <= limit, "{death:?} at {at}: {} ms", NOW_MS.get());
                if !device.inner().is_dead() {
                    assert_eq!(results, [Err(ERR_TIMEOUT), DONE, DONE]);
                    break;
                }
                assert!(driver.failure().is_none_or(|_| device.inner().cut_off == 1));
                let last = no_op(&device, &driver);
                assert!(last.is_err() && driver.failure().is_some(), "{death:?} at {at}");
                assert_eq!(device.inner().cut_off, 1, "{death:?} at {at}");
            }
            at += if cfg!(miri) { 7 } else { 1 };
        }
        assert!(at > 60, "{at}");
    }
}

/// Handlers on several CPUs at once take each event once.
#[test]
fn handlers_can_run_at_the_same_time() {
    let (_guard, device, driver) = started(|_| {});
    let rounds = if cfg!(miri) { 3 } else { 50 };
    for round in 1..=rounds {
        for _ in 0..200 {
            device.inject([0, 0, 0, 32 << 10]);
        }
        std::thread::scope(|scope| {
            for cpu in 0..3 {
                let driver = &driver;
                scope.spawn(move || {
                    crate::arch::set_test_cpu_id(cpu);
                    (0..4).for_each(|_| driver.interrupt());
                });
            }
        });
        assert_eq!(driver.counts().dropped, 200 * round);
    }
    take_messages(&device, &driver);
    assert_eq!(no_op(&device, &driver), DONE);
}

#[test]
fn the_rings_are_a_page_each() {
    assert_eq!((RING_LEN, TRBS), (4096, 256));
}

/// Every place of the ring, in a lap of either cycle state, and what the laps after it find.
/// Each command is run once, and none that is old.
#[test]
fn after_an_abort_at_any_place_the_next_laps_work() {
    const LAP: usize = TRBS - 1;
    let step = if cfg!(miri) { 101 } else { 1 };
    for before in (0..2 * LAP).step_by(step) {
        let (_guard, device, driver) = started(|inner| inner.ignores_cycle = before % 2 == 0);
        let test = |count| during(&device, &driver, |_| {}, || driver.test(count));
        assert_eq!(test(before), Ok(()));
        device.inner().hangs_on = Some(before + 1);
        assert_eq!(no_op(&device, &driver), Err(ERR_TIMEOUT), "{before}");
        for lap in 1..=3 {
            assert_eq!(test(LAP), Ok(()), "{before}, lap {lap}");
            assert_eq!(device.inner().commands, before + 1 + lap * LAP, "{before}, lap {lap}");
        }
        assert_eq!((driver.counts().dropped, NOW_MS.get()), (0, LIMITS.command_ms));
    }
}

/// Without a completion the driver can't know what is still to come for each of these.  So
/// no two may be at one place, and no late completion ends the wait of another command.
#[test]
fn commands_given_up_in_a_row_never_share_a_place() {
    for before in [0, 3, 250, TRBS - 2] {
        let (_guard, device, driver) = started(|inner| inner.aborts_silently = true);
        for _ in 0..before {
            assert_eq!(no_op(&device, &driver), DONE);
        }
        let mut places = std::vec::Vec::new();
        for n in 1..=STARTS {
            let next = device.inner().commands + 1;
            device.inner().hangs_on = Some(next);
            let (its_device, late) = (Arc::clone(&device), places.clone());
            let place = Rc::new(Cell::new(0));
            let its_place = Rc::clone(&place);
            let tell_late = move |_| {
                let mut inner = its_device.inner();
                if let Some(at) = inner.hanging
                    && its_place.replace(at) == 0
                {
                    late.iter().for_each(|old| its_device.command_event(&mut inner, *old, 1, 0));
                }
            };
            let result = during(&device, &driver, tell_late, || driver.command(Command::NO_OP));
            assert_eq!(result, Err(if n < STARTS { ERR_TIMEOUT } else { ERR_SILENT }), "{n}");
            assert!(!places.contains(&place.get()), "{n}");
            places.push(place.get());
        }
        assert_eq!((driver.failure(), device.inner().cut_off), (Some(ERR_SILENT), 1));
    }
}

/// One completion that is matched makes room for as many again.
#[test]
fn a_controller_that_finishes_some_commands_has_not_failed() {
    let (_guard, device, driver) = started(|inner| inner.aborts_silently = true);
    for _ in 0..3 {
        for _ in 1..STARTS {
            let next = device.inner().commands + 1;
            device.inner().hangs_on = Some(next);
            assert_eq!(no_op(&device, &driver), Err(ERR_TIMEOUT));
        }
        assert_eq!(no_op(&device, &driver), DONE);
    }
}

/// Where the message goes only when pending gets set, one miss would end them all.
#[test]
fn pending_is_cleared_for_the_next_interrupt() {
    let (_guard, device, driver) = started(|inner| inner.keeps_pending = true);
    assert_eq!(during(&device, &driver, |_| {}, || driver.test(3)), Ok(()));
    assert_eq!((driver.counts().found_late, NOW_MS.get()), (0, 0));
}

/// While the controller is being cut off, others can see that it has failed, but not that
/// it is off, and the process still sleeps.
#[test]
fn a_controller_is_cut_off_only_when_the_machine_says_so() {
    for stays_on in [false, true] {
        let change = |inner: &mut Inner| (inner.hangs_on, inner.stays_on) = (Some(1), stays_on);
        let (_guard, device, driver) = started(change);
        let its_driver = Arc::clone(&driver);
        let was_called = Rc::new(Cell::new(false));
        let call = Rc::clone(&was_called);
        AT_CUT_OFF.set(Some(Box::new(move || {
            assert_eq!(its_driver.failure(), Some(ERR_MEMORY));
            assert!(!its_driver.is_cut_off() && is_asleep());
            call.set(true);
        })));
        let (its_device, its_driver) = (Arc::clone(&device), Arc::clone(&driver));
        let kill = move |now| {
            if now == TICK_MS {
                its_device.kill(Death::MemoryError);
                its_driver.interrupt();
            }
        };
        assert!(!driver.is_cut_off());
        let result = during(&device, &driver, kill, || driver.command(Command::NO_OP));
        assert_eq!((result, was_called.get()), (Err(ERR_MEMORY), true));
        assert_eq!(driver.is_cut_off(), !stays_on);
    }
}

/// The machine says so later, or while it is still being asked.
#[test]
fn a_controller_can_be_confirmed_to_be_cut_off_later() {
    for is_at_once in [false, true] {
        let (_guard, device, driver) = started(|inner| inner.stays_on = true);
        driver.confirm_cut_off();
        assert!(!driver.is_cut_off(), "it hasn't failed");
        if is_at_once {
            let its_driver = Arc::clone(&driver);
            AT_CUT_OFF.set(Some(Box::new(move || its_driver.confirm_cut_off())));
        }
        device.kill(Death::MemoryError);
        driver.interrupt();
        assert_eq!(driver.is_cut_off(), is_at_once);
        driver.confirm_cut_off();
        assert!(driver.is_cut_off());
        assert_eq!(driver.failure(), Some(ERR_MEMORY));
    }
}

/// It runs, and says at once that it has failed.
#[test]
fn a_controller_that_fails_as_it_starts_is_cut_off() {
    for (death, why) in DEATHS.into_iter().filter(|(death, _)| *death != Death::Halted) {
        let device = Device::new(|inner| inner.dies_at_start = Some(death));
        let err = start(&device).err();
        assert!(err == Some(why) || death == Death::Gone && err.is_some(), "{err:?}");
        assert_eq!(device.inner().cut_off, 1);
    }
}

/// The last look of the process finds the completion, and nothing is aborted.
#[test]
fn a_completion_found_at_the_limit_is_in_time() {
    let (_guard, device, driver) = started(|inner| inner.hangs_on = Some(1));
    device.inner().is_mute = true;
    let its_device = Arc::clone(&device);
    let finish = move |now| {
        if now == LIMITS.command_ms - TICK_MS {
            its_device.finish_command(1);
        }
    };
    assert_eq!(during(&device, &driver, finish, || driver.command(Command::NO_OP)), DONE);
    assert_eq!((device.inner().aborts, NOW_MS.get()), (0, LIMITS.command_ms));
}

/// One call takes a ring of events, for which it has to make room half way, and no more
/// while they keep coming.
#[test]
fn one_interrupt_takes_one_ring_of_events() {
    let (_guard, device, driver) = started(|_| {});
    for _ in 0..4 * TRBS {
        device.inject([0, 0, 0, 32 << 10]);
    }
    driver.interrupt();
    let counts = driver.counts();
    assert_eq!(counts.dropped + counts.full, TRBS);
}

/// The room was given half way, and isn't given again.
#[test]
fn half_a_ring_of_events_is_released_once() {
    let (_guard, device, driver) = started(|_| {});
    for _ in 0..TRBS / 2 {
        device.inject([0, 0, 0, 32 << 10]);
    }
    device.inner().busy = false;
    driver.interrupt();
    assert_eq!((driver.counts().dropped, device.inner().unread()), (TRBS / 2, 0));
    assert_eq!(device.inner().wrote_same_erdp, 0);
}

/// It dies while the abort is waited for.
#[test]
fn a_controller_that_failed_is_not_touched_by_the_abort() {
    for (death, why) in DEATHS {
        let change = |inner: &mut Inner| (inner.hangs_on, inner.never_stops) = (Some(1), true);
        let (_guard, device, driver) = started(change);
        let (its_device, its_driver) = (Arc::clone(&device), Arc::clone(&driver));
        let accesses = Rc::new(Cell::new(0));
        let at_death = Rc::clone(&accesses);
        let kill = move |now| {
            if now == LIMITS.command_ms + TICK_MS {
                its_device.kill(death);
                its_driver.interrupt();
                at_death.set(its_device.inner().accesses);
            }
        };
        let result = during(&device, &driver, kill, || driver.command(Command::NO_OP));
        assert_eq!(result, Err(why));
        assert_eq!(device.inner().accesses, accesses.get(), "{death:?}");
        assert_eq!(device.inner().cut_off, 1);
    }
}
