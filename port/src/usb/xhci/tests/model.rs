//! What the model controller does with slots, endpoints and ports, and the devices that can be
//! plugged into it.
//!
//! It fails the test when the driver writes to a context or to a TRB that is the
//! controller's, uses memory for two things at once, rings the doorbell of a slot or an
//! endpoint that is off, lets a slot go with a transfer still queued, or takes the contexts of
//! a slot away that it hasn't let go.

use std::collections::{BTreeMap, VecDeque};
use std::vec::Vec;

use super::{Death, Device, Inner, NOW_MS, PORTS};

/// The states of an endpoint, as in a context.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub(super) enum EndState {
    #[default]
    Disabled,
    Running,
    Halted,
    Stopped,
    Error,
}

/// An endpoint as the controller knows it.
#[derive(Clone, Default)]
pub(super) struct End {
    pub state: EndState,
    pub kind: u32,
    pub max_packet: u32,
    pub interval: u32,
    pub at: u64,
    pub cycle: u32,

    /// The TRBs that it has seen and not finished.
    pub seen: Vec<(u64, [u32; 4])>,

    /// The data toggle of the next packet.
    pub toggle: bool,

    /// What the driver's last two barriers have made certain, the later one last: how many
    /// TRBs are given from the next on, and whether the one after the next is.
    pub fenced: [(usize, bool); 2],
}

/// How far a slot is.
#[derive(Clone, Copy, Debug, Default, PartialEq, PartialOrd)]
pub(super) enum SlotState {
    #[default]
    Off,
    Enabled,
    Default,
    Addressed,
    Configured,
}

#[derive(Clone, Default)]
pub(super) struct Slot {
    pub state: SlotState,
    pub port: usize,
    pub context: u64,

    /// What the controller has written to its context.
    pub written: Vec<u32>,
    pub ends: BTreeMap<u32, End>,
}

/// What is plugged into a port.
#[derive(Clone)]
pub(super) struct Gadget {
    /// The speed's ID.
    pub speed: u32,
    pub descriptor: [u8; 18],

    /// Has an address, at which it was reached since its port's last reset.
    pub is_addressed: bool,

    /// When it has recovered from its reset or from being given an address.
    pub ready_ms: u64,
    pub configuration: u16,

    /// Answers nothing, so that a transfer never ends.
    pub is_silent: bool,

    /// Ends each control transfer with this code, at the stage given.
    pub fails: Option<(Stage, u8)>,

    /// Refuses to end a halt.
    pub stays_halted: bool,

    /// Says that so many bytes of data were not moved.
    pub claims_left: Option<u32>,

    /// What it sends at its interrupt endpoints, and the codes and bytes left that the
    /// controller gives for it.
    pub reports: VecDeque<Report>,

    /// What it was sent.
    pub received: Vec<Vec<u8>>,
    pub requests: Vec<[u8; 8]>,

    /// The endpoints that are halted, and the toggles, by address.
    pub halted: Vec<u8>,
    pub toggles: BTreeMap<u8, bool>,

    /// The packets that the two sides didn't agree on.
    pub lost: usize,
}

#[derive(Clone, Copy, Debug, PartialEq)]
pub(super) enum Stage {
    Setup,
    Data,
    Status,
}

#[derive(Clone, Debug)]
pub(super) enum Report {
    Packet(Vec<u8>),

    /// Refuses, and is halted from then on.
    Stall,

    /// Something else: the code, and the bytes that weren't moved.
    Event(u8, u32),
}

impl Gadget {
    /// A device with packets of `size` bytes at endpoint 0.
    pub fn new(speed: u32, size: u8) -> Gadget {
        let mut descriptor = [0; 18];
        descriptor[..8].copy_from_slice(&[18, 1, 0, 2, 0, 0, 0, size]);
        descriptor[17] = 1;
        Gadget {
            speed,
            descriptor,
            is_addressed: false,
            ready_ms: 0,
            configuration: 0,
            is_silent: false,
            fails: None,
            stays_halted: false,
            claims_left: None,
            reports: VecDeque::new(),
            received: Vec::new(),
            requests: Vec::new(),
            halted: Vec::new(),
            toggles: BTreeMap::new(),
            lost: 0,
        }
    }

    /// The answer to a request, or `None` if it is refused.
    fn answer(&mut self, setup: [u8; 8], data: &[u8]) -> Option<Vec<u8>> {
        self.requests.push(setup);
        let len = usize::from(u16::from_le_bytes([setup[6], setup[7]]));
        match (setup[0], setup[1]) {
            (0x80, 6) if setup[3] == 1 => Some(self.descriptor[..len.min(18)].to_vec()),
            (0x00, 9) => {
                self.configuration = setup[2].into();
                self.toggles.clear();
                self.halted.clear();
                Some(Vec::new())
            }
            (0x02, 1) if !self.stays_halted => {
                self.halted.retain(|address| *address != setup[4]);
                self.toggles.remove(&setup[4]);
                Some(Vec::new())
            }
            (0xc0, 1) => Some((0..len).map(|n| n as u8).collect()),
            (0x40, 1) => {
                self.received.push(data.to_vec());
                Some(Vec::new())
            }
            _ => None,
        }
    }
}

/// What the model has besides the registers.
#[derive(Default)]
pub(super) struct Bus {
    pub slots: Vec<Slot>,
    pub gadgets: [Option<Gadget>; PORTS],

    /// The commands to come that fail: the type, the code, and whether they do what they are
    /// for all the same.
    pub refusals: Vec<(u32, u8, bool)>,

    /// The slot that Enable Slot claims to have enabled.
    pub claims_slot: Option<u8>,

    /// Ports whose reset doesn't end.
    pub never_resets: bool,
    pub enabled: usize,
    pub disabled: usize,
    pub doorbells: usize,

    /// The types of the commands that were done.
    pub log: Vec<u32>,

    /// Unplug what is at a port at this access, and whether its transfers fail then.
    pub unplugs_at: Option<(usize, usize, bool)>,
    pub has_unplugged: bool,

    /// The input context that a command which hangs is reading.
    pub reading: Option<(u64, Vec<u32>)>,
}

const CHANGES: u32 = 0x7f << 17;

fn overlaps(a: (u64, u64), b: (u64, u64)) -> bool {
    a.0 < b.0 + b.1 && b.0 < a.0 + a.1
}

impl Device {
    fn context_len(&self, inner: &Inner) -> u64 {
        if inner.cparams1 & 1 << 2 == 0 { 32 } else { 64 }
    }

    fn words(&self, inner: &Inner, at: u64, count: usize) -> Vec<u32> {
        (0..count as u64).map(|n| self.load(inner, at + 4 * n)).collect()
    }

    /// Check what the driver may not have touched.  Where that takes long it isn't done at
    /// every access.
    pub(super) fn verify(&self, inner: &Inner) {
        let is_left_out = cfg!(miri) && !inner.accesses.is_multiple_of(16);
        if is_left_out || inner.is_dead() || !inner.running {
            return;
        }
        if let Some((at, words)) = &inner.bus.reading {
            let now = self.words(inner, *at, words.len());
            assert!(now == *words, "an input context was written that a command reads");
        }
        let mut used: Vec<(u64, u64)> = Vec::new();
        for (n, slot) in inner.bus.slots.iter().enumerate() {
            if slot.state < SlotState::Default {
                continue;
            }
            let entry = self.load64(inner, inner.dcbaap + 8 * n as u64);
            assert_eq!(entry, slot.context, "the context of slot {n} was taken away");
            let now = self.words(inner, slot.context, slot.written.len());
            assert!(now == slot.written, "the context of slot {n} was written");
            used.push((slot.context, 4 * slot.written.len() as u64));
            for (index, end) in &slot.ends {
                if end.state != EndState::Running {
                    continue;
                }
                for (at, trb) in &end.seen {
                    let now: [u32; 4] =
                        core::array::from_fn(|n| self.load(inner, at + 4 * n as u64));
                    assert!(now == *trb, "a queued trb of {n}.{index} was written");
                    used.push((*at, 16));
                    if matches!(trb[3] >> 10 & 0x3f, 1 | 3) && trb[2] & 0x1_ffff != 0 {
                        let buffer = u64::from(trb[1]) << 32 | u64::from(trb[0]);
                        used.push((buffer, (trb[2] & 0x1_ffff).into()));
                    }
                }
            }
        }
        for (n, a) in used.iter().enumerate() {
            let is_shared = used[..n].iter().any(|b| overlaps(*a, *b));
            assert!(!is_shared, "memory is used for two things: {a:x?}");
        }
    }

    /// Write the state of a slot and its endpoints to the driver's memory, as the controller
    /// does.
    fn write_context(&self, inner: &mut Inner, n: usize) {
        let len = self.context_len(inner);
        let slot = inner.bus.slots[n].clone();
        let state = match slot.state {
            SlotState::Default => 1,
            SlotState::Addressed => 2,
            SlotState::Configured => 3,
            _ => 0,
        };
        self.store(inner, slot.context + 12, state << 27 | n as u32);
        for index in 1..32 {
            let end = slot.ends.get(&index).cloned().unwrap_or_default();
            let at = slot.context + len * u64::from(index);
            self.store(inner, at, end.interval << 16 | end.state as u32);
            self.store(inner, at + 4, end.max_packet << 16 | end.kind << 3);
            self.store(inner, at + 8, end.at as u32 | end.cycle);
            self.store(inner, at + 12, (end.at >> 32) as u32);
        }
        let written = self.words(inner, slot.context, 8 * len as usize);
        inner.bus.slots[n].written = written;
    }

    fn read_end(&self, inner: &Inner, at: u64, speed: u32) -> End {
        let words = self.words(inner, at, 5);
        let kind = words[1] >> 3 & 7;
        let max_packet = words[1] >> 16;
        assert_eq!(words[1] >> 1 & 3, 3, "an endpoint without its retries");
        assert_eq!(words[1] >> 8 & 0xff, 0, "a burst");
        assert_eq!(words[2] & 0xe, 0, "reserved bits of a dequeue pointer");
        let interval = words[0] >> 16 & 0xff;
        assert_eq!(words[0] & !(0xff << 16), 0, "word 0 of an endpoint");
        match kind {
            4 => assert_eq!((words[4], interval), (8, 0), "a control endpoint"),
            3 | 7 => {
                assert_eq!(words[4], max_packet << 16 | max_packet, "an average length");
                let range = if speed == 3 { 0..=15 } else { 3..=10 };
                assert!(range.contains(&interval), "an interval of {interval}");
            }
            _ => panic!("an endpoint of type {kind}"),
        }
        End {
            state: EndState::Running,
            kind,
            max_packet,
            interval,
            at: u64::from(words[3]) << 32 | u64::from(words[2] & !0xf),
            cycle: words[2] & 1,
            ..End::default()
        }
    }

    /// Do a command that is about slots, and return its code and slot.
    pub(super) fn slot_command(&self, inner: &mut Inner, words: [u32; 4]) -> (u8, u8) {
        let kind = words[3] >> 10 & 0x3f;
        let slot = (words[3] >> 24) as usize;
        inner.bus.log.push(kind);
        let refusal = inner.bus.refusals.iter().position(|(refused, ..)| *refused == kind);
        let refusal = refusal.map(|n| inner.bus.refusals.remove(n));
        if let Some((_, code, false)) = refusal {
            return (code, slot as u8);
        }
        let (code, slot) = self.do_slot_command(inner, kind, slot, words);
        (refusal.map_or(code, |(_, code, _)| code), slot)
    }

    fn do_slot_command(&self, inner: &mut Inner, kind: u32, n: usize, words: [u32; 4]) -> (u8, u8) {
        const CONTEXT_STATE_ERROR: u8 = 19;
        let input = u64::from(words[1]) << 32 | u64::from(words[0]);
        let index = words[3] >> 16 & 0x1f;
        let bits = words[3] & 0x00ff_03fe;
        if kind == 9 {
            assert_eq!((words[0], words[1], words[2], words[3] >> 11), (0, 0, 0, 4), "slot type");
            let free =
                (1..=inner.slots() as usize).find(|n| inner.bus.slots[*n].state == SlotState::Off);
            let Some(free) = free else {
                return (9, 0);
            };
            inner.bus.slots[free] = Slot { state: SlotState::Enabled, ..Slot::default() };
            inner.bus.enabled += 1;
            return (1, inner.bus.claims_slot.take().unwrap_or(free as u8));
        }
        let state = inner.bus.slots.get(n).map_or(SlotState::Off, |slot| slot.state);
        if n == 0 || state == SlotState::Off {
            return (11, n as u8);
        }
        let len = self.context_len(inner);
        let code = match kind {
            10 => {
                assert_eq!((words[0], words[1], words[2], bits), (0, 0, 0, 0));
                for (index, end) in &inner.bus.slots[n].ends {
                    let is_idle = end.state != EndState::Running || end.seen.is_empty();
                    assert!(is_idle, "slot {n} is let go while endpoint {index} works");
                }
                inner.bus.slots[n] = Slot::default();
                inner.bus.disabled += 1;
                1
            }
            11 => {
                assert_eq!((words[2], bits), (0, 0));
                assert_eq!(state, SlotState::Enabled);
                self.address(inner, n, input)
            }
            12 if words[3] & 1 << 9 != 0 => {
                assert_eq!((words[2], input % 64), (0, 0));
                self.words(inner, input, 33 * len as usize / 4);
                let slot = &mut inner.bus.slots[n];
                assert!(slot.state >= SlotState::Addressed);
                for (_, end) in slot.ends.iter().filter(|(index, _)| **index != 1) {
                    assert!(end.state != EndState::Running || end.seen.is_empty(), "in use");
                }
                slot.ends.retain(|index, _| *index == 1);
                slot.state = SlotState::Addressed;
                self.write_context(inner, n);
                1
            }
            12 => self.configure(inner, n, input),
            13 => {
                assert_eq!(self.words(inner, input, 2), [0, 2], "only endpoint 0 is evaluated");
                let speed = self.speed_of(inner, n);
                let end = self.read_end(inner, input + 2 * len, speed);
                let known = inner.bus.slots[n].ends.get_mut(&1).expect("endpoint 0");
                assert!(known.seen.is_empty(), "endpoint 0 is evaluated while it works");
                known.max_packet = end.max_packet;
                self.write_context(inner, n);
                1
            }
            14..=16 => {
                if kind == 16 {
                    let owner = self.load(inner, (input & !0xf) + 12) & 1;
                    assert_ne!(owner, words[0] & 1, "a dequeue pointer at a trb that is given");
                }
                let Some(end) = inner.bus.slots[n].ends.get_mut(&index) else {
                    return (CONTEXT_STATE_ERROR, n as u8);
                };
                let code = match (kind, end.state) {
                    (14, EndState::Halted) => {
                        (end.state, end.toggle) = (EndState::Stopped, false);
                        1
                    }
                    (15, EndState::Running) => {
                        end.state = EndState::Stopped;
                        let at = end.seen.first().map_or(end.at, |(at, _)| *at);
                        end.seen.clear();
                        self.transfer_event(inner, n, index, at, 27, 0);
                        1
                    }
                    (16, EndState::Stopped | EndState::Error) => {
                        assert_eq!(words[2], 0);
                        end.seen.clear();
                        (end.at, end.cycle) = (input & !0xf, words[0] & 1);
                        assert_eq!(words[0] & 0xe, 0);
                        end.state = EndState::Stopped;
                        1
                    }
                    _ => CONTEXT_STATE_ERROR,
                };
                self.write_context(inner, n);
                code
            }
            kind => panic!("a command of type {kind}"),
        };
        (code, n as u8)
    }

    fn speed_of(&self, inner: &Inner, n: usize) -> u32 {
        inner.portsc[inner.bus.slots[n].port - 1] >> 10 & 0xf
    }

    fn address(&self, inner: &mut Inner, n: usize, input: u64) -> u8 {
        let len = self.context_len(inner);
        assert_eq!(self.words(inner, input, 2), [0, 3], "what Address Device adds");
        let words = self.words(inner, input + len, 8);
        let (port, speed) = ((words[1] >> 16) as usize, words[0] >> 20 & 0xf);
        assert_eq!((words[0], words[1]), (1 << 27 | speed << 20, (port as u32) << 16));
        assert_eq!(words[2..], [0; 6]);
        let end = self.read_end(inner, input + 2 * len, speed);
        assert_eq!(end.kind, 4);
        let context = self.load64(inner, inner.dcbaap + 8 * n as u64);
        assert!(context != 0 && context % 64 == 0, "a slot without a context");
        assert!(self.words(inner, context, 8 * len as usize).iter().all(|word| *word == 0));
        let is_taken = |(other, slot): (usize, &Slot)| other != n && slot.port == port;
        assert!(!inner.bus.slots.iter().enumerate().any(is_taken), "the port has a slot");
        let mut others = inner.bus.slots.iter();
        assert!(others.all(|slot| slot.state != SlotState::Default), "two slots in default");
        let nobody = inner.bus.gadgets.iter().zip(inner.portsc).filter(|(gadget, portsc)| {
            portsc & 2 != 0 && gadget.as_ref().is_some_and(|gadget| !gadget.is_addressed)
        });
        assert!(nobody.count() <= 1, "two devices have no address");
        let is_enabled = inner.portsc[port - 1] & 2 != 0;
        if is_enabled {
            assert_eq!(inner.portsc[port - 1] >> 10 & 0xf, speed, "the speed");
        }
        inner.bus.slots[n].port = port;
        inner.bus.slots[n].context = context;
        let gadget = inner.bus.gadgets[port - 1].as_mut().filter(|_| is_enabled);
        let (state, code) = match gadget {
            Some(gadget) if !gadget.is_silent => {
                assert!(NOW_MS.get() >= gadget.ready_ms, "no time to recover from a reset");
                gadget.ready_ms = NOW_MS.get() + 2;
                gadget.is_addressed = true;
                (SlotState::Addressed, 1)
            }
            _ => (SlotState::Default, 4),
        };
        inner.bus.slots[n].state = state;
        inner.bus.slots[n].ends.insert(1, end);
        self.write_context(inner, n);
        code
    }

    fn configure(&self, inner: &mut Inner, n: usize, input: u64) -> u8 {
        let len = self.context_len(inner);
        let speed = self.speed_of(inner, n);
        let words = self.words(inner, input, 2);
        let (drops, adds) = (words[0], words[1]);
        assert!(drops & 3 == 0 && adds & 3 == 1, "flags {drops:#x} {adds:#x}");
        assert!(inner.bus.slots[n].state >= SlotState::Addressed);
        for index in 2..32 {
            if drops & 1 << index != 0 {
                let end = inner.bus.slots[n].ends.remove(&index).expect("a drop of nothing");
                assert!(end.state != EndState::Running || end.seen.is_empty(), "in use");
            }
            if adds & 1 << index != 0 {
                let end = self.read_end(inner, input + len * (u64::from(index) + 1), speed);
                assert_eq!(end.kind, if index % 2 == 1 { 7 } else { 3 });
                let old = inner.bus.slots[n].ends.insert(index, end);
                assert!(old.is_none(), "an endpoint is added twice");
            }
        }
        let last = self.load(inner, input + len) >> 27;
        assert_eq!(Some(&last), inner.bus.slots[n].ends.keys().max(), "the last context");
        inner.bus.slots[n].state =
            if last > 1 { SlotState::Configured } else { SlotState::Addressed };
        self.write_context(inner, n);
        1
    }

    pub(super) fn transfer_event(
        &self,
        inner: &mut Inner,
        slot: usize,
        index: u32,
        at: u64,
        code: u8,
        left: u32,
    ) {
        let control = 32 << 10 | index << 16 | (slot as u32) << 24;
        let status = u32::from(code) << 24 | left & 0xff_ffff;
        self.event(inner, [at as u32, (at >> 32) as u32, status, control]);
    }

    /// The doorbell of an endpoint.
    pub(super) fn ring(&self, inner: &mut Inner, slot: usize, index: u32) {
        inner.bus.doorbells += 1;
        let state = inner.bus.slots.get(slot).map_or(SlotState::Off, |slot| slot.state);
        assert!(state >= SlotState::Default, "the doorbell of slot {slot}, which is off");
        let end = inner.bus.slots[slot].ends.get_mut(&index);
        let end = end.expect("the doorbell of an endpoint that is off");
        let (at, cycle, fenced) = (end.at, end.cycle, end.fenced);
        let given = self.given(inner, at, cycle);
        assert_eq!(fenced[1], given, "a doorbell without a barrier");
        if index == 1 {
            assert_eq!(fenced[0], (0, true), "a transfer whose first trb wasn't given last");
        }
        let end = inner.bus.slots[slot].ends.get_mut(&index).expect("it was there");
        if end.state == EndState::Stopped {
            end.state = EndState::Running;
            self.write_context(inner, slot);
        }
        self.work(inner, slot, index);
    }

    /// How many TRBs are given from that at `at` on, and whether the one after it is.
    fn given(&self, inner: &Inner, mut at: u64, mut cycle: u32) -> (usize, bool) {
        let (mut count, mut is_next, mut has_ended) = (0, false, false);
        for n in 0..16 {
            let mut control = self.load(inner, at + 12);
            if control >> 10 & 0x3f == 6 && control & 1 == cycle {
                at = self.load64(inner, at);
                cycle ^= 1;
                control = self.load(inner, at + 12);
            }
            let is_given = control & 1 == cycle;
            has_ended |= !is_given;
            count += usize::from(!has_ended);
            is_next |= n == 1 && is_given;
            if has_ended && n >= 1 {
                break;
            }
            at += 16;
        }
        (count, is_next)
    }

    /// Everything that the driver wrote before is there for the controller to see.
    pub(super) fn fence(&self) {
        let inner = &mut *self.inner();
        if !inner.running || inner.is_dead() {
            return;
        }
        for slot in 1..inner.bus.slots.len() {
            let indices: Vec<u32> = inner.bus.slots[slot].ends.keys().copied().collect();
            for index in indices {
                let end = self.end_mut(inner, slot, index);
                let (at, cycle, last) = (end.at, end.cycle, end.fenced[1]);
                let given = self.given(inner, at, cycle);
                self.end_mut(inner, slot, index).fenced = [last, given];
            }
        }
    }

    /// Take in what is queued at an endpoint, and do what its device is ready for.
    pub(super) fn work(&self, inner: &mut Inner, slot: usize, index: u32) {
        loop {
            let Some(end) = inner.bus.slots[slot].ends.get(&index) else {
                return;
            };
            if end.state != EndState::Running {
                return;
            }
            let (at, cycle) = (end.at, end.cycle);
            let trb: [u32; 4] = core::array::from_fn(|n| self.load(inner, at + 4 * n as u64));
            if trb[3] & 1 != cycle {
                break;
            }
            let end = inner.bus.slots[slot].ends.get_mut(&index).expect("it was there");
            if trb[3] >> 10 & 0x3f == 6 {
                assert_eq!((trb[2], trb[3] & !1), (0, 6 << 10 | 2), "a link");
                end.at = u64::from(trb[1]) << 32 | u64::from(trb[0]);
                end.cycle ^= 1;
                continue;
            }
            end.seen.push((at, trb));
            end.at += 16;
            assert!(end.seen.len() < 256, "a ring without an end");
        }
        if index == 1 {
            self.control(inner, slot);
        } else {
            self.interrupt_end(inner, slot, index);
        }
    }

    fn end_mut<'a>(&self, inner: &'a mut Inner, slot: usize, index: u32) -> &'a mut End {
        inner.bus.slots[slot].ends.get_mut(&index).expect("the endpoint is on")
    }

    /// End the first TRBs of an endpoint, up to that at `at`, and halt it if the code is an
    /// error.
    fn finish(&self, inner: &mut Inner, (slot, index): (usize, u32), at: u64, code: u8, left: u32) {
        let is_error = !matches!(code, 1 | 13);
        let end = self.end_mut(inner, slot, index);
        let n = end.seen.iter().position(|(seen, _)| *seen == at).expect("a trb that it has");
        end.seen.drain(..=n);
        if is_error {
            end.at = at;
            end.seen.clear();
            end.state = if code == 5 { EndState::Error } else { EndState::Halted };
            self.write_context(inner, slot);
        }
        self.transfer_event(inner, slot, index, at, code, left);
    }

    fn copy_from(&self, inner: &Inner, at: u64, len: usize) -> Vec<u8> {
        let words = (0..len.div_ceil(4) as u64).map(|n| self.load(inner, at + 4 * n));
        words.flat_map(u32::to_le_bytes).take(len).collect()
    }

    fn copy_to(&self, inner: &Inner, at: u64, bytes: &[u8]) {
        for (n, chunk) in (0..).zip(bytes.chunks(4)) {
            let mut word = self.load(inner, at + 4 * n).to_le_bytes();
            word[..chunk.len()].copy_from_slice(chunk);
            self.store(inner, at + 4 * n, u32::from_le_bytes(word));
        }
    }

    /// Do the control transfer that is queued, with the device at the slot's port.
    fn control(&self, inner: &mut Inner, slot: usize) {
        let Some((setup_at, setup)) = self.end_mut(inner, slot, 1).seen.first().copied() else {
            return;
        };
        let seen = self.end_mut(inner, slot, 1).seen.clone();
        let bytes: [u8; 8] = core::array::from_fn(|n| (setup[n / 4] >> (8 * (n % 4))) as u8);
        let len = u32::from(u16::from_le_bytes([bytes[6], bytes[7]]));
        let sends = bytes[0] & 0x80 != 0;
        let kind = if len == 0 { 0 } else { 2 + u32::from(sends) };
        assert_eq!((setup[2], setup[3] & !1), (8, 2 << 10 | 1 << 6 | kind << 16), "a setup");
        assert!(bytes[..2] != [0, 5], "the driver sent SET_ADDRESS");
        let direction = u32::from(sends && len > 0);
        let data = (len > 0).then(|| seen[1]);
        if let Some((_, data)) = data {
            assert_eq!((data[2], data[3] & !1), (len, 3 << 10 | direction << 16 | 1 << 2));
        }
        let (status_at, status) = seen[usize::from(len > 0) + 1];
        assert_eq!(status[..3], [0, 0, 0], "a status");
        assert_eq!(status[3] & !1, 4 << 10 | (direction ^ 1) << 16 | 1 << 5, "a status");
        assert_eq!(seen.len(), 2 + usize::from(len > 0), "one control transfer at a time");

        let port = inner.bus.slots[slot].port;
        let is_there = inner.portsc[port - 1] & 2 != 0;
        let max_packet = self.end_mut(inner, slot, 1).max_packet;
        let sent = data.filter(|_| !sends).map(|(_, trb)| {
            let at = u64::from(trb[1]) << 32 | u64::from(trb[0]);
            self.copy_from(inner, at, len as usize)
        });
        let Some(gadget) = inner.bus.gadgets[port - 1].as_mut().filter(|_| is_there) else {
            return self.finish(inner, (slot, 1), setup_at, 4, 8);
        };
        if gadget.is_silent {
            return;
        }
        assert!(NOW_MS.get() >= gadget.ready_ms, "no time to take the address");
        let is_right = max_packet == gadget.descriptor[7].into();
        assert!(len <= 8 || is_right, "packets of {max_packet} bytes at endpoint 0");
        let (fails, claims) = (gadget.fails, gadget.claims_left);
        let answer = gadget.answer(bytes, sent.as_deref().unwrap_or(&[]));
        if let Some((stage, code)) = fails {
            let at = match (stage, data) {
                (Stage::Setup, _) => setup_at,
                (Stage::Data, Some((at, _))) => at,
                _ => status_at,
            };
            return self.finish(inner, (slot, 1), at, code, len);
        }
        let Some(answer) = answer else {
            let at = data.map_or(status_at, |(at, _)| at);
            return self.finish(inner, (slot, 1), at, 6, len);
        };
        if let Some((at, trb)) = data {
            let moved = if sends { answer.len() as u32 } else { len };
            if sends {
                let to = u64::from(trb[1]) << 32 | u64::from(trb[0]);
                self.copy_to(inner, to, &answer);
            }
            let left = claims.unwrap_or(len - moved);
            if left > 0 {
                self.finish(inner, (slot, 1), at, 13, left);
            }
        }
        self.finish(inner, (slot, 1), status_at, 1, 0);
    }

    /// Move the packets of an interrupt endpoint that both sides are ready for.
    fn interrupt_end(&self, inner: &mut Inner, slot: usize, index: u32) {
        let port = inner.bus.slots[slot].port;
        let address = (index / 2) as u8 | if index % 2 == 1 { 0x80 } else { 0 };
        loop {
            let end = self.end_mut(inner, slot, index);
            if end.state != EndState::Running {
                return;
            }
            let Some((at, trb)) = end.seen.first().copied() else {
                return;
            };
            let (max_packet, toggle) = (end.max_packet, end.toggle);
            let len = trb[2] & 0x1_ffff;
            assert_eq!(trb[3] & !1, 1 << 10 | 1 << 5 | 1 << 2, "a packet");
            assert!(trb[2] == len && len <= max_packet, "more than a packet");
            let buffer = u64::from(trb[1]) << 32 | u64::from(trb[0]);
            let sent = self.copy_from(inner, buffer, len as usize);
            let Some(gadget) = inner.bus.gadgets[port - 1].as_mut() else {
                return;
            };
            if gadget.is_silent {
                return;
            }
            if gadget.halted.contains(&address) {
                return self.finish(inner, (slot, index), at, 6, len);
            }
            let agrees = *gadget.toggles.entry(address).or_default() == toggle;
            if index % 2 == 0 {
                gadget.lost += usize::from(!agrees);
                gadget.toggles.insert(address, !toggle);
                gadget.received.push(sent);
                self.end_mut(inner, slot, index).toggle = !toggle;
                self.finish(inner, (slot, index), at, 1, 0);
                continue;
            }
            let Some(report) = gadget.reports.pop_front() else {
                return;
            };
            match report {
                Report::Packet(_) if !agrees => {
                    gadget.lost += 1;
                    gadget.toggles.insert(address, toggle);
                }
                Report::Packet(bytes) => {
                    assert!(bytes.len() <= len as usize);
                    gadget.toggles.insert(address, !toggle);
                    self.copy_to(inner, buffer, &bytes);
                    self.end_mut(inner, slot, index).toggle = !toggle;
                    let left = len - bytes.len() as u32;
                    self.finish(inner, (slot, index), at, if left > 0 { 13 } else { 1 }, left);
                }
                Report::Stall => {
                    gadget.halted.push(address);
                    self.finish(inner, (slot, index), at, 6, len);
                }
                Report::Event(code, left) => self.finish(inner, (slot, index), at, code, left),
            }
        }
    }

    /// Set change bits of a port, and tell of them if there was none.
    fn change_port(&self, inner: &mut Inner, port: usize, bits: u32) {
        let had_some = inner.portsc[port - 1] & CHANGES != 0;
        inner.portsc[port - 1] |= bits;
        if !had_some && inner.running && !inner.is_dead() {
            self.event(inner, [(port as u32) << 24, 0, 1 << 24, 34 << 10]);
        }
    }

    pub(super) fn write_port(&self, inner: &mut Inner, port: usize, value: u32) {
        const KEPT: u32 = 0b11 << 14 | 0b111 << 25;
        let old = inner.portsc[port - 1];
        assert_eq!(value & KEPT, old & KEPT, "bits of a port that a write has to keep");
        assert_eq!(value & !(KEPT | CHANGES | 0x212), 0, "a write to a port that does more");
        let mut new = old & !(value & CHANGES) & !0x200 | value & 0x200;
        if value & 2 != 0 || value & 0x200 == 0 {
            new &= !2;
        }
        inner.portsc[port - 1] = new;
        if value & 0x10 == 0 {
            return;
        }
        assert!(value & 2 == 0 && new & 0x200 != 0, "a reset of a port that is off");
        if new & 1 == 0 {
            assert!(inner.bus.has_unplugged, "a reset of a port with nothing");
            return;
        }
        if let Some(gadget) = &mut inner.bus.gadgets[port - 1] {
            (gadget.is_addressed, gadget.configuration) = (false, 0);
            gadget.toggles.clear();
            gadget.halted.clear();
        }
        inner.portsc[port - 1] = new & !2 | 0x10;
        if !inner.bus.never_resets {
            self.end_reset(inner, port);
        }
    }

    /// End the reset of a port, which finds the speed of what is there.
    pub(super) fn end_reset(&self, inner: &mut Inner, port: usize) {
        let speed = inner.bus.gadgets[port - 1].as_mut().map_or(1, |gadget| {
            gadget.ready_ms = NOW_MS.get() + 10;
            gadget.speed
        });
        let new = inner.portsc[port - 1] & !(0x10 | 0xf << 5 | 0xf << 10);
        inner.portsc[port - 1] = new | 2 | speed << 10;
        self.change_port(inner, port, 1 << 21);
    }

    pub(super) fn plug(&self, port: usize, gadget: Gadget) {
        let inner = &mut *self.inner();
        inner.bus.gadgets[port - 1] = Some(gadget);
        inner.portsc[port - 1] = inner.portsc[port - 1] & CHANGES | 0x2e1;
        self.change_port(inner, port, 1 << 17);
    }

    /// Pull out what is at `port`.  With `tells` its transfers fail, and else the controller
    /// goes on waiting for it.
    pub(super) fn unplug(&self, port: usize, tells: bool) -> Option<Gadget> {
        self.unplug_from(&mut self.inner(), port, tells)
    }

    pub(super) fn unplug_from(
        &self,
        inner: &mut Inner,
        port: usize,
        tells: bool,
    ) -> Option<Gadget> {
        let gadget = inner.bus.gadgets[port - 1].take();
        inner.portsc[port - 1] = inner.portsc[port - 1] & CHANGES | 0x2a0;
        self.change_port(inner, port, 1 << 17);
        for slot in 1..inner.bus.slots.len() {
            if !tells || inner.bus.slots[slot].port != port {
                continue;
            }
            let indices: Vec<u32> = inner.bus.slots[slot].ends.keys().copied().collect();
            for index in indices {
                let end = self.end_mut(inner, slot, index);
                if end.state == EndState::Running
                    && let Some((at, _)) = end.seen.first().copied()
                {
                    self.finish(inner, (slot, index), at, 4, 0);
                }
            }
        }
        gadget
    }

    /// Change the device at `port`, and let its endpoints go on.
    pub(super) fn with_gadget<R>(&self, port: usize, op: impl FnOnce(&mut Gadget) -> R) -> R {
        let inner = &mut *self.inner();
        let result = op(inner.bus.gadgets[port - 1].as_mut().expect("a device at the port"));
        if inner.death == Some(Death::Gone) {
            return result;
        }
        for slot in 1..inner.bus.slots.len() {
            if inner.bus.slots[slot].port == port {
                let indices: Vec<u32> = inner.bus.slots[slot].ends.keys().copied().collect();
                indices.into_iter().for_each(|index| self.work(inner, slot, index));
            }
        }
        result
    }

    /// Have the device at `port` send `report`.
    pub(super) fn report(&self, port: usize, report: &[u8]) {
        self.with_gadget(port, |gadget| gadget.reports.push_back(Report::Packet(report.to_vec())));
    }
}
