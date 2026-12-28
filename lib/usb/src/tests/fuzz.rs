//! Random and damaged bytes for all that reads what a device sent.  `USB_FUZZ_ROUNDS` and
//! `USB_FUZZ_SEED` in the environment make a longer run, or another.

use std::collections::BTreeSet;
use std::vec;
use std::vec::Vec;

use super::bytes;
use super::model::{Model, Moved, Said};
use super::samples::*;
use crate::*;

const ROUNDS: u64 = if cfg!(miri) { 60 } else { 100_000 };

fn setting(name: &str, default: u64) -> u64 {
    if cfg!(miri) {
        return default;
    }
    std::env::var(name).map_or(default, |value| value.parse().unwrap())
}

/// A xorshift generator.
struct Random(u64);

impl Random {
    fn new(salt: u64) -> Self {
        let seed = setting("USB_FUZZ_SEED", 1);
        Self((seed << 8 | salt).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    fn next(&mut self) -> u64 {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        self.0
    }

    fn below(&mut self, limit: usize) -> usize {
        (self.next() >> 16) as usize % limit.max(1)
    }

    fn bytes(&mut self, len: usize) -> Vec<u8> {
        (0..len).map(|_| (self.next() >> 24) as u8).collect()
    }

    /// A byte that is likely to matter.
    fn byte(&mut self) -> u8 {
        match self.below(4) {
            0 => [0, 1, 2, 7, 8, 9, 0x21, 0x22, 0x29, 0x7f, 0x80, 0xfe, 0xff][self.below(13)],
            _ => (self.next() >> 24) as u8,
        }
    }

    /// Change, add, take out or cut a few bytes.
    fn damage(&mut self, bytes: &mut Vec<u8>) {
        for _ in 0..self.below(4) + 1 {
            let at = self.below(bytes.len());
            match self.below(8) {
                0 => bytes.insert(at, self.byte()),
                1 if !bytes.is_empty() => drop(bytes.remove(at)),
                2 => bytes.truncate(at),
                3 => {
                    let part = bytes[at..].iter().copied().take(12).collect::<Vec<_>>();
                    let to = self.below(bytes.len());
                    bytes.splice(to..to, part);
                }
                4 if !bytes.is_empty() => bytes[at] ^= 1 << self.below(8),
                _ if !bytes.is_empty() => bytes[at] = self.byte(),
                _ => {}
            }
        }
    }
}

/// Read all that can be read of `bytes` as a descriptor or a status.
fn read_descriptors(bytes: &[u8]) -> bool {
    let list: Vec<_> = Descriptors::new(bytes).collect();
    assert!(list.len() <= bytes.len());
    assert!(list.iter().rev().skip(1).all(|it| it.is_ok()));
    let mut is_read = false;
    if let Ok(device) = Device::parse(bytes) {
        assert_eq!(max_packet_size0(bytes), Ok(device.max_packet_size0));
        is_read = true;
    }
    if let Ok(configuration) = Configuration::parse(bytes) {
        is_read = true;
        let total = usize::from(Configuration::total_len(bytes).unwrap());
        let kinds = |kind| {
            let all = Descriptors::new(&bytes[..total]).map(|it| it.unwrap());
            all.skip_while(|it| it.kind != kind::INTERFACE).filter(|it| it.kind == kind).count()
        };
        assert_eq!(configuration.interfaces().count(), kinds(kind::INTERFACE));
        let endpoints = configuration.interfaces().flat_map(|it| it.endpoints());
        assert_eq!(endpoints.count(), kinds(kind::ENDPOINT));
        for interface in configuration.interfaces() {
            let _ = interface.hid();
            let endpoint = interface.interrupt_in();
            assert!(endpoint.is_none_or(|it| (0x81..=0x8f).contains(&it.address())));
        }
    }
    is_read |= Hid::parse(bytes).is_ok();
    if let Ok(string) = StringDescriptor::parse(bytes) {
        is_read = true;
        assert!(string.chars().all(|c| !c.is_control()));
        assert!(string.languages().count() <= 126);
    }
    if let Ok(hub) = HubDescriptor::parse(bytes) {
        is_read = true;
        assert!((0..=255).filter(|&port| hub.is_removable(port)).count() <= 256);
        assert!(changes(bytes, hub.ports).all(|port| port <= hub.ports));
    }
    if let Ok(port) = PortStatus::parse(bytes) {
        assert!(port.changes().count() <= 5 && (port.speed().is_some() == port.is_enabled()));
    }
    let _ = HubStatus::parse(bytes);
    is_read
}

#[test]
fn descriptors_of_random_bytes() {
    let random = &mut Random::new(1);
    let samples = [
        E1_DEVICE,
        E2_CONFIGURATION,
        MANY_CONFIGURATION,
        QEMU_HUB,
        QEMU_HUB_CONFIGURATION,
        "0a 03 41 00 43 00 4d 00 45 00",
        "09 21 11 01 00 01 22 3f 00",
    ]
    .map(bytes);
    let mut read = 0;
    for round in 0..setting("USB_FUZZ_ROUNDS", ROUNDS) {
        let mut input = if round % 4 == 0 {
            let len = random.below(80);
            random.bytes(len)
        } else {
            samples[random.below(samples.len())].clone()
        };
        if round % 4 == 1 {
            let kind = [1, 2, 3, 0x21, 0x29][random.below(5)];
            let len = random.below(80) + 2;
            input = random.bytes(len);
            (input[0], input[1]) = (len as u8, kind);
        } else {
            random.damage(&mut input);
        }
        read += u64::from(read_descriptors(&input));
    }
    assert!(read > 0);
}

/// A report descriptor of items that mean something, most often a sound one.
fn random_items(random: &mut Random) -> Vec<u8> {
    let mut all = vec![0x05, 1, 0x09, [2, 6][random.below(2)], 0xa1, 1];
    let has_ids = random.below(2) == 0;
    if has_ids {
        all.extend([0x85, 1]);
    }
    if random.below(16) == 0 {
        all.extend([0x05, 1, 0x15, 0, 0x25, 1, 0x75, 1, 0x95, 60 + random.below(12) as u8]);
        for at in 0..56 + random.below(12) as u8 {
            all.extend([0x0a, 2 * at, 3]);
        }
        for _ in 0..random.below(6) {
            all.extend([0x0b, [0x30, 0x38, 4, 5, 6][random.below(5)], 0]);
            all.extend([[1, 7, 9][random.below(3)], 0]);
        }
        all.extend([0x81, [0, 2, 6][random.below(3)]]);
    }
    let (mut pushed, mut depth) = (0, 1);
    for _ in 0..random.below(40) {
        let usage = [0x30, 0x31, 0x38, 1, 2, 4, 0xe0, random.byte().into()][random.below(8)];
        let page = [1, 7, 9][random.below(3)];
        let (prefix, value): (u8, u32) = match random.below(24) {
            0..3 => (0x04, page),
            3 => (0x14, [0, 0, 1, 0xff, 0x81][random.below(5)]),
            4 | 5 => (0x24, [1, 7, 0x7f, 0xff][random.below(4)]),
            6 | 7 => (0x74, [1, 1, 3, 8, 8, 12, 16, 32][random.below(8)]),
            8 | 9 => (0x94, random.below(10) as u32),
            10 if has_ids => (0x84, random.below(3) as u32 + 1),
            11 if pushed == 0 || random.below(2) == 0 => {
                pushed += 1;
                (0xa4, 0)
            }
            11 => {
                pushed -= 1;
                (0xb4, 0)
            }
            12..15 => (0x08, usage),
            15 | 16 => {
                all.extend([0x19, usage as u8]);
                (0x28, usage + random.below(12) as u32)
            }
            17 => (0xa8, 1),
            18 => (0xa8, 0),
            19 if depth > 1 => {
                depth -= 1;
                (0xc0, 0)
            }
            19 => {
                depth += 1;
                (0xa0, [0, 1, 2, 0x80][random.below(4)])
            }
            20 => (0x90, 2),
            _ => (0x80, [2, 0, 6, 1, 2, 6][random.below(6)]),
        };
        let is_alone = prefix != 0x28;
        let (code, len) = [(1, 1), (1, 1), (2, 2), (3, 4)][random.below(4)];
        let is_long = len == 4 && prefix & 0x0c == 8 && is_alone;
        let (code, len) = if is_alone || len < 4 { (code, len) } else { (1, 1) };
        all.push(prefix | code);
        let value = if is_long && prefix == 0x08 { value | page << 16 } else { value };
        all.extend(&value.to_le_bytes()[..len]);
    }
    all.extend(core::iter::repeat_n(0xc0, depth));
    all
}

/// What the crate reads in `report`, in the model's words.
fn said(map: &ReportMap, report: &[u8]) -> Result<Said> {
    let axis = |axis| -> Moved {
        match axis {
            Axis::Unchanged => None,
            Axis::Relative(by) => Some((true, by.into())),
            Axis::Absolute { value, min, max } => {
                assert!((min..=max).contains(&value));
                Some((false, value.into()))
            }
        }
    };
    let mut said = Said::default();
    if let Some(found) = map.keys(report)? {
        said.keys = Some(found.keys.iter().collect::<BTreeSet<_>>());
        said.is_error = found.is_error;
    }
    if let Some(pointer) = map.pointer(report)? {
        said.is_pointer = true;
        said.buttons = pointer.buttons;
        (said.x, said.y) = (axis(pointer.x), axis(pointer.y));
        said.wheel = pointer.wheel.into();
    }
    Ok(said)
}

/// The reports of random and damaged descriptors, as the crate and the model read them.
#[test]
fn reports_of_random_bytes() {
    let random = &mut Random::new(2);
    let samples = [
        E6_KEYBOARD,
        E10_MOUSE,
        B1_KEYBOARD,
        S85_MOUSE,
        D1_JOYSTICK,
        QEMU_MOUSE,
        QEMU_TABLET,
        MANY_REPORTS,
        TWO_KEY_REPORTS,
    ]
    .map(bytes);
    let (mut maps, mut full) = (0, 0);
    for round in 0..setting("USB_FUZZ_ROUNDS", ROUNDS) {
        let mut descriptor = match round % 8 {
            0 => {
                let len = random.below(60);
                random.bytes(len)
            }
            1..4 => random_items(random),
            _ => samples[random.below(samples.len())].clone(),
        };
        if round % 8 != 1 && round % 8 != 2 {
            random.damage(&mut descriptor);
        }
        let map = ReportMap::parse(&descriptor);
        for boot in [ReportMap::boot_keyboard(), ReportMap::boot_mouse()] {
            let len = random.below(12);
            let _ = said(&boot, &random.bytes(len));
        }
        let Ok(map) = map else { continue };
        maps += 1;
        assert!(map.report_len() <= REPORT_MAX);
        let model = Model::new(&descriptor);
        let mut keyboard = Keyboard::new();
        for _ in 0..4 {
            let extra = random.below(4);
            let len = (map.report_len() + extra).saturating_sub(random.below(3)).min(200);
            let mut report = random.bytes(len);
            for byte in &mut report {
                *byte = if random.below(3) == 0 { random.byte() & 0x0f } else { *byte };
            }
            if let Some(id) = report.first_mut().filter(|_| random.below(4) != 0) {
                *id = [1, 2, 6, 10][random.below(4)];
            }
            let found = said(&map, &report);
            assert_eq!(
                found.as_ref().ok(),
                model.read(&report).as_ref(),
                "{descriptor:02x?} {report:02x?}"
            );
            full += u64::from(found.is_ok_and(|it| it.keys.is_some() || it.is_pointer));
            let before = keyboard.down();
            let Ok(changes) = keyboard.update(&map, &report) else {
                assert_eq!(keyboard.down(), before);
                continue;
            };
            let mut state = before.iter().collect::<BTreeSet<_>>();
            for event in changes {
                let is_new = if event.is_down {
                    state.insert(event.usage)
                } else {
                    state.remove(&event.usage)
                };
                assert!(is_new);
            }
            assert_eq!(state, keyboard.down().iter().collect());
        }
    }
    assert!(maps > 0 && full > 0);
    if setting("USB_FUZZ_ROUNDS", ROUNDS) != ROUNDS {
        std::eprintln!("{maps} descriptors accepted, {full} reports with fields");
    }
}

/// Every key in every state: nothing panics, and Ctrl gives nothing printable but what the
/// key gives without it.
#[test]
fn all_keys_in_all_states() {
    for layout in [Layout::Uk, Layout::Us] {
        for modifiers in (0..=255u8).step_by(if cfg!(miri) { 51 } else { 1 }) {
            let mut state = KeyState::new();
            for bit in (0..8).filter(|bit| modifiers & 1 << bit != 0) {
                state.update(KeyEvent { usage: 0xe0 + bit, is_down: true });
            }
            for locks in 0..4 {
                (state.caps_lock, state.num_lock) = (locks & 1 != 0, locks & 2 != 0);
                for usage in 0..=255 {
                    let key = layout.key(usage, &state);
                    let is_sign = matches!(usage, 0x04..=0x27 | 0x2d..=0x38 | 0x64);
                    if let (Some(Key::Char(c)), true) = (key, is_sign) {
                        assert_eq!(c.is_control(), state.has_ctrl());
                    }
                }
            }
        }
    }
}
