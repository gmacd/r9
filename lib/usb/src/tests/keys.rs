//! Changes of keys, and what keys mean.

use std::format;
use std::string::String;
use std::vec::Vec;

use super::bytes;
use super::samples::*;
use crate::*;

/// The changes that a report makes: a usage, or minus one for a key that came up.
fn update(keyboard: &mut Keyboard, map: &ReportMap, report: &str) -> Vec<i32> {
    signed(keyboard.update(map, &bytes(report)).unwrap())
}

fn signed(changes: Changes) -> Vec<i32> {
    changes.map(|event| if event.is_down { 1 } else { -1 } * i32::from(event.usage)).collect()
}

/// The table of HID 1.11, appendix C, whose reports have three keys.
#[test]
fn typing_of_the_specification() {
    let map = ReportMap::parse(&bytes(&B1_KEYBOARD.replacen("95 06", "95 03", 1))).unwrap();
    let keyboard = &mut Keyboard::new();
    let mut next = |keys: &str| update(keyboard, &map, &keys.replacen(' ', " 00 ", 1));
    assert_eq!(next("00 00 00 00"), []);
    assert_eq!(next("40 00 00 00"), [0xe6]);
    assert_eq!(next("40 00 00 00"), []);
    assert_eq!(next("40 04 00 00"), [0x04]);
    assert_eq!(next("40 04 1b 00"), [0x1b]);
    assert_eq!(next("40 04 05 1b"), [0x05]);
    assert_eq!(next("40 01 01 01"), [], "too many");
    assert_eq!(next("40 05 14 1b"), [-0x04, 0x14]);
    assert_eq!(next("40 1b 00 00"), [-0x05, -0x14]);
    assert_eq!(next("40 1b 00 00"), []);
    assert_eq!(next("00 1b 00 00"), [-0xe6]);
    assert_eq!(next("00 00 00 00"), [-0x1b]);
}

#[test]
fn errors_leave_the_keys() {
    let map = ReportMap::boot_keyboard();
    for error in ["01", "02", "03"] {
        let keyboard = &mut Keyboard::new();
        assert_eq!(update(keyboard, &map, "01 00 04 05 00 00 00 00"), [0xe0, 4, 5]);
        let all = [error; 6].join(" ");
        assert_eq!(update(keyboard, &map, &format!("02 00 {all}")), [-0xe0, 0xe1]);
        assert_eq!(update(keyboard, &map, "02 00 04 00 00 00 00 00"), [-5]);
        assert_eq!(keyboard.update(&map, &[0; 7]).err(), Some(Error::Truncated));
        assert_eq!(keyboard.down().iter().collect::<Vec<_>>(), [4, 0xe1]);
        assert_eq!(signed(keyboard.release()), [-4, -0xe1]);
        assert!(keyboard.down().is_empty());
    }
}

#[test]
fn order_of_changes() {
    let map = ReportMap::boot_keyboard();
    let keyboard = &mut Keyboard::new();
    assert_eq!(update(keyboard, &map, "22 00 05 04 00 00 00 00"), [0xe1, 0xe5, 4, 5]);
    assert_eq!(update(keyboard, &map, "01 00 06 04 00 00 00 00"), [-5, -0xe1, -0xe5, 0xe0, 6]);
    assert_eq!(update(keyboard, &map, "01 00 04 06 04 06 00 00"), [], "order means nothing");
}

#[test]
fn two_reports_of_keys() {
    let map = ReportMap::parse(&bytes(TWO_KEY_REPORTS)).unwrap();
    let keyboard = &mut Keyboard::new();
    assert_eq!(update(keyboard, &map, "01 02 04 05 00 00 00 00"), [0xe1, 4, 5]);
    let few = "02 00 03 00 00 00 00 00 00 00 00 00 00 00 00 00";
    assert_eq!(update(keyboard, &map, few), [], "both have 4 and 5");
    assert_eq!(update(keyboard, &map, "01 00 00 00 00 00 00 00"), [-0xe1]);
    let none = "02 00 00 00 00 00 00 00 00 00 00 00 00 00 00 00";
    assert_eq!(update(keyboard, &map, none), [-4, -5]);
    assert_eq!(update(keyboard, &map, "07 00 04"), [], "no report of keys");
}

/// The state after these keys went down.
fn state(held: &[u8]) -> KeyState {
    let mut state = KeyState::new();
    for &usage in held {
        state.update(KeyEvent { usage, is_down: true });
    }
    state
}

const CTRL: u8 = 0xe0;
const SHIFT: u8 = 0xe1;
const ALT: u8 = 0xe2;
const RIGHT_CTRL: u8 = 0xe4;
const RIGHT_SHIFT: u8 = 0xe5;
const ALTGR: u8 = 0xe6;
const CAPS_LOCK: u8 = 0x39;
const NUM_LOCK: u8 = 0x53;

/// The characters of the keys with characters, from the one left of 1 to the one beside
/// the right Shift, row by row as they are on the keyboard; a space for none.
fn typed(layout: Layout, held: &[u8]) -> String {
    let rows: [&[u8]; 4] = [
        &[0x35, 0x1e, 0x1f, 0x20, 0x21, 0x22, 0x23, 0x24, 0x25, 0x26, 0x27, 0x2d, 0x2e],
        &[0x14, 0x1a, 0x08, 0x15, 0x17, 0x1c, 0x18, 0x0c, 0x12, 0x13, 0x2f, 0x30],
        &[0x04, 0x16, 0x07, 0x09, 0x0a, 0x0b, 0x0d, 0x0e, 0x0f, 0x33, 0x34, 0x32],
        &[0x64, 0x1d, 0x1b, 0x06, 0x19, 0x05, 0x11, 0x10, 0x36, 0x37, 0x38],
    ];
    let state = state(held);
    let c = |usage| match layout.key(usage, &state) {
        Some(Key::Char(c)) => c,
        None => ' ',
        key => panic!("{key:?}"),
    };
    let keys = rows.iter().flat_map(|row| row.iter().map(|&usage| c(usage)).chain(['\n']));
    keys.collect()
}

/// The states of Microsoft's reference for the UK layout.
#[test]
fn uk_layout() {
    assert_eq!(Layout::default(), Layout::Uk);
    let uk = |held: &[u8]| typed(Layout::Uk, held);
    let plain = "`1234567890-=\nqwertyuiop[]\nasdfghjkl;'#\n\\zxcvbnm,./\n";
    let shift = "¬!\"£$%^&*()_+\nQWERTYUIOP{}\nASDFGHJKL:@~\n|ZXCVBNM<>?\n";
    let caps = "`1234567890-=\nQWERTYUIOP[]\nASDFGHJKL;'#\n\\ZXCVBNM,./\n";
    let shift_caps = "¬!\"£$%^&*()_+\nqwertyuiop{}\nasdfghjkl:@~\n|zxcvbnm<>?\n";
    let altgr = "¦   €        \n  é   úíó   \ná          \\\n           \n";
    let shift_altgr = "             \n  É   ÚÍÓ   \nÁ          |\n           \n";
    let caps_altgr = "¦   €        \n  É   ÚÍÓ   \nÁ          \\\n           \n";
    assert_eq!(uk(&[]), plain);
    assert_eq!(uk(&[SHIFT]), shift);
    assert_eq!(uk(&[RIGHT_SHIFT]), shift);
    assert_eq!(uk(&[CAPS_LOCK]), caps);
    assert_eq!(uk(&[CAPS_LOCK, SHIFT]), shift_caps);
    assert_eq!(uk(&[ALTGR]), altgr);
    assert_eq!(uk(&[ALTGR, SHIFT]), shift_altgr);
    assert_eq!(uk(&[ALTGR, CAPS_LOCK]), caps_altgr);
    assert_eq!(uk(&[ALT]), plain);
}

/// The states of Microsoft's reference for the US layout.
#[test]
fn us_layout() {
    let us = |held: &[u8]| typed(Layout::Us, held);
    let plain = "`1234567890-=\nqwertyuiop[]\nasdfghjkl;'\\\n\\zxcvbnm,./\n";
    let shift = "~!@#$%^&*()_+\nQWERTYUIOP{}\nASDFGHJKL:\"|\n|ZXCVBNM<>?\n";
    let shift_caps = "~!@#$%^&*()_+\nqwertyuiop{}\nasdfghjkl:\"|\n|zxcvbnm<>?\n";
    assert_eq!(us(&[]), plain);
    assert_eq!(us(&[SHIFT]), shift);
    assert_eq!(us(&[CAPS_LOCK, RIGHT_SHIFT]), shift_caps);
    assert_eq!(us(&[ALTGR]), plain, "it is an Alt");
}

#[test]
fn both_keys_beside_enter_are_the_same() {
    for held in [&[][..], &[SHIFT], &[ALTGR], &[ALTGR, SHIFT], &[CTRL]] {
        for layout in [Layout::Uk, Layout::Us] {
            assert_eq!(layout.key(0x31, &state(held)), layout.key(0x32, &state(held)));
        }
    }
}

#[test]
fn control_characters() {
    let none = |count| " ".repeat(count);
    let letters = "\x11\x17\x05\x12\x14\x19\x15\x09\x0f\x10\x1b\x1d";
    let home = "\x01\x13\x04\x06\x07\x08\x0a\x0b\x0c";
    let last = "\x1a\x18\x03\x16\x02\x0e\x0d";
    let uk = format!("{}\n{letters}\n{home}  \x1c\n\x1c{last}   \n", none(13));
    let us = format!("{}\n{letters}\n{home}  \x1c\n\x1c{last}   \n", none(13));
    for ctrl in [CTRL, RIGHT_CTRL] {
        assert_eq!(typed(Layout::Uk, &[ctrl]), uk);
        assert_eq!(typed(Layout::Uk, &[ctrl, CAPS_LOCK]), uk);
        assert_eq!(typed(Layout::Us, &[ctrl]), us);
    }
    let shifted = |layout: Layout, usage| layout.key(usage, &state(&[CTRL, SHIFT]));
    for layout in [Layout::Uk, Layout::Us] {
        assert_eq!(shifted(layout, 0x23), Some(Key::Char('\x1e')));
        assert_eq!(shifted(layout, 0x2d), Some(Key::Char('\x1f')));
        assert_eq!(shifted(layout, 0x06), Some(Key::Char('\x03')));
        for (usage, c) in [(0x28, '\n'), (0x29, '\x1b'), (0x2a, '\x08'), (0x2b, '\t'), (0x2c, ' ')]
        {
            for held in [&[][..], &[CTRL], &[SHIFT], &[ALTGR], &[CAPS_LOCK]] {
                assert_eq!(layout.key(usage, &state(held)), Some(Key::Char(c)));
            }
        }
    }
    assert_eq!(shifted(Layout::Us, 0x20), None, "Ctrl and the US map's # on the 3");
    assert_eq!(shifted(Layout::Uk, 0x32), None);
    assert_eq!(shifted(Layout::Uk, 0x34), Some(Key::Char('\0')));
    assert_eq!(shifted(Layout::Us, 0x1f), Some(Key::Char('\0')));
}

#[test]
fn keypad() {
    let typed = |held: &[u8]| {
        (0x54..=0x63).map(|usage| Layout::Uk.key(usage, &state(held))).collect::<Vec<_>>()
    };
    let digits: Vec<_> = "/*-+\n1234567890.".chars().map(|c| Some(Key::Char(c))).collect();
    assert_eq!(typed(&[]), digits);
    let mut names = digits[..5].to_vec();
    names.extend([Key::End, Key::Down, Key::PageDown, Key::Left].map(Some));
    names.push(None);
    names.extend([Key::Right, Key::Home, Key::Up, Key::PageUp, Key::Insert].map(Some));
    names.push(Some(Key::Char('\x7f')));
    assert_eq!(typed(&[NUM_LOCK]), names);
    assert_eq!(typed(&[NUM_LOCK, NUM_LOCK]), digits);
}

#[test]
fn keys_with_names() {
    let keys = |range: core::ops::RangeInclusive<u8>| {
        range.map(|usage| Layout::Uk.key(usage, &KeyState::new()).unwrap()).collect::<Vec<_>>()
    };
    assert_eq!(keys(0x3a..=0x45), (1..=12).map(Key::F).collect::<Vec<_>>());
    assert_eq!(keys(0x68..=0x73), (13..=24).map(Key::F).collect::<Vec<_>>());
    let middle = [
        Key::PrintScreen,
        Key::ScrollLock,
        Key::Pause,
        Key::Insert,
        Key::Home,
        Key::PageUp,
        Key::Char('\x7f'),
        Key::End,
        Key::PageDown,
        Key::Right,
        Key::Left,
        Key::Down,
        Key::Up,
        Key::NumLock,
    ];
    assert_eq!(keys(0x46..=0x53), middle);
    assert_eq!(keys(0x39..=0x39), [Key::CapsLock]);
    assert_eq!(keys(0x65..=0x65), [Key::Menu]);
    assert_eq!(keys(0x67..=0x67), [Key::Char('=')]);
    let left = [Key::Ctrl, Key::Shift, Key::Alt, Key::Gui];
    assert_eq!(keys(0xe0..=0xe3), left);
    assert_eq!(keys(0xe4..=0xe7), [Key::Ctrl, Key::Shift, Key::AltGr, Key::Gui]);
    assert_eq!(Layout::Us.key(ALTGR, &KeyState::new()), Some(Key::Alt));
    for usage in [0, 1, 2, 3, 0x66, 0x74, 0x7f, 0xa5, 0xdf, 0xe8, 0xff] {
        assert_eq!(Layout::Uk.key(usage, &KeyState::new()), None, "{usage:#x}");
    }
}

#[test]
fn modifiers_and_locks() {
    let mut now = state(&[SHIFT, RIGHT_SHIFT, ALTGR]);
    assert!(now.has_shift() && now.has_altgr(Layout::Uk) && !now.has_alt(Layout::Uk));
    assert!(now.has_alt(Layout::Us) && !now.has_altgr(Layout::Us) && !now.has_ctrl());
    now.update(KeyEvent { usage: SHIFT, is_down: false });
    assert!(now.has_shift(), "the other is down");
    now.update(KeyEvent { usage: RIGHT_SHIFT, is_down: false });
    assert!(!now.has_shift());
    now.update(KeyEvent { usage: CAPS_LOCK, is_down: true });
    now.update(KeyEvent { usage: CAPS_LOCK, is_down: false });
    assert!(now.caps_lock, "until it is pressed again");
    now.update(KeyEvent { usage: CAPS_LOCK, is_down: true });
    assert!(!now.caps_lock);
}

/// The reports that QEMU's keyboard sends for three keys, twice as it does.
#[test]
fn reports_to_characters() {
    let map = ReportMap::parse(&bytes(QEMU_KEYBOARD)).unwrap();
    let reports = [
        "02 00 00 00 00 00 00 00",
        "02 00 64 00 00 00 00 00",
        "02 00 00 00 00 00 00 00",
        "00 00 00 00 00 00 00 00",
        "00 00 31 00 00 00 00 00",
        "00 00 00 00 00 00 00 00",
        "00 00 00 00 00 00 00 00",
        "40 00 00 00 00 00 00 00",
        "40 00 21 00 00 00 00 00",
        "40 00 00 00 00 00 00 00",
    ];
    let typed = |layout: Layout| {
        let (mut keyboard, mut state) = (Keyboard::new(), KeyState::new());
        let mut typed = String::new();
        for report in reports {
            for event in keyboard.update(&map, &bytes(report)).unwrap() {
                state.update(event);
                if let (true, Some(Key::Char(c))) = (event.is_down, layout.key(event.usage, &state))
                {
                    typed.push(c);
                }
            }
        }
        typed
    };
    assert_eq!(typed(Layout::Uk), "|#€");
    assert_eq!(typed(Layout::Us), "|\\4");
}
