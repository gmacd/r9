//! What keys mean: characters, by the layout that is printed on them, or names.

use crate::keyboard::KeyEvent;

const CAPS_LOCK: u8 = 0x39;
const NUM_LOCK: u8 = 0x53;
const MODIFIERS: u8 = 0xe0;

const CTRL: u8 = 1 << 0 | 1 << 4;
const SHIFT: u8 = 1 << 1 | 1 << 5;
const LEFT_ALT: u8 = 1 << 2;
const RIGHT_ALT: u8 = 1 << 6;

/// What a key means.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Key {
    /// A character.  Enter is a newline, Delete 0x7f and Backspace 0x08.
    Char(char),
    /// A function key, 1 to 24.
    F(u8),
    Up,
    Down,
    Left,
    Right,
    Home,
    End,
    PageUp,
    PageDown,
    Insert,
    PrintScreen,
    ScrollLock,
    Pause,
    Menu,
    CapsLock,
    NumLock,
    Ctrl,
    Shift,
    Alt,
    AltGr,
    Gui,
}

/// The modifiers that are down, and the locks.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KeyState {
    /// Bit n is the key with the usage 0xe0 + n.
    modifiers: u8,
    pub caps_lock: bool,
    pub num_lock: bool,
}

impl Default for KeyState {
    fn default() -> Self {
        Self::new()
    }
}

impl KeyState {
    /// No modifiers, and the keypad giving digits.
    pub const fn new() -> Self {
        Self { modifiers: 0, caps_lock: false, num_lock: true }
    }

    /// Take a key that went down or came up, before asking what it means.
    pub fn update(&mut self, event: KeyEvent) {
        match event.usage {
            usage @ MODIFIERS..=0xe7 => {
                let bit = 1 << (usage - MODIFIERS);
                if event.is_down {
                    self.modifiers |= bit;
                } else {
                    self.modifiers &= !bit;
                }
            }
            CAPS_LOCK => self.caps_lock ^= event.is_down,
            NUM_LOCK => self.num_lock ^= event.is_down,
            _ => {}
        }
    }

    pub fn has_ctrl(&self) -> bool {
        self.modifiers & CTRL != 0
    }

    pub fn has_shift(&self) -> bool {
        self.modifiers & SHIFT != 0
    }

    /// Whether an Alt is down, which on a layout with AltGr is only the left one.
    pub fn has_alt(&self, layout: Layout) -> bool {
        let alts = if layout.has_altgr() { LEFT_ALT } else { LEFT_ALT | RIGHT_ALT };
        self.modifiers & alts != 0
    }

    /// Whether AltGr is down, if `layout` has it.
    pub fn has_altgr(&self, layout: Layout) -> bool {
        layout.has_altgr() && self.modifiers & RIGHT_ALT != 0
    }
}

/// What is printed on the keys.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Layout {
    #[default]
    Uk,
    Us,
}

/// The characters of the usages 0x1e to 0x38, without Shift and with it, on a US keyboard.
/// Those from 0x28 to 0x2c are the same with Shift.
const US: [[char; 2]; 27] = [
    ['1', '!'],
    ['2', '@'],
    ['3', '#'],
    ['4', '$'],
    ['5', '%'],
    ['6', '^'],
    ['7', '&'],
    ['8', '*'],
    ['9', '('],
    ['0', ')'],
    ['\n', '\n'],
    ['\x1b', '\x1b'],
    ['\x08', '\x08'],
    ['\t', '\t'],
    [' ', ' '],
    ['-', '_'],
    ['=', '+'],
    ['[', '{'],
    [']', '}'],
    ['\\', '|'],
    ['\\', '|'],
    [';', ':'],
    ['\'', '"'],
    ['`', '~'],
    [',', '<'],
    ['.', '>'],
    ['/', '?'],
];

const US_FIRST: u8 = 0x1e;

/// The characters of the keypad from 0x54 to 0x58.
const KEYPAD_SIGNS: [char; 5] = ['/', '*', '-', '+', '\n'];

/// What the keypad's 1 to 9, 0 and point are without Num Lock.
const KEYPAD_NAMES: [Option<Key>; 11] = [
    Some(Key::End),
    Some(Key::Down),
    Some(Key::PageDown),
    Some(Key::Left),
    None,
    Some(Key::Right),
    Some(Key::Home),
    Some(Key::Up),
    Some(Key::PageUp),
    Some(Key::Insert),
    Some(Key::Char('\x7f')),
];

const KEYPAD_CHARS: [char; 11] = ['1', '2', '3', '4', '5', '6', '7', '8', '9', '0', '.'];

impl Layout {
    fn has_altgr(self) -> bool {
        self == Layout::Uk
    }

    /// What the key with `usage` means now, or nothing.
    pub fn key(self, usage: u8, state: &KeyState) -> Option<Key> {
        let key = match usage {
            0x04..=0x27 | 0x2d..=0x38 | 0x64 => return self.sign(usage, state).map(Key::Char),
            0x28..=0x2c => Key::Char(US[usize::from(usage - US_FIRST)][0]),
            CAPS_LOCK => Key::CapsLock,
            0x3a..=0x45 => Key::F(usage - 0x3a + 1),
            0x46 => Key::PrintScreen,
            0x47 => Key::ScrollLock,
            0x48 => Key::Pause,
            0x49 => Key::Insert,
            0x4a => Key::Home,
            0x4b => Key::PageUp,
            0x4c => Key::Char('\x7f'),
            0x4d => Key::End,
            0x4e => Key::PageDown,
            0x4f => Key::Right,
            0x50 => Key::Left,
            0x51 => Key::Down,
            0x52 => Key::Up,
            NUM_LOCK => Key::NumLock,
            0x54..=0x58 => Key::Char(KEYPAD_SIGNS[usize::from(usage - 0x54)]),
            0x59..=0x63 if state.num_lock => Key::Char(KEYPAD_CHARS[usize::from(usage - 0x59)]),
            0x59..=0x63 => return KEYPAD_NAMES[usize::from(usage - 0x59)],
            0x65 => Key::Menu,
            0x67 => Key::Char('='),
            0x68..=0x73 => Key::F(usage - 0x68 + 13),
            0xe0 | 0xe4 => Key::Ctrl,
            0xe1 | 0xe5 => Key::Shift,
            0xe6 if self.has_altgr() => Key::AltGr,
            0xe2 | 0xe6 => Key::Alt,
            0xe3 | 0xe7 => Key::Gui,
            _ => return None,
        };
        Some(key)
    }

    /// The character of a key that has a letter, a digit or a sign on it.
    fn sign(self, usage: u8, state: &KeyState) -> Option<char> {
        let shift = state.has_shift();
        let c = if state.has_altgr(self) {
            uk_altgr(usage, shift)?
        } else if let letter @ 0x04..=0x1d = usage {
            char::from(b'a' + letter - 0x04)
        } else {
            let us = US[usize::from(if usage == 0x64 { 0x31 } else { usage } - US_FIRST)];
            let signs = if self == Layout::Uk { uk(usage).unwrap_or(us) } else { us };
            signs[usize::from(shift)]
        };
        if state.has_ctrl() {
            return control(if self == Layout::Uk && c == '#' { '\\' } else { c });
        }
        if c.is_alphabetic() && shift != state.caps_lock {
            c.to_uppercase().next()
        } else {
            Some(c)
        }
    }
}

/// The signs that a UK keyboard has elsewhere than a US one, without Shift and with it.
fn uk(usage: u8) -> Option<[char; 2]> {
    Some(match usage {
        0x1f => ['2', '"'],
        0x20 => ['3', '£'],
        0x31 | 0x32 => ['#', '~'],
        0x34 => ['\'', '@'],
        0x35 => ['`', '¬'],
        _ => return None,
    })
}

/// What a UK keyboard gives with AltGr; letters are small.
fn uk_altgr(usage: u8, shift: bool) -> Option<char> {
    Some(match (usage, shift) {
        (0x04, _) => 'á',
        (0x08, _) => 'é',
        (0x0c, _) => 'í',
        (0x12, _) => 'ó',
        (0x18, _) => 'ú',
        (0x21, false) => '€',
        (0x35, false) => '¦',
        (0x31 | 0x32, false) => '\\',
        (0x31 | 0x32, true) => '|',
        _ => return None,
    })
}

/// The control character that Ctrl makes of `c`, if there is one.
fn control(c: char) -> Option<char> {
    match c {
        '@'..='_' | 'a'..='z' => char::from_u32(c as u32 & 0x1f),
        _ => None,
    }
}
