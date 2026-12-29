//! The game's keys, from the messages of `/dev/kbd`.
//!
//! A message is `k` or `K` and the characters of all keys that are down, and the game wants to
//! hear of each key that goes down or up.

use alloc::vec::Vec;

/// A key of the game that went down or up.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Change {
    pub is_down: bool,
    pub key: u8,
}

/// The game's numbers for keys that aren't characters.
pub const FIRE: u8 = CTRL;
pub const USE: u8 = b' ';
pub const STEP_LEFT: u8 = b',';
pub const STEP_RIGHT: u8 = b'.';
const CTRL: u8 = 0x9d;
const SHIFT: u8 = 0xb6;
const ALT: u8 = 0xb8;
const BACKSPACE: u8 = 0x7f;
const ENTER: u8 = 13;

/// Which keys are down.
#[derive(Debug, Default)]
pub struct Keys {
    down: Vec<u8>,
    /// Those of them that the game doesn't know of, as they went down before.
    untold: Vec<u8>,
    has_begun: bool,
}

impl Keys {
    pub const fn new() -> Keys {
        Keys { down: Vec::new(), untold: Vec::new(), has_begun: false }
    }

    /// Give `tell` what `messages` change, each of which ends in a zero byte.
    pub fn read(&mut self, messages: &[u8], tell: &mut dyn FnMut(Change)) {
        for message in messages.split(|byte| *byte == 0) {
            let Some((kind @ (b'k' | b'K'), text)) = message.split_first() else { continue };
            let Ok(text) = core::str::from_utf8(text) else { continue };
            let mut down = Vec::new();
            for key in text.chars().filter_map(key) {
                if !down.contains(&key) {
                    down.push(key);
                }
            }
            // The first message can tell of keys that went down before anyone listened.
            let is_told = self.has_begun || *kind == b'k';
            self.has_begun = true;
            let before = core::mem::replace(&mut self.down, down);
            if !is_told {
                self.untold.clone_from(&self.down);
            } else {
                let is_known = |key: &&u8| !self.untold.contains(key);
                for key in before.iter().filter(|key| !self.down.contains(key)).filter(is_known) {
                    tell(Change { is_down: false, key: *key });
                }
                for key in self.down.iter().filter(|key| !before.contains(key)) {
                    tell(Change { is_down: true, key: *key });
                }
                self.untold.retain(|key| self.down.contains(key));
            }
        }
    }
}

/// The game's key for the one that `kbd` calls `c`.
fn key(c: char) -> Option<u8> {
    let key = match c {
        '\n' | '\r' => ENTER,
        '\u{8}' => BACKSPACE,
        '\u{7f}' => 0xd3,
        '\t' | '\u{1b}' | ' '..='~' => c.to_ascii_lowercase() as u8,
        // F1 to F10, and the two that came later.
        '\u{f001}'..='\u{f00a}' => 0xbb + (c as u32 - 0xf001) as u8,
        '\u{f00b}' => 0xd7,
        '\u{f00c}' => 0xd8,
        // Home, Up, Page Up, Print Screen, Left, Right, Page Down, Insert.
        '\u{f00d}' => 0xc7,
        '\u{f00e}' => 0xad,
        '\u{f00f}' => 0xc9,
        '\u{f010}' => 0xd9,
        '\u{f011}' => 0xac,
        '\u{f012}' => 0xae,
        '\u{f013}' => 0xd1,
        '\u{f014}' => 0xd2,
        '\u{f015}' | '\u{f867}' => ALT,
        '\u{f016}' => SHIFT,
        '\u{f017}' => CTRL,
        // End, Scroll Lock, Down, Pause, Caps Lock, Num Lock.
        '\u{f018}' => 0xcf,
        '\u{f019}' => 0xc6,
        '\u{f800}' => 0xaf,
        '\u{f861}' => 0xff,
        '\u{f864}' => 0xba,
        '\u{f865}' => 0xc5,
        _ => return None,
    };
    Some(key)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The changes that `messages` tell of, as `+` or `-` and the key.
    fn changes(keys: &mut Keys, messages: &str) -> Vec<(char, u8)> {
        let mut told = Vec::new();
        let mut tell = |Change { is_down, key }| told.push((if is_down { '+' } else { '-' }, key));
        keys.read(messages.as_bytes(), &mut tell);
        told
    }

    #[test]
    fn keys_go_down_and_up() {
        let mut keys = Keys::new();
        assert_eq!(changes(&mut keys, "ka\0ca\0"), [('+', b'a')]);
        assert_eq!(changes(&mut keys, "ca\0ca\0"), []);
        assert_eq!(changes(&mut keys, "ka\u{f017}\0"), [('+', FIRE)]);
        assert_eq!(changes(&mut keys, "K\u{f017}\0K\0"), [('-', b'a'), ('-', FIRE)]);
    }

    #[test]
    fn a_message_that_was_lost_is_made_good_by_the_next() {
        let mut keys = Keys::new();
        assert_eq!(changes(&mut keys, "kab\0"), [('+', b'a'), ('+', b'b')]);
        assert_eq!(changes(&mut keys, "Kbc\0"), [('-', b'a'), ('+', b'c')]);
    }

    #[test]
    fn keys_that_were_down_before_are_not_pressed() {
        let mut keys = Keys::new();
        assert_eq!(changes(&mut keys, "K\n\0"), []);
        assert_eq!(changes(&mut keys, "k\n \0"), [('+', USE)]);
        assert_eq!(changes(&mut keys, "K\0"), [('-', USE)]);
        assert_eq!(changes(&mut keys, "k\n\0K\0"), [('+', ENTER), ('-', ENTER)]);
    }

    #[test]
    fn two_keys_that_the_game_has_as_one_are_down_until_both_are_up() {
        let mut keys = Keys::new();
        assert_eq!(changes(&mut keys, "k\u{f015}\0k\u{f015}\u{f867}\0"), [('+', ALT)]);
        assert_eq!(changes(&mut keys, "K\u{f867}\0"), []);
        assert_eq!(changes(&mut keys, "K\0"), [('-', ALT)]);
    }

    #[test]
    fn what_the_game_does_not_know_is_left_out() {
        let mut keys = Keys::new();
        assert_eq!(changes(&mut keys, "\0x\0ké\u{f868}\0q\0"), []);
        keys.read(b"k\xff\0", &mut |change| panic!("{change:?}"));
    }

    #[test]
    fn no_two_keys_have_one_number() {
        let named = ('\u{f001}'..='\u{f019}').chain("\u{f800}\u{f861}\u{f864}\u{f865}".chars());
        let plain =
            "\t\n\u{1b}\u{8}\u{7f}".chars().chain((' '..='~').filter(|c| !c.is_uppercase()));
        let mut all: Vec<u8> = named.chain(plain).filter_map(key).collect();
        assert_eq!(all.len(), 29 + 5 + 95 - 26);
        all.sort();
        all.dedup();
        assert_eq!(all.len(), 29 + 5 + 95 - 26);
    }
}
