//! What a keyboard's reports say, as the messages that `/dev/kbdin` takes: `k` and `K` with
//! the keys that are down, and `c` with a character that was typed.  `port/src/devinput.rs`
//! describes them.

use crate::Result;
use crate::keyboard::{Changes, KeyEvent, KeySet, Keyboard};
use crate::keymap::{Key, KeyState, Layout};
use crate::report::ReportMap;

/// The most bytes of keys in a message.  More keys than that are left out.
pub const KEYS_MAX: usize = 128;

/// The most interfaces of a keyboard that can have keys.
pub const SOURCES_MAX: usize = 4;

/// A letter, the keys and a zero byte.
struct Message {
    bytes: [u8; KEYS_MAX + 2],
    len: usize,
}

impl Message {
    fn new(kind: u8) -> Self {
        let mut bytes = [0; KEYS_MAX + 2];
        bytes[0] = kind;
        Self { bytes, len: 1 }
    }

    /// Add `key`, once.
    fn add(&mut self, key: char) {
        let len = key.len_utf8();
        let has_it = self.keys().contains(key);
        if !has_it && self.len + len <= KEYS_MAX + 1 {
            key.encode_utf8(&mut self.bytes[self.len..]);
            self.len += len;
        }
    }

    fn keys(&self) -> &str {
        core::str::from_utf8(&self.bytes[1..self.len]).unwrap_or("")
    }

    fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len + 1]
    }
}

/// What a key is called in `k` and `K`, as in Plan 9's and 9front's `keyboard(6)`.
fn name(key: Key) -> Option<char> {
    Some(match key {
        Key::Char(c) => c,
        Key::F(number @ 1..=12) => char::from_u32(0xf000 + u32::from(number))?,
        Key::F(_) | Key::Menu => return None,
        Key::Home => '\u{f00d}',
        Key::Up => '\u{f00e}',
        Key::PageUp => '\u{f00f}',
        Key::PrintScreen => '\u{f010}',
        Key::Left => '\u{f011}',
        Key::Right => '\u{f012}',
        Key::PageDown => '\u{f013}',
        Key::Insert => '\u{f014}',
        Key::Alt => '\u{f015}',
        Key::Shift => '\u{f016}',
        Key::Ctrl => '\u{f017}',
        Key::End => '\u{f018}',
        Key::ScrollLock => '\u{f019}',
        Key::Down => '\u{f800}',
        Key::Pause => '\u{f861}',
        Key::CapsLock => '\u{f864}',
        Key::NumLock => '\u{f865}',
        Key::AltGr => '\u{f867}',
        Key::Gui => '\u{f868}',
    })
}

/// One keyboard, from its reports to messages.  Those that belong together are handed over one
/// after the other.
///
/// A keyboard may have its keys in several interfaces, such as the first six in one and the others
/// in the next.  Each is a source, a number below [`SOURCES_MAX`], and a key is down while any
/// has it.
#[derive(Clone, Debug)]
pub struct Typist {
    layout: Layout,
    keyboards: [Keyboard; SOURCES_MAX],
    state: KeyState,
    down: KeySet,

    /// The key that repeats while it is held: the last that typed a character.
    held: Option<u8>,
}

impl Typist {
    pub fn new(layout: Layout) -> Self {
        Self {
            layout,
            keyboards: core::array::from_fn(|_| Keyboard::new()),
            state: KeyState::new(),
            down: KeySet::EMPTY,
            held: None,
        }
    }

    /// Take a report of `source`, which `map` describes, and give `tell` the messages.  One that
    /// gives an error lets all keys of the source go, since it may have said that.
    ///
    /// # Panics
    ///
    /// If `source` is not below [`SOURCES_MAX`].
    pub fn report(
        &mut self,
        source: usize,
        map: &ReportMap,
        report: &[u8],
        tell: &mut dyn FnMut(&[u8]),
    ) -> Result<()> {
        let result = self.keyboards[source].update(map, report).map(drop);
        if result.is_err() {
            self.keyboards[source].release();
        }
        self.change_to_reported(tell);
        result
    }

    /// Let go of all keys of `source`, as when a report of it was lost.
    ///
    /// # Panics
    ///
    /// If `source` is not below [`SOURCES_MAX`].
    pub fn release(&mut self, source: usize, tell: &mut dyn FnMut(&[u8])) {
        self.keyboards[source].release();
        self.change_to_reported(tell);
    }

    fn change_to_reported(&mut self, tell: &mut dyn FnMut(&[u8])) {
        let down = self.keyboards.iter().fold(KeySet::EMPTY, |all, one| all.union(one.down()));
        Changes::between(self.down, down).for_each(|event| self.change(event, tell));
    }

    /// The usage of the key that is held and repeats.
    pub fn held(&self) -> Option<u8> {
        self.held
    }

    /// Type the character of the key that is held once more.
    pub fn repeat(&self, tell: &mut dyn FnMut(&[u8])) {
        if let Some(c) = self.held.and_then(|usage| self.typed(usage)) {
            tell_typed(c, tell);
        }
    }

    pub(crate) fn change(&mut self, event: KeyEvent, tell: &mut dyn FnMut(&[u8])) {
        let KeyEvent { usage, is_down } = event;
        self.state.update(event);
        if is_down {
            self.down.insert(usage.into());
        } else {
            self.down.remove(usage);
            self.held = self.held.filter(|held| *held != usage);
        }
        if self.name(usage).is_some() {
            let mut message = Message::new(if is_down { b'k' } else { b'K' });
            self.down.iter().filter_map(|usage| self.name(usage)).for_each(|key| message.add(key));
            tell(message.as_bytes());
        }
        if is_down && let Some(c) = self.typed(usage) {
            self.held = Some(usage);
            tell_typed(c, tell);
        }
    }

    /// The name of a key, which no modifier or lock changes.
    fn name(&self, usage: u8) -> Option<char> {
        self.layout.key(usage, &KeyState::new()).and_then(name)
    }

    /// The character that a key types now.  The console takes no zero character.
    fn typed(&self, usage: u8) -> Option<char> {
        match self.layout.key(usage, &self.state) {
            Some(Key::Char(c)) if c != '\0' => Some(c),
            _ => None,
        }
    }
}

fn tell_typed(c: char, tell: &mut dyn FnMut(&[u8])) {
    let mut message = Message::new(b'c');
    message.add(c);
    tell(message.as_bytes());
}
