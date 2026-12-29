//! The keys that are down, and how that changes from report to report.

use core::ops::RangeInclusive;

use crate::Result;
use crate::report::{KEY_REPORTS_MAX, ReportMap};

/// Keys, by their usages on the keyboard page, 0x04 to 0xe7.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct KeySet {
    words: [u64; 4],
}

impl KeySet {
    pub const EMPTY: Self = Self { words: [0; 4] };

    /// Left Ctrl, Shift, Alt and GUI, then the right ones.
    pub const MODIFIERS: Self = Self { words: [0, 0, 0, 0xff << 32] };

    /// The usages that stand for a state of the keyboard, not a key.
    pub(crate) const ERRORS: RangeInclusive<u32> = 1..=3;

    const KEYS: RangeInclusive<u32> = 0x04..=0xe7;

    pub fn is_empty(&self) -> bool {
        *self == Self::EMPTY
    }

    pub fn contains(&self, usage: u8) -> bool {
        self.words[usize::from(usage / 64)] & 1 << (usage % 64) != 0
    }

    /// Add a key.  A usage that is no key's is left out.
    pub(crate) fn insert(&mut self, usage: u32) {
        if Self::KEYS.contains(&usage) {
            self.words[usage as usize / 64] |= 1 << (usage % 64);
        }
    }

    pub(crate) fn remove(&mut self, usage: u8) {
        self.words[usize::from(usage / 64)] &= !(1 << (usage % 64));
    }

    /// The keys in either set.
    pub(crate) fn union(self, other: Self) -> Self {
        self.combine(other, |a, b| a | b)
    }

    /// The keys in both sets.
    fn intersection(self, other: Self) -> Self {
        self.combine(other, |a, b| a & b)
    }

    /// The keys that are not in `other`.
    fn difference(self, other: Self) -> Self {
        self.combine(other, |a, b| a & !b)
    }

    fn combine(self, other: Self, with: fn(u64, u64) -> u64) -> Self {
        Self { words: core::array::from_fn(|at| with(self.words[at], other.words[at])) }
    }

    /// The keys, from the lowest usage.
    pub fn iter(self) -> impl Iterator<Item = u8> {
        (0..=u8::MAX).filter(move |&usage| self.contains(usage))
    }

    /// Take out the key with the lowest usage.
    fn take_first(&mut self) -> Option<u8> {
        let at = self.words.iter().position(|&word| word != 0)?;
        let bit = self.words[at].trailing_zeros();
        self.words[at] &= self.words[at] - 1;
        Some((at * 64) as u8 + bit as u8)
    }
}

/// A key that went down or came up.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct KeyEvent {
    pub usage: u8,
    pub is_down: bool,
}

/// What changed from one report to the next.  A report doesn't say in what order, so:
/// keys that came up, modifiers that came up, modifiers that went down, and then keys
/// that went down.  A key that comes with a modifier has it.
#[derive(Clone, Debug)]
pub struct Changes {
    steps: [(KeySet, bool); 4],
}

impl Changes {
    pub(crate) fn between(before: KeySet, after: KeySet) -> Self {
        let up = before.difference(after);
        let down = after.difference(before);
        Self {
            steps: [
                (up.difference(KeySet::MODIFIERS), false),
                (up.intersection(KeySet::MODIFIERS), false),
                (down.intersection(KeySet::MODIFIERS), true),
                (down.difference(KeySet::MODIFIERS), true),
            ],
        }
    }
}

impl Iterator for Changes {
    type Item = KeyEvent;

    fn next(&mut self) -> Option<KeyEvent> {
        self.steps.iter_mut().find_map(|(keys, is_down)| {
            Some(KeyEvent { usage: keys.take_first()?, is_down: *is_down })
        })
    }
}

/// The keys of one interface.
///
/// An interface may have keys in several reports, such as six keys in one and all in
/// another.  Each report speaks for its own fields only, so a key is down while any of
/// them has it.
#[derive(Clone, Debug, Default)]
pub struct Keyboard {
    down: [KeySet; KEY_REPORTS_MAX],
}

impl Keyboard {
    pub fn new() -> Self {
        Self::default()
    }

    /// The keys that are down.
    pub fn down(&self) -> KeySet {
        self.down.iter().fold(KeySet::EMPTY, |all, &keys| all.union(keys))
    }

    /// Take a report that `map` describes, always the same one.  When more keys are down
    /// than the keyboard can tell, only the modifiers change.  A report without keys
    /// changes nothing.
    ///
    /// Nor does one that gives an error, but what it would have said is lost, and that may be
    /// that a key came up.  The caller should then call [`Keyboard::release`], or the key can
    /// stay down.  A key that is still held is then pressed anew by the next good report.
    pub fn update(&mut self, map: &ReportMap, report: &[u8]) -> Result<Changes> {
        let before = self.down();
        if let Some(found) = map.keys(report)? {
            let down = &mut self.down[found.index];
            *down = if found.is_error {
                let keys = down.difference(KeySet::MODIFIERS);
                keys.union(found.keys.intersection(KeySet::MODIFIERS))
            } else {
                found.keys
            };
        }
        Ok(Changes::between(before, self.down()))
    }

    /// Let go of all keys, as when the keyboard is unplugged.
    pub fn release(&mut self) -> Changes {
        let before = self.down();
        *self = Self::new();
        Changes::between(before, KeySet::EMPTY)
    }
}
