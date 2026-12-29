//! Characters, and which of them count in a comparison and as what.

use crate::order::Rules;

/// Whether `byte` is white space: a space or a tab.
pub fn is_blank(byte: &u8) -> bool {
    matches!(byte, b' ' | b'\t')
}

/// The bytes that `bytes` starts with that are blanks.
pub fn blanks(bytes: &[u8]) -> usize {
    bytes.iter().position(|byte| !is_blank(byte)).unwrap_or(bytes.len())
}

/// The first character of `bytes`, which isn't empty, and its length.  A byte that is no part
/// of a rune is a character of its own, and `None`.
pub fn first(bytes: &[u8]) -> (Option<char>, usize) {
    let len = match bytes[0] {
        byte @ 0x00..=0x7f => return (Some(byte.into()), 1),
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        _ => 4,
    };
    let text = bytes.get(..len).and_then(|bytes| core::str::from_utf8(bytes).ok());
    match text.and_then(|text| text.chars().next()) {
        Some(rune) => (Some(rune), len),
        None => (None, 1),
    }
}

/// The length of the first `count` characters of `bytes`, or of all when there are fewer.
pub fn length_of(bytes: &[u8], count: usize) -> usize {
    let mut at = 0;
    for _ in 0..count {
        if at == bytes.len() {
            break;
        }
        at += first(&bytes[at..]).1;
    }
    at
}

/// The bytes of a key that count under its rules, each letter as what it counts as.
pub struct Significant<'a> {
    rest: &'a [u8],
    rules: Rules,
    /// A character of more than one byte, of which those from `at` on are still to come.
    bytes: [u8; 4],
    at: usize,
    len: usize,
}

impl<'a> Significant<'a> {
    pub fn new(key: &'a [u8], rules: Rules) -> Significant<'a> {
        Significant { rest: key, rules, bytes: [0; 4], at: 0, len: 0 }
    }

    /// Whether an ASCII character counts.
    fn counts(&self, byte: u8) -> bool {
        let rules = &self.rules;
        !(rules.no_blanks && is_blank(&byte)
            || rules.printable && !matches!(byte, b' '..=b'~')
            || rules.dictionary && !(byte.is_ascii_alphanumeric() || is_blank(&byte)))
    }
}

impl Iterator for Significant<'_> {
    type Item = u8;

    fn next(&mut self) -> Option<u8> {
        if self.at < self.len {
            self.at += 1;
            return Some(self.bytes[self.at - 1]);
        }
        loop {
            let byte = *self.rest.first()?;
            if byte.is_ascii() {
                self.rest = &self.rest[1..];
                if self.counts(byte) {
                    return Some(if self.rules.fold { byte.to_ascii_uppercase() } else { byte });
                }
                continue;
            }
            let (rune, len) = first(self.rest);
            self.rest = &self.rest[len..];
            if self.rules.printable
                || self.rules.dictionary && !rune.is_some_and(char::is_alphanumeric)
            {
                continue;
            }
            let Some(rune) = rune else { return Some(byte) };
            let rune = if self.rules.fold { fold(rune) } else { rune };
            self.len = rune.encode_utf8(&mut self.bytes).len();
            self.at = 1;
            return Some(self.bytes[0]);
        }
    }
}

/// The upper case of `rune` without its accents.  A letter whose upper case is not one letter,
/// such as `ß`, stays as it is.
fn fold(rune: char) -> char {
    let place = |from: char| (rune as usize).checked_sub(from as usize);
    let base = place('\u{c0}')
        .and_then(|at| LATIN.get(at))
        .or_else(|| place('\u{1e00}').and_then(|at| LATIN_ADDITIONAL.get(at)));
    match (base, rune) {
        (_, 'Ǣ' | 'ǣ' | 'Ǽ' | 'ǽ') => 'Æ',
        (_, 'Ǿ' | 'ǿ') => 'Ø',
        (_, 'Ǯ' | 'ǯ') => 'Ʒ',
        (Some(&base), _) if base != b'.' => base.into(),
        _ => {
            let mut upper = rune.to_uppercase();
            if upper.len() == 1 { upper.next().unwrap_or(rune) } else { rune }
        }
    }
}

/// The letter under the accents of each character from U+00C0 to U+024F in upper case, by the
/// decompositions of Unicode, or `.` where that is no letter of ASCII or the character has no
/// accent.
const LATIN: &[u8; 0x190] = b"\
AAAAAA.CEEEEIIII.NOOOOO..UUUUY..AAAAAA.CEEEEIIII.NOOOOO..UUUUY.Y\
AAAAAACCCCCCCCDD..EEEEEEEEEEGGGGGGGGHH..IIIIIIIII...JJKK.LLLLLL.\
...NNNNNN...OOOOOO..RRRRRRSSSSSSSSTTTT..UUUUUUUUUUUUWWYYYZZZZZZ.\
................................OO.............UU...............\
.............AAIIOOUUUUUUUUUU.AAAA....GGKKOOOO..J...GG..NNAA....\
AAAAEEEEIIIIOOOORRRRUUUUSSTT..HH......AAEEOOOOOOOOYY............\
................";

/// The same for U+1E00 to U+1EFF.
const LATIN_ADDITIONAL: &[u8; 0x100] = b"\
AABBBBBBCCDDDDDDDDDDEEEEEEEEEEFFGGHHHHHHHHHHIIIIKKKKKKLLLLLLLLMM\
MMMMNNNNNNNNOOOOOOOOPPPPRRRRRRRRSSSSSSSSSSTTTTTTTTUUUUUUUUUUVVVV\
WWWWWWWWWWXXXXYYZZZZZZHTWY.S....AAAAAAAAAAAAAAAAAAAAAAAAEEEEEEEE\
EEEEEEEEIIIIOOOOOOOOOOOOOOOOOOOOOOOOUUUUUUUUUUUUUUYYYYYYYY......";
