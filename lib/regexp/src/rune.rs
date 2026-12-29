//! Characters: decoding and folding them.

/// The character that is byte 0, when that is no part of a rune.
const BROKEN: u32 = char::MAX as u32 + 1;

/// The most bytes in a character.
const LONGEST: usize = 4;

/// The first character of `bytes` and its length: a rune, or a byte that begins none,
/// which is numbered above them.
#[inline]
pub fn decode(bytes: &[u8]) -> Option<(u32, usize)> {
    let first = *bytes.first()?;
    let len = match first {
        0x00..=0x7f => return Some((u32::from(first), 1)),
        0x80..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xff => 4,
    };
    let rune = bytes.get(..len).and_then(|bytes| core::str::from_utf8(bytes).ok()?.chars().next());
    Some(rune.map_or((BROKEN + u32::from(first), 1), |rune| (u32::from(rune), len)))
}

/// The last character of `bytes` and its length, as [`decode`] gives it when all before it was
/// decoded.
pub fn decode_last(bytes: &[u8]) -> Option<(u32, usize)> {
    let last = *bytes.last()?;
    let starts = (2..=LONGEST.min(bytes.len())).map(|len| bytes.len() - len);
    let mut starts = starts.take_while(|&start| last >= 0x80 && bytes[start + 1] & 0xc0 == 0x80);
    let rune = starts.find_map(|start| {
        decode(&bytes[start..]).filter(|&(_, len)| len > 1 && start + len == bytes.len())
    });
    Some(rune.unwrap_or(if last < 0x80 { (last.into(), 1) } else { (BROKEN + u32::from(last), 1) }))
}

/// The lower case of `rune`, or `rune` when that is not one rune.
pub fn lower(rune: u32) -> u32 {
    char::from_u32(rune).and_then(|c| single(c.to_lowercase())).unwrap_or(rune)
}

/// The upper case of `rune`, or `rune` when that is not one rune or has another lower
/// case.
fn upper(rune: u32) -> u32 {
    let upper = char::from_u32(rune).and_then(|c| single(c.to_uppercase())).unwrap_or(rune);
    if lower(upper) == lower(rune) { upper } else { rune }
}

fn single(mut runes: impl Iterator<Item = char>) -> Option<u32> {
    let first = runes.next();
    if runes.next().is_some() { None } else { first.map(u32::from) }
}

/// A character of the text, in the forms the instructions look at.  They are all the
/// same when case is not folded.
pub struct Cased {
    pub rune: u32,
    pub lower: u32,
    pub upper: u32,
}

impl Cased {
    pub fn new(rune: u32, fold: bool) -> Cased {
        if fold {
            Cased { rune, lower: lower(rune), upper: upper(rune) }
        } else {
            Cased { rune, lower: rune, upper: rune }
        }
    }
}
