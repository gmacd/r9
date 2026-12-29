//! Characters in bytes that should be UTF-8.
//!
//! A byte that begins a rune is never inside another, so whether a character starts at
//! an offset is seen from the three bytes on either side.

/// The most bytes in a character.
pub const LONGEST: usize = 4;

/// The first character of `bytes` and its length.  A byte that is no part of a rune is
/// [`char::REPLACEMENT_CHARACTER`] with the length 1.
pub fn decode(bytes: &[u8]) -> Option<(char, usize)> {
    let first = *bytes.first()?;
    let len = match first {
        0x00..=0x7f => return Some((char::from(first), 1)),
        0x80..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xff => LONGEST,
    };
    let rune = bytes.get(..len).and_then(|bytes| core::str::from_utf8(bytes).ok()?.chars().next());
    Some(rune.map_or((char::REPLACEMENT_CHARACTER, 1), |rune| (rune, len)))
}

/// Where the character starts that has the offset `at` inside it, or `at` when none has.
pub fn floor(bytes: &[u8], at: usize) -> usize {
    let is_inner = |at: usize| bytes.get(at).is_some_and(|byte| byte & 0xc0 == 0x80);
    if !is_inner(at) {
        return at;
    }
    let first = (at.saturating_sub(LONGEST - 1)..at).rev().find(|&at| !is_inner(at));
    let around = first.and_then(|first| Some((first, decode(&bytes[first..])?.1)));
    around.map_or(at, |(first, len)| if first + len > at { first } else { at })
}

/// Where the first character starts at the offset `at` or after it.
pub fn ceil(bytes: &[u8], at: usize) -> usize {
    let first = floor(bytes, at);
    if first == at { at } else { first + decode(&bytes[first..]).map_or(0, |(_, len)| len) }
}

/// The number of characters in `bytes`.
pub fn count(bytes: &[u8]) -> usize {
    match core::str::from_utf8(bytes) {
        Ok(text) => text.chars().count(),
        Err(_) => {
            let chunks = bytes.utf8_chunks();
            chunks.map(|chunk| chunk.valid().chars().count() + chunk.invalid().len()).sum()
        }
    }
}
