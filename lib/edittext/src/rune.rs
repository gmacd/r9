//! Characters in bytes that should be UTF-8.
//!
//! A byte that begins a rune is never inside another, so whether a character starts at
//! an offset is seen from the three bytes on either side.

use regexp::decode;

/// The most bytes in a character.
pub const LONGEST: usize = 4;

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
