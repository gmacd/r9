//! Characters: runes, and the bytes that are no part of one.

/// The number of the byte 0 as a character of its own.  A byte that is no part of a
/// rune is numbered from here, above every rune.
const BYTE: u32 = char::MAX as u32 + 1;

/// The number of the first character of `bytes` and its length.
pub fn decode(bytes: &[u8]) -> Option<(u32, usize)> {
    let first = *bytes.first()?;
    let len = match first {
        0x00..=0x7f => return Some((first.into(), 1)),
        0xc0..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xff => 4,
        _ => 1,
    };
    let text = bytes.get(..len).and_then(|bytes| core::str::from_utf8(bytes).ok());
    match text.and_then(|text| text.chars().next()) {
        Some(rune) => Some((rune.into(), len)),
        None => Some((BYTE + u32::from(first), 1)),
    }
}

/// The place of each character of `bytes`, and its number.
pub fn characters(bytes: &[u8]) -> impl Iterator<Item = (usize, u32)> {
    let mut at = 0;
    core::iter::from_fn(move || {
        let (character, len) = decode(&bytes[at..])?;
        at += len;
        Some((at - len, character))
    })
}
