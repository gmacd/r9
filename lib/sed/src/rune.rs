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

/// The bytes of the character numbered `character`.
pub fn encode(character: u32, buffer: &mut [u8; 4]) -> &[u8] {
    match char::from_u32(character) {
        Some(rune) => rune.encode_utf8(buffer).as_bytes(),
        None => {
            buffer[0] = (character - BYTE) as u8;
            &buffer[..1]
        }
    }
}

/// The numbers of the characters of `bytes`.
pub fn characters(mut bytes: &[u8]) -> impl Iterator<Item = u32> {
    core::iter::from_fn(move || {
        let (character, len) = decode(bytes)?;
        bytes = &bytes[len..];
        Some(character)
    })
}
