//! The 10x20 font of Plan 9's `lib/font/bit/fixed`, which came from XFree86 and was
//! marked as public domain there.  It holds the characters U+0020 to U+007E and U+00A0 to
//! U+00FF, each as 20 little-endian 16-bit rows from the top, whose top bit is the
//! leftmost pixel.

#![no_std]
#![forbid(unsafe_code)]

/// The pixels of a character.
pub const WIDTH: usize = 10;
pub const HEIGHT: usize = 20;

/// The bytes of a glyph: two for each row, with the leftmost pixel in bit 15.
const LEN: usize = HEIGHT * 2;

static FONT: &[u8; 191 * LEN] = include_bytes!("font.bin");

/// Row `y` of the glyph for `c`, or of the one for `?` when the font has none, with the
/// leftmost pixel in bit 15.
pub fn row(c: u8, y: usize) -> u16 {
    let index = match c {
        0x20..=0x7e => c - 0x20,
        0xa0..=0xff => c - 0xa0 + 95,
        _ => b'?' - 0x20,
    };
    let at = usize::from(index) * LEN + y * 2;
    u16::from_le_bytes([FONT[at], FONT[at + 1]])
}
