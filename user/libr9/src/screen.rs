//! The screen, as `/dev/fbctl` describes it.

use crate::{OREAD, close, open, read};

/// The bytes of a pixel in `/dev/fb`: blue, green, red, and one that is all ones.
pub const PIXEL_LEN: usize = 4;

/// The sizes of the screen.
#[derive(Clone, Copy)]
pub struct Screen {
    /// In pixels.
    pub width: usize,
    /// In rows.
    pub height: usize,
    /// The bytes from the start of one row to the start of the next.
    pub pitch: usize,
}

impl Screen {
    /// The offset in `/dev/fb` of the pixel at `x`, `y`.
    pub fn offset(&self, x: usize, y: usize) -> i64 {
        (y * self.pitch + x * PIXEL_LEN) as i64
    }
}

/// The machine's screen, or `None` if it has none that this library knows how
/// to draw on.
pub fn screen() -> Option<Screen> {
    let fd = open("/dev/fbctl", OREAD)?;
    let mut buf = [0u8; 80];
    let len = read(fd, &mut buf);
    close(fd);
    let mut fields = core::str::from_utf8(&buf[..len?]).ok()?.split_ascii_whitespace();
    let mut number = || fields.next()?.parse().ok();
    let screen = Screen { width: number()?, height: number()?, pitch: number()? };
    (fields.next() == Some("x8r8g8b8")).then_some(screen)
}
