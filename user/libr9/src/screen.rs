//! The screen, as `/dev/fbctl` describes it.

use crate::{Error, File, OREAD};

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

/// The machine's screen.  It is an error to have none, or one that this library
/// does not know how to draw on.
pub fn screen() -> Result<Screen, Error> {
    let mut buf = [0u8; 80];
    let len = File::open("/dev/fbctl", OREAD)?.read(&mut buf)?;
    if len == 0 {
        return Err("no screen".into());
    }
    Ok(parse(&buf[..len]).ok_or("unknown kind of screen")?)
}

fn parse(sizes: &[u8]) -> Option<Screen> {
    let mut fields = core::str::from_utf8(sizes).ok()?.split_ascii_whitespace();
    let mut number = || fields.next()?.parse().ok();
    let screen = Screen { width: number()?, height: number()?, pitch: number()? };
    (fields.next() == Some("x8r8g8b8")).then_some(screen)
}
