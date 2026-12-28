//! The screen: its sizes, as `/dev/fbctl` describes them, and its pixels in memory.

use crate::{Error, File, ORDWR, OREAD, last_error};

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
    Ok(describe(&File::open("/dev/fbctl", OREAD)?)?.0)
}

/// What `ctl`, which is `/dev/fbctl`, says: the screen, and where in its memory
/// `/dev/fb` starts.
fn describe(ctl: &File) -> Result<(Screen, usize), Error> {
    let mut buf = [0u8; 120];
    let len = crate::pread(ctl.fd(), &mut buf, 0).ok_or_else(last_error)?;
    if len == 0 {
        return Err("no screen".into());
    }
    Ok(parse(&buf[..len]).ok_or("unknown kind of screen")?)
}

/// The screen's memory, for drawing without tearing: a picture is drawn while the
/// other one is shown.  Only one program at a time can have it.
pub struct Pixels {
    ctl: File,
    screen: Screen,
    memory: *mut u8,
    /// Where in `memory` the hidden picture starts.
    hidden: usize,
}

impl Pixels {
    /// Attach the memory.  The hidden picture is an unknown one at first.
    pub fn open() -> Result<Pixels, Error> {
        let fb = File::open("/dev/fb", ORDWR)?;
        let ctl = File::open("/dev/fbctl", ORDWR)?;
        let (screen, hidden) = describe(&ctl)?;
        if !screen.pitch.is_multiple_of(PIXEL_LEN) {
            return Err("unknown kind of screen".into());
        }
        let memory = crate::segattach(fb.fd()).ok_or_else(last_error)?;
        let mut pixels = Pixels { ctl, screen, memory, hidden };
        pixels.send(b"double")?;
        Ok(pixels)
    }

    pub fn screen(&self) -> Screen {
        self.screen
    }

    /// The row `y` of the hidden picture: words with blue in bits 7:0, green, red, and
    /// ones in 31:24.  Reading them is slow.
    pub fn row(&mut self, y: usize) -> &mut [u32] {
        assert!(y < self.screen.height, "no such row");
        let start = self.hidden + y * self.screen.pitch;
        // SAFETY: the row is in the attached memory, which holds whole pictures, and it
        // starts at a word.  Nothing else writes it: the kernel gives the memory to one
        // program, and changes it only in a flip.
        unsafe {
            let row = self.memory.add(start).cast();
            core::slice::from_raw_parts_mut(row, self.screen.width)
        }
    }

    /// Show the hidden picture, and hide the one that was shown.  That is then the one
    /// from before the picture now shown.
    pub fn flip(&mut self) -> Result<(), Error> {
        self.send(b"flip")
    }

    fn send(&mut self, message: &[u8]) -> Result<(), Error> {
        self.ctl.write(message)?;
        self.hidden = describe(&self.ctl)?.1;
        Ok(())
    }
}

impl Drop for Pixels {
    fn drop(&mut self) {
        let _ = crate::segdetach(self.memory);
    }
}

fn parse(sizes: &[u8]) -> Option<(Screen, usize)> {
    let mut fields = core::str::from_utf8(sizes).ok()?.split_ascii_whitespace();
    let mut number = || fields.next()?.parse().ok();
    let screen = Screen { width: number()?, height: number()?, pitch: number()? };
    if fields.next() != Some("x8r8g8b8") {
        return None;
    }
    Some((screen, fields.next()?.parse().ok()?))
}
