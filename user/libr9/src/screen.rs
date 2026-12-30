//! The screen: its sizes, as `/dev/fbctl` describes them, and its pixels in memory.

use alloc::string::String;
use alloc::vec;
use alloc::vec::Vec;

use crate::{Error, File, MBEFORE, MREPL, ORDWR, OREAD, last_error};

/// The bytes of a pixel in `/dev/fb`: blue, green, red, and one that is all ones.
pub const PIXEL_LEN: usize = 4;

/// The variable that a script has which `wsys` starts for a press of a button: its number.
pub const PRESS: &str = "wsyspress";

/// The error of a window's `fb` and `fbctl` that were opened before it got another size.  Opened
/// again, `fb` first, they are of the new one.
pub const RESIZED: &str = "window resized";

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
    screen_of("/dev/fbctl")
}

/// The screen that the file `ctl` describes, as `/dev/fbctl` does.
pub fn screen_of(ctl: &str) -> Result<Screen, Error> {
    Ok(describe(&File::open(ctl, OREAD)?)?.0)
}

/// Have the new window that `spec` describes, which `server`, `/srv/wsys`, makes, be the
/// screen, the mouse, the keyboard and the console in this name space.  Those there were are
/// hidden, so that nothing draws or reads there once the window is gone: `/dev/fb`, `/dev/cons`
/// and the like are then `/dev/null`.  What is open stays as it is.
pub fn open_window(server: &File, spec: &str) -> Result<(), Error> {
    const HIDDEN: [&str; 11] = [
        "fb", "fbctl", "fbmem", "mouse", "kbd", "cons", "consctl", "wctl", "label", "text", "snarf",
    ];
    for name in HIDDEN {
        let path = alloc::format!("/dev/{name}");
        if crate::path_stat(&path).is_ok() {
            crate::path_bind("/dev/null", &path, MREPL)?;
        }
    }
    let press = if spec.starts_with("-m") { press() } else { String::new() };
    crate::path_mount(server, "/dev", MBEFORE, Some(&alloc::format!("new {press}{spec}")))
}

/// The option that says which press of a button a window for a menu is for, if this program is
/// of a script that was started for one.  Anything but a number in the variable is ignored.
fn press() -> String {
    let mut number = [0; 12];
    let number = crate::getenv(PRESS, &mut number).unwrap_or(b"");
    let number = core::str::from_utf8(number).ok().and_then(|number| number.parse::<u32>().ok());
    number.map_or(String::new(), |number| alloc::format!("-p {number} "))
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

/// The screen, for drawing without tearing: a picture is drawn while the other one is
/// shown.  Only one program at a time can have it.  The screen may be a window, and it
/// may be on another machine.
pub struct Pixels {
    memory: Memory,
    /// Keeps the screen this program's.  It is closed after the memory is detached.
    fb: File,
    ctl: File,
    screen: Screen,
}

/// What became of a picture that was to be shown.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[must_use]
pub enum Flipped {
    Shown,
    /// The window has got another size since the picture was begun.  Nothing of the picture is
    /// shown, [`screen`](Pixels::screen) says the new size, and both pictures of that are to be
    /// drawn whole.
    Resized,
}

/// Where the hidden picture is drawn.
enum Memory {
    /// In the screen's own memory, which is attached at `at`, from `hidden` bytes on.
    Attached { at: *mut u8, hidden: usize },
    /// In this program, which writes the rows that may have changed.
    Own { pictures: [Picture; 2], hidden: usize },
}

/// A picture that is a copy of one of the screen's.
struct Picture {
    pixels: Vec<u32>,
    is_changed: Vec<bool>,
}

impl Picture {
    /// One that is not known to be the same in any row.
    fn new(screen: &Screen) -> Picture {
        Picture {
            pixels: vec![0; screen.width * screen.height],
            is_changed: vec![true; screen.height],
        }
    }
}

impl Pixels {
    /// Take the screen.  The hidden picture is an unknown one at first.
    pub fn open() -> Result<Pixels, Error> {
        loop {
            match Pixels::open_once() {
                Err(err) if err == RESIZED => {}
                result => return result,
            }
        }
    }

    /// Take the screen, if it does not get another size meanwhile.
    fn open_once() -> Result<Pixels, Error> {
        let fb = File::open("/dev/fb", ORDWR)?;
        let ctl = File::open("/dev/fbctl", ORDWR)?;
        let screen = describe(&ctl)?.0;
        if !screen.pitch.is_multiple_of(PIXEL_LEN) {
            return Err("unknown kind of screen".into());
        }
        let memory = match crate::segattach(fb.fd()).or_else(attach_window) {
            Some(at) => Memory::Attached { at, hidden: 0 },
            None => {
                Memory::Own { pictures: [Picture::new(&screen), Picture::new(&screen)], hidden: 0 }
            }
        };
        let mut pixels = Pixels { memory, fb, ctl, screen };
        pixels.ctl.write(b"double")?;
        pixels.find_hidden()?;
        Ok(pixels)
    }

    pub fn screen(&self) -> Screen {
        self.screen
    }

    /// Whether the screen's memory is attached, so that a child has it too.
    pub fn is_shared(&self) -> bool {
        matches!(self.memory, Memory::Attached { .. })
    }

    /// The descriptors this needs.
    pub fn fds(&self) -> [u64; 2] {
        [self.fb.fd(), self.ctl.fd()]
    }

    /// The row `y` of the hidden picture: words with blue in bits 7:0, green, red, and
    /// ones in 31:24.  Reading them is slow.
    pub fn row(&mut self, y: usize) -> &mut [u32] {
        let Screen { width, height, pitch } = self.screen;
        assert!(y < height, "no such row");
        match &mut self.memory {
            Memory::Attached { at, hidden } => {
                // SAFETY: the row is in the attached memory, which holds whole pictures, and
                // it starts at a word.  Nothing else writes it: the memory is given to one
                // program, and changes only in a flip.
                unsafe {
                    let row = at.add(*hidden + y * pitch).cast();
                    core::slice::from_raw_parts_mut(row, width)
                }
            }
            Memory::Own { pictures, hidden } => {
                let picture = &mut pictures[*hidden];
                picture.is_changed[y] = true;
                &mut picture.pixels[y * width..][..width]
            }
        }
    }

    /// Show the hidden picture, and hide the one that was shown.  That is then the one
    /// from before the picture now shown.
    ///
    /// When the screen is a window that got another size, take it again instead.  The memory that
    /// this drew in until now was of no use to anybody since then, and is given back.
    pub fn flip(&mut self) -> Result<Flipped, Error> {
        self.flip_as(b"flip")
    }

    /// Do as [`flip`](Pixels::flip) when the two pictures are the same but for a part, whose left
    /// top corner is at `corner` and which has the width and height `size`.
    pub fn flip_part(&mut self, corner: [usize; 2], size: [usize; 2]) -> Result<Flipped, Error> {
        let ([x, y], [width, height]) = (corner, size);
        self.flip_as(alloc::format!("flip {x} {y} {width} {height}").as_bytes())
    }

    fn flip_as(&mut self, message: &[u8]) -> Result<Flipped, Error> {
        match self.flip_same(message) {
            Ok(()) => Ok(Flipped::Shown),
            Err(err) if err == RESIZED => {
                *self = Pixels::open()?;
                Ok(Flipped::Resized)
            }
            Err(err) => Err(err),
        }
    }

    fn flip_same(&mut self, message: &[u8]) -> Result<(), Error> {
        if let Memory::Own { pictures, hidden } = &mut self.memory {
            send(&mut pictures[*hidden], &self.screen, &self.fb)?;
            *hidden = 1 - *hidden;
        }
        self.ctl.write(message)?;
        self.find_hidden()
    }

    /// Show the hidden picture for another process, which shares the screen's memory and
    /// calls [`find_hidden`](Pixels::find_hidden) before it draws again.  The error is [`RESIZED`]
    /// when [`flip`](Pixels::flip) would take the window again.
    pub fn show(&self) -> Result<(), Error> {
        self.ctl.write(b"flip")
    }

    /// Find which picture is hidden, after another process has called
    /// [`show`](Pixels::show).
    pub fn find_hidden(&mut self) -> Result<(), Error> {
        if let Memory::Attached { hidden, .. } = &mut self.memory {
            *hidden = describe(&self.ctl)?.1;
        }
        Ok(())
    }
}

/// Attach the memory of the window that this program's screen is, if it is one on this
/// machine.
fn attach_window() -> Option<*mut u8> {
    let mut path = [0; 128];
    let len = File::open("/dev/fbmem", OREAD).ok()?.read(&mut path).ok()?;
    let path = core::str::from_utf8(&path[..len]).ok()?.trim_end();
    crate::segattach(File::open(path, ORDWR).ok()?.fd())
}

/// Write the rows of `picture` that may have changed to `fb`.
fn send(picture: &mut Picture, screen: &Screen, fb: &File) -> Result<(), Error> {
    let mut bytes = Vec::with_capacity(screen.width * PIXEL_LEN);
    for (y, row) in picture.pixels.chunks_exact(screen.width).enumerate() {
        if core::mem::take(&mut picture.is_changed[y]) {
            bytes.clear();
            bytes.extend(row.iter().flat_map(|pixel| pixel.to_le_bytes()));
            fb.write_at(&bytes, screen.offset(0, y))?;
        }
    }
    Ok(())
}

impl Drop for Memory {
    fn drop(&mut self) {
        if let Memory::Attached { at, .. } = self {
            let _ = crate::segdetach(*at);
        }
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
