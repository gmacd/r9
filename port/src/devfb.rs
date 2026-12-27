//! The framebuffer device `#f`: the machine's screen, as two files.
//!
//! - `fb` is the pixels, row after row from the top, each row left to right.
//! - `fbctl` reads as one line, `1920 1080 7680 x8r8g8b8`: the width, the
//!   height, the bytes from one row to the next, and what a pixel holds from its
//!   top bits down, as Plan 9 writes it.  See [`screen::PIXEL_LEN`].
//!
//! One program at a time can have `fb` open for writing.  On a machine without a
//! screen `fbctl` reads as nothing and `fb` can't be opened.

use core::sync::atomic::{AtomicUsize, Ordering};

use alloc::sync::Arc;

use crate::chan::{Chan, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_UNSUPPORTED, Text};
use crate::screen::{self, Geometry, Screen};
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The error for `fb` on a machine without a screen.
pub const ERR_NOSCREEN: &str = "no screen";

/// The error for a second program that opens `fb` for writing.
pub const ERR_INUSE: &str = "file in use";

/// The framebuffer device.  It holds the address of the Chan that has `fb` open
/// for writing, or 0.
pub struct Framebuffer(AtomicUsize);

/// The machine's framebuffer device.
pub static FRAMEBUFFER: Framebuffer = Framebuffer::new();

const ROOT_PATH: u64 = 0;
const FB_PATH: u64 = 1;
const FBCTL_PATH: u64 = 2;

/// The files of the directory.
const CHILDREN: [(Qid, &str); 2] = [
    (Qid { path: FB_PATH, version: 0, ty: 0 }, "fb"),
    (Qid { path: FBCTL_PATH, version: 0, ty: 0 }, "fbctl"),
];

/// The most bytes `fbctl` holds.
const LINE_MAX: usize = 3 * 21 + "x8r8g8b8\n".len();

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

/// What `fbctl` reads as.
fn line(screen: Option<&Screen>) -> Text<LINE_MAX> {
    match screen {
        Some(Screen { geometry: Geometry { width, height, pitch }, .. }) => {
            Text::format(format_args!("{width} {height} {pitch} x8r8g8b8\n"))
        }
        None => Text::format(format_args!("")),
    }
}

/// The length of the file `qid` names.
fn file_len(screen: Option<&Screen>, qid: Qid) -> u64 {
    match screen {
        Some(screen) if qid.path == FB_PATH => screen.pixels.size() as u64,
        _ => 0,
    }
}

/// Where in memory a transfer of up to `len` bytes at `offset` is, and how many
/// bytes of it are on the screen.
fn transfer(screen: &Screen, offset: u64, len: usize) -> (*mut u8, usize) {
    let size = screen.pixels.size();
    let start = usize::try_from(offset).unwrap_or(size).min(size);
    (core::ptr::with_exposed_provenance_mut(screen.pixels.start + start), len.min(size - start))
}

fn read_pixels(screen: &Screen, offset: u64, buf: &mut [u8]) -> usize {
    let (from, n) = transfer(screen, offset, buf.len());
    // SAFETY: the `n` bytes are inside the screen's pixels, which stay mapped,
    // and no reference to them exists.  `buf` is other memory.
    unsafe { core::ptr::copy_nonoverlapping(from, buf.as_mut_ptr(), n) };
    n
}

fn write_pixels(screen: &Screen, offset: u64, buf: &[u8]) -> usize {
    let (to, n) = transfer(screen, offset, buf.len());
    // SAFETY: as in `read_pixels`.  Any bytes are valid pixels, so two writes at
    // once can only mix their pictures.
    unsafe { core::ptr::copy_nonoverlapping(buf.as_ptr(), to, n) };
    n
}

impl Framebuffer {
    const fn new() -> Self {
        Self(AtomicUsize::new(0))
    }

    /// Make `chan` the one that writes, if there is none.
    fn take(&self, chan: &Chan) -> crate::Result<()> {
        self.0
            .compare_exchange(0, address(chan), Ordering::Acquire, Ordering::Relaxed)
            .map(|_| ())
            .map_err(|_| ERR_INUSE)
    }

    /// Let another Chan write, if `chan` is the one that does.
    fn release(&self, chan: &Chan) {
        let _ = self.0.compare_exchange(address(chan), 0, Ordering::Release, Ordering::Relaxed);
    }

    /// Open the file `chan` names on `screen`.
    fn open_on(&self, screen: Option<&Screen>, chan: &Chan, mode: u64) -> crate::Result<()> {
        match (chan.qid().path, mode & !OTRUNC) {
            (ROOT_PATH, _) => dev::open_directory(mode),
            (FBCTL_PATH, OREAD) => Ok(()),
            (FB_PATH, OREAD | OWRITE | ORDWR) if screen.is_none() => Err(ERR_NOSCREEN),
            (FB_PATH, OREAD) => Ok(()),
            (FB_PATH, OWRITE | ORDWR) => self.take(chan),
            _ => Err(ERR_BADARG),
        }
    }
}

/// The address that tells an open Chan from the others.
fn address(chan: &Chan) -> usize {
    core::ptr::from_ref(chan).addr()
}

impl Dev for Framebuffer {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Qid> {
        if spec.is_empty() { Ok(root_qid()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Qid> {
        let found = CHILDREN.iter().find(|(_, name)| name.as_bytes() == elem);
        found.map(|(qid, _)| *qid).ok_or(ERR_NOENT)
    }

    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let qid = chan.qid();
        let name = match CHILDREN.iter().find(|(child, _)| *child == qid) {
            Some((_, name)) => name,
            None => core::str::from_utf8(crate::devroot::last_component(chan.name()))
                .map_err(|_| ERR_NOENT)?,
        };
        dev::record_with_len(dev::FB, qid, name, file_len(screen::get(), qid)).encode(buf)
    }

    /// `OTRUNC` does nothing, because the screen has the length it has.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        self.open_on(screen::get(), &chan, mode)?;
        Ok(chan)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        self.release(chan);
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        let screen = screen::get();
        match chan.qid().path {
            FB_PATH => Ok(read_pixels(screen.ok_or(ERR_NOSCREEN)?, offset, buf)),
            FBCTL_PATH => Ok(line(screen).read_at(offset, buf)),
            _ => {
                let children = CHILDREN.map(|(qid, name)| (qid, name, file_len(screen, qid)));
                dev::read_records_with_len(dev::FB, offset, buf, children.into_iter())
            }
        }
    }

    /// Write pixels.  What is past the end of the screen is not written, and a
    /// write that starts there is an error.
    fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        if chan.qid().path != FB_PATH {
            return Err(ERR_UNSUPPORTED);
        }
        match write_pixels(screen::get().ok_or(ERR_NOSCREEN)?, offset, buf) {
            0 if !buf.is_empty() => Err(ERR_BADARG),
            n => Ok(n),
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mem::VirtRange;

    /// A screen of 3 by 2 pixels with a word between its rows, in `memory`.
    fn screen(memory: &mut [u8; 32]) -> Screen {
        Screen {
            geometry: Geometry { width: 3, height: 2, pitch: 16 },
            pixels: VirtRange::with_len(memory.as_mut_ptr().expose_provenance(), memory.len()),
        }
    }

    fn chan(path: u64) -> Arc<Chan> {
        Chan::new(dev::FB, Qid { path, version: 0, ty: 0 }, b"/dev/x").unwrap()
    }

    #[test]
    fn fbctl_describes_the_screen() {
        let mut memory = [0; 32];
        assert_eq!(line(Some(&screen(&mut memory))).as_ref(), "3 2 16 x8r8g8b8\n");
        assert_eq!(line(None).as_ref(), "");
        let most = Screen {
            geometry: Geometry { width: usize::MAX, height: usize::MAX, pitch: usize::MAX },
            pixels: VirtRange::with_len(0, 0),
        };
        assert_eq!(line(Some(&most)).as_bytes().len(), LINE_MAX);
    }

    #[test]
    fn pixels_are_written_and_read_back() {
        let mut memory = [0; 32];
        let screen = screen(&mut memory);
        assert_eq!(write_pixels(&screen, 5, &[1, 2, 3]), 3);
        let mut buf = [9; 5];
        assert_eq!(read_pixels(&screen, 4, &mut buf), 5);
        assert_eq!(buf, [0, 1, 2, 3, 0]);
    }

    #[test]
    fn transfers_end_with_the_screen() {
        let mut memory = [7; 32];
        let screen = screen(&mut memory);
        let mut buf = [0; 8];
        assert_eq!(read_pixels(&screen, 30, &mut buf), 2);
        assert_eq!(buf, [7, 7, 0, 0, 0, 0, 0, 0]);
        for offset in [32, 33, u64::MAX] {
            assert_eq!(read_pixels(&screen, offset, &mut buf), 0);
            assert_eq!(write_pixels(&screen, offset, &buf), 0);
        }
        assert_eq!(write_pixels(&screen, 31, &[0; 8]), 1);
        assert_eq!(memory[30..], [7, 0]);
    }

    #[test]
    fn one_chan_at_a_time_writes() {
        let mut memory = [0; 32];
        let screen = Some(screen(&mut memory));
        let screen = screen.as_ref();
        let device = Framebuffer::new();
        let (first, second) = (chan(FB_PATH), chan(FB_PATH));
        assert_eq!(device.open_on(screen, &first, OWRITE), Ok(()));
        assert_eq!(device.open_on(screen, &second, ORDWR), Err(ERR_INUSE));
        assert_eq!(device.open_on(screen, &second, OREAD), Ok(()));
        device.close(&second).unwrap();
        assert_eq!(device.open_on(screen, &second, OWRITE), Err(ERR_INUSE));
        device.close(&first).unwrap();
        assert_eq!(device.open_on(screen, &second, OWRITE | OTRUNC), Ok(()));
    }

    #[test]
    fn a_machine_without_a_screen_has_no_fb_to_open() {
        let device = Framebuffer::new();
        for mode in [OREAD, OWRITE, ORDWR] {
            assert_eq!(device.open_on(None, &chan(FB_PATH), mode), Err(ERR_NOSCREEN));
        }
        assert_eq!(device.open_on(None, &chan(FBCTL_PATH), OREAD), Ok(()));
        assert_eq!(device.open_on(None, &chan(FBCTL_PATH), OWRITE), Err(ERR_BADARG));
        assert_eq!(device.write(&chan(FB_PATH), 0, &[1]), Err(ERR_NOSCREEN));
        assert_eq!(file_len(None, CHILDREN[0].0), 0);
    }
}
