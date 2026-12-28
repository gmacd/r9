//! The framebuffer device `#f`: the machine's screen, as two files.
//!
//! - `fb` is the pixels, row after row from the top, each row left to right.
//! - `fbctl` reads as one line, `1920 1080 7680 x8r8g8b8 0`: the width, the
//!   height, the bytes from one row to the next, what a pixel holds from its
//!   top bits down, as Plan 9 writes it, and where `fb` starts in the attached
//!   memory.  See [`screen::PIXEL_LEN`].
//!
//! `segattach` of `fb`, open for reading too, maps all of the screen's memory: each
//! buffer from a page of its own.  It keeps `fb` open until it is detached.
//!
//! One program at a time can have `fb` open for writing.  On a machine without a
//! screen `fbctl` reads as nothing and `fb` can't be opened.
//!
//! While a program has, a write to `fbctl` is one of these messages, for drawing
//! without tearing:
//!
//! - `double` makes `fb` a hidden buffer, for reads too.  It holds an unknown
//!   picture at first.
//! - `flip` shows the hidden buffer, and hides the one that was shown.  It returns
//!   once the display has stopped reading that, so that it can be drawn in.  It
//!   still holds its picture, the one from before the picture now shown.
//! - `flip x y width height` does the same, and says that the hidden buffer differs
//!   from the shown one in that rectangle at most.  The screen has no use for that,
//!   but a window has, and has the same files.
//!
//! Once `fb` is closed, it is the shown buffer again.

use alloc::sync::Arc;

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_UNSUPPORTED, Text};
use crate::mem::{PAGE_SIZE_4K, PhysRange, VirtRange};
use crate::qlock::QLock;
use crate::screen::{self, Geometry, Screen, Second};
use crate::shared::Shared;
use crate::syscall::{ORDWR, OREAD, OTRUNC, OWRITE};

/// The error for `fb` on a machine without a screen.
pub const ERR_NOSCREEN: &str = "no screen";

/// The error for a second program that opens `fb` for writing.
pub const ERR_INUSE: &str = "file in use";

/// The error for a message while no program has `fb` open for writing.
pub const ERR_NOWRITER: &str = "fb is not open for writing";

/// The error for `double` on a screen with one buffer, and for `flip` before
/// `double`.
pub const ERR_NOHIDDEN: &str = "no hidden buffer";

/// The framebuffer device.  A transfer, a flip and a close wait for each other, so
/// a flip never changes the buffer under a write, or outlasts its writer.
pub struct Framebuffer(QLock<State>);

/// Who draws, and on which buffer.
struct State {
    /// The address of the Chan that has `fb` open for writing.
    writer: Option<usize>,
    /// The buffer that is shown: 0 for the screen's first, 1 for its second.
    shown: usize,
    /// Whether `fb` is the other one.
    double: bool,
}

impl State {
    /// The second buffer, if that is what `fb` is.
    fn second<'a>(&self, screen: &'a Screen) -> Option<&'a Second> {
        screen.second.as_ref().filter(|_| (self.shown == 1) != self.double)
    }

    /// The pixels that `fb` is.
    fn pixels(&self, screen: &Screen) -> VirtRange {
        self.second(screen).map_or(screen.pixels, |second| second.pixels)
    }

    /// Where `fb` starts in what [`memory_of`] gives.
    fn start(&self, screen: &Screen) -> usize {
        self.second(screen).map_or(0, |_| screen.pixels.size().next_multiple_of(PAGE_SIZE_4K))
    }

    /// Do what `message` asks.
    fn control(&mut self, screen: &Screen, message: &[u8]) -> crate::Result<()> {
        if self.writer.is_none() {
            return Err(ERR_NOWRITER);
        }
        match message {
            b"double" if screen.second.is_some() => self.double = true,
            b"flip" if self.double => self.flip(screen)?,
            b"double" | b"flip" => return Err(ERR_NOHIDDEN),
            _ => {
                let area = message.strip_prefix(b"flip ").ok_or(ERR_BADARG)?;
                if !is_within(area, &screen.geometry) {
                    return Err(ERR_BADARG);
                }
                return self.control(screen, b"flip");
            }
        }
        Ok(())
    }

    /// Show the hidden buffer.  Where the display can't, exchange the pictures, so
    /// that a program finds the older one in the hidden buffer on any machine.
    fn flip(&mut self, screen: &Screen) -> crate::Result<()> {
        let second = screen.second.as_ref().ok_or(ERR_NOHIDDEN)?;
        match second.display {
            Some(display) => {
                display.show(1 - self.shown)?;
                self.shown = 1 - self.shown;
            }
            None => exchange(screen.pixels, second.pixels),
        }
        Ok(())
    }
}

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
const LINE_MAX: usize = 4 * 21 + "x8r8g8b8 ".len();

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

/// What `fbctl` reads as, when `fb` starts at `start`.
fn line(screen: Option<&Screen>, start: usize) -> Text<LINE_MAX> {
    match screen {
        Some(Screen { geometry: Geometry { width, height, pitch }, .. }) => {
            Text::format(format_args!("{width} {height} {pitch} x8r8g8b8 {start}\n"))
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

/// What can be done with the file `qid` names: nothing with `fb` when there is no screen.
fn perm_on(screen: Option<&Screen>, qid: Qid) -> u32 {
    match qid.path {
        ROOT_PATH => 0o555,
        FB_PATH if screen.is_none() => 0,
        _ => 0o666,
    }
}

/// Where in memory a transfer of up to `len` bytes at `offset` is, and how many
/// bytes of it are in `pixels`.
fn transfer(pixels: VirtRange, offset: u64, len: usize) -> (*mut u8, usize) {
    let size = pixels.size();
    let start = usize::try_from(offset).unwrap_or(size).min(size);
    (core::ptr::with_exposed_provenance_mut(pixels.start + start), len.min(size - start))
}

fn read_pixels(pixels: VirtRange, offset: u64, buf: &mut [u8]) -> usize {
    let (from, n) = transfer(pixels, offset, buf.len());
    // SAFETY: the `n` bytes are inside a buffer of the screen, which stays mapped,
    // and no reference to them exists.  `buf` is other memory.
    unsafe { core::ptr::copy_nonoverlapping(from, buf.as_mut_ptr(), n) };
    n
}

fn write_pixels(pixels: VirtRange, offset: u64, buf: &[u8]) -> usize {
    let (to, n) = transfer(pixels, offset, buf.len());
    // SAFETY: as in `read_pixels`.  Any bytes are valid pixels.
    unsafe { core::ptr::copy_nonoverlapping(buf.as_ptr(), to, n) };
    n
}

/// The buffers of `screen` as memory to attach, which keeps `file` open.
fn memory_of(screen: &Screen, file: &Arc<Chan>) -> crate::Result<Arc<Shared>> {
    let len = screen.pixels.size();
    let buffers = [Some(screen.memory), screen.second.as_ref().map(|second| second.memory)];
    let buffers = buffers.map(|buffer| buffer.map(|b| PhysRange::with_pa_len(b.start, len)));
    Shared::device(buffers, Arc::clone(file))
}

/// Exchange the pictures of a screen's two buffers.
fn exchange(first: VirtRange, second: VirtRange) {
    let (a, len) = transfer(first, 0, second.size());
    let (b, _) = transfer(second, 0, len);
    // SAFETY: both buffers have `len` bytes and stay mapped, they are different
    // memory, and no reference to them exists.
    unsafe { core::ptr::swap_nonoverlapping(a, b, len) };
}

impl Framebuffer {
    const fn new() -> Self {
        Self(QLock::new(State { writer: None, shown: 0, double: false }))
    }

    /// Make `chan` the one that writes, if there is none.
    fn take(&self, chan: &Chan) -> crate::Result<()> {
        self.0.with(|state| match state.writer {
            Some(_) => Err(ERR_INUSE),
            None => {
                state.writer = Some(address(chan));
                Ok(())
            }
        })
    }

    /// Open the file `chan` names on `screen`.
    fn open_on(&self, screen: Option<&Screen>, chan: &Chan, mode: u64) -> crate::Result<()> {
        match (chan.qid().path, mode & !OTRUNC) {
            (ROOT_PATH, _) => dev::open_directory(mode),
            (FBCTL_PATH, OREAD | OWRITE | ORDWR) => Ok(()),
            (FB_PATH, OREAD | OWRITE | ORDWR) if screen.is_none() => Err(ERR_NOSCREEN),
            (FB_PATH, OREAD) => Ok(()),
            (FB_PATH, OWRITE | ORDWR) => self.take(chan),
            _ => Err(ERR_BADARG),
        }
    }

    fn read_on(
        &self,
        screen: Option<&Screen>,
        chan: &Chan,
        offset: u64,
        buf: &mut [u8],
    ) -> crate::Result<usize> {
        match chan.qid().path {
            FB_PATH => {
                let screen = screen.ok_or(ERR_NOSCREEN)?;
                Ok(self.0.with(|state| read_pixels(state.pixels(screen), offset, buf)))
            }
            FBCTL_PATH => {
                let start = screen.map_or(0, |screen| self.0.with(|state| state.start(screen)));
                Ok(line(screen, start).read_at(offset, buf))
            }
            _ => {
                let children = CHILDREN.map(|(qid, name)| (qid, name, file_len(screen, qid)));
                dev::read_records_with_len(dev::FB, offset, buf, children.into_iter())
            }
        }
    }

    fn write_on(
        &self,
        screen: Option<&Screen>,
        chan: &Chan,
        offset: u64,
        buf: &[u8],
    ) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            return Err(ERR_UNSUPPORTED);
        }
        let screen = screen.ok_or(ERR_NOSCREEN)?;
        if chan.qid().path == FBCTL_PATH {
            let message = buf.strip_suffix(b"\n").unwrap_or(buf);
            self.0.with(|state| state.control(screen, message))?;
            return Ok(buf.len());
        }
        match self.0.with(|state| write_pixels(state.pixels(screen), offset, buf)) {
            0 if !buf.is_empty() => Err(ERR_BADARG),
            n => Ok(n),
        }
    }
}

/// Whether `area` is `x y width height` in decimal, a rectangle with something in it that
/// is on a screen of this geometry.
fn is_within(area: &[u8], geometry: &Geometry) -> bool {
    let mut numbers = [0usize; 4];
    let mut words = area.split(|&byte| byte == b' ');
    for number in &mut numbers {
        let word = words.next().and_then(|word| core::str::from_utf8(word).ok());
        match word.and_then(|word| word.parse().ok()) {
            Some(value) => *number = value,
            None => return false,
        }
    }
    let [x, y, width, height] = numbers;
    let fits = |at: usize, len: usize, end: usize| len > 0 && at <= end && len <= end - at;
    words.next().is_none() && fits(x, width, geometry.width) && fits(y, height, geometry.height)
}

/// The address that tells an open Chan from the others.
fn address(chan: &Chan) -> usize {
    core::ptr::from_ref(chan).addr()
}

impl Dev for Framebuffer {
    /// The device has one root and takes no attach spec.
    fn attach(&self, spec: &[u8]) -> crate::Result<Node> {
        if spec.is_empty() { Ok(root_qid().into()) } else { Err(ERR_BADSPEC) }
    }

    fn walk(&self, _dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let found = CHILDREN.iter().find(|(_, name)| name.as_bytes() == elem);
        found.map(|(qid, _)| (*qid).into()).ok_or(ERR_NOENT)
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

    fn perm(&self, qid: Qid) -> u32 {
        perm_on(screen::get(), qid)
    }

    fn length(&self, chan: &Chan) -> crate::Result<u64> {
        match chan.qid().path {
            FB_PATH => Ok(file_len(screen::get(), chan.qid())),
            _ => Err(ERR_UNSUPPORTED),
        }
    }

    /// `OTRUNC` does nothing, because the screen has the length it has.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        self.open_on(screen::get(), &chan, mode)?;
        Ok(chan)
    }

    /// Let another Chan write, if `chan` is the one that does, and make `fb` the
    /// shown buffer again.
    fn close(&self, chan: &Chan) -> crate::Result<()> {
        if chan.qid().path == FB_PATH {
            self.0.with(|state| {
                if state.writer == Some(address(chan)) {
                    (state.writer, state.double) = (None, false);
                }
            });
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        self.read_on(screen::get(), chan, offset, buf)
    }

    /// Write pixels, or one message with or without a newline after it.  Pixels
    /// past the end of the screen are not written, and a write that starts there
    /// is an error.
    fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        self.write_on(screen::get(), chan, offset, buf)
    }

    fn memory(&self, chan: &Arc<Chan>) -> crate::Result<Arc<Shared>> {
        if chan.qid().path != FB_PATH {
            return Err(ERR_UNSUPPORTED);
        }
        memory_of(screen::get().ok_or(ERR_NOSCREEN)?, chan)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::mach::mach;
    use crate::proc::{State as ProcState, kproc, lock_for_test, reset_for_test, with_table};
    use crate::screen::Flip;
    use alloc::boxed::Box;
    use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
    use std::sync::{Mutex, MutexGuard};

    /// A process to run the test as, because only a process can wait for a lock.
    fn setup() -> MutexGuard<'static, ()> {
        let guard = lock_for_test();
        reset_for_test();
        let pid = kproc("test", |_| {}, 0);
        with_table(|table| {
            let idx = table.slot_of(pid).expect("the process has a slot");
            table.procs[idx].state = ProcState::Running;
        });
        mach().current.store(pid, Ordering::Relaxed);
        guard
    }

    /// The pixels of a buffer that lasts as long as the tests.
    fn buffer() -> VirtRange {
        static BUFFERS: Mutex<Vec<Box<[u8]>>> = Mutex::new(Vec::new());
        let mut buffers = BUFFERS.lock().unwrap();
        let memory = buffers.push_mut(Box::new([0; 32]));
        VirtRange::with_len(memory.as_mut_ptr().expose_provenance(), memory.len())
    }

    /// A screen of 3 by 2 pixels with a word between its rows.
    fn screen(second: Option<Second>) -> Screen {
        let geometry = Geometry { width: 3, height: 2, pitch: 16 };
        Screen { geometry, pixels: buffer(), memory: PhysRange::with_len(0x1000, 32), second }
    }

    fn chan(path: u64) -> Arc<Chan> {
        Chan::new(dev::FB, Qid { path, version: 0, ty: 0 }, b"/dev/x").unwrap()
    }

    #[test]
    fn fbctl_describes_the_screen() {
        assert_eq!(line(Some(&screen(None)), 0).as_ref(), "3 2 16 x8r8g8b8 0\n");
        assert_eq!(line(None, 0).as_ref(), "");
        let most = Screen {
            geometry: Geometry { width: usize::MAX, height: usize::MAX, pitch: usize::MAX },
            pixels: VirtRange::with_len(0, 0),
            memory: PhysRange::with_len(0, 0),
            second: None,
        };
        assert_eq!(line(Some(&most), usize::MAX).as_bytes().len(), LINE_MAX);
    }

    #[test]
    fn pixels_are_written_and_read_back() {
        let pixels = buffer();
        assert_eq!(write_pixels(pixels, 5, &[1, 2, 3]), 3);
        let mut buf = [9; 5];
        assert_eq!(read_pixels(pixels, 4, &mut buf), 5);
        assert_eq!(buf, [0, 1, 2, 3, 0]);
    }

    #[test]
    fn transfers_end_with_the_screen() {
        let pixels = buffer();
        write_pixels(pixels, 0, &[7; 32]);
        let mut buf = [0; 8];
        assert_eq!(read_pixels(pixels, 30, &mut buf), 2);
        assert_eq!(buf, [7, 7, 0, 0, 0, 0, 0, 0]);
        for offset in [32, 33, u64::MAX] {
            assert_eq!(read_pixels(pixels, offset, &mut buf), 0);
            assert_eq!(write_pixels(pixels, offset, &buf), 0);
        }
        assert_eq!(write_pixels(pixels, 31, &[0; 8]), 1);
        assert_eq!(read_pixels(pixels, 30, &mut buf), 2);
        assert_eq!(buf[..2], [7, 0]);
    }

    #[test]
    fn one_chan_at_a_time_writes() {
        let _guard = setup();
        let screen = screen(None);
        let screen = Some(&screen);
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
        assert_eq!(device.write_on(None, &chan(FBCTL_PATH), 0, b"double"), Err(ERR_NOSCREEN));
        assert_eq!(device.write_on(None, &chan(FB_PATH), 0, &[1]), Err(ERR_NOSCREEN));
        assert_eq!(file_len(None, CHILDREN[0].0), 0);
        assert_eq!(CHILDREN.map(|(qid, _)| perm_on(None, qid)), [0, 0o666]);
        assert_eq!(CHILDREN.map(|(qid, _)| perm_on(Some(&screen(None)), qid)), [0o666; 2]);
    }

    /// A device and its open files, on a screen.
    struct Files<'a> {
        device: &'a Framebuffer,
        screen: Screen,
        fb: Arc<Chan>,
        fbctl: Arc<Chan>,
    }

    impl<'a> Files<'a> {
        fn open(device: &'a Framebuffer, second: Option<Second>) -> Self {
            let files = Files {
                device,
                screen: screen(second),
                fb: chan(FB_PATH),
                fbctl: chan(FBCTL_PATH),
            };
            files.reopen();
            files
        }

        fn reopen(&self) {
            assert_eq!(self.device.open_on(Some(&self.screen), &self.fb, ORDWR), Ok(()));
        }

        fn send(&self, message: &[u8]) -> crate::Result<usize> {
            self.device.write_on(Some(&self.screen), &self.fbctl, 9, message)
        }

        /// Fill `fb` with `value`.
        fn draw(&self, value: u8) {
            assert_eq!(self.device.write_on(Some(&self.screen), &self.fb, 0, &[value; 32]), Ok(32));
        }

        /// What all of `fb` holds.
        fn read(&self) -> u8 {
            let mut buf = [0; 32];
            assert_eq!(
                self.device.read_on(Some(&self.screen), &self.fb, 0, &mut buf),
                Ok(buf.len())
            );
            assert_eq!(buf, [buf[0]; 32]);
            buf[0]
        }
    }

    #[test]
    fn messages_need_a_writer_and_a_second_buffer() {
        let _guard = setup();
        let device = Framebuffer::new();
        let files = Files::open(&device, None);
        assert_eq!(files.send(b"double"), Err(ERR_NOHIDDEN));
        assert_eq!(files.send(b"flip"), Err(ERR_NOHIDDEN));
        assert_eq!(files.send(b"flop"), Err(ERR_BADARG));
        files.draw(1);
        assert_eq!(files.read(), 1);
        device.close(&files.fb).unwrap();

        let files = Files::open(
            &device,
            Some(Second {
                pixels: buffer(),
                memory: PhysRange::with_len(0x8000, 32),
                display: None,
            }),
        );
        assert_eq!(files.send(b"flip"), Err(ERR_NOHIDDEN));
        assert_eq!(files.send(b"double\n"), Ok(7));
        device.close(&files.fbctl).unwrap();
        assert_eq!(files.send(b"flip"), Ok(4));
        device.close(&files.fb).unwrap();
        assert_eq!(files.send(b"flip"), Err(ERR_NOWRITER));
        files.reopen();
        assert_eq!(files.send(b"flip"), Err(ERR_NOHIDDEN));
    }

    /// A flip may name a rectangle, which must be on the screen, and flips all of it.
    #[test]
    fn a_flip_may_name_what_changed() {
        let _guard = setup();
        let device = Framebuffer::new();
        let memory = PhysRange::with_len(0x8000, 32);
        let files = Files::open(&device, Some(Second { pixels: buffer(), memory, display: None }));
        let (width, height) = (files.screen.geometry.width, files.screen.geometry.height);
        let whole = std::format!("flip 0 0 {width} {height}\n");
        assert_eq!(files.send(whole.as_bytes()), Err(ERR_NOHIDDEN));
        files.draw(1);
        files.send(b"double").unwrap();
        files.draw(2);
        assert_eq!(files.send(whole.as_bytes()), Ok(whole.len()));
        assert_eq!(files.read(), 1);
        for area in [
            "",
            "0 0 1",
            "0 0 1 1 1",
            "0 0 0 1",
            "0 0 1 0",
            "0 0 1 -1",
            "0  0 1 1",
            "a 0 1 1",
            "4294967295 0 1 1",
            "1 0 4294967295 1",
        ] {
            assert_eq!(files.send(std::format!("flip {area}").as_bytes()), Err(ERR_BADARG));
        }
        let wide = std::format!("flip 1 0 {width} 1");
        let high = std::format!("flip 0 {height} 1 1");
        assert_eq!(files.send(wide.as_bytes()), Err(ERR_BADARG));
        assert_eq!(files.send(high.as_bytes()), Err(ERR_BADARG));
        assert_eq!(files.read(), 1);
    }

    /// The attached memory is one buffer after the other, and `fbctl` says which `fb` is.
    #[test]
    fn fbctl_finds_fb_in_the_attached_memory() {
        let _guard = setup();
        let device = Framebuffer::new();
        let memory = PhysRange::with_len(0x8000, 32);
        let files = Files::open(&device, Some(Second { pixels: buffer(), memory, display: None }));
        let start = || {
            let mut line = [0; LINE_MAX];
            let n = device.read_on(Some(&files.screen), &files.fbctl, 0, &mut line).unwrap();
            let line = core::str::from_utf8(&line[..n]).unwrap();
            line.split_whitespace().last().unwrap().parse::<usize>().unwrap()
        };
        assert_eq!(start(), 0);
        files.send(b"double").unwrap();
        assert_eq!(start(), PAGE_SIZE_4K);
        let attached = memory_of(&files.screen, &files.fb).unwrap();
        assert_eq!((attached.size(), Arc::strong_count(&files.fb)), (2 * PAGE_SIZE_4K, 2));
        assert_eq!(memory_of(&screen(None), &files.fb).unwrap().size(), PAGE_SIZE_4K);
    }

    /// Draw, flip and close: `fb` is the hidden buffer until the close.
    fn check_pictures(files: &Files) {
        files.draw(1);
        assert_eq!(files.send(b"double"), Ok(6));
        files.draw(2);
        assert_eq!(files.send(b"flip"), Ok(4));
        assert_eq!(files.read(), 1);
        files.draw(3);
        assert_eq!(files.send(b"flip"), Ok(4));
        assert_eq!(files.read(), 2);
        assert_eq!(files.send(b"flip"), Ok(4));
        assert_eq!(files.read(), 3);
        files.device.close(&files.fb).unwrap();
        assert_eq!(files.read(), 2);
        files.reopen();
        files.draw(4);
        assert_eq!(files.read(), 4);
    }

    #[test]
    fn pictures_are_exchanged_where_the_display_cannot_flip() {
        let _guard = setup();
        let device = Framebuffer::new();
        let files = Files::open(
            &device,
            Some(Second {
                pixels: buffer(),
                memory: PhysRange::with_len(0x8000, 32),
                display: None,
            }),
        );
        check_pictures(&files);
        let mut buf = [0; 1];
        read_pixels(files.screen.pixels, 0, &mut buf);
        assert_eq!(buf, [4]);
    }

    /// A display that checks that a close would wait for it.
    struct FakeDisplay {
        device: Framebuffer,
        shown: AtomicUsize,
        stuck: AtomicBool,
    }

    impl Flip for FakeDisplay {
        fn show(&self, buffer: usize) -> crate::Result<()> {
            assert!(self.device.0.is_held());
            if self.stuck.load(Ordering::Relaxed) {
                return Err("stuck");
            }
            assert_eq!(self.shown.swap(buffer, Ordering::Relaxed), 1 - buffer);
            Ok(())
        }
    }

    impl FakeDisplay {
        const fn new() -> FakeDisplay {
            FakeDisplay {
                device: Framebuffer::new(),
                shown: AtomicUsize::new(0),
                stuck: AtomicBool::new(false),
            }
        }
    }

    #[test]
    fn the_display_flips_and_a_close_leaves_what_it_shows() {
        let _guard = setup();
        static DISPLAY: FakeDisplay = FakeDisplay::new();
        let display = &DISPLAY;
        let second = Second {
            pixels: buffer(),
            memory: PhysRange::with_len(0x8000, 32),
            display: Some(display),
        };
        let files = Files::open(&display.device, Some(second));
        check_pictures(&files);
        assert_eq!(display.shown.load(Ordering::Relaxed), 1);
        let shown = files.screen.second.as_ref().unwrap().pixels;
        let mut buf = [0; 1];
        read_pixels(shown, 0, &mut buf);
        assert_eq!(buf, [4]);
    }

    /// After a flip that failed, the same buffer is still the hidden one.
    #[test]
    fn a_failed_flip_changes_nothing() {
        let _guard = setup();
        static DISPLAY: FakeDisplay = FakeDisplay::new();
        let display = &DISPLAY;
        let second = Second {
            pixels: buffer(),
            memory: PhysRange::with_len(0x8000, 32),
            display: Some(display),
        };
        let files = Files::open(&display.device, Some(second));
        files.draw(1);
        files.send(b"double").unwrap();
        files.draw(2);
        display.stuck.store(true, Ordering::Relaxed);
        assert_eq!(files.send(b"flip"), Err("stuck"));
        assert_eq!(files.read(), 2);
        display.stuck.store(false, Ordering::Relaxed);
        assert_eq!(files.send(b"flip"), Ok(4));
        assert_eq!(files.read(), 1);
        display.stuck.store(true, Ordering::Relaxed);
        assert_eq!(files.send(b"flip"), Err("stuck"));
        display.device.close(&files.fb).unwrap();
        assert_eq!(files.read(), 2);
    }
}
