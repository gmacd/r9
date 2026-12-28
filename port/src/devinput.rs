//! The input device `#i`: a directory with the files that programs read the mouse and the
//! keyboard from, `mouse` and `kbd`, and those that drivers write what they do to,
//! `mousein` and `kbdin`.  The drivers are programs.
//!
//! # The mouse
//!
//! `mouse`, which is only read, is as in Plan 9's `mouse(3)`.  A read waits until the
//! mouse has changed since the last, and gives 49 bytes: the letter `m`, and in decimal
//! the position from the left and from the top, the buttons and a time in milliseconds,
//! each right-aligned in 11 columns with a blank after it.  The buttons are the sum of 1
//! for the left, 2 for the middle and 4 for the right, and of 8 or 16 for the wheel.  The
//! time has 32 bits and starts again after 49 days.  A read of fewer bytes than that
//! fails and takes nothing.
//!
//! Moves add up while nobody reads.  A change of the buttons keeps its own message, with
//! the position where it happened, until it is read.  [`CHANGES_LEN`] of them can wait.
//! Of any more only the last position and buttons are kept, which a read gives after
//! those that wait.
//!
//! One program at a time has `mouse` open.  What happens while nobody has it open only
//! changes the position and the buttons.  A program that opens it while buttons are down
//! first gets a message with them, and else waits for the next change.  The messages that
//! a program has not read when it closes `mouse` are dropped.
//!
//! A write to `mousein` is one message, whose numbers have blanks between them and
//! which may end in a newline:
//!
//! - `m dx dy buttons` moves the position by so much, to the right and down.
//! - `A x y buttons` puts it there, in pixels of the screen.
//!
//! The position stays inside the screen.  On a machine without one it stays at or above
//! 0 and has no other bound.  The buttons are all that are down, whichever driver wrote
//! last.  A turn of the wheel by one click, 8 for up and 16 for down, is no button that
//! stays down: each write that has one is a change, though the write before had the same,
//! and once the changes are read there is a message without it.
//!
//! # The keyboard
//!
//! `kbd` and its messages are as in 9front's `kbdfs(8)`, whose `r` and `R` are not taken.
//! A message is a letter, UTF-8 text and a zero byte:
//!
//! - `k` says that a key went down, and has the keys that are down now, each as the
//!   character that it makes without Shift or the like.
//! - `K` says that a key went up, and has the keys that are still down, or none.
//! - `c` has the one character that was typed, which comes again while its key repeats.
//!
//! A key without a character of its own has one from Unicode's private use area in `k` and
//! `K`, the same as in Plan 9's and 9front's `keyboard(6)`:
//!
//! | Key | Character |
//! |---|---|
//! | F1 to F12 | U+F001 to U+F00C |
//! | Home, Up, Page Up | U+F00D, U+F00E, U+F00F |
//! | Print Screen, Left, Right | U+F010, U+F011, U+F012 |
//! | Page Down, Insert | U+F013, U+F014 |
//! | Alt, Shift, Ctrl | U+F015, U+F016, U+F017 |
//! | End, Scroll Lock | U+F018, U+F019 |
//! | Down | U+F800 |
//! | Pause | U+F861 |
//! | Caps Lock, Num Lock | U+F864, U+F865 |
//! | AltGr, the logo key | U+F867, U+F868 |
//!
//! Two keys with the same character, as the left and the right Shift, are in a message
//! once, for as long as one of them is down.  These characters are not typed: a driver
//! writes no `c` with one, so none comes to the console.  The device itself knows none of
//! them, and hands on what the driver writes.
//!
//! One program at a time has `kbd` open.  A read waits until there is a message, and gives
//! as many whole ones as fit.  One with no room for the first fails and takes nothing.
//!
//! [`MESSAGES_LEN`] bytes of messages can wait.  A `c` with no room is dropped.  A `k` or
//! `K` with none is dropped too, and then, unless another found room since, a read
//! that has come to the end of the messages gets a `K` with the keys that are down.  So
//! what a program holds to be down is right again once it has read all there is.
//!
//! A write to `kbdin` is one or more of the same messages, of no more than [`KEYS_LEN`]
//! bytes of keys each.  A zero character cannot be typed.  The keys that are down are
//! those of the last message, whichever driver wrote it.
//!
//! While nobody has `kbd` open, the characters go to the console, as
//! [`crate::devcons`] says, and while somebody has it they do not.  The keys that reset
//! the machine do in both cases.  No key stays down when that changes:
//!
//! - A program that opens `kbd` while keys are down first gets a `K` with them.  That is no
//!   press, and says what later messages go on from.
//! - The messages that a program has not read when it closes `kbd` are dropped, the
//!   characters too.  The console is told of characters and not of keys, so it holds none
//!   to be down.  A key that is held goes on there with its next `c`.
//!
//! # Drivers
//!
//! A write that is not as above is an error and changes nothing.  When a file that a
//! driver has open closes, as when the driver dies, all buttons go up with `mousein` and
//! all keys with `kbdin`, since nobody else might say so.  Another driver's next message
//! says what is still down.
//!
//! # Locks
//!
//! The state of the mouse and that of the keyboard each have a lock, under which no other
//! is taken.  The tests of sleeping readers take them under the process table lock, so
//! nobody is woken in a hold of them.  Readers of a file take turns, and so do the writers
//! of `kbdin`, whose characters thus keep their order on the way to the console.

use alloc::sync::Arc;

use crate::chan::{Chan, ERR_INUSE, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_UNSUPPORTED, Text};
use crate::devcons;
use crate::mcslock::IrqLock;
use crate::qlock::QLock;
use crate::screen;
use crate::sleep::Rendez;
use crate::syscall::{OREAD, OTRUNC, OWRITE};

/// The error string for a message to a driver's file that is not one.
pub const ERR_BADINPUT: &str = "bad input message";

/// The error string for a read with no room for a message.
pub const ERR_SMALL: &str = "read too small for a message";

/// The changes of the mouse's buttons that can wait to be read.
pub const CHANGES_LEN: usize = 64;

/// The bytes of the keyboard's messages that can wait to be read.
pub const MESSAGES_LEN: usize = 2048;

/// The most bytes that the keys of one message take.
pub const KEYS_LEN: usize = 128;

/// The length of a message of the mouse.
const MOUSE_LEN: usize = 1 + 4 * 12;

/// The bits of the buttons that are one click of the wheel each.
const WHEEL: u32 = 8 | 16;

/// Every bit the buttons can have.
const BUTTONS: u32 = 1 | 2 | 4 | WHEEL;

/// Where the mouse is and what is pressed there.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
struct Pointer {
    x: i32,
    y: i32,
    buttons: u32,
    /// The time, in milliseconds.
    ms: u32,
}

impl Pointer {
    /// What a read of `mouse` gives.
    fn message(&self) -> Text<MOUSE_LEN> {
        let Pointer { x, y, buttons, ms } = self;
        Text::format(format_args!("m{x:>11} {y:>11} {buttons:>11} {ms:>11} "))
    }
}

/// What a driver says a mouse did.
#[derive(Clone, Copy, Debug, PartialEq)]
struct Motion {
    is_absolute: bool,
    x: i32,
    y: i32,
    buttons: u32,
}

impl Motion {
    /// The message that is the whole of a write to `mousein`.
    fn parse(message: &[u8]) -> crate::Result<Motion> {
        let message = message.strip_suffix(b"\n").unwrap_or(message);
        let message = core::str::from_utf8(message).map_err(|_| ERR_BADINPUT)?;
        let mut words = message.split(' ').filter(|word| !word.is_empty());
        let is_absolute = match words.next() {
            Some("m") => false,
            Some("A") => true,
            _ => return Err(ERR_BADINPUT),
        };
        let mut number = || words.next()?.parse::<i32>().ok();
        let (Some(x), Some(y), Some(buttons), None) = (number(), number(), number(), words.next())
        else {
            return Err(ERR_BADINPUT);
        };
        let buttons = u32::try_from(buttons).ok().filter(|buttons| buttons & !BUTTONS == 0);
        Ok(Motion { is_absolute, x, y, buttons: buttons.ok_or(ERR_BADINPUT)? })
    }
}

/// What the mouse did that nobody has read.
struct Mouse {
    /// How it is now, without the wheel.
    now: Pointer,
    /// The changes of the buttons, the oldest first.
    changes: [Pointer; CHANGES_LEN],
    first: usize,
    len: usize,
    /// It is not now as the last message says, waiting or read.
    is_changed: bool,
    /// Somebody has `mouse` open.
    is_open: bool,
}

impl Mouse {
    const fn new() -> Mouse {
        const START: Pointer = Pointer { x: 0, y: 0, buttons: 0, ms: 0 };
        Mouse {
            now: START,
            changes: [START; CHANGES_LEN],
            first: 0,
            len: 0,
            is_changed: false,
            is_open: false,
        }
    }

    /// Do what `motion` says at the time `ms`, on a screen of the size `screen`.
    fn write(&mut self, motion: Motion, screen: (i32, i32), ms: u32) {
        let place = |now: i32, given: i32, size: i32| {
            let to = if motion.is_absolute { given } else { now.saturating_add(given) };
            to.clamp(0, size - 1)
        };
        let before = self.now;
        let buttons = motion.buttons & !WHEEL;
        let x = place(before.x, motion.x, screen.0);
        let y = place(before.y, motion.y, screen.1);
        self.now = Pointer { x, y, buttons, ms };
        if !self.is_open {
            return;
        }
        let is_turned = motion.buttons & WHEEL != 0;
        if buttons == before.buttons && !is_turned {
            self.is_changed |= (x, y) != (before.x, before.y);
        } else if self.len == CHANGES_LEN {
            self.is_changed = true;
        } else {
            let last = (self.first + self.len) % CHANGES_LEN;
            self.changes[last] = Pointer { buttons: motion.buttons, ..self.now };
            self.len += 1;
            self.is_changed = is_turned;
        }
    }

    /// Let go of all buttons at the time `ms`.
    fn release(&mut self, ms: u32) {
        let Pointer { x, y, buttons, .. } = self.now;
        if buttons != 0 {
            let up = Motion { is_absolute: true, x, y, buttons: 0 };
            self.write(up, (i32::MAX, i32::MAX), ms);
        }
    }

    fn is_ready(&self) -> bool {
        self.len > 0 || self.is_changed
    }

    /// Take the next message.
    fn take(&mut self) -> Option<Pointer> {
        if self.len > 0 {
            let change = self.changes[self.first];
            self.first = (self.first + 1) % CHANGES_LEN;
            self.len -= 1;
            return Some(change);
        }
        core::mem::take(&mut self.is_changed).then_some(self.now)
    }

    fn open(&mut self) -> crate::Result<()> {
        if self.is_open {
            return Err(ERR_INUSE);
        }
        (self.is_open, self.len, self.is_changed) = (true, 0, self.now.buttons != 0);
        Ok(())
    }
}

/// A message of the keyboard, without its zero byte.
#[derive(Clone, Copy, Debug, PartialEq)]
enum Key<'a> {
    /// A key went down, and these are.
    Down(&'a str),
    /// A key went up, and these are down.
    Up(&'a str),
    Typed(char),
}

impl Key<'_> {
    /// The first message in `bytes`, and what is after it.
    fn parse(bytes: &[u8]) -> crate::Result<(Key<'_>, &[u8])> {
        let end = bytes.iter().position(|&b| b == 0).ok_or(ERR_BADINPUT)?;
        let message = core::str::from_utf8(&bytes[..end]).map_err(|_| ERR_BADINPUT)?;
        let mut chars = message.chars();
        let letter = chars.next();
        let text = chars.as_str();
        let key = match (letter, chars.next(), chars.next()) {
            (Some('c'), Some(typed), None) => Key::Typed(typed),
            (Some('k'), Some(_), _) if text.len() <= KEYS_LEN => Key::Down(text),
            (Some('K'), _, _) if text.len() <= KEYS_LEN => Key::Up(text),
            _ => return Err(ERR_BADINPUT),
        };
        Ok((key, &bytes[end + 1..]))
    }
}

/// The keys that are down, and what of the keyboard's nobody has read.
struct Keyboard {
    down: [u8; KEYS_LEN],
    down_len: usize,
    /// The messages, whole and one after another.
    ring: [u8; MESSAGES_LEN],
    first: usize,
    len: usize,
    /// The keys that are down are not those that the messages say.
    is_stale: bool,
    /// Somebody has `kbd` open.
    is_open: bool,
}

impl Keyboard {
    const fn new() -> Keyboard {
        Keyboard {
            down: [0; KEYS_LEN],
            down_len: 0,
            ring: [0; MESSAGES_LEN],
            first: 0,
            len: 0,
            is_stale: false,
            is_open: false,
        }
    }

    fn open(&mut self) -> crate::Result<()> {
        if self.is_open {
            return Err(ERR_INUSE);
        }
        (self.is_open, self.len, self.is_stale) = (true, 0, self.down_len > 0);
        Ok(())
    }

    /// Do what `key` says, and return a character that is the console's.
    fn write(&mut self, key: Key) -> Option<char> {
        let (letter, keys) = match key {
            Key::Typed(typed) if !self.is_open => return Some(typed),
            Key::Typed(typed) => {
                self.push(b'c', typed.encode_utf8(&mut [0; char::MAX_LEN_UTF8]).as_bytes());
                return None;
            }
            Key::Down(keys) => (b'k', keys),
            Key::Up(keys) => (b'K', keys),
        };
        self.down[..keys.len()].copy_from_slice(keys.as_bytes());
        self.down_len = keys.len();
        if self.is_open {
            self.is_stale = !self.push(letter, keys.as_bytes());
        }
        None
    }

    /// Let go of all keys.
    fn release(&mut self) {
        if self.down_len > 0 {
            self.write(Key::Up(""));
        }
    }

    /// Put a message last, and return whether there was room.
    fn push(&mut self, letter: u8, text: &[u8]) -> bool {
        if self.len + text.len() + 2 > MESSAGES_LEN {
            return false;
        }
        for &b in [letter].iter().chain(text).chain(&[0]) {
            self.ring[(self.first + self.len) % MESSAGES_LEN] = b;
            self.len += 1;
        }
        true
    }

    fn is_ready(&self) -> bool {
        self.len > 0 || self.is_stale
    }

    /// The bytes that wait, from the first.
    fn bytes(&self) -> impl Iterator<Item = u8> {
        (0..self.len).map(|i| self.ring[(self.first + i) % MESSAGES_LEN])
    }

    /// Take the messages that `buf` has room for, and return how long they are; or `None`
    /// when there is none.
    fn take(&mut self, buf: &mut [u8]) -> crate::Result<Option<usize>> {
        if self.len == 0 && self.is_stale {
            let message = buf.get_mut(..self.down_len + 2).ok_or(ERR_SMALL)?;
            message[0] = b'K';
            message[1..=self.down_len].copy_from_slice(&self.down[..self.down_len]);
            message[self.down_len + 1] = 0;
            self.is_stale = false;
            return Ok(Some(self.down_len + 2));
        }
        if self.len == 0 {
            return Ok(None);
        }
        let room = buf.len().min(self.len);
        let ends = self.bytes().take(room).enumerate().filter(|&(_, b)| b == 0);
        let len = ends.last().ok_or(ERR_SMALL)?.0 + 1;
        buf.iter_mut().zip(self.bytes().take(len)).for_each(|(to, b)| *to = b);
        self.first = (self.first + len) % MESSAGES_LEN;
        self.len -= len;
        Ok(Some(len))
    }
}

/// The turns of the readers of a file, and where the one whose turn it is waits.
struct Readers {
    turn: QLock<()>,
    readable: Rendez,
}

impl Readers {
    const fn new() -> Readers {
        Readers { turn: QLock::new(()), readable: Rendez::new() }
    }

    /// What `take` gives once it gives something, sleeping while it does not and
    /// `is_ready` says that it would not.  One that is interrupted has taken nothing.
    fn wait<T>(
        &self,
        mut take: impl FnMut() -> crate::Result<Option<T>>,
        is_ready: impl Fn() -> bool,
    ) -> crate::Result<T> {
        self.turn.with_interruptible(|_| {
            loop {
                crate::proc::check_interrupted()?;
                if let Some(taken) = take()? {
                    return Ok(taken);
                }
                self.readable.sleep(&is_ready)?;
            }
        })
    }
}

/// The input device, and all that drivers have told it.  Both locks are leaves.
pub struct Inputs {
    mouse: IrqLock<Mouse>,
    mouse_readers: Readers,
    keyboard: IrqLock<Keyboard>,
    keyboard_readers: Readers,
    /// The turn of a writer of `kbdin`.
    typists: QLock<()>,
}

/// The machine's mouse and keyboard, which the device serves.
pub static INPUTS: Inputs = Inputs::new();

const ROOT_PATH: u64 = 0;
const MOUSE_PATH: u64 = 1;
const MOUSEIN_PATH: u64 = 2;
const KBD_PATH: u64 = 3;
const KBDIN_PATH: u64 = 4;

/// The files of the directory.
const CHILDREN: [(Qid, &str); 4] = [
    file(MOUSE_PATH, "mouse"),
    file(MOUSEIN_PATH, "mousein"),
    file(KBD_PATH, "kbd"),
    file(KBDIN_PATH, "kbdin"),
];

const fn file(path: u64, name: &str) -> (Qid, &str) {
    (Qid { path, version: 0, ty: 0 }, name)
}

/// The qid of the device's root.
pub fn root_qid() -> Qid {
    Qid { path: ROOT_PATH, version: 0, ty: QTDIR }
}

/// The time that a message of the mouse has.
fn now_ms() -> u32 {
    (crate::arch::monotonic_ns() / 1_000_000) as u32
}

/// The width and height that the position stays inside.
fn screen_size() -> (i32, i32) {
    let size = |size: usize| i32::try_from(size).unwrap_or(i32::MAX);
    screen::get().map_or((i32::MAX, i32::MAX), |screen| {
        (size(screen.geometry.width), size(screen.geometry.height))
    })
}

impl Inputs {
    const fn new() -> Inputs {
        Inputs {
            mouse: IrqLock::new("mouse", Mouse::new()),
            mouse_readers: Readers::new(),
            keyboard: IrqLock::new("keyboard", Keyboard::new()),
            keyboard_readers: Readers::new(),
            typists: QLock::new(()),
        }
    }

    fn read_mouse(&self, buf: &mut [u8]) -> crate::Result<usize> {
        let buf = buf.get_mut(..MOUSE_LEN).ok_or(ERR_SMALL)?;
        let pointer = self.mouse_readers.wait(
            || Ok(self.mouse.with_leaf(Mouse::take)),
            || self.mouse.with_leaf(|mouse| mouse.is_ready()),
        )?;
        Ok(pointer.message().read_at(0, buf))
    }

    fn write_mouse(&self, message: &[u8], screen: (i32, i32)) -> crate::Result<()> {
        let motion = Motion::parse(message)?;
        let ms = now_ms();
        self.mouse.with_leaf(|mouse| mouse.write(motion, screen, ms));
        self.mouse_readers.readable.wakeup();
        Ok(())
    }

    fn read_keyboard(&self, buf: &mut [u8]) -> crate::Result<usize> {
        self.keyboard_readers.wait(
            || self.keyboard.with_leaf(|keyboard| keyboard.take(buf)),
            || self.keyboard.with_leaf(|keyboard| keyboard.is_ready()),
        )
    }

    /// Do what `messages` say, all of them or, when one is wrong, none.
    fn write_keyboard(&self, messages: &[u8]) -> crate::Result<()> {
        let mut left = Key::parse(messages)?.1;
        while !left.is_empty() {
            left = Key::parse(left)?.1;
        }
        self.typists.with_interruptible(|_| {
            let mut left = messages;
            while !left.is_empty() {
                let (key, after) = Key::parse(left)?;
                left = after;
                match (self.keyboard.with_leaf(|keyboard| keyboard.write(key)), key) {
                    (Some(typed), _) => devcons::receive_key(typed),
                    (None, Key::Typed(typed)) => devcons::watch_key_for_reset(typed),
                    (None, _) => {}
                }
            }
            Ok(())
        })?;
        self.keyboard_readers.readable.wakeup();
        Ok(())
    }
}

impl Dev for Inputs {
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
        let name = if qid.is_dir() {
            let name = crate::devroot::last_component(chan.name());
            core::str::from_utf8(name).map_err(|_| ERR_NOENT)?
        } else {
            CHILDREN.iter().find(|(child, _)| child.path == qid.path).ok_or(ERR_NOENT)?.1
        };
        dev::record_of(dev::INPUT, qid, name).encode(buf)
    }

    fn perm(&self, qid: Qid) -> u32 {
        match qid.path {
            ROOT_PATH => 0o555,
            MOUSE_PATH | KBD_PATH => 0o444,
            _ => 0o222,
        }
    }

    /// Each file opens only for what it does.  `OTRUNC` does nothing to a driver's, which
    /// has no length to cut.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        if chan.qid().is_dir() {
            dev::open_directory(mode)?;
            return Ok(chan);
        }
        match (chan.qid().path, mode) {
            (MOUSE_PATH, OREAD) => self.mouse.with_leaf(Mouse::open)?,
            (KBD_PATH, OREAD) => self.keyboard.with_leaf(Keyboard::open)?,
            (MOUSEIN_PATH | KBDIN_PATH, mode) if mode & !OTRUNC == OWRITE => {}
            _ => return Err(ERR_BADARG),
        }
        Ok(chan)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        match chan.qid().path {
            MOUSE_PATH => self.mouse.with_leaf(|mouse| mouse.is_open = false),
            KBD_PATH => self.keyboard.with_leaf(|keyboard| keyboard.is_open = false),
            MOUSEIN_PATH => {
                let ms = now_ms();
                self.mouse.with_leaf(|mouse| mouse.release(ms));
                self.mouse_readers.readable.wakeup();
            }
            KBDIN_PATH => {
                self.keyboard.with_leaf(Keyboard::release);
                self.keyboard_readers.readable.wakeup();
            }
            _ => {}
        }
        Ok(())
    }

    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        if chan.qid().is_dir() {
            return dev::read_records(dev::INPUT, offset, buf, &CHILDREN);
        }
        match chan.qid().path {
            _ if buf.is_empty() => Ok(0),
            MOUSE_PATH => self.read_mouse(buf),
            KBD_PATH => self.read_keyboard(buf),
            _ => Err(ERR_UNSUPPORTED),
        }
    }

    /// Take a driver's messages.  The offset means nothing.
    fn write(&self, chan: &Chan, _offset: u64, buf: &[u8]) -> crate::Result<usize> {
        match chan.qid().path {
            MOUSEIN_PATH => self.write_mouse(buf, screen_size())?,
            KBDIN_PATH => self.write_keyboard(buf)?,
            _ => return Err(ERR_UNSUPPORTED),
        }
        Ok(buf.len())
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::dev::ERR_INTERRUPTED;
    use crate::syscall::{ORCLOSE, ORDWR};
    use core::sync::atomic::Ordering;

    const SCREEN: (i32, i32) = (1024, 768);

    fn chan(path: u64) -> Arc<Chan> {
        Chan::new(dev::INPUT, file(path, "").0, b"/dev/file").expect("there is memory")
    }

    fn open(path: u64, mode: u64) -> crate::Result<Arc<Chan>> {
        dev::open(chan(path), mode)
    }

    /// Put the table and the machine's device back to their boot state and make a running
    /// process, which a read or a write of `kbdin` needs.
    fn running_process() {
        crate::devcons::tests::reset();
        INPUTS.mouse.with_leaf(|mouse| *mouse = Mouse::new());
        INPUTS.keyboard.with_leaf(|keyboard| *keyboard = Keyboard::new());
        new_process();
    }

    /// Put the table back to its boot state and make a running process.
    fn new_process() {
        crate::proc::reset_for_test();
        let pid = crate::proc::kproc("driver", |_| {}, 0);
        crate::proc::with_table(|table| table.procs[0].state = crate::proc::State::Running);
        crate::mach::mach().current.store(pid, Ordering::Relaxed);
    }

    /// A mouse that somebody reads.
    fn opened_mouse() -> Mouse {
        let mut mouse = Mouse::new();
        mouse.open().expect("nobody has it");
        mouse
    }

    impl Mouse {
        /// Do what `message` says at the time 7.
        #[track_caller]
        fn say(&mut self, message: &str) {
            self.write(Motion::parse(message.as_bytes()).expect("a message"), SCREEN, 7);
        }

        /// The place and the buttons of the next message.
        fn next(&mut self) -> Option<(i32, i32, u32)> {
            self.take().map(|pointer| (pointer.x, pointer.y, pointer.buttons))
        }
    }

    /// The messages that a read into a buffer of `room` bytes takes, with `|` for zero.
    fn taken(keyboard: &mut Keyboard, room: usize) -> crate::Result<Option<String>> {
        let mut buf = std::vec![0; room];
        let len = keyboard.take(&mut buf)?;
        Ok(len.map(|len| String::from_utf8(buf[..len].to_vec()).unwrap().replace('\0', "|")))
    }

    #[test]
    fn a_mouse_message_is_49_bytes_in_fixed_columns() {
        let message = Pointer { x: 1023, y: 7, buttons: 5, ms: 123_456 }.message();
        let want = "m       1023           7           5      123456 ";
        assert_eq!(message.as_ref(), want);
        assert_eq!(want.len(), 49);
        let most = Pointer { x: i32::MAX, y: i32::MAX, buttons: 31, ms: u32::MAX }.message();
        assert_eq!(most.as_ref(), "m 2147483647  2147483647          31  4294967295 ");
    }

    #[test]
    fn a_motion_is_a_letter_and_three_numbers() {
        let motion = |is_absolute, x, y, buttons| Ok(Motion { is_absolute, x, y, buttons });
        for (message, want) in [
            ("m 1 -2 4", motion(false, 1, -2, 4)),
            ("A 30 40 0\n", motion(true, 30, 40, 0)),
            ("m          -5           6          31 ", motion(false, -5, 6, 31)),
            ("m 2147483647 -2147483648 0", motion(false, i32::MAX, i32::MIN, 0)),
        ] {
            assert_eq!(Motion::parse(message.as_bytes()), want, "{message}");
        }
        for bad in [
            &b""[..],
            b"\n",
            b"m",
            b"m 1 2",
            b"m 1 2 3 4",
            b"a 1 2 3",
            b"M 1 2 3",
            b"mm 1 2 3",
            b"m1 2 3",
            b"m 1 2 32",
            b"m 1 2 -1",
            b"m 1 2 x",
            b"m 1.5 2 0",
            b"m 2147483648 0 0",
            b"m 1 2 3\n\n",
            b"m 1 2 3\nm 1 2 3",
            b"m\t1\t2\t3",
            b"m 1 2 3\0",
            b"m \xff 2 3",
        ] {
            assert_eq!(Motion::parse(bad), Err(ERR_BADINPUT), "{bad:?}");
        }
    }

    #[test]
    fn moves_add_up_and_a_change_of_buttons_keeps_its_place() {
        let mut mouse = opened_mouse();
        assert_eq!(mouse.next(), None);
        ["m 10 20 0", "m 1 -2 0", "m 5 5 1", "m 1 1 1", "m 1 1 1", "m 0 0 0", "A 100 200 0"]
            .iter()
            .for_each(|message| mouse.say(message));
        for want in [(16, 23, 1), (18, 25, 0), (100, 200, 0)] {
            assert_eq!(mouse.next(), Some(want));
        }
        assert_eq!(mouse.next(), None);
        mouse.say("m 0 0 0");
        assert_eq!(mouse.next(), None, "nothing changed");
    }

    #[test]
    fn the_position_stays_inside_the_screen() {
        let mut mouse = opened_mouse();
        for (message, want) in [
            ("m 5000 5000 0", (1023, 767)),
            ("m 2147483647 1 0", (1023, 767)),
            ("m -1 -2147483648 0", (1022, 0)),
            ("A -5 900 0", (0, 767)),
        ] {
            mouse.say(message);
            assert_eq!((mouse.now.x, mouse.now.y), want, "{message}");
        }
        let far = Motion::parse(b"A 100000 -1 0").unwrap();
        mouse.write(far, (i32::MAX, i32::MAX), 0);
        assert_eq!((mouse.now.x, mouse.now.y), (100_000, 0));
    }

    /// Each click of the wheel is a message, and after the last there is one without it.
    #[test]
    fn the_wheel_clicks_and_does_not_stay_down() {
        let mut mouse = opened_mouse();
        ["m 0 0 8", "m 0 0 8", "m 0 0 17"].iter().for_each(|message| mouse.say(message));
        for want in [8, 8, 17, 1] {
            assert_eq!(mouse.next(), Some((0, 0, want)));
        }
        assert_eq!(mouse.next(), None);
        mouse.say("m 0 0 9");
        mouse.say("m 0 0 0");
        assert_eq!([mouse.next(), mouse.next()], [Some((0, 0, 9)), Some((0, 0, 0))]);
        assert_eq!(mouse.next(), None);
    }

    /// As many changes as are promised wait, and past that the last state is right.
    #[test]
    fn changes_are_kept_up_to_the_bound() {
        for extra in 0..4 {
            let mut mouse = opened_mouse();
            (0..5).for_each(|_| mouse.say("m 0 0 0"));
            for i in 0..CHANGES_LEN + extra {
                mouse.say(&std::format!("m 1 0 {}", (i + 1) % 2));
            }
            for i in 0..CHANGES_LEN {
                assert_eq!(mouse.next(), Some((i as i32 + 1, 0, (i as u32 + 1) % 2)));
            }
            let all = CHANGES_LEN + extra;
            let last = (extra > 0).then_some((all as i32, 0, all as u32 % 2));
            assert_eq!(mouse.next(), last);
            assert_eq!(mouse.next(), None);
        }
    }

    /// Buttons that are down when `mouse` changes hands are told of first, and what the
    /// last opener did not read is gone.
    #[test]
    fn no_button_is_stuck_when_the_opener_changes() {
        let mut mouse = Mouse::new();
        mouse.say("m 3 4 0");
        mouse.open().expect("nobody has it");
        assert_eq!(mouse.open(), Err(ERR_INUSE));
        assert_eq!(mouse.next(), None, "nothing is down");
        ["m 0 0 2", "m 0 0 0", "m 1 0 1"].iter().for_each(|message| mouse.say(message));
        mouse.is_open = false;
        mouse.open().expect("it is closed");
        assert_eq!([mouse.next(), mouse.next()], [Some((4, 4, 1)), None]);
        mouse.say("m 0 0 0");
        assert_eq!(mouse.next(), Some((4, 4, 0)));
        mouse.say("m 0 0 2");
        mouse.release(9);
        assert_eq!([mouse.next(), mouse.next()], [Some((4, 4, 2)), Some((4, 4, 0))]);
        mouse.release(9);
        assert_eq!(mouse.next(), None);
    }

    #[test]
    fn a_key_message_is_a_letter_text_and_a_zero() {
        let messages = "kaé\0c\u{f00e}\0Ka\0K\0c\x03\0".as_bytes();
        let mut left = messages;
        for want in
            [Key::Down("aé"), Key::Typed('\u{f00e}'), Key::Up("a"), Key::Up(""), Key::Typed('\x03')]
        {
            let (key, after) = Key::parse(left).expect("a message");
            assert_eq!(key, want);
            left = after;
        }
        assert!(left.is_empty());
        let keys = |len| [b"K", &[b'x'; KEYS_LEN + 1][..len], b"\0"].concat();
        assert!(Key::parse(&keys(KEYS_LEN)).is_ok());
        let long = keys(KEYS_LEN + 1);
        for bad in
            [&b""[..], b"\0", b"k\0", b"c\0", b"cab\0", b"ca", b"x\0", b"r1\0", b"c\xc3\0", &long]
        {
            assert!(Key::parse(bad).is_err(), "{bad:?}");
        }
    }

    /// A read gives as many whole messages as fit.
    #[test]
    fn a_read_gives_whole_messages() {
        let mut keyboard = Keyboard::new();
        keyboard.open().expect("nobody has it");
        for key in [Key::Down("a"), Key::Typed('é'), Key::Up("")] {
            assert_eq!(keyboard.write(key), None);
        }
        assert_eq!(taken(&mut keyboard, 2), Err(ERR_SMALL));
        assert_eq!(taken(&mut keyboard, 6), Ok(Some("ka|".into())));
        assert_eq!(taken(&mut keyboard, 100), Ok(Some("cé|K|".into())));
        assert_eq!(taken(&mut keyboard, 100), Ok(None));
    }

    /// Messages with no room are dropped whole, and the reader still learns which keys
    /// are down.
    #[test]
    fn a_full_queue_leaves_no_key_stuck() {
        for (last, is_told) in [(Key::Up(""), "K|"), (Key::Down("xy"), "Kxy|")] {
            let mut keyboard = Keyboard::new();
            keyboard.first = MESSAGES_LEN - 1;
            keyboard.open().expect("nobody has it");
            keyboard.write(Key::Down("xz"));
            while keyboard.len + 3 <= MESSAGES_LEN {
                keyboard.write(Key::Typed('x'));
            }
            let len = keyboard.len;
            keyboard.write(Key::Typed('y'));
            keyboard.write(last);
            assert_eq!(keyboard.len, len);
            let all = taken(&mut keyboard, MESSAGES_LEN).unwrap().unwrap();
            assert_eq!(all, "kxz|".to_string() + &"cx|".repeat((len - 4) / 3));
            assert!(keyboard.is_ready());
            assert_eq!(taken(&mut keyboard, 1), Err(ERR_SMALL));
            assert_eq!(taken(&mut keyboard, 9), Ok(Some(is_told.into())));
            assert_eq!(taken(&mut keyboard, 9), Ok(None));

            for _ in 0..MESSAGES_LEN {
                keyboard.write(Key::Typed('x'));
            }
            keyboard.write(Key::Up("z"));
            assert!(taken(&mut keyboard, 9).is_ok());
            keyboard.write(Key::Up(""));
            let all = taken(&mut keyboard, MESSAGES_LEN).unwrap().unwrap();
            assert!(all.ends_with("cx|K|"));
            assert_eq!(taken(&mut keyboard, 9), Ok(None), "it was told already");
        }
    }

    /// Keys that are down when `kbd` changes hands are told of first, what the last
    /// opener did not read is gone, and characters go to the console in between.
    #[test]
    fn no_key_is_stuck_when_the_opener_changes() {
        let mut keyboard = Keyboard::new();
        assert_eq!(keyboard.write(Key::Down("ab")), None);
        assert_eq!(keyboard.write(Key::Typed('a')), Some('a'));
        keyboard.open().expect("nobody has it");
        assert_eq!(keyboard.open(), Err(ERR_INUSE));
        assert_eq!(taken(&mut keyboard, 9), Ok(Some("Kab|".into())));
        assert_eq!(taken(&mut keyboard, 9), Ok(None));
        keyboard.write(Key::Up("b"));
        keyboard.write(Key::Typed('b'));
        keyboard.is_open = false;
        assert_eq!(keyboard.write(Key::Typed('b')), Some('b'));
        keyboard.write(Key::Up(""));
        keyboard.open().expect("it is closed");
        assert_eq!(taken(&mut keyboard, 9), Ok(None));
        keyboard.write(Key::Down("c"));
        keyboard.release();
        keyboard.release();
        assert_eq!(taken(&mut keyboard, 9), Ok(Some("kc|K|".into())));
    }

    /// Each file opens only for what it does, and those that are read once at a time.
    #[test]
    fn a_file_opens_for_what_it_does() {
        let _lock = crate::proc::lock_for_test();
        running_process();
        for path in [MOUSE_PATH, MOUSEIN_PATH, KBD_PATH, KBDIN_PATH] {
            for mode in [OREAD, OWRITE, ORDWR, OWRITE | OTRUNC, OREAD | OTRUNC, OREAD | ORCLOSE] {
                let is_right = match path {
                    MOUSE_PATH | KBD_PATH => mode == OREAD,
                    _ => mode & !OTRUNC == OWRITE,
                };
                assert_eq!(open(path, mode).is_ok(), is_right, "{path} {mode}");
            }
        }
        for path in [MOUSE_PATH, KBD_PATH] {
            let file = open(path, OREAD).expect("nobody has it");
            assert_eq!(open(path, OREAD).err(), Some(ERR_INUSE));
            drop(file);
            assert!(open(path, OREAD).is_ok());
        }
        let _drivers = [(); 2].map(|_| open(KBDIN_PATH, OWRITE).expect("any number may"));
        crate::proc::reset_for_test();
    }

    /// The root lists every file there is a walk to.
    #[test]
    fn the_root_lists_the_files() {
        let root = Chan::new(dev::INPUT, root_qid(), b"/dev").expect("there is memory");
        let mut buf = [0; 1024];
        let len = INPUTS.read(&root, 0, &mut buf).expect("the directory reads");
        let mut at = 0;
        for (name, mode) in [("mouse", 0o444), ("mousein", 0o222), ("kbd", 0o444), ("kbdin", 0o222)]
        {
            let end = at + ninep::record_len(&buf[at..len]).expect("a size");
            let stat = ninep::Stat::decode(&buf[at..end]).expect("the record decodes");
            assert_eq!((stat.name, stat.mode), (name, mode));
            assert_eq!(INPUTS.walk(&root, name.as_bytes()).expect("it is there").qid, stat.qid);
            at = end;
        }
        assert_eq!(at, len);
        assert!(INPUTS.walk(&root, b"nope").is_err());
        assert!(INPUTS.attach(b"x").is_err());
    }

    /// A write that is wrong anywhere changes nothing, though it begins well.
    #[test]
    fn a_wrong_write_changes_nothing() {
        let _lock = crate::proc::lock_for_test();
        running_process();
        let mouse = open(MOUSE_PATH, OREAD).expect("it opens");
        let mousein = open(MOUSEIN_PATH, OWRITE).expect("it opens");
        let kbdin = open(KBDIN_PATH, OWRITE).expect("it opens");
        assert_eq!(dev::write(&mousein, 0, b"m 1 2 64"), Err(ERR_BADINPUT));
        assert!(!INPUTS.mouse.with_leaf(|mouse| mouse.is_ready()));
        for bad in [&b"ca\0kb\0c"[..], b"", b"ca\0kb\0cbc\0"] {
            assert_eq!(dev::write(&kbdin, 0, bad), Err(ERR_BADINPUT));
        }
        assert_eq!(INPUTS.keyboard.with_leaf(|keyboard| keyboard.down_len), 0);
        assert_eq!(dev::write(&kbdin, 0, b"c\n\0"), Ok(3));
        let mut buf = [0; 8];
        assert_eq!(devcons::read(&mut buf), Ok(1), "only the newline is typed");
        assert_eq!(dev::read(&mouse, 0, &mut [0; 48]), Err(ERR_SMALL));
        assert_eq!(dev::read(&mouse, 0, &mut []), Ok(0));
        drop((mouse, mousein, kbdin));
        crate::proc::reset_for_test();
    }

    /// What a driver held down goes up when its file closes.
    #[test]
    fn a_driver_that_goes_lets_go() {
        let _lock = crate::proc::lock_for_test();
        running_process();
        let (mouse, kbd) = (open(MOUSE_PATH, OREAD).unwrap(), open(KBD_PATH, OREAD).unwrap());
        let mousein = open(MOUSEIN_PATH, OWRITE).expect("it opens");
        let kbdin = open(KBDIN_PATH, OWRITE).expect("it opens");
        dev::write(&mousein, 0, b"m 2 3 4").expect("it takes that");
        dev::write(&kbdin, 0, b"kab\0").expect("it takes that");
        drop((mousein, kbdin));
        let mut buf = [0; 64];
        for buttons in [4, 0] {
            assert_eq!(dev::read(&mouse, 0, &mut buf), Ok(MOUSE_LEN));
            let want = std::format!("m          2           3           {buttons} ");
            assert_eq!(buf[..want.len()], *want.as_bytes());
        }
        assert_eq!(dev::read(&kbd, 0, &mut buf), Ok(6));
        assert_eq!(buf[..6], *b"kab\0K\0");
        drop((mouse, kbd));
        crate::proc::reset_for_test();
    }

    /// Characters are the console's but while somebody has `kbd` open, and the reset keys
    /// are watched for then too.
    #[test]
    fn characters_go_to_who_has_the_keyboard() {
        let _lock = crate::proc::lock_for_test();
        running_process();
        let kbdin = open(KBDIN_PATH, OWRITE).expect("it opens");
        let write = |messages: &[u8]| dev::write(&kbdin, 0, messages).expect("it takes them");
        write(b"kp\0cp\0K\0");
        crate::devcons::tests::type_keys(b"i");
        let kbd = open(KBD_PATH, OREAD).expect("nobody has it");
        let before = crate::devcons::tests::resets();
        write(b"cX\0c\x03\0c\x14\0c\x14\0cr\0");
        assert_eq!(crate::devcons::tests::resets(), before + 1);
        let mut buf = [0; 64];
        assert_eq!(dev::read(&kbd, 0, &mut buf), Ok(15));
        assert_eq!(buf[..15], *b"cX\0c\x03\0c\x14\0c\x14\0cr\0");
        drop(kbd);
        write(b"cn\0cg\0c\n\0");
        assert_eq!(devcons::read(&mut buf), Ok(5));
        assert_eq!(buf[..5], *b"ping\n");
        drop(kbdin);
        crate::proc::reset_for_test();
    }

    /// A driver's write and its close, at any point of a read, wake the reader.
    #[test]
    fn a_driver_wakes_the_reader() {
        let _lock = crate::proc::lock_for_test();
        for (path, driver, held, said) in [
            (KBD_PATH, KBDIN_PATH, &b""[..], Some(&b"ka\0"[..])),
            (KBD_PATH, KBDIN_PATH, b"kb\0", None),
            (MOUSE_PATH, MOUSEIN_PATH, b"", Some(b"m 1 1 0")),
            (MOUSE_PATH, MOUSEIN_PATH, b"m 0 0 1", None),
        ] {
            for after in 0.. {
                running_process();
                let file = open(path, OREAD).expect("nobody has it");
                let source = open(driver, OWRITE).expect("it opens");
                if !held.is_empty() {
                    dev::write(&source, 0, held).expect("it takes that");
                    dev::read(&file, 0, &mut [0; 64]).expect("what is held");
                }
                let kept = said.map(|_| Arc::clone(&source));
                let writer = crate::proc::kproc("writer", |_| {}, 0);
                let other = move || {
                    let current = &crate::mach::mach().current;
                    let reader = current.swap(writer, Ordering::Relaxed);
                    if let Some(message) = said {
                        assert_eq!(dev::write(&source, 0, message), Ok(message.len()));
                    }
                    drop(source);
                    current.store(reader, Ordering::Relaxed);
                    assert!(!crate::proc::is_asleep(1), "it sleeps on");
                };
                let mut buf = [0; 64];
                let (got, cut) =
                    crate::arch::preempt_after(after, other, || dev::read(&file, 0, &mut buf));
                assert!(got.is_ok(), "{path} {after}: {got:?}");
                drop((file, kept));
                if !cut {
                    assert!(after > 3, "the read was hardly cut");
                    break;
                }
            }
        }
        crate::proc::reset_for_test();
    }

    /// What one writer of `kbdin` types in a write is not mixed with another's.
    #[test]
    fn writers_of_kbdin_take_turns() {
        let _lock = crate::proc::lock_for_test();
        let mut waits = 0;
        for after in 0.. {
            running_process();
            let second = crate::proc::kproc("second", |_| {}, 0);
            crate::proc::with_table(|table| {
                let idx = table.slot_of(second).expect("it lives");
                table.procs[idx].state = crate::proc::State::Running;
            });
            let other = move || {
                let current = &crate::mach::mach().current;
                let first = current.swap(second, Ordering::Relaxed);
                let written = INPUTS.write_keyboard(b"cX\0cY\0");
                assert!(matches!(written, Ok(()) | Err(ERR_INTERRUPTED)));
                current.store(first, Ordering::Relaxed);
            };
            let write = || INPUTS.write_keyboard(b"ca\0cb\0cc\0");
            let (written, cut) = crate::arch::preempt_after(after, other, write);
            assert_eq!(written, Ok(()));
            crate::devcons::tests::type_keys(b"\n");
            let mut buf = [0; 16];
            let len = devcons::read(&mut buf).expect("a line");
            match &buf[..len] {
                b"XYabc\n" | b"abcXY\n" => {}
                b"abc\n" => waits += 1,
                other => panic!("{after}: {other:?}"),
            }
            if !cut {
                break;
            }
        }
        assert!(waits > 3, "the second writer hardly met the first");
        crate::proc::reset_for_test();
    }

    /// A message that comes at any point of a read is what it gets, and a read that is
    /// killed at any point takes nothing.
    #[test]
    fn a_read_misses_nothing_and_can_be_interrupted() {
        let _lock = crate::proc::lock_for_test();
        type Say = fn();
        let motion = || INPUTS.write_mouse(b"m 1 1 1", SCREEN).expect("a message");
        let press = || {
            INPUTS.keyboard.with_leaf(|keyboard| keyboard.write(Key::Down("a")));
            INPUTS.keyboard_readers.readable.wakeup();
        };
        for (path, say, len) in
            [(MOUSE_PATH, motion as Say, MOUSE_LEN), (KBD_PATH, press as Say, 3)]
        {
            for after in 0.. {
                running_process();
                let file = open(path, OREAD).expect("it opens");
                let read = || dev::read(&file, 0, &mut [0; 64]);
                let other = move || {
                    say();
                    assert!(!crate::proc::is_asleep(1), "it sleeps on");
                };
                let (got, cut) = crate::arch::preempt_after(after, other, read);
                assert_eq!(got, Ok(len));
                new_process();
                let kill = || {
                    crate::proc::kill_for_test(1);
                    assert!(!crate::proc::is_asleep(1), "it sleeps on");
                };
                let (got, _) = crate::arch::preempt_after(after, kill, read);
                assert_eq!(got, Err(ERR_INTERRUPTED));
                new_process();
                say();
                crate::proc::kill_for_test(1);
                assert_eq!(read(), Err(ERR_INTERRUPTED));
                new_process();
                assert_eq!(read(), Ok(len), "the killed read took it");
                drop(file);
                if !cut {
                    assert!(after > 3, "the read was hardly cut");
                    break;
                }
            }
        }
        crate::proc::reset_for_test();
    }
}
