//! The input device `#i`: a directory with the files that programs read the mouse and the
//! keyboard from, `mouse` and `kbd`, and those that drivers write what they do to,
//! `mousein` and `kbdin`.  The drivers are programs.
//!
//! The messages, and the queues that they wait in, are those of `lib/input`, which the window
//! system has too, for the files of each window.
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
//! - `A x y` does that too, and leaves the buttons as they are.  It is for a program that is no
//!   driver, like the window system.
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

pub use input::{CHANGES_LEN, KEYS_LEN, MESSAGES_LEN};
use input::{ERR_SMALL, Key, Keyboard, MOUSE_LEN, Mouse};

use crate::chan::{Chan, Node, QTDIR, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADSPEC, ERR_NOENT, ERR_UNSUPPORTED, Owner};
use crate::devcons;
use crate::mcslock::IrqLock;
use crate::qlock::QLock;
use crate::screen;
use crate::sleep::Rendez;
use crate::syscall::{OREAD, OTRUNC, OWRITE};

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
        buf.copy_from_slice(&pointer.message());
        Ok(MOUSE_LEN)
    }

    fn write_mouse(&self, message: &[u8], screen: (i32, i32)) -> crate::Result<()> {
        let motion = input::Motion::parse(message)?;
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

    fn owner(&self, _qid: Qid) -> Owner {
        Owner::Host
    }

    fn perm(&self, qid: Qid) -> crate::Result<u32> {
        Ok(match qid.path {
            ROOT_PATH => 0o555,
            MOUSE_PATH | KBD_PATH => 0o400,
            _ => 0o200,
        })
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
            MOUSE_PATH => self.mouse.with_leaf(Mouse::close),
            KBD_PATH => self.keyboard.with_leaf(Keyboard::close),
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
    use crate::chan::ERR_INUSE;
    use crate::dev::ERR_INTERRUPTED;
    use crate::syscall::{ORCLOSE, ORDWR};
    use core::sync::atomic::Ordering;
    use input::ERR_BADINPUT;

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
        for (name, mode) in [("mouse", 0o400), ("mousein", 0o200), ("kbd", 0o400), ("kbdin", 0o200)]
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
        assert!(!INPUTS.keyboard.with_leaf(|keyboard| keyboard.is_down()));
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
