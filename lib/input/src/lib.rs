//! The messages of a mouse and a keyboard, and the queues that they wait in until a program
//! reads them.  The kernel's input device has one of each queue, and the window system one of
//! each for every window, so that their files do the same.  `port/src/devinput.rs` says what
//! the messages are and what a reader is told.
//!
//! A queue only has a state, and whoever holds it lets readers wait and wakes them.
//! [`line`] is what a console does with what is typed, in the kernel and in a window.

#![no_std]
#![forbid(unsafe_code)]

pub mod line;

/// The result of an operation that fails with the error string that a program gets.
pub type Result<T> = core::result::Result<T, &'static str>;

/// The error string for a file that one program at a time can have.
pub const ERR_INUSE: &str = "file is in use";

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

/// The length of a number in a message of the mouse, with the blank after it.
const COLUMN_LEN: usize = 12;

/// The length of a message of the mouse.
pub const MOUSE_LEN: usize = 1 + 4 * COLUMN_LEN;

/// The bits of the buttons that are one click of the wheel each.
const WHEEL_UP: u32 = 8;
const WHEEL_DOWN: u32 = 16;
const WHEEL: u32 = WHEEL_UP | WHEEL_DOWN;

/// Every bit the buttons can have.
const BUTTONS: u32 = 1 | 2 | 4 | WHEEL;

/// Where the mouse is and what is pressed there.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Pointer {
    pub x: i32,
    pub y: i32,
    pub buttons: u32,
    /// The time, in milliseconds.
    pub ms: u32,
}

impl Pointer {
    /// What a read of `mouse` gives.
    pub fn message(&self) -> [u8; MOUSE_LEN] {
        let mut message = [b' '; MOUSE_LEN];
        message[0] = b'm';
        let numbers = [self.x.into(), self.y.into(), self.buttons.into(), self.ms.into()];
        for (column, number) in message[1..].as_chunks_mut::<COLUMN_LEN>().0.iter_mut().zip(numbers)
        {
            put_number(column, number);
        }
        message
    }

    /// What [`message`](Pointer::message) said, also in a message that [`says_resized`].
    pub fn parse(message: &[u8]) -> Result<Pointer> {
        let message = core::str::from_utf8(message).map_err(|_| ERR_BADINPUT)?;
        let numbers = message.strip_prefix(['m', 'r']).ok_or(ERR_BADINPUT)?;
        let mut words = numbers.split_ascii_whitespace();
        let mut next = || words.next().ok_or(ERR_BADINPUT);
        let (x, y, buttons, ms) = (next()?, next()?, next()?, next()?);
        let place = |word: &str| word.parse::<i32>().map_err(|_| ERR_BADINPUT);
        let count = |word: &str| word.parse::<u32>().map_err(|_| ERR_BADINPUT);
        let pointer =
            Pointer { x: place(x)?, y: place(y)?, buttons: count(buttons)?, ms: count(ms)? };
        let is_right = pointer.buttons & !BUTTONS == 0 && words.next().is_none();
        if is_right { Ok(pointer) } else { Err(ERR_BADINPUT) }
    }

    /// The buttons that are down, which a turn of the wheel is not.
    pub fn held(&self) -> u32 {
        self.buttons & !WHEEL
    }

    /// The way that the wheel was turned: -1 for up, 1 for down, and 0 for not at all.
    pub fn turn(&self) -> i32 {
        match self.buttons & WHEEL {
            WHEEL_UP => -1,
            WHEEL_DOWN => 1,
            _ => 0,
        }
    }
}

/// The letter that a message of `mouse` begins with, in place of `m`, when it is the first one after
/// the window has got another size.
const RESIZED: u8 = b'r';

/// Whether `message`, which a read of `mouse` gave, says that the window has another size than
/// before.  The rest of it is as in any other.
pub fn says_resized(message: &[u8]) -> bool {
    message.first() == Some(&RESIZED)
}

/// Put `number` in `column` in decimal, with a blank after it.
fn put_number(column: &mut [u8; COLUMN_LEN], number: i64) {
    let mut left = number.unsigned_abs();
    let mut at = COLUMN_LEN - 1;
    while at > 0 && (left > 0 || at == COLUMN_LEN - 1) {
        at -= 1;
        column[at] = b'0' + (left % 10) as u8;
        left /= 10;
    }
    if number < 0 && at > 0 {
        column[at - 1] = b'-';
    }
}

/// What a driver says a mouse did.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Motion {
    is_absolute: bool,
    x: i32,
    y: i32,
    /// Those that are down, or none when nothing is said about them.
    buttons: Option<u32>,
}

impl Motion {
    /// The message that is the whole of a write to `mousein`.
    pub fn parse(message: &[u8]) -> Result<Motion> {
        let message = message.strip_suffix(b"\n").unwrap_or(message);
        let message = core::str::from_utf8(message).map_err(|_| ERR_BADINPUT)?;
        let mut words = message.split(' ').filter(|word| !word.is_empty());
        let is_absolute = match words.next() {
            Some("m") => false,
            Some("A") => true,
            _ => return Err(ERR_BADINPUT),
        };
        let mut number = || words.next()?.parse::<i32>().ok();
        let (Some(x), Some(y)) = (number(), number()) else { return Err(ERR_BADINPUT) };
        let buttons = words.next().map(|word| {
            let buttons = word.parse::<u32>().ok().filter(|buttons| buttons & !BUTTONS == 0);
            buttons.ok_or(ERR_BADINPUT)
        });
        if words.next().is_some() || (buttons.is_none() && !is_absolute) {
            return Err(ERR_BADINPUT);
        }
        Ok(Motion { is_absolute, x, y, buttons: buttons.transpose()? })
    }
}

/// What the mouse did that nobody has read.
pub struct Mouse {
    /// How it is now, without the wheel.
    now: Pointer,
    /// The changes of the buttons, the oldest first.
    changes: [Pointer; CHANGES_LEN],
    first: usize,
    len: usize,
    /// It is not now as the last message says, waiting or read.
    is_changed: bool,
    /// The window has another size, and no message has said so.
    is_resized: bool,
    /// Somebody has `mouse` open.
    is_open: bool,
}

impl Mouse {
    pub const fn new() -> Mouse {
        const START: Pointer = Pointer { x: 0, y: 0, buttons: 0, ms: 0 };
        Mouse {
            now: START,
            changes: [START; CHANGES_LEN],
            first: 0,
            len: 0,
            is_changed: false,
            is_resized: false,
            is_open: false,
        }
    }

    /// Do what `motion` says at the time `ms`, on a screen of the size `screen`.
    pub fn write(&mut self, motion: Motion, screen: (i32, i32), ms: u32) {
        let place = |now: i32, given: i32, size: i32| {
            let to = if motion.is_absolute { given } else { now.saturating_add(given) };
            to.clamp(0, size - 1)
        };
        let Pointer { x, y, buttons, .. } = self.now;
        let (x, y) = (place(x, motion.x, screen.0), place(y, motion.y, screen.1));
        self.put(Pointer { x, y, buttons: motion.buttons.unwrap_or(buttons), ms });
    }

    /// Be where `to` says, with those buttons and turns of the wheel.
    pub fn put(&mut self, to: Pointer) {
        let before = self.now;
        self.now = Pointer { buttons: to.held(), ..to };
        if !self.is_open {
            return;
        }
        let is_turned = to.buttons != self.now.buttons;
        if self.now.buttons == before.buttons && !is_turned {
            self.is_changed |= (to.x, to.y) != (before.x, before.y);
        } else if self.len == CHANGES_LEN {
            self.is_changed = true;
        } else {
            self.changes[(self.first + self.len) % CHANGES_LEN] = to;
            self.len += 1;
            self.is_changed = is_turned;
        }
    }

    /// Let go of all buttons at the time `ms`.
    pub fn release(&mut self, ms: u32) {
        if self.now.buttons != 0 {
            self.put(Pointer { buttons: 0, ms, ..self.now });
        }
    }

    /// Have the next message say that the window has another size.
    pub fn resize(&mut self) {
        self.is_resized = self.is_open;
    }

    pub fn is_ready(&self) -> bool {
        self.len > 0 || self.is_changed || self.is_resized
    }

    /// Take the next message as a read gives it, which may be one that [`says_resized`].
    pub fn take_message(&mut self) -> Option<[u8; MOUSE_LEN]> {
        let is_resized = core::mem::take(&mut self.is_resized);
        let pointer = self.take().or(is_resized.then_some(self.now))?;
        let mut message = pointer.message();
        if is_resized {
            message[0] = RESIZED;
        }
        Some(message)
    }

    /// Take where the mouse was next, and what was pressed there.
    pub fn take(&mut self) -> Option<Pointer> {
        if self.len > 0 {
            let change = self.changes[self.first];
            self.first = (self.first + 1) % CHANGES_LEN;
            self.len -= 1;
            return Some(change);
        }
        core::mem::take(&mut self.is_changed).then_some(self.now)
    }

    /// Have a program read from now on, whose first message is of the buttons that are down.
    pub fn open(&mut self) -> Result<()> {
        if self.is_open {
            return Err(ERR_INUSE);
        }
        (self.is_open, self.len, self.is_changed) = (true, 0, self.now.buttons != 0);
        self.is_resized = false;
        Ok(())
    }

    /// Have no program read any more.
    pub fn close(&mut self) {
        (self.is_open, self.is_resized) = (false, false);
    }

    /// Whether a program reads.
    pub fn is_open(&self) -> bool {
        self.is_open
    }
}

impl Default for Mouse {
    fn default() -> Mouse {
        Mouse::new()
    }
}

/// A message of the keyboard, without its zero byte.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Key<'a> {
    /// A key went down, and these are.
    Down(&'a str),
    /// A key went up, and these are down.
    Up(&'a str),
    Typed(char),
}

impl Key<'_> {
    /// The first message in `bytes`, and what is after it.
    pub fn parse(bytes: &[u8]) -> Result<(Key<'_>, &[u8])> {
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
pub struct Keyboard {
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
    pub const fn new() -> Keyboard {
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

    /// Have a program read from now on, whose first message is of the keys that are down.
    pub fn open(&mut self) -> Result<()> {
        if self.is_open {
            return Err(ERR_INUSE);
        }
        (self.is_open, self.len, self.is_stale) = (true, 0, self.down_len > 0);
        Ok(())
    }

    /// Have no program read any more.
    pub fn close(&mut self) {
        self.is_open = false;
    }

    /// Whether any key is down.
    pub fn is_down(&self) -> bool {
        self.down_len > 0
    }

    /// Do what `key` says, and return a character that no program reads here, which is
    /// the console's.
    pub fn write(&mut self, key: Key) -> Option<char> {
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
    pub fn release(&mut self) {
        if self.is_down() {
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

    pub fn is_ready(&self) -> bool {
        self.len > 0 || self.is_stale
    }

    /// The bytes that wait, from the first.
    fn bytes(&self) -> impl Iterator<Item = u8> {
        (0..self.len).map(|i| self.ring[(self.first + i) % MESSAGES_LEN])
    }

    /// Take the messages that `buf` has room for, and return how long they are; or `None`
    /// when there is none.
    pub fn take(&mut self, buf: &mut [u8]) -> Result<Option<usize>> {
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

impl Default for Keyboard {
    fn default() -> Keyboard {
        Keyboard::new()
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::string::{String, ToString};

    const SCREEN: (i32, i32) = (1024, 768);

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
    fn taken(keyboard: &mut Keyboard, room: usize) -> Result<Option<String>> {
        let mut buf = std::vec![0; room];
        let len = keyboard.take(&mut buf)?;
        Ok(len.map(|len| String::from_utf8(buf[..len].to_vec()).unwrap().replace('\0', "|")))
    }

    #[test]
    fn a_mouse_message_is_49_bytes_in_fixed_columns() {
        let message = Pointer { x: 1023, y: 7, buttons: 5, ms: 123_456 }.message();
        let want = "m       1023           7           5      123456 ";
        assert_eq!(message, want.as_bytes());
        assert_eq!(want.len(), 49);
        let most = Pointer { x: i32::MAX, y: i32::MAX, buttons: 31, ms: u32::MAX }.message();
        assert_eq!(&most, b"m 2147483647  2147483647          31  4294967295 ");
        let least = Pointer { x: i32::MIN, y: -1, buttons: 0, ms: 0 }.message();
        assert_eq!(&least, b"m-2147483648          -1           0           0 ");
    }

    #[test]
    fn a_mouse_message_says_the_same_when_it_is_read() {
        let least = Pointer { x: i32::MIN, y: -1, buttons: 0, ms: 0 };
        let most = Pointer { x: i32::MAX, y: 7, buttons: 31, ms: u32::MAX };
        for pointer in [least, most] {
            assert_eq!(Pointer::parse(&pointer.message()), Ok(pointer));
        }
        for bad in [
            &b""[..],
            b"m",
            b"m 1 2 3",
            b"m 1 2 3 4 5",
            b"M 1 2 3 4",
            b"m 1 2 32 4",
            b"m 1 2 -1 4",
            b"m 2147483648 2 0 4",
            b"m 1 2 0 4294967296",
            b"m \xff 2 0 4",
        ] {
            assert_eq!(Pointer::parse(bad), Err(ERR_BADINPUT), "{bad:?}");
        }
    }

    #[test]
    fn the_first_message_after_a_new_size_says_so() {
        let mut mouse = Mouse::new();
        mouse.resize();
        assert!(!mouse.is_ready(), "nobody is there to be told");
        mouse.open().expect("nobody has it");
        assert_eq!(mouse.take_message(), None, "the size is known to who opens the file later");
        let at = |x, buttons| Pointer { x, y: 2, buttons, ms: 7 };
        mouse.put(at(1, 1));
        mouse.put(at(1, 0));
        mouse.resize();
        for (letter, pointer) in [(b'r', at(1, 1)), (b'm', at(1, 0))] {
            let message = mouse.take_message().expect("a button changed");
            assert_eq!((message[0], Pointer::parse(&message)), (letter, Ok(pointer)));
            assert_eq!(says_resized(&message), letter == b'r');
        }
        assert!(!mouse.is_ready());
        mouse.resize();
        mouse.resize();
        assert!(mouse.is_ready(), "a mouse that is still tells nobody");
        let message = mouse.take_message().expect("the size changed");
        assert_eq!((message[0], Pointer::parse(&message)), (b'r', Ok(at(1, 0))));
        assert_eq!(mouse.take_message(), None);
        mouse.resize();
        mouse.close();
        assert!(!mouse.is_ready());
    }

    #[test]
    fn a_motion_is_a_letter_and_numbers() {
        let motion = |is_absolute, x, y, buttons| Ok(Motion { is_absolute, x, y, buttons });
        for (message, want) in [
            ("m 1 -2 4", motion(false, 1, -2, Some(4))),
            ("A 30 40 0\n", motion(true, 30, 40, Some(0))),
            ("A 30 40", motion(true, 30, 40, None)),
            ("m          -5           6          31 ", motion(false, -5, 6, Some(31))),
            ("m 2147483647 -2147483648 0", motion(false, i32::MAX, i32::MIN, Some(0))),
        ] {
            assert_eq!(Motion::parse(message.as_bytes()), want, "{message}");
        }
        for bad in [
            &b""[..],
            b"\n",
            b"m",
            b"m 1 2",
            b"m 1 2 3 4",
            b"A 1",
            b"A 1 2 x",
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
    fn a_place_alone_leaves_the_buttons() {
        let mut mouse = opened_mouse();
        ["m 10 20 1", "A 30 40", "m 1 1 1", "A 5 5", "m 0 0 0"].iter().for_each(|m| mouse.say(m));
        assert_eq!([mouse.next(), mouse.next()], [Some((10, 20, 1)), Some((5, 5, 0))]);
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
        mouse.close();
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
        keyboard.close();
        assert_eq!(keyboard.write(Key::Typed('b')), Some('b'));
        keyboard.write(Key::Up(""));
        keyboard.open().expect("it is closed");
        assert_eq!(taken(&mut keyboard, 9), Ok(None));
        keyboard.write(Key::Down("c"));
        keyboard.release();
        keyboard.release();
        assert_eq!(taken(&mut keyboard, 9), Ok(Some("kc|K|".into())));
    }
}
