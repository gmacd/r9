//! The line discipline of the console: what each byte typed at a terminal does to the
//! input its readers get.  This is only the state and its rules.  The kernel's console,
//! `port/src/devcons.rs`, has one and each window has one, and they do what an [`Effect`]
//! says.
//!
//! All input is in one ring, in three parts: what readers have taken, the lines that
//! are ready for them, and after those the pending line, which is still edited.  To
//! complete a line is to move the bound between the last two, so nothing is copied and
//! nothing is allocated.
//!
//! `^D` leaves a mark in the ring, which is no byte of the input.  One that completes a
//! pending line only says where it stops.  One with nothing pending is an end of file,
//! and is read by itself.
//!
//! `^C` drops all input that nobody has read: whole lines, the rest of one that was read in
//! part, and ends of file, as well as the pending line.  It was typed for the program that is
//! interrupted, and is not for whoever reads next.  What is typed after it stays.
//!
//! While anybody holds the console raw, a byte is ready as it comes and none is
//! special.  The rubbing out of a tab, or of a character that is not one column wide,
//! leaves the terminal's cursor in the wrong column, and that of a line which has gone on
//! to the terminal's next row leaves what is on the rows above.  The line itself is
//! right.

/// The bytes and marks of input that wait, the pending line included.
pub const RING_LEN: usize = 4096;

/// The most bytes of a pending line, not counting what completes it.  To rub this many
/// out takes 67 ms at 115200 baud, or twice that when all are control characters, in an
/// interrupt handler.
pub const LINE_LEN: usize = 256;

/// Remove the last character of the pending line.
const BACKSPACE: u8 = 0x08;
const DELETE: u8 = 0x7f;

/// Remove the whole pending line.
const KILL: u8 = 0x15;

/// Complete the pending line as it is, or, with none, end the file.
const EOF: u8 = 0x04;

/// Drop all input, and interrupt.
const INTERRUPT: u8 = 0x03;

/// What a slot of the ring holds.
#[derive(Clone, Copy, PartialEq, Debug)]
enum Slot {
    Byte(u8),
    /// A line stops here, with no newline.
    Stop,
    /// The file ends here.
    End,
}

/// What the terminal is to be sent for a byte typed.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Echo {
    Nothing,
    Byte(u8),
    /// A control character, as `^` and the letter it is typed with.
    Control(u8),
    /// As many columns before the cursor blanked, and the cursor put there.
    RubOut(usize),
}

/// Who types.  The two edit one line, but what one typed just before says nothing about
/// what the other types.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Source {
    Uart,
    Keyboard,
}

/// How many of [`Source`] there are.
pub const SOURCES: usize = 2;

/// What is to be done for a byte typed, but for the reset keys, which are not the
/// discipline's.
#[derive(Clone, Copy, PartialEq, Debug)]
pub struct Effect {
    pub echo: Echo,
    /// The interrupt key was typed.  Its echo ends the line on the terminal too.
    pub is_interrupt: bool,
}

impl Effect {
    const NOTHING: Effect = Effect { echo: Echo::Nothing, is_interrupt: false };

    const fn echo(echo: Echo) -> Effect {
        Effect { echo, ..Effect::NOTHING }
    }
}

/// The input and the mode of a terminal.
pub struct Line {
    ring: [Slot; RING_LEN],
    /// The slots taken, ever.
    taken: usize,
    /// The slots that are ready or taken, ever.
    ready: usize,
    /// The slots filled, ever, less those of the pending line that were removed.
    end: usize,
    /// How many hold the console raw.
    raw: usize,
    /// What each source typed just before.
    before: [Before; SOURCES],
}

/// What the byte before says about the next of the same source.
#[derive(Clone, Copy)]
struct Before {
    /// It was a carriage return that completed a line.
    is_return: bool,
    /// Its character was refused, and any more bytes of it are too.
    is_refused: bool,
}

impl Before {
    const NOTHING: Before = Before { is_return: false, is_refused: false };
}

impl Line {
    /// No input, and not raw.
    pub const fn new() -> Line {
        Line {
            ring: [Slot::Stop; RING_LEN],
            taken: 0,
            ready: 0,
            end: 0,
            raw: 0,
            before: [Before::NOTHING; SOURCES],
        }
    }

    /// Whether a read has something to take.
    pub fn is_ready(&self) -> bool {
        self.taken != self.ready
    }

    /// Whether anybody holds the console raw.
    pub fn is_raw(&self) -> bool {
        self.raw > 0
    }

    /// How many bytes the pending line has.
    pub fn pending(&self) -> usize {
        self.end.wrapping_sub(self.ready)
    }

    /// The bytes of the pending line.
    pub fn pending_bytes(&self) -> impl Iterator<Item = u8> {
        (0..self.pending()).filter_map(|at| {
            match self.ring[self.ready.wrapping_add(at) % RING_LEN] {
                Slot::Byte(b) => Some(b),
                Slot::Stop | Slot::End => None,
            }
        })
    }

    /// Whether a character of `len` bytes has to wait until a read has taken something.
    pub fn is_full(&self, len: usize) -> bool {
        !self.has_room(len + 1)
    }

    /// Whether the ring has room for `count` more.
    fn has_room(&self, count: usize) -> bool {
        self.end.wrapping_sub(self.taken) + count <= RING_LEN
    }

    /// Whether the pending line has room for a character of `len` bytes, and the ring
    /// for that and what completes the line.
    fn takes(&self, len: usize) -> bool {
        self.pending() + len <= LINE_LEN && self.has_room(len + 1)
    }

    fn push(&mut self, slot: Slot) {
        self.ring[self.end % RING_LEN] = slot;
        self.end = self.end.wrapping_add(1);
    }

    /// Do what the byte `b`, just typed at `source`, does.
    ///
    /// A carriage return is a newline, and a newline that comes right after one is part
    /// of it, for a terminal that sends both.  The price is that a `^J` typed as the very
    /// next key after a return does nothing.
    ///
    /// A character there is no room for is dropped, whole when it has more bytes than
    /// one.  One that is taken leaves room for what completes its line, so that always
    /// can be.  One of several bytes that is taken can still lose its end, when the other
    /// source fills the line in between.
    pub fn input(&mut self, source: Source, b: u8) -> Effect {
        let before = core::mem::replace(&mut self.before[source as usize], Before::NOTHING);
        let is_refused = before.is_refused && is_continuation(b);
        if self.raw > 0 {
            return self.complete(Slot::Byte(b), Echo::Nothing);
        }
        match b {
            b'\n' if before.is_return => Effect::NOTHING,
            b'\n' | b'\r' => {
                self.before[source as usize].is_return = b == b'\r';
                self.complete(Slot::Byte(b'\n'), Echo::Byte(b'\n'))
            }
            BACKSPACE | DELETE if self.pending() > 0 => {
                Effect::echo(Echo::RubOut(self.remove_last()))
            }
            KILL if self.pending() > 0 => Effect::echo(Echo::RubOut(self.remove_pending())),
            BACKSPACE | DELETE | KILL => Effect::NOTHING,
            EOF if self.pending() > 0 => self.complete(Slot::Stop, Echo::Nothing),
            EOF => self.complete(Slot::End, Echo::Nothing),
            INTERRUPT => {
                self.drop_input();
                Effect { echo: Echo::Control(b), is_interrupt: true }
            }
            _ if is_refused || !self.takes(char_len(b)) => {
                self.before[source as usize].is_refused = true;
                Effect::NOTHING
            }
            _ => {
                self.push(Slot::Byte(b));
                Effect::echo(if is_control(b) { Echo::Control(b) } else { Echo::Byte(b) })
            }
        }
    }

    /// Put `slot` after the pending line and make both ready.
    fn complete(&mut self, slot: Slot, echo: Echo) -> Effect {
        if !self.has_room(1) {
            return Effect::NOTHING;
        }
        self.push(slot);
        self.ready = self.end;
        Effect::echo(echo)
    }

    /// Remove the last character of the pending line, which has one, and return how
    /// many columns its echo took.  A byte that ends no UTF-8 character is one itself.
    fn remove_last(&mut self) -> usize {
        let count = self.pending().min(char::MAX_LEN_UTF8);
        let mut last = [0; char::MAX_LEN_UTF8];
        for (i, byte) in last.iter_mut().rev().take(count).enumerate() {
            if let Slot::Byte(b) = self.ring[self.end.wrapping_sub(i + 1) % RING_LEN] {
                *byte = b;
            }
        }
        let tail = |len: usize| &last[char::MAX_LEN_UTF8 - len..];
        let len = (1..=count).find(|&len| core::str::from_utf8(tail(len)).is_ok()).unwrap_or(1);
        self.end = self.end.wrapping_sub(len);
        if is_control(tail(len)[0]) { 2 } else { 1 }
    }

    /// Remove the pending line, and return how many columns its echo took.
    pub fn remove_pending(&mut self) -> usize {
        let mut columns = 0;
        while self.pending() > 0 {
            columns += self.remove_last();
        }
        columns
    }

    fn drop_input(&mut self) {
        (self.ready, self.end) = (self.taken, self.taken);
    }

    /// Drop all input as the interrupt key does, for a key of the terminal's own that sends a
    /// note, and return the echo, which takes the pending line away.  What was typed before says
    /// nothing about what is typed after.
    pub fn hang_up(&mut self) -> Echo {
        self.before = [Before::NOTHING; SOURCES];
        let columns = self.remove_pending();
        self.drop_input();
        Echo::RubOut(columns)
    }

    /// Take what one read gets into `buf`, which must have room, and return how much
    /// that is, 0 at an end of file; or `None` when nothing is ready.
    ///
    /// That is no more than a line.  The rest of one longer than `buf` is for the next
    /// read.  The stop of a line goes with its last byte, so that the next read does not
    /// take it for an end of file.
    pub fn take(&mut self, buf: &mut [u8]) -> Option<usize> {
        if !self.is_ready() {
            return None;
        }
        let mut len = 0;
        while self.is_ready() {
            match self.ring[self.taken % RING_LEN] {
                Slot::Byte(_) if len == buf.len() => break,
                Slot::End if len > 0 => break,
                slot => {
                    self.taken = self.taken.wrapping_add(1);
                    let Slot::Byte(b) = slot else { break };
                    buf[len] = b;
                    len += 1;
                    if b == b'\n' {
                        break;
                    }
                }
            }
        }
        Some(len)
    }

    /// Hold the console raw once more.  The pending line becomes ready as it is, and
    /// this returns whether there was one.  What was typed before it says nothing about
    /// what is typed after.
    pub fn hold_raw(&mut self) -> bool {
        self.before = [Before::NOTHING; SOURCES];
        self.raw += 1;
        let had_pending = self.pending() > 0;
        self.ready = self.end;
        had_pending
    }

    /// End one hold of [`hold_raw`](Line::hold_raw).
    pub fn end_raw(&mut self) {
        self.raw -= 1;
    }
}

impl Default for Line {
    fn default() -> Self {
        Self::new()
    }
}

/// Whether `b` is echoed as `^` and a letter.  A tab is echoed as it is.
fn is_control(b: u8) -> bool {
    b < b' ' && b != b'\t'
}

/// Whether `b` is a byte of a UTF-8 character after its first.
pub fn is_continuation(b: u8) -> bool {
    b & 0xc0 == 0x80
}

/// How many bytes the UTF-8 character that starts with `b` has, or 1 when none does.
fn char_len(b: u8) -> usize {
    match b {
        0xc2..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf4 => 4,
        _ => 1,
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::string::String;
    use std::vec::Vec;

    /// Type `bytes`, and return what the terminal shows for them, where `<` stands for
    /// each column rubbed out, `!` for the interrupt and `;` for something ready.
    fn typed(line: &mut Line, bytes: &[u8]) -> String {
        let mut shown = Vec::new();
        for &b in bytes {
            let ready = line.ready;
            let effect = line.input(Source::Uart, b);
            match effect.echo {
                Echo::Nothing => {}
                Echo::Byte(b) => shown.push(b),
                Echo::Control(b) => shown.extend([b'^', b + b'@']),
                Echo::RubOut(columns) => shown.extend(core::iter::repeat_n(b'<', columns)),
            }
            shown.extend(effect.is_interrupt.then_some(b'!'));
            let is_more = line.ready != ready && !effect.is_interrupt;
            shown.extend(is_more.then_some(b';'));
        }
        String::from_utf8_lossy(&shown).into_owned()
    }

    /// What a read with room for `len` bytes gets.
    fn read(line: &mut Line, len: usize) -> Option<Vec<u8>> {
        let mut buf = std::vec![0; len];
        line.take(&mut buf).map(|len| buf[..len].to_vec())
    }

    /// Every read there is until none is ready.
    fn reads(line: &mut Line) -> Vec<String> {
        let text = |bytes: Vec<u8>| String::from_utf8_lossy(&bytes).into_owned();
        core::iter::from_fn(|| read(line, 2 * RING_LEN).map(text)).collect()
    }

    /// The keys typed at a new terminal, what it shows, and what the reads get.
    #[test]
    fn a_line_is_edited_until_it_is_complete() {
        for (keys, shown, got) in [
            (&b"ping\n"[..], "ping\n;", &["ping\n"][..]),
            (b"ping", "ping", &[]),
            (b"\n", "\n;", &["\n"]),
            (b"a\rb\r", "a\n;b\n;", &["a\n", "b\n"]),
            (b"a\r\nb\r\n", "a\n;b\n;", &["a\n", "b\n"]),
            (b"\r\n\r\n\n", "\n;\n;\n;", &["\n", "\n", "\n"]),
            (b"\r\x08\n", "\n;\n;", &["\n", "\n"]),
            (b"pg\x08ing\n", "pg<ing\n;", &["ping\n"]),
            (b"pg\x7fing\n", "pg<ing\n;", &["ping\n"]),
            (b"\x08\x7f\x15a\x08\x08\x7f\x15b\n", "a<b\n;", &["b\n"]),
            (b"a\n\x08\x15b\n", "a\n;b\n;", &["a\n", "b\n"]),
            (b"wrong\x15ping\n", "wrong<<<<<ping\n;", &["ping\n"]),
            ("é€𐍈\x08\x08\x08\x08a\n".as_bytes(), "é€𐍈<<<a\n;", &["a\n"]),
            ("aé\x15b\n".as_bytes(), "aé<<b\n;", &["b\n"]),
            (b"\x01\t\x1b\x08\x15\n", "^A\t^[<<<<<\n;", &["\n"]),
            (b"abc\x03d\n", "abc^C!d\n;", &["d\n"]),
            (b"\x03\x03", "^C!^C!", &[]),
            (b"a\nb\x03", "a\n;b^C!", &[]),
            (b"a\nb\n\x03c\nd", "a\n;b\n;^C!c\n;d", &["c\n"]),
        ] {
            let mut line = Line::new();
            assert_eq!(typed(&mut line, keys), shown, "{keys:?}");
            assert_eq!(reads(&mut line), got, "{keys:?}");
        }
    }

    /// A byte that is no part of a character is removed alone, and does not take what
    /// is before it.
    #[test]
    fn a_stray_byte_is_a_character() {
        for stray in [&b"\xa9"[..], b"\xc3", b"\xff", b"\xe2\x82", b"\xa9\xa9\xa9\xa9\xa9"] {
            let mut line = Line::new();
            typed(&mut line, b"a");
            typed(&mut line, stray);
            for _ in stray {
                assert_eq!(line.input(Source::Uart, DELETE).echo, Echo::RubOut(1));
            }
            assert_eq!(typed(&mut line, b"\x7f\x7f"), "<");
        }
    }

    /// `^D` gives a line without a newline, or an end of file, which is read once and
    /// apart from what is before and after it.
    #[test]
    fn an_end_of_file_is_read_once() {
        for (keys, got) in [
            (&b"\x04"[..], &[""][..]),
            (b"\x04\x04", &["", ""]),
            (b"ab\x04", &["ab"]),
            (b"ab\x04\x04", &["ab", ""]),
            (b"ab\n\x04c\n", &["ab\n", "", "c\n"]),
            (b"ab\x04c\n", &["ab", "c\n"]),
            (b"a\x08\x04", &[""]),
            (b"a\x03\x04", &[""]),
            (b"\x04ab\x04\x04\x03", &[]),
            (b"\x04\x03c\n", &["c\n"]),
        ] {
            let mut line = Line::new();
            typed(&mut line, keys);
            assert_eq!(reads(&mut line), got, "{keys:?}");
        }
    }

    /// Reads of any size put together are the line, and none of them is empty.
    #[test]
    fn a_long_line_is_read_in_pieces() {
        for keys in [&b"abcd\n"[..], b"abcd\x04", b"abc\x04"] {
            for len in 1..7 {
                let mut line = Line::new();
                typed(&mut line, keys);
                typed(&mut line, b"\x04");
                let whole = keys.strip_suffix(b"\x04").unwrap_or(keys);
                for piece in whole.chunks(len) {
                    assert_eq!(read(&mut line, len).as_deref(), Some(piece));
                }
                assert_eq!(read(&mut line, len).as_deref(), Some(&b""[..]));
                assert_eq!(read(&mut line, len), None);
            }
        }
    }

    /// What is typed between two reads of one line goes after it.
    #[test]
    fn input_between_two_reads_goes_after() {
        let mut line = Line::new();
        typed(&mut line, b"abc\nd");
        assert_eq!(read(&mut line, 2).as_deref(), Some(&b"ab"[..]));
        typed(&mut line, b"\x08e\n");
        assert_eq!(reads(&mut line), ["c\n", "e\n"]);
    }

    /// Both keys that send a note drop all that no read has taken, be it a whole line, the rest
    /// of one, an end of file or what came raw, and leave all of the ring free.  What is typed
    /// after them is read as ever.
    #[test]
    fn a_note_drops_what_nobody_has_read() {
        let interrupt = |line: &mut Line| {
            assert!(line.input(Source::Keyboard, INTERRUPT).is_interrupt);
        };
        let hang_up = |line: &mut Line| assert_eq!(line.hang_up(), Echo::RubOut(2));
        for drop in [&interrupt as &dyn Fn(&mut Line), &hang_up] {
            let mut line = Line::new();
            for _ in 0..3 {
                line.hold_raw();
                typed(&mut line, b"\x03raw");
                line.end_raw();
                typed(&mut line, b"abcd\n\x04ef\n");
                assert_eq!(read(&mut line, 6).as_deref(), Some(&b"\x03rawab"[..]));
                typed(&mut line, "gé".as_bytes());
                drop(&mut line);
                assert!(!line.is_ready());
                assert_eq!(read(&mut line, 9), None);
                assert_eq!(typed(&mut line, b"\x08\x15"), "", "there is a pending line");
                typed(&mut line, &b"x\n".repeat(RING_LEN / 2));
                assert_eq!(reads(&mut line).concat(), "x\n".repeat(RING_LEN / 2));
            }
        }
    }

    /// While the console is raw the interrupt key is a byte that drops nothing.
    #[test]
    fn a_raw_interrupt_drops_nothing() {
        let mut line = Line::new();
        typed(&mut line, b"a\nb");
        line.hold_raw();
        typed(&mut line, b"\x03c");
        assert_eq!(reads(&mut line), ["a\n", "b\x03c"]);
    }

    /// The delete key of a terminal is no part of a return that comes before a newline.
    #[test]
    fn a_newline_after_hanging_up_is_one() {
        let mut line = Line::new();
        typed(&mut line, b"a\r");
        line.hang_up();
        assert_eq!(typed(&mut line, b"\n"), "\n;");
        assert_eq!(reads(&mut line), ["\n"]);
    }

    /// A pending line that is full shows and keeps no more, can be edited, and can be
    /// completed.
    #[test]
    fn a_full_line_takes_no_more() {
        let mut line = Line::new();
        assert_eq!(typed(&mut line, &[b'a'; LINE_LEN]).len(), LINE_LEN);
        assert_eq!(typed(&mut line, b"bc"), "");
        assert_eq!(typed(&mut line, b"\x08de"), "<d");
        assert_eq!(typed(&mut line, b"\n"), "\n;");
        let whole = "a".repeat(LINE_LEN - 1) + "d\n";
        assert_eq!(reads(&mut line), [whole]);
    }

    /// A ring that is full of lines nobody reads takes nothing more, and keeps what it
    /// has.  Where it fills in the middle of a line, that can still be completed.
    #[test]
    fn a_full_ring_takes_no_more() {
        for spare in 0..5 {
            let mut line = Line::new();
            let mut want = Vec::new();
            while RING_LEN - want.len() > spare {
                let len = (RING_LEN - want.len() - spare).min(100);
                want.extend(core::iter::repeat_n(b'a', len - 1));
                want.push(b'\n');
                typed(&mut line, &want[want.len() - len..]);
            }
            let fits = spare.saturating_sub(1).min(3);
            assert_eq!(typed(&mut line, b"xyz"), "xyz"[..fits]);
            assert_eq!(typed(&mut line, b"\n"), if spare > 0 { "\n;" } else { "" });
            for keys in [&b"\n"[..], b"\x04", b"q"] {
                let is_room = spare > fits + 1 && spare > 0;
                assert_eq!(typed(&mut line, keys).is_empty(), !is_room || keys == b"q");
                if is_room {
                    break;
                }
            }
            let got: Vec<u8> = reads(&mut line).concat().into_bytes();
            assert!(got.starts_with(&want));
            assert_eq!(typed(&mut line, b"new\n"), "new\n;");
            assert_eq!(reads(&mut line), ["new\n"]);
        }
    }

    /// A character the line or the ring has no room for all of is dropped whole, and one
    /// that just fits is taken.
    #[test]
    fn a_character_is_not_cut() {
        for text in ["é", "€", "𐍈"] {
            for spare in 0..6 {
                let mut line = Line::new();
                typed(&mut line, &std::vec![b'a'; LINE_LEN - spare]);
                let shown = if spare >= text.len() { text } else { "" };
                assert_eq!(typed(&mut line, text.as_bytes()), shown, "{spare}");
                let is_room = spare > shown.len();
                assert_eq!(typed(&mut line, b"b"), if is_room { "b" } else { "" });
                typed(&mut line, b"\n");
                let end = if is_room { "b\n" } else { "\n" };
                assert_eq!(reads(&mut line), ["a".repeat(LINE_LEN - spare) + shown + end]);

                let mut line = Line::new();
                for _ in 0..(RING_LEN - spare) / 128 {
                    typed(&mut line, &[&[b'a'; 127][..], b"\n"].concat());
                }
                let rest = (RING_LEN - spare) % 128;
                typed(&mut line, &std::vec![b'a'; rest]);
                typed(&mut line, b"\x04");
                let left = if rest == 0 { spare } else { spare.saturating_sub(1) };
                let shown = if left > text.len() { text } else { "" };
                assert_eq!(typed(&mut line, text.as_bytes()), shown, "{spare} of the ring");
            }
        }
    }

    /// Whatever characters and edits are typed, as many columns are rubbed out as were
    /// shown, and the line that is read is what is left on the terminal.
    #[test]
    fn what_is_rubbed_out_is_what_was_shown() {
        let keys = ["a", "é", "€", "𐍈", "\x01", "\t", "\x08", "\x7f", "\x15"];
        let mut random = 1u32;
        let mut next = |below: usize| {
            random ^= random << 13;
            random ^= random >> 17;
            random ^= random << 5;
            random as usize % below
        };
        for round in 0..if cfg!(miri) { 10 } else { 200 } {
            let mut line = Line::new();
            let mut screen: Vec<u8> = Vec::new();
            let mut most = 0;
            for _ in 0..next(600) {
                let key = keys[if next(8) == 0 && round % 2 == 0 { next(9) } else { next(6) }];
                for &b in key.as_bytes() {
                    match line.input(Source::Uart, b).echo {
                        Echo::Nothing => {}
                        Echo::Byte(b) => screen.push(b),
                        Echo::Control(b) => screen.extend([b'^', b + b'@']),
                        Echo::RubOut(columns) => {
                            let mut text = String::from_utf8(screen).expect("whole characters");
                            for _ in 0..columns {
                                text.pop().expect("a column that was shown");
                            }
                            screen = text.into_bytes();
                        }
                    }
                }
                most = most.max(line.pending());
            }
            assert!(round % 2 == 0 || most <= LINE_LEN);
            typed(&mut line, b"\n");
            let got = reads(&mut line).concat().replace('\x01', "^A");
            assert_eq!(got.into_bytes(), [&screen[..], b"\n"].concat());
        }
    }

    /// The ring goes on past its end, for edits too.
    #[test]
    fn the_ring_wraps_around() {
        let mut line = Line::new();
        for i in 0..2 * RING_LEN / 7 {
            let want = std::format!("é{:03}\n", i % 1000);
            typed(&mut line, "xé\x15é€\x08".as_bytes());
            typed(&mut line, &want.as_bytes()[2..]);
            assert_eq!(reads(&mut line), [want]);
        }
    }

    /// While anybody holds the console raw, each byte is ready as it is typed, with no
    /// echo.  The line that was pending is ready as it was, and the next one is edited.
    #[test]
    fn raw_bytes_are_ready_as_typed() {
        let keys = b"\x03\x04\x08\x15\x7f\r\n\r\x00a";
        let mut line = Line::new();
        typed(&mut line, b"one\npen");
        assert!(line.hold_raw());
        assert_eq!(reads(&mut line), ["one\n", "pen"]);
        assert_eq!(typed(&mut line, keys), ";".repeat(keys.len()));
        assert!(!line.hold_raw());
        line.end_raw();
        assert_eq!(typed(&mut line, b"\x04"), ";");
        line.end_raw();
        assert_eq!(typed(&mut line, b"\x08\x15b\x04"), "b;");
        let got = reads(&mut line).concat().into_bytes();
        assert_eq!(got, [&keys[..], b"\x04b"].concat());
        assert_eq!(typed(&mut line, b"\x04"), ";");
        assert_eq!(reads(&mut line), [""]);
    }

    /// An end of file typed after raw input is not lost behind it, and a carriage
    /// return typed raw does not take the newline typed after it.
    #[test]
    fn the_end_of_raw_mode_starts_a_line() {
        let mut line = Line::new();
        line.hold_raw();
        typed(&mut line, b"ab\r");
        line.end_raw();
        typed(&mut line, b"\n\x04");
        assert_eq!(reads(&mut line), ["ab\r\n", ""]);

        for raw in ["", "x"] {
            typed(&mut line, b"a\r");
            line.hold_raw();
            typed(&mut line, raw.as_bytes());
            line.end_raw();
            typed(&mut line, b"\n");
            assert_eq!(reads(&mut line), ["a\n".into(), std::format!("{raw}\n")]);
        }

        line.hold_raw();
        typed(&mut line, b"ab");
        line.end_raw();
        typed(&mut line, b"\x04");
        assert_eq!(reads(&mut line), ["ab", ""]);
    }
}
