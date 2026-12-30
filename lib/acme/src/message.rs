//! What the processes that wait for input write to the pipe of the one that has the editor.
//!
//! A message begins with a letter that says what it is, and how long: one of the mouse has the
//! length that `mouse` gives, `o` and `r` are all of theirs, and all others end with a zero byte.
//!
//! | Letter | What |
//! |---|---|
//! | `m` | what a read of `mouse` gave |
//! | `k`, `K`, `c` | one message of those that a read of `kbd` gave |
//! | `r` | the window has another size, and the places of the mouse after this are in that |
//! | `t` | the reader of the mouse waits for a byte, which says that all before this was taken |
//! | `o` | a report of a command waits in the pipe for those |
//! | `f` | the command with this number could not be started, and why |
//! | `e` | there is no more input, and why |
//!
//! # The order of the mouse and the keys
//!
//! They come in the order in which their readers wrote them.  Moves of the mouse could fill the
//! pipe while nobody takes them, so [`Relay`] holds one back until the one before was taken or the
//! mouse rests, and forgets it when another comes.  A change of the buttons never waits, and has
//! its own place, so keys that are typed after a click come after it.

use input::{Key, MOUSE_LEN, Pointer};

/// A message.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Message<'a> {
    Mouse(Pointer),
    Key(Key<'a>),
    Resized,
    Turn,
    Reported,
    Failed(u32, &'a str),
    End(&'a str),
}

/// The times that a move is asked for in vain until the mouse is taken to rest.
const RESTS: u32 = 5;

/// What the reader of the mouse passes on, and when.
#[derive(Default)]
pub struct Relay {
    buttons: u32,
    /// The last move, if it was not passed on.
    held: Option<Pointer>,
    /// The moves that were passed on and are not known to be taken.
    waiting: usize,
    rests: u32,
}

impl Relay {
    /// Take what the mouse did, and return it if it is a change of the buttons, which is to be
    /// passed on at once.  A move is held for [`next_move`](Relay::next_move).
    pub fn change(&mut self, pointer: Pointer) -> Option<Pointer> {
        self.rests = 0;
        let is_change = core::mem::replace(&mut self.buttons, pointer.held()) != pointer.buttons;
        self.held = (!is_change).then_some(pointer);
        is_change.then_some(pointer)
    }

    /// Take it that `count` more moves were taken.
    pub fn taken(&mut self, count: usize) {
        self.waiting = self.waiting.saturating_sub(count);
    }

    /// Whether to ask for a move again soon.
    pub fn is_holding(&self) -> bool {
        self.held.is_some()
    }

    /// The move to pass on now, with a [`Message::Turn`] after it.
    pub fn next_move(&mut self) -> Option<Pointer> {
        if self.waiting > 0 && self.rests < RESTS {
            self.rests += 1;
            return None;
        }
        let next = self.held.take()?;
        self.waiting += 1;
        Some(next)
    }
}

/// The length of the first message in `bytes`, whatever is in it, or `None` when it isn't all
/// there yet.
pub fn message_len(bytes: &[u8]) -> Option<usize> {
    let len = match bytes.first()? {
        b'm' => MOUSE_LEN,
        b'o' | b'r' => 1,
        _ => bytes.iter().position(|&b| b == 0)? + 1,
    };
    (len <= bytes.len()).then_some(len)
}

/// What is between the letter of a message and the zero byte.
fn text(message: &[u8]) -> &str {
    core::str::from_utf8(&message[1..message.len() - 1]).unwrap_or("")
}

impl Message<'_> {
    /// The first message in `bytes` and its length, or `None` when it isn't all there yet.
    pub fn parse(bytes: &[u8]) -> input::Result<Option<(Message<'_>, usize)>> {
        let Some(len) = message_len(bytes) else { return Ok(None) };
        let message = &bytes[..len];
        let message = match message[0] {
            b'm' => Message::Mouse(Pointer::parse(message)?),
            b'r' => Message::Resized,
            b't' => Message::Turn,
            b'o' => Message::Reported,
            b'f' => {
                let (id, why) = text(message).split_once(' ').unwrap_or_default();
                Message::Failed(id.parse().unwrap_or(0), why)
            }
            b'e' => Message::End(text(message)),
            _ => Message::Key(Key::parse(message)?.0),
        };
        Ok(Some((message, len)))
    }
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::vec::Vec;

    /// However the bytes are cut, all messages come, in order and whole.
    #[test]
    fn messages_are_found_wherever_the_bytes_are_cut() {
        let pointer = Pointer { x: 640, y: -2, buttons: 5, ms: 77 };
        let mut bytes = "kaé\0cé\0".as_bytes().to_vec();
        bytes.extend(pointer.message());
        bytes.extend("ot\0rof12 no pipe\0K\0egone\0".as_bytes());
        let wanted = [
            Message::Key(Key::Down("aé")),
            Message::Key(Key::Typed('é')),
            Message::Mouse(pointer),
            Message::Reported,
            Message::Turn,
            Message::Resized,
            Message::Reported,
            Message::Failed(12, "no pipe"),
            Message::Key(Key::Up("")),
            Message::End("gone"),
        ];
        for cut in 0..=bytes.len() {
            let mut count = 0;
            let mut held = Vec::new();
            for piece in [&bytes[..cut], &bytes[cut..]] {
                held.extend_from_slice(piece);
                while let Some((message, len)) = Message::parse(&held).unwrap() {
                    assert_eq!(message, wanted[count], "{cut}");
                    count += 1;
                    held.drain(..len);
                }
            }
            assert_eq!((count, held.len()), (wanted.len(), 0), "{cut}");
        }
    }

    #[test]
    fn what_is_no_message_is_an_error() {
        for bytes in [&b"\0"[..], b"x\0", b"cab\0", b"c\xff\0", &[b'm'; MOUSE_LEN]] {
            assert!(Message::parse(bytes).is_err(), "{bytes:?}");
            assert_eq!(message_len(&[bytes, b"rest\0"].concat()), Some(bytes.len()));
        }
        assert_eq!(Message::parse(b""), Ok(None));
    }

    fn at(x: i32, buttons: u32) -> Pointer {
        Pointer { x, buttons, ..Pointer::default() }
    }

    #[test]
    fn a_change_of_the_buttons_never_waits() {
        let mut relay = Relay::default();
        assert_eq!((relay.change(at(1, 0)), relay.next_move()), (None, Some(at(1, 0))));
        assert_eq!((relay.change(at(2, 0)), relay.next_move()), (None, None));
        for change in [at(3, 1), at(3, 0), at(3, 8), at(3, 8), at(4, 1)] {
            assert_eq!(relay.change(change), Some(change));
            assert!(!relay.is_holding());
        }
        assert_eq!((relay.change(at(5, 1)), relay.next_move()), (None, None));
        relay.taken(1);
        assert_eq!(relay.next_move(), Some(at(5, 1)));
    }

    /// While nobody takes them, moves go on only when the mouse rests, and the last always does.
    #[test]
    fn moves_do_not_pile_up() {
        let mut relay = Relay::default();
        let mut passed = Vec::new();
        for x in 0..1000 {
            relay.change(at(x, 0));
            passed.extend(relay.next_move());
        }
        assert_eq!(passed, [at(0, 0)]);
        while relay.is_holding() {
            passed.extend(relay.next_move());
        }
        assert_eq!(passed, [at(0, 0), at(999, 0)]);
        relay.taken(2);
        relay.change(at(7, 0));
        assert_eq!(relay.next_move(), Some(at(7, 0)));
    }
}
