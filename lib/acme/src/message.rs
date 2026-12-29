//! What the processes that wait for input write to the pipe of the one that has the editor.
//!
//! A message begins with a letter that says what it is, and how long: one of the mouse has the
//! length that `mouse` gives, and all others end with a zero byte.
//!
//! | Letter | What |
//! |---|---|
//! | `m` | what a read of `mouse` gave |
//! | `k`, `K`, `c` | one message of those that a read of `kbd` gave |
//! | `e` | there is no more input, and why |

use input::{Key, MOUSE_LEN, Pointer};

/// A message.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Message<'a> {
    Mouse(Pointer),
    Key(Key<'a>),
    End(&'a str),
}

impl Message<'_> {
    /// The first message in `bytes` and its length, or `None` when it isn't all there yet.
    pub fn parse(bytes: &[u8]) -> input::Result<Option<(Message<'_>, usize)>> {
        let len = match bytes.first() {
            Some(b'm') => MOUSE_LEN,
            _ => bytes.iter().position(|&b| b == 0).map_or(usize::MAX, |zero| zero + 1),
        };
        let Some(message) = bytes.get(..len) else { return Ok(None) };
        let message = match message[0] {
            b'm' => Message::Mouse(Pointer::parse(message)?),
            b'e' => Message::End(core::str::from_utf8(&message[1..len - 1]).unwrap_or("")),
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
        bytes.extend("K\0egone\0".as_bytes());
        let wanted = [
            Message::Key(Key::Down("aé")),
            Message::Key(Key::Typed('é')),
            Message::Mouse(pointer),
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
        }
        assert_eq!(Message::parse(b""), Ok(None));
    }
}
