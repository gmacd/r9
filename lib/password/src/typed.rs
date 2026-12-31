//! A password as it is typed, on a console that shows nothing.

use crate::LEN_MAX;

/// What a key did.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Pressed {
    /// More can be typed.
    More,
    /// The password is whole.
    Enter,
    /// Who types gives up, by `^C`, or by `^D` before anything else.
    Stop,
}

/// The bytes typed so far.  They are wiped when they are cleared or dropped.
pub struct Typed {
    /// One more than a password has, so that one that is too long shows as such.
    bytes: [u8; LEN_MAX + 1],
    len: usize,
}

impl Default for Typed {
    fn default() -> Typed {
        Typed { bytes: [0; LEN_MAX + 1], len: 0 }
    }
}

impl Typed {
    /// Take the next byte.  Backspace and Delete take the last character back, and `^U` all of them.
    pub fn push(&mut self, byte: u8) -> Pressed {
        match byte {
            b'\r' | b'\n' => return Pressed::Enter,
            0x03 => return Pressed::Stop,
            0x04 if self.len == 0 => return Pressed::Stop,
            0x08 | 0x7f => self.erase(),
            0x15 => self.clear(),
            _ if self.len < self.bytes.len() => {
                self.bytes[self.len] = byte;
                self.len += 1;
            }
            _ => {}
        }
        Pressed::More
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// Forget all that was typed.
    pub fn clear(&mut self) {
        self.bytes.fill(0);
        core::hint::black_box(&self.bytes);
        self.len = 0;
    }

    /// Take the last character back, with all its bytes.
    fn erase(&mut self) {
        while self.len > 0 {
            self.len -= 1;
            let byte = core::mem::take(&mut self.bytes[self.len]);
            if byte & 0xc0 != 0x80 {
                break;
            }
        }
    }
}

impl Drop for Typed {
    fn drop(&mut self) {
        self.clear();
    }
}
