//! Text that is typed as if by the keys, but in which no character does what a key can do.

use alloc::rc::Rc;
use alloc::vec::Vec;

use input::line::LINE_LEN;

pub const ERR_LONG: &str = "a line is too long to paste";
pub const ERR_PASTING: &str = "another paste waits for a reader";

/// What is still to be typed of a text, and of what comes after it, which was typed before and so
/// holds nothing that a key does.
pub struct Paste {
    text: Rc<[u8]>,
    rest: Vec<u8>,
    /// How many bytes of both were typed or left out.
    at: usize,
}

impl Paste {
    pub fn new(text: Rc<[u8]>, rest: Vec<u8>) -> Paste {
        Paste { text, rest, at: 0 }
    }

    /// The bytes from `at` on, up to the end of the text or of the rest.
    fn bytes(&self, at: usize) -> &[u8] {
        match at.checked_sub(self.text.len()) {
            Some(at) => &self.rest[at.min(self.rest.len())..],
            None => &self.text[at..],
        }
    }

    /// The next character to type from `at` on, and where it starts and ends.  A return is a
    /// newline, also with one after it, other control characters of the text are left out but for
    /// tabs, and what is no UTF-8 is a `?`.
    fn char_at(&self, mut at: usize) -> Option<(char, usize, usize)> {
        loop {
            let bytes = self.bytes(at);
            let is_rest = at >= self.text.len();
            let start = &bytes[..bytes.len().min(char::MAX_LEN_UTF8)];
            let chunk = start.utf8_chunks().next()?;
            let c = chunk.valid().chars().next();
            let end = at + c.map_or(chunk.invalid().len(), char::len_utf8);
            match c {
                Some('\r') if bytes.get(1) == Some(&b'\n') => return Some(('\n', at, end + 1)),
                Some('\r') => return Some(('\n', at, end)),
                Some(c) if !is_rest && c.is_control() && c != '\n' && c != '\t' => at = end,
                c => return Some((c.unwrap_or('?'), at, end)),
            }
        }
    }

    /// The next character to type, which stays that.
    pub fn next_char(&mut self) -> Option<char> {
        let (c, start, _) = self.char_at(self.at)?;
        self.at = start;
        Some(c)
    }

    /// Go on after [`next_char`](Paste::next_char).
    pub fn skip_char(&mut self) {
        if let Some((.., end)) = self.char_at(self.at) {
            self.at = end;
        }
    }

    /// Whether there is a line that is longer than one can be, with the `pending` bytes of the line
    /// that is typed already before the first.
    pub fn is_too_long(&self, mut pending: usize) -> bool {
        let mut at = self.at;
        while let Some((c, _, end)) = self.char_at(at) {
            at = end;
            pending = if c == '\n' { 0 } else { pending + c.len_utf8() };
            if pending > LINE_LEN {
                return true;
            }
        }
        false
    }
}
