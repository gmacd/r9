//! Runes in input that comes in blocks.

/// The most bytes in a rune.
const LONGEST: usize = 4;

/// Finds the runes in blocks that may end in the middle of one.
#[derive(Default)]
pub struct Decoder {
    held: [u8; LONGEST],
    len: usize,
}

/// What some bytes begin with.
enum Start {
    Rune(char),
    Broken,
    Unfinished,
}

impl Decoder {
    /// Give `each` every rune of `block` with its bytes, or `None` and one byte that is no
    /// part of a rune.  A rune that isn't whole yet is kept for the next block.
    pub fn push(&mut self, mut block: &[u8], mut each: impl FnMut(Option<char>, &[u8])) {
        while self.len > 0 {
            let Some((&byte, rest)) = block.split_first() else { return };
            block = rest;
            self.held[self.len] = byte;
            self.len += 1;
            self.release(false, &mut each);
        }
        while !block.is_empty() {
            let (rune, len) = match start(block) {
                Start::Rune(rune) => (Some(rune), rune.len_utf8()),
                Start::Broken => (None, 1),
                Start::Unfinished => {
                    self.held[..block.len()].copy_from_slice(block);
                    self.len = block.len();
                    return;
                }
            };
            let (bytes, rest) = block.split_at(len);
            each(rune, bytes);
            block = rest;
        }
    }

    /// Give `each` the bytes of a rune that the input ended in.
    pub fn finish(&mut self, mut each: impl FnMut(Option<char>, &[u8])) {
        self.release(true, &mut each);
    }

    /// Give `each` what is held and decided, which is everything at the end.
    fn release(&mut self, is_end: bool, each: &mut impl FnMut(Option<char>, &[u8])) {
        let mut at = 0;
        while at < self.len {
            let bytes = &self.held[at..self.len];
            let (rune, len) = match start(bytes) {
                Start::Rune(rune) => (Some(rune), rune.len_utf8()),
                Start::Unfinished if !is_end => break,
                Start::Broken | Start::Unfinished => (None, 1),
            };
            each(rune, &bytes[..len]);
            at += len;
        }
        self.held.copy_within(at..self.len, 0);
        self.len -= at;
    }
}

/// What `bytes`, of which there is at least one, begin with.
fn start(bytes: &[u8]) -> Start {
    if bytes[0] < 0x80 {
        return Start::Rune(char::from(bytes[0]));
    }
    let some = &bytes[..bytes.len().min(LONGEST)];
    let (valid, is_unfinished) = match core::str::from_utf8(some) {
        Ok(text) => (text, false),
        Err(error) => {
            let valid = core::str::from_utf8(&some[..error.valid_up_to()]).unwrap_or("");
            (valid, error.error_len().is_none())
        }
    };
    match valid.chars().next() {
        Some(rune) => Start::Rune(rune),
        None if is_unfinished => Start::Unfinished,
        None => Start::Broken,
    }
}
