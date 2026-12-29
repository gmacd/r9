//! Characters from bytes that come in pieces.

/// The start of a character whose rest is yet to come.
#[derive(Default)]
pub struct Decoder {
    start: [u8; char::MAX_LEN_UTF8],
    len: usize,
}

impl Decoder {
    /// Give `put` each character in `bytes`, after what the last call left, and a `?` for
    /// each sequence that is none.
    pub fn decode(&mut self, mut bytes: &[u8], mut put: impl FnMut(char)) {
        while self.len > 0
            && let Some((&b, rest)) = bytes.split_first()
        {
            self.start[self.len] = b;
            match core::str::from_utf8(&self.start[..=self.len]) {
                Ok(whole) => {
                    whole.chars().for_each(&mut put);
                    (self.len, bytes) = (0, rest);
                }
                Err(err) if err.error_len().is_none() => (self.len, bytes) = (self.len + 1, rest),
                Err(_) => {
                    put('?');
                    self.len = 0;
                }
            }
        }
        let mut chunks = bytes.utf8_chunks().peekable();
        while let Some(chunk) = chunks.next() {
            chunk.valid().chars().for_each(&mut put);
            let bad = chunk.invalid();
            let is_start = core::str::from_utf8(bad).is_err_and(|err| err.error_len().is_none());
            if is_start && chunks.peek().is_none() {
                self.start[..bad.len()].copy_from_slice(bad);
                self.len = bad.len();
            } else if !bad.is_empty() {
                put('?');
            }
        }
    }
}
