//! Lines and blocks of what a file holds.

use alloc::vec::Vec;

use crate::{Error, grow};

/// The bytes read from a file and not yet taken.  Each call is given the way to
/// read more, which returns the number of bytes it read and 0 at the end of the
/// file.  It is not called again after that.
#[derive(Default)]
pub struct InputBuffer {
    bytes: Vec<u8>,
    start: usize,
    end: usize,
    ended: bool,
}

impl InputBuffer {
    /// A buffer with nothing in it, which takes no memory until it is read into.
    pub const fn new() -> InputBuffer {
        InputBuffer { bytes: Vec::new(), start: 0, end: 0, ended: false }
    }

    /// The next line without its newline, or `None` at the end of the file.  The
    /// last line needs no newline, and is returned like any other without one.
    /// Every other byte is kept, a carriage return or a NUL too.  Counting and exact
    /// copying use [`block`](InputBuffer::block).  The buffer grows to hold a line of
    /// any length.
    pub fn line(
        &mut self,
        mut read: impl FnMut(&mut [u8]) -> Result<usize, Error>,
    ) -> Result<Option<&[u8]>, Error> {
        let mut searched = 0;
        loop {
            let newline =
                self.bytes[self.start + searched..self.end].iter().position(|&byte| byte == b'\n');
            if let Some(at) = newline {
                let line = self.start..self.start + searched + at;
                self.start = line.end + 1;
                return Ok(Some(&self.bytes[line]));
            }
            searched = self.end - self.start;
            if !self.fill(&mut read)? {
                return Ok(self.take());
            }
        }
    }

    /// The bytes read and not yet taken, or the next ones there are, or `None` at
    /// the end of the file.  Every byte comes once, for counting and exact copying.
    pub fn block(
        &mut self,
        mut read: impl FnMut(&mut [u8]) -> Result<usize, Error>,
    ) -> Result<Option<&[u8]>, Error> {
        if self.start == self.end {
            self.fill(&mut read)?;
        }
        Ok(self.take())
    }

    /// Everything in the buffer, or `None` when that is nothing.
    fn take(&mut self) -> Option<&[u8]> {
        let all = self.start..self.end;
        self.start = self.end;
        (!all.is_empty()).then(|| &self.bytes[all])
    }

    /// Read once, after what is there, and return whether that gave anything.
    fn fill(
        &mut self,
        read: &mut impl FnMut(&mut [u8]) -> Result<usize, Error>,
    ) -> Result<bool, Error> {
        if self.ended {
            return Ok(false);
        }
        if self.start == self.end || self.end == self.bytes.len() {
            self.bytes.copy_within(self.start..self.end, 0);
            self.end -= self.start;
            self.start = 0;
        }
        if self.end == self.bytes.len() {
            grow(&mut self.bytes)?;
        }
        let count = read(&mut self.bytes[self.end..])?;
        self.end += count;
        self.ended = count == 0;
        Ok(count > 0)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testalloc::with_allocations;
    use crate::{BLOCK_LEN, ERR_NOMEM};
    use alloc::vec;

    /// A file that gives at most `step` bytes a read, and fails the test when it
    /// is read after its end.
    fn file(mut left: &[u8], step: usize) -> impl FnMut(&mut [u8]) -> Result<usize, Error> {
        let mut ended = false;
        move |buf| {
            assert!(!ended && !buf.is_empty());
            let (now, later) = left.split_at(left.len().min(step).min(buf.len()));
            buf[..now.len()].copy_from_slice(now);
            left = later;
            ended = now.is_empty();
            Ok(now.len())
        }
    }

    fn lines(text: &[u8], step: usize) -> Vec<Vec<u8>> {
        let (mut input, mut read) = (InputBuffer::new(), file(text, step));
        let mut lines = Vec::new();
        while let Some(line) = input.line(&mut read).expect("it reads") {
            lines.push(line.to_vec());
        }
        assert_eq!(input.line(&mut read), Ok(None));
        lines
    }

    #[test]
    fn lines_come_whole_however_short_the_reads() {
        for step in [1, 2, 3, 100] {
            assert_eq!(lines(b"one\n\nthree\n", step), [&b"one"[..], b"", b"three"]);
            assert_eq!(lines(b"one\ntwo", step), [&b"one"[..], b"two"]);
            assert_eq!(lines(b"\n", step), [b""]);
            assert!(lines(b"", step).is_empty());
        }
    }

    #[test]
    fn only_the_newline_is_taken_off() {
        assert_eq!(lines(b"a\r\nb\0c\n\r\n\0", 2), [&b"a\r"[..], b"b\0c", b"\r", b"\0"]);
    }

    #[test]
    fn a_line_may_be_longer_than_the_buffer() {
        for len in [BLOCK_LEN - 1, BLOCK_LEN, BLOCK_LEN + 1, 5 * BLOCK_LEN] {
            let long = vec![b'x'; len];
            let text = [b"a\n", &long[..], b"\nb\n", &long[..]].concat();
            for step in [1000, usize::MAX] {
                assert_eq!(lines(&text, step), [b"a", &long[..], b"b", &long[..]], "{len}");
            }
        }
    }

    #[test]
    fn lines_across_buffer_ends_are_whole() {
        let line = b"seventeen bytes..";
        let text = [&line[..], b"\n"].concat().repeat(2000);
        assert!(lines(&text, usize::MAX).iter().all(|got| got == line));
        assert_eq!(lines(&text, 777).len(), 2000);
    }

    #[test]
    fn a_block_starts_where_the_last_line_ended() {
        let (mut input, mut read) = (InputBuffer::new(), file(b"one\ntwo\nthree", 9));
        assert_eq!(input.line(&mut read), Ok(Some(&b"one"[..])));
        assert_eq!(input.block(&mut read), Ok(Some(&b"two\nt"[..])));
        assert_eq!(input.block(&mut read), Ok(Some(&b"hree"[..])));
        assert_eq!(input.block(&mut read), Ok(None));
        assert_eq!(input.block(&mut read), Ok(None));
    }

    #[test]
    fn a_failed_read_is_an_error_and_loses_nothing() {
        let mut input = InputBuffer::new();
        let mut reads = [Ok(&b"on"[..]), Err("i/o error"), Ok(b"e\n")].into_iter();
        let mut read = |buf: &mut [u8]| {
            let bytes = reads.next().expect("a read")?;
            buf[..bytes.len()].copy_from_slice(bytes);
            Ok(bytes.len())
        };
        assert_eq!(input.line(&mut read), Err("i/o error".into()));
        assert_eq!(input.line(&mut read), Ok(Some(&b"one"[..])));
    }

    #[test]
    fn no_memory_is_an_error() {
        let text = vec![b'x'; 3 * BLOCK_LEN];
        for allocations in 0..2 {
            let (mut input, mut read) = (InputBuffer::new(), file(&text, usize::MAX));
            let line = with_allocations(allocations, || input.line(&mut read).map(|_| ()));
            assert_eq!(line, Err(ERR_NOMEM.into()));
            assert_eq!(input.line(&mut read), Ok(Some(&text[..])));
        }
    }
}
