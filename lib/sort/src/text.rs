//! The lines that are sorted.

use alloc::vec::Vec;
use command::{ERR_NOMEM, Error};

use crate::order::Order;

/// The bytes that [`Text::write`] gives out at once.
const BLOCK: usize = 8192;

/// The text of all files.  Each call that needs memory it can't have fails, and leaves what is
/// there.
#[derive(Default)]
pub struct Text {
    bytes: Vec<u8>,
    lines: Vec<Line>,
}

/// Where a line is in the text, without its newline.
#[derive(Clone, Copy)]
struct Line {
    start: usize,
    end: usize,
}

impl Text {
    /// No text.
    pub const fn new() -> Text {
        Text { bytes: Vec::new(), lines: Vec::new() }
    }

    /// Have memory for `count` more bytes, for a file whose length is known: no more than that
    /// for the first file, and with room to grow for the others, if there is the memory.
    pub fn reserve(&mut self, count: usize) -> Result<(), Error> {
        if self.bytes.is_empty() || self.bytes.try_reserve(count).is_err() {
            self.bytes.try_reserve_exact(count).map_err(|_| ERR_NOMEM)?;
        }
        Ok(())
    }

    /// Add `bytes`, which may end anywhere in a line.
    pub fn add(&mut self, bytes: &[u8]) -> Result<(), Error> {
        self.reserve(bytes.len())?;
        self.bytes.extend_from_slice(bytes);
        Ok(())
    }

    /// End a file: its last line gets a newline if it has none.
    pub fn end_file(&mut self) -> Result<(), Error> {
        if self.bytes.last().is_some_and(|&byte| byte != b'\n') {
            self.add(b"\n")?;
        }
        Ok(())
    }

    /// Find the lines, once every file has ended.
    pub fn split(&mut self) -> Result<(), Error> {
        let count = self.bytes.iter().filter(|&&byte| byte == b'\n').count();
        self.lines.clear();
        self.lines.try_reserve_exact(count).map_err(|_| ERR_NOMEM)?;
        let mut start = 0;
        for (end, _) in self.bytes.iter().enumerate().filter(|&(_, &byte)| byte == b'\n') {
            self.lines.push(Line { start, end });
            start = end + 1;
        }
        Ok(())
    }

    /// The number of the first line that is not in its place, counted from 1.  With `is_unique`
    /// a line whose keys equal those of the line before it isn't either.
    pub fn disorder(&self, order: &Order, is_unique: bool) -> Option<usize> {
        let is_wrong = |pair: &[Line]| {
            let [one, other] = [pair[0], pair[1]].map(|line| &self.bytes[line.start..line.end]);
            if is_unique {
                order.compare_keys(one, other).is_ge()
            } else {
                order.compare(one, other).is_gt()
            }
        };
        self.lines.windows(2).position(is_wrong).map(|at| at + 2)
    }

    /// Sort the lines, without any more memory.  With `is_unique` only the first line that was
    /// added stays of those whose keys are equal.
    pub fn sort(&mut self, order: &Order, is_unique: bool) {
        let bytes = &self.bytes;
        let slice = |line: &Line| &bytes[line.start..line.end];
        if is_unique {
            self.lines.sort_unstable_by(|one, other| {
                let keys = order.compare_keys(slice(one), slice(other));
                keys.then_with(|| one.start.cmp(&other.start))
            });
            self.lines
                .dedup_by(|later, first| order.compare_keys(slice(first), slice(later)).is_eq());
        } else {
            self.lines.sort_unstable_by(|one, other| order.compare(slice(one), slice(other)));
        }
    }

    /// Give the lines, each with its newline, to `out` in large pieces, until one fails.
    pub fn write(&self, mut out: impl FnMut(&[u8]) -> Result<(), Error>) -> Result<(), Error> {
        let mut block = [0; BLOCK];
        let mut len = 0;
        for line in &self.lines {
            let mut rest = &self.bytes[line.start..=line.end];
            while !rest.is_empty() {
                let (now, later) = rest.split_at(rest.len().min(BLOCK - len));
                block[len..len + now.len()].copy_from_slice(now);
                len += now.len();
                rest = later;
                if len == BLOCK {
                    out(&block)?;
                    len = 0;
                }
            }
        }
        if len > 0 { out(&block[..len]) } else { Ok(()) }
    }
}
