//! The bytes of a text, and where its lines and characters are.
//!
//! The bytes are in one piece but for a gap where they last changed, so a change takes
//! time in proportion to how far it is from the one before.  The memory, gap and all, is
//! divided into blocks, and for each the newlines and the characters that start in it are
//! counted.  Finding one is adding up the counts and looking through one block.
//!
//! The gap is never inside a character, so the bytes on each side of it can be read
//! without the other.

use alloc::vec::Vec;
use core::ops::Range;

use crate::{NoMemory, rune};

/// The bytes in a block.
const BLOCK: usize = 4096;

/// The least bytes the gap grows to.
const LEAST_GAP: usize = 64;

/// The bytes a buffer holds and does not show are those in `gap`.
pub struct Buffer {
    bytes: Vec<u8>,
    gap: Range<usize>,
    blocks: Vec<Counts<u16>>,
    /// The memory whose bytes may not be the ones that were counted.
    stale: Range<usize>,
}

/// How many newlines and starts of characters there are in some bytes.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Counts<T> {
    pub newlines: T,
    pub chars: T,
}

/// What can be found by its number.
#[derive(Clone, Copy)]
pub enum Unit {
    Newline,
    Char,
}

/// Bytes on one side of the gap.
struct Piece<'a> {
    /// All bytes on that side.
    side: &'a [u8],
    /// Which of them are meant.
    range: Range<usize>,
    /// The offset in the text where the side starts.
    base: usize,
}

impl Buffer {
    /// A buffer that holds `bytes`.
    pub fn new(bytes: Vec<u8>) -> Result<Buffer, NoMemory> {
        let len = bytes.len();
        let mut buffer = Buffer { bytes, gap: len..len, blocks: Vec::new(), stale: 0..0 };
        buffer.blocks.try_reserve_exact(len.div_ceil(BLOCK))?;
        buffer.blocks.resize(len.div_ceil(BLOCK), Counts::default());
        buffer.recount(0..len);
        Ok(buffer)
    }

    pub fn len(&self) -> usize {
        self.bytes.len() - self.gap.len()
    }

    /// The bytes before the gap and those after it.
    fn sides(&self) -> [&[u8]; 2] {
        [&self.bytes[..self.gap.start], &self.bytes[self.gap.end..]]
    }

    /// The side the byte at `at` is on, and where that starts in the text.
    pub fn side(&self, at: usize) -> (&[u8], usize) {
        let [before, after] = self.sides();
        if at < before.len() { (before, 0) } else { (after, before.len()) }
    }

    /// The bytes in `range`, in two pieces.
    pub fn slices(&self, range: Range<usize>) -> [&[u8]; 2] {
        let [before, after] = self.sides();
        let middle = before.len();
        [
            &before[range.start.min(middle)..range.end.min(middle)],
            &after[range.start.max(middle) - middle..range.end.max(middle) - middle],
        ]
    }

    /// The bytes in `range`, which has no end inside a character, in one piece.  The gap is
    /// moved when it is among them.
    pub fn joined(&mut self, range: Range<usize>) -> &[u8] {
        let gap = self.gap.start;
        if range.start < gap && gap < range.end {
            let is_start_near = gap - range.start < range.end - gap;
            self.move_gap(if is_start_near { range.start } else { range.end });
            self.settle();
        }
        let (side, base) = self.side(range.start);
        &side[range.start - base..range.end - base]
    }

    /// Make room for `count` bytes more.
    pub fn reserve(&mut self, count: usize) -> Result<(), NoMemory> {
        if self.gap.len() >= count {
            return Ok(());
        }
        let old = self.bytes.len();
        let more = count.max(self.len() / 8).max(LEAST_GAP) - self.gap.len();
        self.bytes.try_reserve_exact(more)?;
        let blocks = (old + more).div_ceil(BLOCK);
        self.blocks.try_reserve(blocks - self.blocks.len())?;
        self.bytes.resize(old + more, 0);
        self.blocks.resize(blocks, Counts::default());
        self.bytes.copy_within(self.gap.end..old, self.gap.end + more);
        self.gap.end += more;
        self.recount(self.gap.start..old + more);
        Ok(())
    }

    /// Put `new` in place of the `old` bytes from `at` on.  What it has more than those must
    /// have been reserved, or be no more than the text had once.
    pub fn splice(&mut self, at: usize, old: usize, new: &[u8]) {
        self.splice_first(at, old, new);
        self.settle();
    }

    /// Do as [`splice`](Buffer::splice) for a change with more after it.  Only bytes can be asked
    /// for then, until [`settle`](Buffer::settle).
    pub fn splice_first(&mut self, at: usize, old: usize, new: &[u8]) {
        self.move_gap(at);
        let Range { start, end } = self.gap;
        self.bytes[start..start + new.len()].copy_from_slice(new);
        self.gap = start + new.len()..end + old;
        self.spoil(start..end + old);
    }

    /// Have the memory in `range` be counted again.
    fn spoil(&mut self, range: Range<usize>) {
        self.stale = if self.stale.is_empty() {
            range
        } else {
            self.stale.start.min(range.start)..self.stale.end.max(range.end)
        };
    }

    /// Have all be in order after changes.
    pub fn settle(&mut self) {
        self.mend();
        let stale = core::mem::take(&mut self.stale);
        if !stale.is_empty() {
            self.recount(stale);
        }
    }

    /// Move the gap out of the character it is in, if the bytes about it make one.
    fn mend(&mut self) {
        let mut seam = [0; 2 * (rune::LONGEST - 1)];
        let [before, after] = self.sides();
        let before = &before[before.len().saturating_sub(rune::LONGEST - 1)..];
        let after = &after[..after.len().min(rune::LONGEST - 1)];
        let (at, len) = (before.len(), before.len() + after.len());
        seam[..at].copy_from_slice(before);
        seam[at..len].copy_from_slice(after);
        let inside = at - rune::floor(&seam[..len], at);
        if inside > 0 {
            self.move_gap(self.gap.start - inside);
        }
    }

    /// Have the gap start at `to`.
    fn move_gap(&mut self, to: usize) {
        let Range { start, end } = self.gap;
        let (from, into) = if to < start {
            (to..start, end - (start - to))
        } else {
            (end..end + (to - start), start)
        };
        if from.is_empty() {
            return;
        }
        self.bytes.copy_within(from.clone(), into);
        self.gap = to..to + (end - start);
        self.spoil(from.start.min(into)..from.end.max(into + from.len()));
    }

    /// Count again in the blocks where a byte in `range` of the memory may matter.
    fn recount(&mut self, range: Range<usize>) {
        let first = range.start.saturating_sub(rune::LONGEST) / BLOCK;
        let end = (range.end + rune::LONGEST).div_ceil(BLOCK).min(self.blocks.len());
        for block in first..end {
            let counts = self.count(block * BLOCK..(block + 1) * BLOCK);
            self.blocks[block] =
                Counts { newlines: counts.newlines as u16, chars: counts.chars as u16 };
        }
    }

    /// What `range` of the memory has of the text.
    fn pieces(&self, range: Range<usize>) -> [Piece<'_>; 2] {
        let [before, after] = self.sides();
        let Range { start, end } = self.gap;
        let in_after = |at: usize| at.clamp(end, self.bytes.len()) - end;
        [
            Piece { side: before, range: range.start.min(start)..range.end.min(start), base: 0 },
            Piece { side: after, range: in_after(range.start)..in_after(range.end), base: start },
        ]
    }

    /// Count in `range` of the memory.
    fn count(&self, range: Range<usize>) -> Counts<usize> {
        let mut counts = Counts::default();
        for Piece { side, range, .. } in self.pieces(range) {
            counts.newlines += side[range.clone()].iter().filter(|&&byte| byte == b'\n').count();
            counts.chars +=
                rune::count(&side[rune::ceil(side, range.start)..rune::ceil(side, range.end)]);
        }
        counts
    }

    /// Count in the text before the offset `at`.
    pub fn count_before(&self, at: usize) -> Counts<usize> {
        let at = if at < self.gap.start { at } else { at + self.gap.len() };
        let block = at / BLOCK;
        let mut counts = self.count(block * BLOCK..at);
        for block in &self.blocks[..block] {
            counts.newlines += usize::from(block.newlines);
            counts.chars += usize::from(block.chars);
        }
        counts
    }

    /// Where the newline or the character is that has `n` before it.
    pub fn find(&self, unit: Unit, n: usize) -> Option<usize> {
        let mut left = n;
        let block = self.blocks.iter().position(|counts| {
            let count = usize::from(match unit {
                Unit::Newline => counts.newlines,
                Unit::Char => counts.chars,
            });
            let is_in = left < count;
            left -= if is_in { 0 } else { count };
            is_in
        })?;
        let pieces = self.pieces(block * BLOCK..(block + 1) * BLOCK).into_iter();
        let mut places = pieces.flat_map(|Piece { side, range, base }| {
            let is_unit = move |&at: &usize| match unit {
                Unit::Newline => side[at] == b'\n',
                Unit::Char => rune::floor(side, at) == at,
            };
            range.filter(is_unit).map(move |at| base + at)
        });
        places.nth(left)
    }

    /// Expect the counts to be right and the gap not to be inside a character.
    #[cfg(test)]
    pub fn check(&self) {
        assert_eq!(self.blocks.len(), self.bytes.len().div_ceil(BLOCK));
        for (block, counts) in self.blocks.iter().enumerate() {
            let right = self.count(block * BLOCK..(block + 1) * BLOCK);
            let counts = (usize::from(counts.newlines), usize::from(counts.chars));
            assert_eq!(counts, (right.newlines, right.chars));
        }
        let text = self.sides().concat();
        assert_eq!(rune::floor(&text, self.gap.start), self.gap.start);
    }
}
