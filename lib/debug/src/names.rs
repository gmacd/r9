//! The table of the names of a program's functions, and of where each of its calls is in the
//! source.  This is the one place that says how it is made: `xtask` writes it by the constants
//! here, and [`Names`] reads it.
//!
//! It is the section [`SECTION`] of the program's ELF file, which no segment holds, so a process
//! has no copy of it.  All numbers are little-endian, and nothing is aligned:
//!
//! ```text
//! header    0  u32  MAGIC
//!           4  u32  checksum of all that follows it, by checksum()
//!           8  u64  base: the address that the entries count from
//!          16  u32  the number of entries
//!          20  u32  the length of the names in bytes
//!          24  u32  the number of blocks
//!          28  u32  the length of the files in bytes
//!          32  u32  the length of the rows in bytes
//! entries  36  for each function 12 bytes:
//!              u32  its first address, less the base
//!              u32  its length in bytes, not 0
//!              u32  where its name starts, from the first of the names
//! names        UTF-8 texts, not empty, with a byte 0 after each
//! blocks       for each block of rows 8 bytes:
//!              u32  the address of its first row, less the base
//!              u32  where it starts, from the first of the rows
//! files        the paths of the source, as the names
//! rows         as below
//! ```
//!
//! - The table ends with the rows, and is at most [`LEN_MAX`] bytes long.
//! - The entries are in the order of their addresses and don't overlap.  An address between two
//!   of them is in no function.
//! - Names are demangled.  Functions of the same name can share its text.
//! - A name or a path has no control characters, so that none can forge what is printed around it.
//!
//! A row says where the call at an address is, and so are those after it, up to the next row.  Only
//! an address that has a call may be looked up: for any other the answer means nothing.  A row
//! starts with a byte:
//!
//! ```text
//! ROW_FILE  a number follows, which file it is from here on, and then the row
//! ROW_NONE  a number: how many instructions the row is after the one before it.  The calls from
//!           here on have no place in the source
//! ROW_FAR   that number, and how many lines it is further on, with the sign in the lowest bit
//! others    less ROW_NEAR, by NEAR_LINES: the quotient and 1 is the number of instructions, and
//!           the rest, less NEAR_BACK, the number of lines
//! ```
//!
//! A number has 7 bits in each byte, the lowest first, and the highest bit says that more follow.
//! The first row of a block is 0 instructions after the address of the block, and counts its lines
//! from 0 and names its file, so that a block is read alone.

use crate::elf::CALL_LEN;
use crate::{Error, array, u32_at};

/// The name of the section that holds the table.
pub const SECTION: &str = ".r9.names";

/// The first four bytes, `r9n` and the version of the format.
pub const MAGIC: u32 = u32::from_le_bytes(*b"r9n\x02");

/// The length of the header.
pub const HEADER_LEN: usize = 36;

/// The length of an entry.
pub const ENTRY_LEN: usize = 12;

/// The length of what is known of a block of rows.
pub const BLOCK_LEN: usize = 8;

/// What a row starts with, as the module says.
pub const ROW_FILE: u8 = 0;
pub const ROW_NONE: u8 = 1;
pub const ROW_FAR: u8 = 2;
pub const ROW_NEAR: u8 = 3;

/// How many numbers of lines a near row can have, and how many of those are back.
pub const NEAR_LINES: u8 = 15;
pub const NEAR_BACK: u8 = 7;

/// Where the bytes start that the checksum is of.
pub const SUMMED: usize = 8;

/// The most bytes of a table.
pub const LEN_MAX: usize = 16 << 20;

/// The checksum of `bytes`, which is FNV-1a of 32 bits: a change of any one byte changes it.
pub fn checksum(bytes: &[u8]) -> u32 {
    bytes.iter().fold(0x811c_9dc5, |sum, &byte| (sum ^ u32::from(byte)).wrapping_mul(0x0100_0193))
}

/// A function of the program.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Function<'a> {
    pub name: &'a str,
    /// Its first address.
    pub start: u64,
    /// Its length in bytes, which is not 0.  The last address doesn't wrap.
    pub len: u32,
}

/// A line of the source.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Line<'a> {
    pub file: &'a str,
    pub line: u32,
}

/// A table that was checked as a whole, but for its rows.  What is wrong with those is found when
/// they are read, and gives no line.
#[derive(Clone, Copy, Debug)]
pub struct Names<'a> {
    base: u64,
    entries: &'a [[u8; ENTRY_LEN]],
    names: &'a str,
    blocks: &'a [[u8; BLOCK_LEN]],
    files: &'a str,
    rows: &'a [u8],
}

impl<'a> Names<'a> {
    /// The table that is all of `bytes`.
    pub fn parse(bytes: &'a [u8]) -> Result<Self, Error> {
        Self::checked(bytes).ok_or(Error::BadNames)
    }

    /// The table at the start of `bytes`, whatever follows it.
    pub fn parse_first(bytes: &'a [u8]) -> Result<Self, Error> {
        let len = |at| u32_at(bytes, at).and_then(|len| usize::try_from(len).ok());
        let parts = [(16, ENTRY_LEN), (20, 1), (24, BLOCK_LEN), (28, 1), (32, 1)];
        let end = parts
            .iter()
            .try_fold(HEADER_LEN, |end, &(at, each)| end.checked_add(len(at)?.checked_mul(each)?));
        Self::parse(end.and_then(|end| bytes.get(..end)).ok_or(Error::BadNames)?)
    }

    /// The table, unless it breaks a rule of the format.
    fn checked(bytes: &'a [u8]) -> Option<Self> {
        if bytes.len() > LEN_MAX
            || u32_at(bytes, 0)? != MAGIC
            || u32_at(bytes, 4)? != checksum(bytes.get(SUMMED..)?)
        {
            return None;
        }
        let base = array(bytes, 8).map(u64::from_le_bytes)?;
        let mut rest = bytes.get(HEADER_LEN..)?;
        let mut part = |at, each| {
            let count = usize::try_from(u32_at(bytes, at)?).ok()?;
            let (part, after) = rest.split_at_checked(count.checked_mul(each)?)?;
            rest = after;
            Some(part)
        };
        let entries = part(16, ENTRY_LEN)?.as_chunks().0;
        let names = texts(part(20, 1)?)?;
        let blocks = part(24, BLOCK_LEN)?.as_chunks().0;
        let files = texts(part(28, 1)?).filter(|files| are_whole(files))?;
        let rows = part(32, 1)?;
        if !rest.is_empty() {
            return None;
        }
        let table = Names { base, entries, names, blocks, files, rows };
        table.is_right().then_some(table)
    }

    /// Whether each entry is a function after the one before it, and has a name.
    fn is_right(&self) -> bool {
        let mut free = 0;
        let names = self.names.as_bytes();
        let ends = names.last().is_none_or(|&byte| byte == 0);
        ends && self.entries.iter().all(|entry| {
            let [start, len, name] = fields(entry);
            let end = u64::from(start) + u64::from(len);
            let is_after = u64::from(start) >= free && len > 0;
            free = end;
            let name = name as usize;
            let is_start = name == 0 || names.get(name - 1) == Some(&0);
            let is_named = is_start && names.get(name).is_some_and(|&byte| byte != 0);
            is_after && self.base.checked_add(end).is_some() && is_named
        })
    }

    /// The function that has the byte at `address`.
    pub fn find(&self, address: u64) -> Option<Function<'a>> {
        let offset = address.checked_sub(self.base)?;
        let after = self.entries.partition_point(|entry| u64::from(fields(entry)[0]) <= offset);
        let function = self.function(self.entries.get(after.checked_sub(1)?)?);
        (address - function.start < u64::from(function.len)).then_some(function)
    }

    /// Where the call at `address` is in the source, if that is known.  An address without a call
    /// has no right answer.
    pub fn line(&self, address: u64) -> Option<Line<'a>> {
        let offset = u32::try_from(address.checked_sub(self.base)?).ok()?;
        let after = self.blocks.partition_point(|block| pair(block)[0] <= offset);
        let [start, place] = pair(self.blocks.get(after.checked_sub(1)?)?);
        let end = self.blocks.get(after).map_or(self.rows.len(), |block| pair(block)[1] as usize);
        let mut rows = Rows { bytes: self.rows.get(place as usize..end)?, file: 0, line: 0 };
        let (mut at, mut found) = (start, None);
        while !rows.bytes.is_empty() {
            let (instructions, is_known) = rows.next()?;
            at = at.checked_add(instructions.checked_mul(CALL_LEN as u32)?)?;
            if at > offset {
                break;
            }
            found = is_known.then_some((rows.file, rows.line));
        }
        let (file, line) = found?;
        let file = self.files.split_terminator('\0').nth(file as usize)?;
        Some(Line { file, line })
    }

    /// The functions in the order of their addresses.
    pub fn functions(&self) -> impl Iterator<Item = Function<'a>> {
        self.entries.iter().map(|entry| self.function(entry))
    }

    fn function(&self, entry: &[u8; ENTRY_LEN]) -> Function<'a> {
        let [start, len, name] = fields(entry);
        let name = self.names.get(name as usize..).and_then(|names| names.split('\0').next());
        Function { name: name.unwrap_or(""), start: self.base + u64::from(start), len }
    }
}

/// The rows of a block that are still to be read, and the file and the line of the one before.
struct Rows<'a> {
    bytes: &'a [u8],
    file: u32,
    line: u32,
}

impl Rows<'_> {
    /// Read the next row, and return how many instructions it is after the one before it, and
    /// whether it has a place.
    fn next(&mut self) -> Option<(u32, bool)> {
        let mut kind = self.byte()?;
        if kind == ROW_FILE {
            self.file = self.number()?;
            kind = self.byte()?;
        }
        let (instructions, lines) = match kind {
            ROW_FILE => return None,
            ROW_NONE => return Some((self.number()?, false)),
            ROW_FAR => {
                let instructions = self.number()?;
                let lines = self.number()?;
                (instructions, (lines >> 1) as i32 ^ -((lines & 1) as i32))
            }
            near => {
                let near = near - ROW_NEAR;
                let lines = i32::from(near % NEAR_LINES) - i32::from(NEAR_BACK);
                (u32::from(near / NEAR_LINES) + 1, lines)
            }
        };
        self.line = self.line.checked_add_signed(lines)?;
        Some((instructions, true))
    }

    fn byte(&mut self) -> Option<u8> {
        let (&byte, rest) = self.bytes.split_first()?;
        self.bytes = rest;
        Some(byte)
    }

    /// A number, or `None` when it has more than 32 bits.
    fn number(&mut self) -> Option<u32> {
        let mut number = 0;
        for shift in (0..u32::BITS).step_by(7) {
            let byte = self.byte()?;
            let bits = u32::from(byte & 0x7f);
            if bits << shift >> shift != bits {
                return None;
            }
            number |= bits << shift;
            if byte & 0x80 == 0 {
                return Some(number);
            }
        }
        None
    }
}

/// The texts that are all of `bytes`, unless they have a control character.
fn texts(bytes: &[u8]) -> Option<&str> {
    let texts = core::str::from_utf8(bytes).ok()?;
    let is_plain = !texts.chars().any(|c| c.is_control() && c != '\0');
    is_plain.then_some(texts)
}

/// Whether each of `texts` has something and a 0 after it.
fn are_whole(texts: &str) -> bool {
    let is_each = |texts: &str| texts.split('\0').all(|text| !text.is_empty());
    texts.is_empty() || texts.strip_suffix('\0').is_some_and(is_each)
}

/// The address and the place that `block` has.
fn pair(block: &[u8; BLOCK_LEN]) -> [u32; 2] {
    let words = block.as_chunks().0;
    [0, 1].map(|i| words.get(i).copied().map_or(0, u32::from_le_bytes))
}

/// The start, the length and the place of the name that `entry` has.
fn fields(entry: &[u8; ENTRY_LEN]) -> [u32; 3] {
    let words = entry.as_chunks().0;
    [0, 1, 2].map(|i| words.get(i).copied().map_or(0, u32::from_le_bytes))
}

#[cfg(test)]
mod tests;
