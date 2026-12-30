//! The table of the names of a program's functions.  This is the one place that says how it is
//! made: `xtask` writes it by the constants here, and [`Names`] reads it.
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
//! entries  24  for each function 12 bytes:
//!              u32  its first address, less the base
//!              u32  its length in bytes, not 0
//!              u32  where its name starts, from the first of the names
//! names        UTF-8 texts, not empty, with a byte 0 after each
//! ```
//!
//! - The table ends with the names, and is at most [`LEN_MAX`] bytes long.
//! - The entries are in the order of their addresses and don't overlap.  An address between two
//!   of them is in no function.
//! - Names are demangled.  Functions of the same name can share its text.
//! - A name has no control characters, so that none can forge what is printed around it.

use crate::{Error, array, u32_at};

/// The name of the section that holds the table.
pub const SECTION: &str = ".r9.names";

/// The first four bytes, `r9n` and the version of the format.
pub const MAGIC: u32 = u32::from_le_bytes(*b"r9n\x01");

/// The length of the header.
pub const HEADER_LEN: usize = 24;

/// The length of an entry.
pub const ENTRY_LEN: usize = 12;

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

/// A table that was checked as a whole.
#[derive(Clone, Copy, Debug)]
pub struct Names<'a> {
    base: u64,
    entries: &'a [[u8; ENTRY_LEN]],
    names: &'a str,
}

impl<'a> Names<'a> {
    /// The table that is all of `bytes`.
    pub fn parse(bytes: &'a [u8]) -> Result<Self, Error> {
        Self::checked(bytes).ok_or(Error::BadNames)
    }

    /// The table at the start of `bytes`, whatever follows it.
    pub fn parse_first(bytes: &'a [u8]) -> Result<Self, Error> {
        let len = |at| u32_at(bytes, at).and_then(|len| usize::try_from(len).ok());
        let entries = len(16).and_then(|count| count.checked_mul(ENTRY_LEN));
        let end = entries
            .zip(len(20))
            .and_then(|(entries, names)| HEADER_LEN.checked_add(entries)?.checked_add(names));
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
        let count = usize::try_from(u32_at(bytes, 16)?).ok()?;
        let names_len = usize::try_from(u32_at(bytes, 20)?).ok()?;
        let rest = bytes.get(HEADER_LEN..)?;
        let (entries, names) = rest.split_at_checked(count.checked_mul(ENTRY_LEN)?)?;
        if names.len() != names_len {
            return None;
        }
        let names = core::str::from_utf8(names).ok()?;
        if names.chars().any(|c| c.is_control() && c != '\0') {
            return None;
        }
        let table = Names { base, entries: entries.as_chunks().0, names };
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

/// The start, the length and the place of the name that `entry` has.
fn fields(entry: &[u8; ENTRY_LEN]) -> [u32; 3] {
    let words = entry.as_chunks().0;
    [0, 1, 2].map(|i| words.get(i).copied().map_or(0, u32::from_le_bytes))
}

#[cfg(test)]
mod tests;
