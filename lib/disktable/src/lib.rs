//! The partitions of a disk, as Plan 9 writes them: `part name start end`, with sectors in
//! decimal, of which the end is the first that is not in the partition.  Such lines are the
//! table in the second sector of a disk, and one is a message to the disk's `ctl`.
//!
//! Plan 9's manual leaves some things open, and here:
//! - A sector that doesn't begin with `part` and a space holds no table.
//! - The table ends at the first byte 0 or with the sector.  All of it is good or none is.
//! - A name is what [`is_name`] says.
//! - The partitions of a table don't overlap, and none is called [`WHOLE`].

#![no_std]
#![forbid(unsafe_code)]

use core::fmt;

/// The sector that holds the table.
pub const SECTOR: u64 = 1;

/// The bytes of a sector that has a table.
pub const SECTOR_LEN: usize = 512;

/// The most bytes of a name, with which any table of [`COUNT_MAX`] fits its sector.
pub const NAME_MAX: usize = 25;

/// The most partitions of a table.
pub const COUNT_MAX: usize = 7;

/// What the first sector of a partition is a multiple of where [`Table::append`] chooses it, so
/// that a file system's blocks of 4096 bytes are blocks of the disk.
pub const ALIGN: u64 = 8;

/// The name of the partition that is all of a disk, and is there without a table.
pub const WHOLE: &str = "data";

/// The names of the other files that a disk's directory has.
const TAKEN: [&str; 2] = ["ctl", "raw"];

pub const ERR_LINE: &str = "bad partition";
pub const ERR_NAME: &str = "bad partition name";
pub const ERR_RANGE: &str = "partition is not on the disk";
pub const ERR_SAME: &str = "two partitions of one name";
pub const ERR_OVERLAP: &str = "partitions overlap";
pub const ERR_COUNT: &str = "too many partitions";

/// Whether `name` can be a partition's: letters, digits, `.`, `_` and `-`, at most
/// [`NAME_MAX`], and none of a disk's other files, nor `.` or `..`.
pub fn is_name(name: &str) -> bool {
    let is_plain = |byte: u8| byte.is_ascii_alphanumeric() || b"._-".contains(&byte);
    (1..=NAME_MAX).contains(&name.len())
        && name.bytes().all(is_plain)
        && ![".", ".."].contains(&name)
        && !TAKEN.contains(&name)
}

/// The sectors of a disk from `start` up to `end`, which is not in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Partition<'a> {
    pub name: &'a str,
    pub start: u64,
    pub end: u64,
}

impl<'a> Partition<'a> {
    /// The partition that `line` says, for a disk of `sectors`.  The line has no newline.
    pub fn parse(line: &'a str, sectors: u64) -> Result<Partition<'a>, &'static str> {
        let mut words = line.split_ascii_whitespace();
        let (Some("part"), Some(name), Some(start), Some(end), None) =
            (words.next(), words.next(), words.next(), words.next(), words.next())
        else {
            return Err(ERR_LINE);
        };
        let partition = Partition { name, start: number(start)?, end: number(end)? };
        partition.check(sectors)?;
        Ok(partition)
    }

    /// Fail unless the name is good and the partition is on a disk of `sectors`, and not empty.
    fn check(&self, sectors: u64) -> Result<(), &'static str> {
        if !is_name(self.name) {
            return Err(ERR_NAME);
        }
        if self.start >= self.end || self.end > sectors {
            return Err(ERR_RANGE);
        }
        Ok(())
    }

    /// Whether a sector is in both.
    pub fn overlaps(&self, other: &Partition) -> bool {
        self.start < other.end && other.start < self.end
    }
}

impl fmt::Display for Partition<'_> {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "part {} {} {}", self.name, self.start, self.end)
    }
}

/// The number that `text`, all decimal digits, says.
fn number(text: &str) -> Result<u64, &'static str> {
    if !text.bytes().all(|byte| byte.is_ascii_digit()) {
        return Err(ERR_LINE);
    }
    text.parse().map_err(|_| ERR_LINE)
}

/// The bytes that `text` says: a number, and a K, M or G for that many times 1024, its square or
/// its cube.
pub fn parse_size(text: &str) -> Option<u64> {
    let (digits, unit) = match text.as_bytes().last()? {
        b'K' | b'k' => (&text[..text.len() - 1], 1 << 10),
        b'M' | b'm' => (&text[..text.len() - 1], 1 << 20),
        b'G' | b'g' => (&text[..text.len() - 1], 1 << 30),
        _ => (text, 1),
    };
    number(digits).ok()?.checked_mul(unit)
}

/// The partitions of a disk's table, in its order.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Table<'a> {
    partitions: [Partition<'a>; COUNT_MAX],
    count: usize,
    sectors: u64,
}

impl<'a> Table<'a> {
    /// The table with nothing in it, for a disk of `sectors`.
    pub fn new(sectors: u64) -> Table<'a> {
        let none = Partition { name: "", start: 0, end: 0 };
        Table { partitions: [none; COUNT_MAX], count: 0, sectors }
    }

    /// Put `partition` after the others.
    pub fn add(&mut self, partition: Partition<'a>) -> Result<(), &'static str> {
        partition.check(self.sectors)?;
        if partition.name == WHOLE {
            return Err(ERR_NAME);
        }
        if self.partitions().iter().any(|other| other.name == partition.name) {
            return Err(ERR_SAME);
        }
        if self.partitions().iter().any(|other| other.overlaps(&partition)) {
            return Err(ERR_OVERLAP);
        }
        *self.partitions.get_mut(self.count).ok_or(ERR_COUNT)? = partition;
        self.count += 1;
        Ok(())
    }

    /// Put a partition of `count` sectors, or of all that are left, after the others.  It starts at
    /// the next multiple of [`ALIGN`].
    pub fn append(&mut self, name: &'a str, count: Option<u64>) -> Result<(), &'static str> {
        let after = self.partitions().last().map_or(1, |last| last.end);
        let start = after.checked_next_multiple_of(ALIGN).ok_or(ERR_RANGE)?;
        let end = match count {
            Some(count) => start.checked_add(count).ok_or(ERR_RANGE)?,
            None => self.sectors,
        };
        self.add(Partition { name, start, end })
    }

    /// The table in `sector`, the second of a disk of `sectors`, which has nothing in it when
    /// there is none.
    pub fn decode(sector: &'a [u8], sectors: u64) -> Result<Table<'a>, &'static str> {
        let mut table = Table::new(sectors);
        if !sector.starts_with(b"part ") {
            return Ok(table);
        }
        let len = sector.iter().position(|&byte| byte == 0).unwrap_or(sector.len());
        let text = core::str::from_utf8(&sector[..len]).map_err(|_| ERR_LINE)?;
        for line in text.split_terminator('\n') {
            table.add(Partition::parse(line, sectors)?)?;
        }
        Ok(table)
    }

    /// The sector that holds the table.
    pub fn encode(&self) -> Result<[u8; SECTOR_LEN], &'static str> {
        let mut sector = Sector { bytes: [0; SECTOR_LEN], len: 0 };
        for partition in self.partitions() {
            fmt::write(&mut sector, format_args!("{partition}\n")).map_err(|_| ERR_COUNT)?;
        }
        Ok(sector.bytes)
    }

    pub fn partitions(&self) -> &[Partition<'a>] {
        &self.partitions[..self.count]
    }
}

/// A sector that text is written to.
struct Sector {
    bytes: [u8; SECTOR_LEN],
    len: usize,
}

impl fmt::Write for Sector {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        let end = self.len + text.len();
        self.bytes.get_mut(self.len..end).ok_or(fmt::Error)?.copy_from_slice(text.as_bytes());
        self.len = end;
        Ok(())
    }
}

#[cfg(test)]
mod tests;
