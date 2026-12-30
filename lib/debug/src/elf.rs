//! Where the table of names is in a program's ELF file, by the file's section headers, and where
//! its instructions are, by the program headers.

use alloc::vec::Vec;
use core::ops::Range;

use crate::names::{LEN_MAX, SECTION};
use crate::{Error, array, u32_at};

/// The length of the ELF header of a 64-bit file.
const HEADER_LEN: usize = 64;

/// The length of a section header of such a file.
const SECTION_LEN: usize = 64;

/// How a 64-bit little-endian ELF file starts.
const MAGIC: &[u8] = b"\x7fELF\x02\x01";

/// The type of a section that has no bytes in the file.
const NO_BITS: u32 = 8;

/// The length of a program header of such a file.
const SEGMENT_LEN: usize = 56;

/// The type of a segment that is loaded.
const LOADED: u32 = 1;

/// The flag of a segment whose bytes are executed.
const EXECUTED: u32 = 1;

/// What the header of a section says: its type, where its name starts in the section of the names
/// of sections, and its place in the file, whose end doesn't wrap.
struct Section {
    kind: u32,
    name: u32,
    range: Range<u64>,
}

/// Find the table of names in an ELF file, of which `read` reads the bytes from an offset on,
/// as many as the buffer holds, or fails.  The result is where the table is, at most [`LEN_MAX`]
/// bytes: whether the file has them all is known only when they are read.
pub fn names_range<E: From<Error>>(
    mut read: impl FnMut(u64, &mut [u8]) -> Result<(), E>,
) -> Result<Range<u64>, E> {
    let mut header = [0; HEADER_LEN];
    read(0, &mut header)?;
    let (table, count, texts) = section_table(&header).ok_or(Error::NotElf)?;
    if count == 0 {
        return Err(Error::NoNames.into());
    }
    let mut bytes = [0; SECTION_LEN];
    read(place(table, texts).ok_or(Error::NotElf)?, &mut bytes)?;
    let texts = section(&bytes).ok_or(Error::NotElf)?.range;
    for index in 0..count {
        read(place(table, index).ok_or(Error::NotElf)?, &mut bytes)?;
        let section = section(&bytes).ok_or(Error::NotElf)?;
        let mut name = [0; SECTION.len() + 1];
        let at = texts.start.checked_add(section.name.into()).ok_or(Error::NotElf)?;
        if texts.end.checked_sub(name.len() as u64).is_none_or(|last| at > last) {
            continue;
        }
        read(at, &mut name)?;
        if name.strip_suffix(&[0]) != Some(SECTION.as_bytes()) || section.kind == NO_BITS {
            continue;
        }
        if section.range.end - section.range.start > LEN_MAX as u64 {
            return Err(Error::BadNames.into());
        }
        return Ok(section.range);
    }
    Err(Error::NoNames.into())
}

/// The bytes of a table of names that are read at once.
const PIECE: usize = 64 << 10;

/// The table of names in an ELF file, unchecked, which `read` reads as for [`names_range`].
pub fn read_names<E: From<Error>>(
    mut read: impl FnMut(u64, &mut [u8]) -> Result<(), E>,
) -> Result<Vec<u8>, E> {
    let range = names_range(&mut read)?;
    let mut names = Vec::new();
    let mut at = range.start;
    while at < range.end {
        let len = usize::try_from(range.end - at).map_or(PIECE, |rest| rest.min(PIECE));
        names.try_reserve(len).map_err(|_| Error::NoMemory)?;
        let done = names.len();
        names.resize(done + len, 0);
        read(at, &mut names[done..])?;
        at += len as u64;
    }
    Ok(names)
}

/// Where the instructions of a program are: in the first segment that is loaded to be executed.
/// r9's programs have only that one.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Code {
    /// The addresses of those that the file has.  Neither they nor their offsets wrap.
    addresses: Range<u64>,
    /// Where the first is in the file.
    offset: u64,
}

impl Code {
    /// Find the instructions in an ELF file, which `read` reads as for [`names_range`].
    pub fn find<E: From<Error>>(
        mut read: impl FnMut(u64, &mut [u8]) -> Result<(), E>,
    ) -> Result<Code, E> {
        let mut header = [0; HEADER_LEN];
        read(0, &mut header)?;
        let (table, count) = segment_table(&header).ok_or(Error::NotElf)?;
        for index in 0..u64::from(count) {
            let at = table.checked_add(index * SEGMENT_LEN as u64).ok_or(Error::NotElf)?;
            let mut bytes = [0; SEGMENT_LEN];
            read(at, &mut bytes)?;
            if u32_at(&bytes, 0) == Some(LOADED)
                && u32_at(&bytes, 4).is_some_and(|flags| flags & EXECUTED != 0)
            {
                return Ok(code(&bytes).ok_or(Error::NotElf)?);
            }
        }
        Err(Error::NotElf.into())
    }

    /// Whether the instruction before `address` is a call, as it is for each address that a call
    /// returns to.  One that can't be read is none.
    pub fn follows_call<E>(
        &self,
        address: u64,
        mut read: impl FnMut(u64, &mut [u8]) -> Result<(), E>,
    ) -> bool {
        let Some(call) = address.checked_sub(CALL_LEN) else { return false };
        if !address.is_multiple_of(CALL_LEN)
            || call < self.addresses.start
            || address > self.addresses.end
        {
            return false;
        }
        let mut word = [0; CALL_LEN as usize];
        read(self.offset + (call - self.addresses.start), &mut word).is_ok()
            && is_call(u32::from_le_bytes(word))
    }
}

/// The length of an instruction of aarch64, which a call is.
pub(crate) const CALL_LEN: u64 = 4;

/// Whether the instruction `word` of aarch64 is `bl` or `blr`.
pub fn is_call(word: u32) -> bool {
    word >> 26 == 0b100101 || word & 0xffff_fc1f == 0xd63f_0000
}

/// Where the program headers start by the ELF header, and how many there are.
fn segment_table(header: &[u8; HEADER_LEN]) -> Option<(u64, u16)> {
    let is_right =
        header.starts_with(MAGIC) && u16::from_le_bytes(array(header, 54)?) as usize == SEGMENT_LEN;
    let table = u64::from_le_bytes(array(header, 32)?);
    is_right.then_some((table, u16::from_le_bytes(array(header, 56)?)))
}

/// The code that a program header is of.
fn code(bytes: &[u8; SEGMENT_LEN]) -> Option<Code> {
    let [offset, start] = [8, 16].map(|at| array(bytes, at).map(u64::from_le_bytes));
    let (offset, start) = (offset?, start?);
    let len = u64::from_le_bytes(array(bytes, 32)?);
    offset.checked_add(len)?;
    Some(Code { addresses: start..start.checked_add(len)?, offset })
}

/// Where the section headers start by the ELF header, how many there are, and which of them is of
/// the names of sections.
fn section_table(header: &[u8; HEADER_LEN]) -> Option<(u64, u16, u16)> {
    let count = u16::from_le_bytes(array(header, 60)?);
    if !header.starts_with(MAGIC)
        || count > 0 && u16::from_le_bytes(array(header, 58)?) as usize != SECTION_LEN
    {
        return None;
    }
    let table = u64::from_le_bytes(array(header, 40)?);
    Some((table, count, u16::from_le_bytes(array(header, 62)?)))
}

/// Where the section header `index` is in the file.
fn place(table: u64, index: u16) -> Option<u64> {
    table.checked_add(u64::from(index) * SECTION_LEN as u64)
}

fn section(bytes: &[u8; SECTION_LEN]) -> Option<Section> {
    let start = u64::from_le_bytes(array(bytes, 24)?);
    let end = start.checked_add(u64::from_le_bytes(array(bytes, 32)?))?;
    Some(Section { name: u32_at(bytes, 0)?, kind: u32_at(bytes, 4)?, range: start..end })
}

#[cfg(test)]
mod tests;
