//! Where the table of names is in a program's ELF file, by the file's section headers.

use crate::names::{LEN_MAX, SECTION};
use crate::{Error, array, u32_at};
use core::ops::Range;

/// The length of the ELF header of a 64-bit file.
const HEADER_LEN: usize = 64;

/// The length of a section header of such a file.
const SECTION_LEN: usize = 64;

/// How a 64-bit little-endian ELF file starts.
const MAGIC: &[u8] = b"\x7fELF\x02\x01";

/// The type of a section that has no bytes in the file.
const NO_BITS: u32 = 8;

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
