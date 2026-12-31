//! Where the calls of a program are in the source, for the [table](debug::names) that it carries.
//!
//! The compiler puts small functions into those that call them, and most of these are of Rust's
//! library.  Its own place for a call is then a line of the library, which says little, and that of
//! a small function of ours is in another one than the stack names.  So a call has the outermost
//! place that is in this tree.  It has none when the whole function isn't, or when the compiler
//! gives no line.

use crate::Result;
use addr2line::Context;
use addr2line::gimli::{self, DwarfSections, EndianSlice, LittleEndian};
use debug::names::{BLOCK_LEN, NEAR_BACK, NEAR_LINES, ROW_FAR, ROW_FILE, ROW_NEAR, ROW_NONE};
use object::{Object, ObjectSection, SectionKind};
use std::{borrow::Cow, collections::HashMap, path::Component, path::Path, path::PathBuf};

/// The length of an instruction.
const INSTRUCTION: usize = 4;

/// How many rows a block has.
const BLOCK_ROWS: usize = 32;

/// The file and the line of a call.
pub type Place = (String, u32);

/// A call of a program.
#[derive(Clone, Debug, PartialEq)]
pub struct Call {
    pub address: u64,
    pub place: Option<Place>,
}

/// The calls in the text of the ELF file `elf`, in the order of their addresses, with the paths of
/// their files from the directory `tree` on.
pub fn calls(elf: &[u8], tree: &Path) -> Result<Vec<Call>> {
    let elf = object::File::parse(elf)?;
    let section = |id: gimli::SectionId| -> std::result::Result<Cow<[u8]>, object::Error> {
        elf.section_by_name(id.name())
            .map_or(Ok(Cow::default()), |section| section.data().map(Cow::from))
    };
    let sections = DwarfSections::load(section)?;
    let context =
        Context::from_dwarf(sections.borrow(|bytes| EndianSlice::new(bytes, LittleEndian)))?;
    let mut calls = Vec::new();
    for section in elf.sections().filter(|section| section.kind() == SectionKind::Text) {
        for (at, word) in
            (section.address()..).step_by(INSTRUCTION).zip(section.data()?.as_chunks().0)
        {
            if debug::is_call(u32::from_le_bytes(*word)) {
                calls.push(Call { address: at, place: place(&context, at, tree)? });
            }
        }
    }
    calls.sort_by_key(|call| call.address);
    Ok(calls)
}

/// The outermost place of the instruction at `address` in a file below `tree`.
fn place(
    context: &Context<EndianSlice<LittleEndian>>,
    address: u64,
    tree: &Path,
) -> Result<Option<Place>> {
    let mut found = None;
    let mut frames = context.find_frames(address).skip_all_loads()?;
    while let Some(frame) = frames.next()? {
        let Some(location) = frame.location else { continue };
        if let (Some(file), Some(line)) = (location.file, location.line)
            && let Some(file) = below(tree, Path::new(file))
        {
            found = Some((file, line));
        }
    }
    Ok(found)
}

/// The path of `file` from `tree` on, if it is below that.
fn below(tree: &Path, file: &Path) -> Option<String> {
    let mut plain = PathBuf::new();
    for part in file.components() {
        match part {
            Component::ParentDir => _ = plain.pop(),
            Component::CurDir => {}
            part => plain.push(part),
        }
    }
    Some(plain.strip_prefix(tree).ok()?.to_str()?.to_string())
}

/// The blocks, the files and the rows of a table that counts from `base`.
pub struct Parts {
    pub blocks: Vec<u8>,
    pub files: Vec<u8>,
    pub rows: Vec<u8>,
}

/// The rows for `calls`, which are in the order of their addresses, from `base` on.  One that is in
/// the line of the one before it needs none.
pub fn parts(base: u64, calls: &[Call]) -> Result<Parts> {
    let mut parts = Parts { blocks: Vec::new(), files: Vec::new(), rows: Vec::new() };
    let mut numbers = HashMap::new();
    let mut last: Option<(&Call, u32, Option<u32>)> = None;
    let mut count = 0;
    for call in calls {
        if call.place.as_ref() == last.and_then(|(last, ..)| last.place.as_ref()) {
            continue;
        }
        let offset = call.address.checked_sub(base).ok_or("a call before the first function")?;
        let offset = u32::try_from(offset)?;
        if count % BLOCK_ROWS == 0 {
            for number in [offset, u32::try_from(parts.rows.len())?] {
                parts.blocks.extend(number.to_le_bytes());
            }
            last = None;
        }
        count += 1;
        let (from, line, file) = match last {
            Some((last, line, file)) => (last.address, line, file),
            None => (call.address, 0, None),
        };
        let instructions = u32::try_from((call.address - from) / INSTRUCTION as u64)?;
        last = Some(match &call.place {
            None => {
                parts.rows.push(ROW_NONE);
                number(&mut parts.rows, instructions);
                (call, line, file)
            }
            Some((path, to)) => {
                if path.is_empty() || path.contains(char::is_control) {
                    return Err(format!("a bad path: {path:?}").into());
                }
                let next = u32::try_from(numbers.len())?;
                let own = *numbers.entry(path).or_insert_with(|| {
                    parts.files.extend(path.bytes().chain([0]));
                    next
                });
                if file != Some(own) {
                    parts.rows.push(ROW_FILE);
                    number(&mut parts.rows, own);
                }
                row(&mut parts.rows, instructions, i64::from(*to) - i64::from(line))?;
                (call, *to, Some(own))
            }
        });
    }
    debug_assert!(parts.blocks.len() == count.div_ceil(BLOCK_ROWS) * BLOCK_LEN);
    Ok(parts)
}

/// Add the row that is `instructions` and `lines` further on.
fn row(rows: &mut Vec<u8>, instructions: u32, lines: i64) -> Result<()> {
    let near = u32::try_from(lines + i64::from(NEAR_BACK)).ok();
    let near = near.filter(|&lines| lines < NEAR_LINES.into() && instructions > 0);
    let near = near.and_then(|lines| {
        let kind = (instructions - 1).checked_mul(NEAR_LINES.into())?.checked_add(lines)?;
        u8::try_from(kind.checked_add(ROW_NEAR.into())?).ok()
    });
    if let Some(kind) = near {
        rows.push(kind);
        return Ok(());
    }
    rows.push(ROW_FAR);
    number(rows, instructions);
    number(rows, u32::try_from((lines << 1) ^ (lines >> 63))?);
    Ok(())
}

/// Add `number` in pieces of 7 bits.
fn number(rows: &mut Vec<u8>, mut number: u32) {
    while number >= 0x80 {
        rows.push(number as u8 | 0x80);
        number >>= 7;
    }
    rows.push(number as u8);
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::names;
    use debug::Names;

    fn call(address: u64, file: &str, line: u32) -> Call {
        Call { address, place: Some((file.into(), line)) }
    }

    /// What is written is read again, near and far, forwards and back, over the ends of blocks.
    #[test]
    fn each_call_has_its_place_again() {
        let mut calls = vec![Call { address: 0x1_0000, place: None }];
        let mut address = 0x1_0000;
        for step in 1..500u32 {
            address += u64::from(1 + step * 7 % 40) * 4;
            calls.push(match step % 9 {
                0 => Call { address, place: None },
                1 => call(address, "b.rs", u32::MAX / 2 - step),
                2 | 3 => call(address, "a/é.rs", 100),
                rest => call(address, "a/é.rs", 100 + rest * step % 23),
            });
        }
        let all = names::function(0x1_0000, address - 0x1_0000 + 4, "all");
        let table = names::table(&[all], &calls).unwrap();
        let names = Names::parse(&table).unwrap();
        for call in &calls {
            let found = names.line(call.address).map(|line| (line.file.to_string(), line.line));
            assert_eq!(found, call.place, "{:#x}", call.address);
        }
    }

    #[test]
    fn a_line_near_by_takes_one_byte() {
        let sizes = |instructions, lines| {
            let mut rows = Vec::new();
            row(&mut rows, instructions, lines).unwrap();
            rows.len()
        };
        for (instructions, lines) in [(1, -7), (1, 7), (16, 7), (17, 5)] {
            assert_eq!(sizes(instructions, lines), 1, "{instructions} {lines}");
        }
        for (instructions, lines) in [(0, 0), (1, -8), (1, 8), (17, 6), (18, 0)] {
            assert!(sizes(instructions, lines) > 1, "{instructions} {lines}");
        }
    }

    #[test]
    fn only_files_of_the_tree_have_a_path() {
        let path = |file| below(Path::new("/home/r9"), Path::new(file));
        assert_eq!(path("/home/r9/user/chello/../libc/a.c").as_deref(), Some("user/libc/a.c"));
        assert_eq!(path("/home/r9/./port/src/lib.rs").as_deref(), Some("port/src/lib.rs"));
        for file in ["/rustc/1/library/core/src/lib.rs", "/home/r9x/a.rs", "a.rs", "/home/r9/../a"]
        {
            assert_eq!(path(file), None, "{file}");
        }
    }

    #[test]
    fn what_a_table_cannot_hold_is_an_error() {
        assert!(parts(8, &[call(4, "a", 1)]).is_err());
        assert!(parts(0, &[call(1 << 32, "a", 1)]).is_err());
        assert!(parts(0, &[call(0, "a\n", 1)]).is_err());
    }
}
