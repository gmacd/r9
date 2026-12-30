//! The header block.

use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};
use core::ops::Range;

use crate::{BLOCK, Kind, Member, padding};

const NAME: Range<usize> = 0..100;
const MODE: Range<usize> = 100..108;
const USER_NUMBER: Range<usize> = 108..116;
const GROUP_NUMBER: Range<usize> = 116..124;
const SIZE: Range<usize> = 124..136;
const MTIME: Range<usize> = 136..148;
const SUM: Range<usize> = 148..156;
const KIND: usize = 156;
const MAGIC: Range<usize> = 257..265;
const USER: Range<usize> = 265..297;
const GROUP: Range<usize> = 297..329;
const PREFIX: Range<usize> = 345..500;

/// The magic of POSIX's format with its version.
const USTAR: &[u8; 8] = b"ustar\x0000";

/// The first byte of a size that isn't in octal.
const BINARY: u8 = 0x80;

/// The bits of a mode for the kind of file, and those of a directory.
const TYPE_BITS: u64 = 0o170000;
const TYPE_DIRECTORY: u64 = 0o040000;

/// How headers are written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Format {
    /// Whether it is POSIX's, with the names of the owners, and room for longer names.
    pub is_posix: bool,
    pub user_number: u32,
    pub group_number: u32,
}

/// The blocks before the bytes of `member`, or `None` when its name is too long for `format`.
pub fn header(member: &Member, format: &Format) -> Option<Vec<u8>> {
    let mut name = member.name.clone();
    if member.kind == Kind::Directory && !name.ends_with('/') {
        name.push('/');
    }
    if let Some((prefix, name)) = split(&name, format.is_posix) {
        return Some(block(member, prefix, name, format, None).to_vec());
    }
    if !format.is_posix {
        return None;
    }
    let record = record("path", &name);
    let short = &name[name.ceil_char_boundary(name.len() - NAME.len())..];
    let extra = Member { kind: Kind::File, size: record.len() as u64, ..member.clone() };
    let mut blocks = block(&extra, "", short.trim_end_matches('/'), format, Some(b'x')).to_vec();
    blocks.extend(record.as_bytes());
    blocks.resize(blocks.len() + padding(extra.size), 0);
    blocks.extend(block(member, "", short, format, None));
    Some(blocks)
}

/// A line of a POSIX extended header.  The length in front counts itself.
fn record(key: &str, value: &str) -> String {
    let rest = key.len() + value.len() + 3;
    let mut len = rest;
    while len != rest + format!("{len}").len() {
        len = rest + format!("{len}").len();
    }
    format!("{len} {key}={value}\n")
}

/// The two parts of `name` for the header, the first of them empty for a short name.
fn split(name: &str, is_posix: bool) -> Option<(&str, &str)> {
    if name.len() <= NAME.len() {
        return Some(("", name));
    }
    let is_fitting = |at: usize| (1..=PREFIX.len()).contains(&at) && at + 1 < name.len();
    let mut slashes = name.rmatch_indices('/').map(|(at, _)| at);
    let at = slashes.find(|&at| is_fitting(at)).filter(|_| is_posix)?;
    (name.len() - at - 1 <= NAME.len()).then(|| (&name[..at], &name[at + 1..]))
}

fn block(
    member: &Member,
    prefix: &str,
    name: &str,
    format: &Format,
    kind: Option<u8>,
) -> [u8; BLOCK] {
    let mut block = [0; BLOCK];
    let mut put = |field: Range<usize>, text: &str| {
        block[field][..text.len()].copy_from_slice(text.as_bytes());
    };
    put(NAME, name);
    put(MODE, &format!("{:07o}", member.mode & 0o777));
    put(USER_NUMBER, &format!("{:07o}", format.user_number));
    put(GROUP_NUMBER, &format!("{:07o}", format.group_number));
    put(MTIME, &format!("{:011o}", member.mtime));
    if format.is_posix {
        put(PREFIX, prefix);
        for (field, owner) in [(USER, &member.user), (GROUP, &member.group)] {
            put(field, &owner[..owner.floor_char_boundary(USER.len() - 1)]);
        }
    }
    let octal = format!("{:011o}", member.size);
    if octal.len() < SIZE.len() {
        put(SIZE, &octal);
    } else {
        block[SIZE.end - 8..SIZE.end].copy_from_slice(&member.size.to_be_bytes());
        block[SIZE.start] = BINARY;
    }
    if format.is_posix {
        block[MAGIC].copy_from_slice(USTAR);
    }
    block[KIND] = kind.unwrap_or(if member.kind == Kind::Directory { b'5' } else { b'0' });
    let sum = format!("{:06o}\0 ", sums(&block).0);
    block[SUM].copy_from_slice(sum.as_bytes());
    block
}

/// The sum of the bytes of `block`, with blanks for the sum in it, and the same of the bytes as
/// signed numbers, which some old programs wrote.
fn sums(block: &[u8; BLOCK]) -> (u32, i32) {
    let bytes =
        block.iter().enumerate().map(|(i, &byte)| if SUM.contains(&i) { b' ' } else { byte });
    bytes.fold((0, 0), |(sum, signed), byte| {
        (sum + u32::from(byte), signed + i32::from(byte.cast_signed()))
    })
}

/// A header block of an archive whose sum is right.
pub struct Header<'a>(&'a [u8; BLOCK]);

impl<'a> Header<'a> {
    pub fn new(block: &'a [u8; BLOCK]) -> Option<Header<'a>> {
        let sum = octal(&block[SUM])?;
        let (unsigned, signed) = sums(block);
        let is_right = sum == u64::from(unsigned) || u64::try_from(signed) == Ok(sum);
        is_right.then_some(Header(block))
    }

    pub fn kind(&self) -> u8 {
        self.0[KIND]
    }

    /// The size, or `None` when it is no number or too large.
    pub fn size(&self) -> Option<u64> {
        let field = &self.0[SIZE];
        if field[0] == BINARY {
            let size = field[1..]
                .iter()
                .try_fold(0u64, |size, &byte| Some(size.checked_mul(256)? + u64::from(byte)));
            return size.filter(|&size| i64::try_from(size).is_ok());
        }
        if is_blank(field) { Some(0) } else { octal(field) }
    }

    /// Whether no bytes follow, whatever the size is.  A directory of another kind than its own,
    /// such as GNU's with a list of its files, has bytes.
    pub fn is_alone(&self) -> bool {
        matches!(self.kind(), b'1' | b'2' | b's' | b'5')
    }

    /// The member that the header describes, with `name` and `size` in place of its own.
    pub fn member(&self, name: String, size: u64) -> Member {
        let mode = octal(&self.0[MODE]).unwrap_or(0);
        let kind = match self.kind() {
            _ if name.ends_with('/') || mode & TYPE_BITS == TYPE_DIRECTORY => Kind::Directory,
            b'5' => Kind::Directory,
            0 | b'0' | b'7' => Kind::File,
            b'1' => Kind::Other("link"),
            b'2' | b's' => Kind::Other("symbolic link"),
            b'3' | b'4' => Kind::Other("device"),
            b'6' => Kind::Other("pipe"),
            _ => Kind::Other("member of an unknown kind"),
        };
        let owner = |field| if self.is_ustar() { text(&self.0[field]) } else { String::new() };
        Member {
            name,
            kind,
            mode: mode as u32 & 0o777,
            size: if kind == Kind::Directory { 0 } else { size },
            mtime: octal(&self.0[MTIME]).map_or(0, |time| time.try_into().unwrap_or(u32::MAX)),
            user: owner(USER),
            group: owner(GROUP),
        }
    }

    pub fn name(&self) -> String {
        let name = text(&self.0[NAME]);
        if self.0[MAGIC][..6] != USTAR[..6] || self.0[PREFIX.start] == 0 {
            return name;
        }
        text(&self.0[PREFIX]) + "/" + &name
    }

    /// Whether the header has the names of the owners, as POSIX's and GNU's have.
    fn is_ustar(&self) -> bool {
        self.0[MAGIC].starts_with(b"ustar")
    }
}

/// The text of a field, which ends at a zero byte or with the field.
pub fn text(field: &[u8]) -> String {
    let len = field.iter().position(|&byte| byte == 0).unwrap_or(field.len());
    String::from_utf8_lossy(&field[..len]).into_owned()
}

fn is_blank(field: &[u8]) -> bool {
    field.iter().all(|byte| matches!(byte, b' ' | 0))
}

/// The octal number of a field, after blanks or zero bytes and up to one.
fn octal(field: &[u8]) -> Option<u64> {
    let start = field.iter().position(|byte| !matches!(byte, b' ' | 0))?;
    let digits = field[start..].split(|byte| matches!(byte, b' ' | 0)).next()?;
    digits.iter().try_fold(0u64, |number, &byte| {
        let digit = byte.checked_sub(b'0').filter(|&digit| digit < 8)?;
        number.checked_mul(8)?.checked_add(digit.into())
    })
}

/// The empty blocks that end an archive whose length was a multiple of [`crate::RECORD`] and `len`
/// bytes, up to such a length again.
pub fn end(len: u64) -> Vec<u8> {
    let used = (len % crate::RECORD as u64) as usize;
    let count = (used + 2 * BLOCK).next_multiple_of(crate::RECORD) - used;
    vec![0; count]
}
