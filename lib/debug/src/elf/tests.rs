use super::*;

/// The place of the table in [`file`].
const TABLE: Range<usize> = 64..69;

/// Where the section headers of [`file`] start.
const SECTIONS: usize = 96;

/// A file by hand: the ELF header, the table's five bytes, the names of the sections, and the
/// headers of an empty section, of `.r9.names` and of the names of the sections.
fn file() -> Vec<u8> {
    let mut bytes = vec![0; SECTIONS + 3 * SECTION_LEN];
    bytes[..6].copy_from_slice(b"\x7fELF\x02\x01");
    bytes[40] = SECTIONS as u8;
    bytes[58..64].copy_from_slice(&[64, 0, 3, 0, 2, 0]);
    bytes[TABLE].copy_from_slice(b"names");
    bytes[72..90].copy_from_slice(b"\0.text\0.r9.names\0\0");
    for (index, name, kind, start, len) in [(1, 7, 1, 64, 5), (2, 1, 3, 72, 18)] {
        let header = &mut bytes[SECTIONS + index * SECTION_LEN..][..SECTION_LEN];
        header[0] = name;
        header[4] = kind;
        header[24] = start;
        header[32] = len;
    }
    bytes
}

/// The error of a read past the end, or of the search.
#[derive(Debug, PartialEq)]
enum Failure {
    Past,
    Search(Error),
}

impl From<Error> for Failure {
    fn from(err: Error) -> Self {
        Failure::Search(err)
    }
}

/// Look for the table in `bytes`.
fn find(bytes: &[u8]) -> Result<Range<u64>, Failure> {
    names_range(|at, buf| {
        let at = usize::try_from(at).map_err(|_| Failure::Past)?;
        let from = bytes.get(at..).and_then(|rest| rest.get(..buf.len()));
        buf.copy_from_slice(from.ok_or(Failure::Past)?);
        Ok(())
    })
}

/// The file with `new` at `at`.
fn with(at: usize, new: &[u8]) -> Vec<u8> {
    let mut bytes = file();
    bytes[at..at + new.len()].copy_from_slice(new);
    bytes
}

#[test]
fn the_table_is_found_by_its_name() {
    let range = find(&file()).unwrap();
    assert_eq!(range, TABLE.start as u64..TABLE.end as u64);
}

#[test]
fn a_file_without_a_table_has_no_names() {
    let none = Err(Failure::Search(Error::NoNames));
    let kind = SECTIONS + SECTION_LEN + 4;
    assert_eq!(find(&with(80, b"x")), none);
    assert_eq!(find(&with(88, b"x")), none);
    assert_eq!(find(&with(60, &[0])), none);
    assert_eq!(find(&with(58, &[0, 0, 0, 0])), none);
    assert_eq!(find(&with(60, &[1])), none);
    assert_eq!(find(&with(kind, &NO_BITS.to_le_bytes())), none);
    let texts = SECTIONS + 2 * SECTION_LEN;
    assert!(find(&with(texts + 32, &[17])).is_ok());
    assert_eq!(find(&with(texts + 32, &[16])), none);
}

#[test]
fn what_is_wrong_is_an_error() {
    let not_elf = Err(Failure::Search(Error::NotElf));
    let table = SECTIONS + SECTION_LEN;
    let big = u64::MAX.to_le_bytes();
    assert_eq!(find(&with(0, b"#!/bin")), not_elf);
    assert_eq!(find(&with(4, &[1])), not_elf);
    assert_eq!(find(&with(5, &[2])), not_elf);
    assert_eq!(find(&with(58, &[63])), not_elf);
    assert_eq!(find(&with(40, &big)), not_elf);
    assert_eq!(find(&with(table + 24, &big)), not_elf);
    assert_eq!(find(&with(62, &[3])), Err(Failure::Past));
    let long = (LEN_MAX as u64 + 1).to_le_bytes();
    assert_eq!(find(&with(table + 32, &long)), Err(Failure::Search(Error::BadNames)));
}

#[test]
fn a_damaged_file_does_no_harm() {
    let whole = file();
    for len in 0..whole.len() {
        let _ = find(&whole[..len]);
    }
    assert_eq!(find(&whole[..SECTIONS]), Err(Failure::Past));
    for at in 0..whole.len() {
        for byte in (0..=u8::MAX).step_by(if cfg!(miri) { 85 } else { 1 }) {
            let _ = find(&with(at, &[byte]));
        }
        if at + 8 <= whole.len() {
            for word in [u64::from(u32::MAX), i64::MAX as u64, u64::MAX - 9, u64::MAX] {
                let _ = find(&with(at, &word.to_le_bytes()));
            }
        }
    }
}

#[test]
#[cfg_attr(miri, ignore)]
fn the_search_ends_after_the_most_sections() {
    let mut reads = 0;
    let found = names_range(|at, buf| {
        reads += 1;
        buf.fill(0);
        if at == 0 && buf.len() == HEADER_LEN {
            buf[..6].copy_from_slice(MAGIC);
            buf[40] = 64;
            buf[58..62].copy_from_slice(&[64, 0, 0xff, 0xff]);
        } else if buf.len() == SECTION_LEN {
            buf[32] = 200;
        }
        Ok::<_, Error>(())
    });
    assert_eq!(found, Err(Error::NoNames));
    assert_eq!(reads, 2 + 2 * u32::from(u16::MAX));
}

/// Where the program header of the code is in [`program`], after one of data.
const CODE: usize = HEADER_LEN + SEGMENT_LEN;

/// A file by hand of two segments, whose code is these instructions at 0x10000: `bl`, `nop`,
/// `blr x8`, `br x8`, `b`, `ret`, one that isn't any but has the last byte of a `bl` in its
/// middle, and `bl`.  A `bl` that isn't part of it follows.
fn program() -> Vec<u8> {
    let mut bytes = vec![0; HEADER_LEN + 2 * SEGMENT_LEN];
    bytes[..6].copy_from_slice(MAGIC);
    bytes[32] = HEADER_LEN as u8;
    bytes[54..58].copy_from_slice(&[SEGMENT_LEN as u8, 0, 2, 0]);
    bytes[HEADER_LEN..HEADER_LEN + 8].copy_from_slice(&[1, 0, 0, 0, 6, 0, 0, 0]);
    bytes[CODE..CODE + 8].copy_from_slice(&[1, 0, 0, 0, 5, 0, 0, 0]);
    let start = bytes.len() as u64;
    bytes[CODE + 8..CODE + 16].copy_from_slice(&start.to_le_bytes());
    bytes[CODE + 16..CODE + 24].copy_from_slice(&0x10000u64.to_le_bytes());
    bytes[CODE + 32] = 8 * 4;
    for word in [
        0x9400_0001u32,
        0xd503_201f,
        0xd63f_0100,
        0xd61f_0100,
        0x1400_0001,
        0xd65f_03c0,
        0x0000_9400,
        0x97ff_ffff,
        0x9400_0001,
    ] {
        bytes.extend(word.to_le_bytes());
    }
    bytes
}

/// Read from `bytes`, or fail past their end.
fn reader(bytes: &[u8]) -> impl FnMut(u64, &mut [u8]) -> Result<(), Failure> {
    |at, buf| {
        let from = usize::try_from(at).ok().and_then(|at| bytes.get(at..)?.get(..buf.len()));
        buf.copy_from_slice(from.ok_or(Failure::Past)?);
        Ok(())
    }
}

#[test]
fn a_return_address_follows_a_call() {
    let bytes = program();
    let code = Code::find(reader(&bytes)).unwrap();
    let follow: Vec<u64> = (0..=u64::from(u16::MAX) * 2)
        .filter(|&address| code.follows_call(address, reader(&bytes)))
        .collect();
    assert_eq!(follow, [0x10004, 0x1000c, 0x10020]);
    assert!(!code.follows_call(u64::MAX, reader(&bytes)));
    assert!(!code.follows_call(u64::MAX - 3, reader(&bytes)));
    assert!(!code.follows_call(0x10020, reader(&bytes[..bytes.len() - 5])));
}

#[test]
fn a_file_without_code_is_no_program() {
    let not_elf = Err(Failure::Search(Error::NotElf));
    let find = |at: usize, new: &[u8]| {
        let mut bytes = program();
        bytes[at..at + new.len()].copy_from_slice(new);
        Code::find(reader(&bytes))
    };
    assert!(find(0, &[]).is_ok());
    assert_eq!(find(0, b"#!"), not_elf);
    assert_eq!(find(54, &[55]), not_elf);
    assert_eq!(find(56, &[1]), not_elf);
    assert_eq!(find(CODE, &[2]), not_elf);
    assert_eq!(find(CODE + 4, &[4]), not_elf);
    for at in [32, CODE + 8, CODE + 16, CODE + 32] {
        assert!(find(at, &(u64::MAX - 9).to_le_bytes()).is_err());
    }
    assert_eq!(Code::find(reader(&program()[..CODE])), Err(Failure::Past));
}

#[test]
fn a_damaged_program_does_no_harm() {
    let whole = program();
    for at in 0..whole.len() {
        for new in [&[0xff][..], &[0x7f; 8], &[0xff; 8], &[0]] {
            let mut bytes = whole.clone();
            for (byte, &new) in bytes[at..].iter_mut().zip(new) {
                *byte = new;
            }
            let Ok(code) = Code::find(reader(&bytes)) else { continue };
            for address in [0, 4, 0x10000, 0x10008, code.addresses.start, code.addresses.end] {
                code.follows_call(address, reader(&bytes));
            }
        }
    }
}
