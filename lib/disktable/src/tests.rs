extern crate std;

use super::*;
use std::{format, string::String, vec::Vec};

const SECTORS: u64 = 32768;

fn part(name: &str, start: u64, end: u64) -> Partition<'_> {
    Partition { name, start, end }
}

fn sector(text: &str) -> Vec<u8> {
    let mut sector = text.as_bytes().to_vec();
    sector.resize(SECTOR_LEN, 0);
    sector
}

/// The example of sd(3), and what a message may look like.
#[test]
fn a_line_says_a_partition() {
    let parse = |line| Partition::parse(line, 242725);
    assert_eq!(parse("part data 0 242725"), Ok(part("data", 0, 242725)));
    assert_eq!(parse("part  fs\t8 9 "), Ok(part("fs", 8, 9)));
    assert_eq!(format!("{}", part("fs", 8, 9)), "part fs 8 9");
    for line in ["", "part", "part fs 8", "part fs 8 9 10", "delpart fs 8 9", "part fs a 9"] {
        assert_eq!(parse(line), Err(ERR_LINE), "{line}");
    }
    for line in ["part fs +8 9", "part fs -1 9", "part fs 8 99999999999999999999", "part fs 0x8 9"]
    {
        assert_eq!(parse(line), Err(ERR_LINE), "{line}");
    }
    for line in ["part fs 8 8", "part fs 9 8", "part fs 0 242726", "part fs 242725 242726"] {
        assert_eq!(parse(line), Err(ERR_RANGE), "{line}");
    }
}

#[test]
fn a_name_is_a_plain_file_name() {
    let longest = "a".repeat(NAME_MAX);
    for name in ["fs", "9fat", "dos.1", "a-b_c", "data", &longest] {
        assert!(is_name(name), "{name}");
    }
    let too_long = "a".repeat(NAME_MAX + 1);
    for name in ["", ".", "..", "ctl", "raw", "a/b", "a b", "é", "a\n", &too_long] {
        assert!(!is_name(name), "{name}");
    }
}

#[test]
fn partitions_touch_but_do_not_overlap() {
    let middle = part("a", 5, 10);
    for (start, end, want) in
        [(0, 5, false), (10, 12, false), (0, 6, true), (9, 12, true), (6, 7, true), (0, 99, true)]
    {
        assert_eq!(middle.overlaps(&part("b", start, end)), want);
        assert_eq!(part("b", start, end).overlaps(&middle), want);
    }
}

#[test]
fn a_table_is_read_from_its_sector() {
    let text = "part fs 8 100\npart swap 100 200\n";
    let bytes = sector(text);
    let table = Table::decode(&bytes, SECTORS).unwrap();
    assert_eq!(table.partitions(), [part("fs", 8, 100), part("swap", 100, 200)]);
    assert_eq!(table.encode().unwrap()[..], bytes);

    let unended = sector("part fs 8 100");
    assert_eq!(Table::decode(&unended, SECTORS).unwrap().partitions(), [part("fs", 8, 100)]);
}

#[test]
fn a_sector_without_a_table_has_no_partitions() {
    for bytes in [&[][..], &[0; SECTOR_LEN], b"r9diskfs", b"partition", b"part"] {
        assert_eq!(Table::decode(bytes, SECTORS), Ok(Table::new(SECTORS)));
    }
}

#[test]
fn a_table_is_good_as_a_whole() {
    let decode = |text: &str| Table::decode(&sector(text), SECTORS).map(|table| table.count);
    assert_eq!(decode("part a 8 9\nnonsense\n"), Err(ERR_LINE));
    assert_eq!(decode("part a 8 9\n\npart b 9 10\n"), Err(ERR_LINE));
    assert_eq!(decode("part a 8 9\npart a 9 10\n"), Err(ERR_SAME));
    assert_eq!(decode("part a 8 10\npart b 9 11\n"), Err(ERR_OVERLAP));
    assert_eq!(decode("part data 0 32768\n"), Err(ERR_NAME));
    assert_eq!(decode("part a 8 32769\n"), Err(ERR_RANGE));
    let lines = |count: usize| -> String {
        (0..count).map(|n| format!("part p{n} {} {}\n", n + 8, n + 9)).collect()
    };
    assert_eq!(decode(&lines(COUNT_MAX)), Ok(COUNT_MAX));
    assert_eq!(decode(&lines(COUNT_MAX + 1)), Err(ERR_COUNT));
}

#[test]
fn partitions_are_laid_out_in_order() {
    let mut table = Table::new(SECTORS);
    table.append("a", Some(3)).unwrap();
    table.append("b", Some(8)).unwrap();
    assert_eq!(table.append("huge", Some(u64::MAX)), Err(ERR_RANGE));
    table.append("c", None).unwrap();
    assert_eq!(table.append("d", None), Err(ERR_RANGE));
    let want = [part("a", 8, 11), part("b", 16, 24), part("c", 24, SECTORS)];
    assert_eq!(table.partitions(), want);
    assert_eq!(Table::new(8).append("a", None), Err(ERR_RANGE));
}

#[test]
fn a_size_has_a_unit() {
    for (text, size) in [("512", 512), ("32K", 32768), ("3m", 3 << 20), ("2G", 2 << 30)] {
        assert_eq!(parse_size(text), Some(size), "{text}");
    }
    for bad in ["", "K", "1T", "-1", "+1", "1.5M", "1é", "17179869184G"] {
        assert_eq!(parse_size(bad), None, "{bad}");
    }
}

/// The longest table there can be fits its sector.
#[test]
fn every_table_can_be_written() {
    let names: Vec<String> =
        (0..COUNT_MAX).map(|n| format!("{n}{}", "x".repeat(NAME_MAX - 1))).collect();
    let mut table = Table::new(u64::MAX);
    for (n, name) in names.iter().enumerate() {
        let end = u64::MAX - (COUNT_MAX - 1 - n) as u64;
        table.add(part(name, end - 1, end)).unwrap();
    }
    let sector = table.encode().unwrap();
    assert_eq!(Table::decode(&sector, u64::MAX), Ok(table));
}

/// Any bytes give a table or an error, and a table that comes out goes back in.
#[test]
fn any_sector_is_read_without_a_panic() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = move |below: usize| {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        (seed >> 11) as usize % below
    };
    const ODD: &[u8] = b"part 0123456789\n\0\xff.-xyz";
    let good = sector("part fs 8 100\npart swap 100 200\npart other 300 32768\n");
    let runs = if cfg!(miri) { 200 } else { 200_000 };
    let mut tables = 0;
    for _ in 0..runs {
        let mut bytes = good.clone();
        for _ in 0..random(4) {
            let at = random(60);
            bytes[at] = ODD[random(ODD.len())];
        }
        bytes.truncate([SECTOR_LEN, random(70)][random(2)]);
        if let Ok(table) = Table::decode(&bytes, SECTORS) {
            tables += usize::from(table.count > 0);
            let again = table.encode().unwrap();
            assert_eq!(Table::decode(&again, SECTORS), Ok(table));
        }
    }
    assert!(tables > runs / 20, "{tables} tables");
}
