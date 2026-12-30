use alloc::string::{String, ToString};
use alloc::vec::Vec;
use alloc::{format, vec};
use std::process::{Command, Stdio};
use std::{env, fs};

use command::Error;

use crate::header::Header;
use crate::*;

const POSIX: Format = Format { is_posix: true, user_number: 0, group_number: 0 };

/// An archive in memory, which gives at most `piece` bytes at once.
struct Bytes<'a> {
    bytes: &'a [u8],
    piece: usize,
    can_skip: bool,
}

impl Source for Bytes<'_> {
    fn read(&mut self, buf: &mut [u8]) -> Result<usize, Error> {
        let len = buf.len().min(self.piece).min(self.bytes.len());
        let (now, rest) = self.bytes.split_at(len);
        buf[..len].copy_from_slice(now);
        self.bytes = rest;
        Ok(len)
    }

    fn skip(&mut self, count: u64) -> Result<bool, Error> {
        if self.can_skip {
            self.bytes = self.bytes.get(count as usize..).unwrap_or(&[]);
        }
        Ok(self.can_skip)
    }
}

fn file(name: &str, size: u64) -> Member {
    Member {
        name: name.into(),
        kind: Kind::File,
        mode: 0o644,
        size,
        mtime: 1_700_000_000,
        user: "glenda".into(),
        group: "sys".into(),
    }
}

fn directory(name: &str) -> Member {
    Member { kind: Kind::Directory, mode: 0o755, ..file(name, 0) }
}

/// The archive of `members` with their bytes, and its end.
fn archive(members: &[(Member, &[u8])]) -> Vec<u8> {
    let mut archive = Vec::new();
    for (member, bytes) in members {
        archive.extend(header(member, &POSIX).expect("a header"));
        archive.extend_from_slice(bytes);
        archive.resize(archive.len().next_multiple_of(BLOCK), 0);
    }
    archive.extend(end(archive.len() as u64));
    assert!(archive.len().is_multiple_of(RECORD));
    archive
}

/// Members with their bytes.
type Found = Vec<(Member, Vec<u8>)>;

/// The members of `archive` with their bytes, and whether it had its end, or the error.
fn members(archive: &[u8], piece: usize, skips_damage: bool) -> Result<(Found, bool), String> {
    let mut reader = Reader::new(Bytes { bytes: archive, piece, can_skip: false }, skips_damage);
    let mut found = Vec::new();
    while let Some(member) = reader.next_member().map_err(|err| err.as_str().to_string())? {
        let mut bytes = Vec::new();
        let mut buf = [0; 700];
        loop {
            match reader.read(&mut buf).map_err(|err| err.as_str().to_string())? {
                0 => break,
                len => bytes.extend_from_slice(&buf[..len]),
            }
        }
        found.push((member, bytes));
    }
    Ok((found, reader.has_end()))
}

/// `archive` with `text` at `at` of its first header, and the sum made right.
fn changed(archive: &[u8], at: usize, text: &[u8]) -> Vec<u8> {
    let mut archive = archive.to_vec();
    archive[at..at + text.len()].copy_from_slice(text);
    archive[148..156].fill(b' ');
    let sum: u32 = archive[..BLOCK].iter().map(|&byte| u32::from(byte)).sum();
    archive[148..156].copy_from_slice(format!("{sum:06o}\0 ").as_bytes());
    archive
}

/// A member of the kind `kind` in front of others.
fn special(kind: u8, bytes: &[u8]) -> Vec<u8> {
    let mut special = header(&file("special", bytes.len() as u64), &POSIX).expect("a header");
    special = changed(&special, 156, &[kind]);
    special.extend_from_slice(bytes);
    special.resize(special.len().next_multiple_of(BLOCK), 0);
    special
}

#[test]
fn what_is_written_is_read_again() {
    let bytes = vec![b'x'; 1300];
    let deep = format!("{}/{}", "d".repeat(100), "f".repeat(100));
    let longest = format!("{}/{}", "d".repeat(155), "f".repeat(100));
    let too_long = format!("{}/{}", "d".repeat(156), "f".repeat(100));
    let one_part = "é".repeat(80);
    let names = ["a", "b c/é", &deep, &longest, &too_long, &one_part, &"n".repeat(100)];
    let mut written: Vec<(Member, &[u8])> = Vec::new();
    for (i, name) in names.iter().enumerate() {
        let size = [0, 1, 511, 512, 513, 1300][i % 6];
        written.push((file(name, size as u64), &bytes[..size]));
        written.push((directory(name), &[]));
    }
    let archive = archive(&written);
    for (_, member) in written.iter_mut().enumerate().filter(|(i, _)| i % 2 == 1) {
        member.0.name.push('/');
    }
    for piece in if cfg!(miri) { &[700][..] } else { &[1, 100, 512, 5000] } {
        let (found, has_end) = members(&archive, *piece, false).expect("an archive");
        assert!(has_end);
        assert_eq!(found.len(), written.len());
        for ((member, bytes), wanted) in found.iter().zip(&written) {
            assert_eq!((member, &bytes[..]), (&wanted.0, wanted.1));
        }
    }
}

#[test]
fn a_header_is_as_the_format_says() {
    let format = Format { user_number: 8, group_number: 0o7777777, ..POSIX };
    let block = header(&file("dir/a", 0o1234), &format).expect("a header");
    assert_eq!(block.len(), BLOCK);
    for (at, text) in [
        (0, &b"dir/a\0"[..]),
        (100, b"0000644\0"),
        (108, b"0000010\0"),
        (116, b"7777777\0"),
        (124, b"00000001234\0"),
        (136, b"14524770400\0"),
        (156, b"0\0"),
        (257, b"ustar\x0000glenda\0"),
        (297, b"sys\0"),
        (345, b"\0"),
    ] {
        assert_eq!(&block[at..at + text.len()], text, "at {at}");
    }
    let sum: u32 = block.iter().map(|&byte| u32::from(byte)).sum::<u32>();
    let own: u32 = block[148..156].iter().map(|&byte| u32::from(byte)).sum();
    assert_eq!(block[148..156], *format!("{:06o}\0 ", sum - own + 8 * 32).as_bytes());
}

/// Names at the limits of the two fields take one block, and others an extended header.  All are
/// read again as they were.
#[test]
fn names_at_the_limits() {
    let part = |len: usize| "n".repeat(len);
    for (name, blocks) in [
        (part(100), 1),
        (part(101), 3),
        (format!("{}/{}", part(155), part(100)), 1),
        (format!("{}/{}", part(156), part(100)), 3),
        (format!("{}/{}", part(155), part(101)), 3),
        (format!("/{}", part(100)), 3),
        (format!("{}/", part(100)), 3),
        (format!("{}/", part(99)), 1),
    ] {
        let made = header(&file(&name, 0), &POSIX).expect("a header");
        assert_eq!(made.len(), blocks * BLOCK, "{name}");
        assert_eq!(members(&made, 512, false).expect("an archive").0[0].0.name, name);
    }
}

#[test]
fn what_has_no_room_or_no_place_is_left_out() {
    for (owner, wanted) in [("é".repeat(20), "é".repeat(15)), ("u".repeat(32), "u".repeat(31))] {
        let member = Member { mode: 0o100644, user: owner.clone(), group: owner, ..file("a", 0) };
        let made = header(&member, &POSIX).expect("a header");
        assert_eq!(&made[100..108], b"0000644\0");
        let found = &members(&made, 512, false).expect("an archive").0[0].0;
        assert_eq!((&found.user, &found.group), (&wanted, &wanted));
    }
    let good = archive(&[(file("a", 0), b"")]);
    let gnu = changed(&changed(&good, 345, b"12345"), 257, b"ustar  \0");
    assert_eq!(&*members(&gnu, 512, false).expect("an archive").0[0].0.name, "a");
    let blank = changed(&good, 124, b"            ");
    assert_eq!(members(&blank, 512, false).expect("an archive").0.len(), 1);
}

/// An old header has no names of owners and no room for a long name.
#[test]
fn the_old_format() {
    let old = Format { is_posix: false, ..POSIX };
    let block = header(&file(&"n".repeat(100), 0), &old).expect("a header");
    assert!(block[257..].iter().all(|&byte| byte == 0));
    let (found, _) = members(&block, 512, false).expect("an archive");
    assert_eq!((&*found[0].0.name, &*found[0].0.user), (&*"n".repeat(100), ""));
    assert_eq!(header(&file(&"n".repeat(101), 0), &old), None);
    assert_eq!(header(&directory(&"n".repeat(100)), &old), None);
    assert_eq!(header(&file(&format!("d/{}", "n".repeat(99)), 0), &old), None);
}

#[test]
fn sizes_that_are_not_octal() {
    for size in [0o77777777777, 0o100000000000, i64::MAX as u64] {
        let block = header(&file("a", size), &POSIX).expect("a header");
        let block = block.first_chunk().expect("a block");
        assert_eq!(Header::new(block).expect("a good sum").size(), Some(size));
        assert_eq!(block[124] == 0x80, size > 0o77777777777);
    }
    let good = archive(&[(file("a", 1), b"a")]);
    let sizes: [(&[u8], &str); 5] = [
        (&[0xff; 12], "bad size in a header"),
        (b"\x80\0\0\0\x80\0\0\0\0\0\0\0", "bad size in a header"),
        (b"\x80\x01\0\0\0\0\0\0\0\0\0\0", "bad size in a header"),
        (b"0000000000x\0", "bad size in a header"),
        (b"00000000019\0", "bad size in a header"),
    ];
    for (size, error) in sizes {
        assert_eq!(members(&changed(&good, 124, size), 512, false), Err(error.into()));
    }
    for size in [b"          1 ", b"1\0junk\0\0\0\0\0\0", b"000000000001"] {
        let (found, _) = members(&changed(&good, 124, size), 512, false).expect("an archive");
        assert_eq!(found[0].1, b"a");
    }
}

#[test]
fn members_of_other_kinds() {
    let good = archive(&[(file("a", 0), b""), (file("b", 0), b"")]);
    for (kind, wanted) in [
        (0, Kind::File),
        (b'7', Kind::File),
        (b'5', Kind::Directory),
        (b'1', Kind::Other("link")),
        (b'2', Kind::Other("symbolic link")),
        (b'3', Kind::Other("device")),
        (b'6', Kind::Other("pipe")),
        (b's', Kind::Other("symbolic link")),
        (b'S', Kind::Other("member of an unknown kind")),
    ] {
        let (found, _) = members(&changed(&good, 156, &[kind]), 512, false).expect("an archive");
        assert_eq!((found[0].0.kind, found.len()), (wanted, 2));
    }
    let (found, _) = members(&changed(&good, 0, b"a/"), 512, false).expect("an archive");
    assert_eq!(found[0].0.kind, Kind::Directory);
    let (found, _) = members(&changed(&good, 100, b"0040755\0"), 512, false).expect("an archive");
    assert_eq!((found[0].0.kind, found[0].0.mode), (Kind::Directory, 0o755));
    for kind in [b"1", b"2", b"s", b"5"] {
        for size in [b"00000001000\0", b"junk\0\0\0\0\0\0\0\0"] {
            let alone = changed(&changed(&good, 124, size), 156, kind);
            assert_eq!(members(&alone, 512, false).expect("an archive").0.len(), 2);
        }
    }
    let listed = archive(&[(file("a", 700), &[b'x'; 700]), (file("b", 0), b"")]);
    for listed in [changed(&listed, 156, b"D"), listed.clone()] {
        let (found, _) = members(&changed(&listed, 0, b"a/"), 512, false).expect("an archive");
        assert_eq!((found[0].0.kind, found[0].0.size), (Kind::Directory, 0));
        assert_eq!(&*found[1].0.name, "b");
    }
}

#[test]
fn what_describes_the_next_member() {
    let rest = archive(&[(file("a", 2), b"xy"), (file("b", 0), b"")]);
    let lines = b"20 path=a/long name\n13 mtime=9.5\n12 uname=ed\n13 comment==\n12 gname=me\n";
    for (extra, wanted) in [
        (special(b'x', lines), ("a/long name", 9, "ed", "me")),
        (special(b'L', b"a/long name\0"), ("a/long name", 1_700_000_000, "glenda", "sys")),
        (special(b'g', lines), ("a", 1_700_000_000, "glenda", "sys")),
        (special(b'K', b"target\0"), ("a", 1_700_000_000, "glenda", "sys")),
    ] {
        let (found, _) = members(&[extra, rest.clone()].concat(), 512, false).expect("an archive");
        let one = &found[0].0;
        assert_eq!((&*one.name, one.mtime, &*one.user, &*one.group), wanted);
        assert_eq!((&*found[0].1, &*found[1].0.name), (&b"xy"[..], "b"));
        assert_eq!(found[1].0.mtime, 1_700_000_000);
    }
    for (time, wanted) in [("-5", 0), ("99999999999", u32::MAX), ("x", 1_700_000_000)] {
        let line = format!("{} mtime={time}\n", time.len() + 10);
        let line = if line.len() == time.len() + 10 { line } else { line.replacen("12", "11", 1) };
        let timed = [special(b'x', line.as_bytes()), rest.clone()].concat();
        assert_eq!(members(&timed, 512, false).expect("an archive").0[0].0.mtime, wanted);
    }
    for empty in [special(b'x', b"8 path=\n"), special(b'L', b"\0")] {
        let (found, _) = members(&[empty, rest.clone()].concat(), 512, false).expect("an archive");
        assert_eq!(&*found[0].0.name, "a");
    }
    let huge = [special(b'x', b"28 size=9223372036854775808\n"), rest.clone()].concat();
    assert_eq!(members(&huge, 512, false), Err("bad size in a header".into()));
    let sparse = [special(b'x', b"22 GNU.sparse.major=1\n"), rest.clone()].concat();
    let (found, _) = members(&sparse, 512, false).expect("an archive");
    assert_eq!(found[0].0.kind, Kind::Other("sparse file"));
    let sized = [special(b'x', b"10 size=2\n"), changed(&rest, 124, &[0xff; 12])].concat();
    assert_eq!(members(&sized, 512, false).expect("an archive").0[0].1, b"xy");
    let nothing = [special(b'g', lines), vec![0; 1024]].concat();
    assert_eq!(members(&nothing, 512, false), Ok((vec![], true)));
    let sized = [special(b'x', b"10 size=2\n"), changed(&rest, 124, b"00000000000\0")].concat();
    assert_eq!(members(&sized, 512, false).expect("an archive").0[0].1, b"xy");
    for bad in
        [&b"path=a\n"[..], b"99 path=a\n", b"3 path=a\n", b"10 path=ab", b"0 ", b"9 path a\n"]
    {
        let bad = [special(b'x', bad), rest.clone()].concat();
        assert_eq!(members(&bad, 512, false), Err("bad extended header".into()));
    }
    let huge = changed(&special(b'x', b""), 124, b"00004000001\0");
    assert_eq!(members(&huge, 512, false), Err("bad extended header".into()));
}

/// A file whose bytes are two whole blocks.
fn archive_of_blocks() -> Vec<u8> {
    archive(&[(file("a", 1024), &[b'x'; 1024])])
}

#[test]
fn archives_that_end_too_early() {
    let archive = archive(&[(file("a", 600), &[b'x'; 600]), (file("b", 0), b"")]);
    let whole = [0, 3, 4];
    for len in (0..=4 * BLOCK).step_by(if cfg!(miri) { 256 } else { 1 }) {
        let result = members(&archive[..len], 512, false);
        if whole.contains(&(len / BLOCK)) && len % BLOCK == 0 {
            assert!(!result.expect("whole members").1);
        } else {
            assert_eq!(result, Err("the archive ends in the middle of a member".into()), "{len}");
        }
    }
    assert!(members(&archive[..5 * BLOCK], 512, false).expect("an archive").1);
    let full = archive_of_blocks();
    for len in (512..1536).step_by(256) {
        assert!(members(&full[..len], 512, false).is_err(), "{len}");
    }
    let alone = special(b'L', b"name");
    assert!(members(&alone, 512, false).is_err());
}

#[test]
fn damage_is_passed_over_when_asked() {
    let good = archive(&[(file("a", 3), b"abc"), (file("b", 0), b"")]);
    let mut bad = good.clone();
    bad[5] = b'x';
    assert_eq!(members(&bad, 512, false), Err("bad checksum in a header".into()));
    let (found, _) = members(&bad, 512, true).expect("the rest");
    assert_eq!((found.len(), &*found[0].0.name), (1, "b"));
    let names = |archive: &[u8]| {
        let mut reader = Reader::new(Bytes { bytes: archive, piece: 512, can_skip: false }, true);
        let mut names = Vec::new();
        while let Some(member) = reader.next_member().expect("the rest") {
            names.push(member.name);
        }
        (names.join(" "), reader.was_damaged())
    };
    assert_eq!(names(&good), ("a b".into(), false));
    assert_eq!(names(&bad), ("b".into(), true));
    let mut holes = vec![b'x'; 2000];
    holes[512..1536].fill(0);
    let holes = archive(&[(file("a", 2000), &holes), (file("b", 2), b"xy"), (file("c", 0), b"")]);
    assert_eq!(names(&holes), ("a b c".into(), false));
    let mut damaged = holes;
    damaged[0] = b'q';
    assert_eq!(names(&damaged), ("b c".into(), true), "zeros in a damaged file");
    for extra in [special(b'x', b"8 path=q\n"), special(b'L', b"q\0")] {
        let lost = [&bad[..512], &extra, &[0; 512], &good].concat();
        assert_eq!(names(&lost), ("a b".into(), true), "the name of a lost header went on");
        let unended = [&good[..], &bad[..512]].concat();
        assert_eq!(names(&unended).1, false, "the end came before the damage");
    }
    let mut again = [&bad[..512], &[0; 512], &good[..1024]].concat();
    let mut reader = Reader::new(Bytes { bytes: &again, piece: 512, can_skip: false }, true);
    while reader.next_member().expect("the rest").is_some() {}
    assert!(!reader.has_end(), "the end was before a good member");
    again.truncate(1024);
    again.extend(&bad[..512]);
    let mut reader = Reader::new(Bytes { bytes: &again, piece: 512, can_skip: false }, true);
    while reader.next_member().expect("the rest").is_some() {}
    assert!(!reader.has_end(), "the end was before more damage");
    let mut last = Reader::new(Bytes { bytes: &bad[..512], piece: 512, can_skip: false }, true);
    assert_eq!((last.next_member(), last.has_end()), (Ok(None), false));
    let ended = [&bad[..512], &[0; 1024]].concat();
    let mut last = Reader::new(Bytes { bytes: &ended, piece: 512, can_skip: false }, true);
    assert_eq!((last.next_member(), last.has_end()), (Ok(None), true));
    let line = b"22 path=of the damaged\n10 size=2\n";
    let line = [b"23".as_slice(), &line[2..]].concat();
    for extra in [special(b'x', &line), special(b'L', b"of the damaged\0")] {
        let archive = [extra, bad.clone()].concat();
        assert_eq!(names(&archive), ("b".into(), true), "the name went to another file");
    }
    assert_eq!(names(&changed(&good, 124, &[0xff; 12])), ("b".into(), true));
    let wrong = [special(b'x', b"99 path=q\n"), good.clone()].concat();
    assert_eq!(names(&wrong), ("a b".into(), true));
    let huge = [changed(&special(b'x', b""), 124, b"00004000001\0"), good.clone()].concat();
    assert_eq!(names(&huge), ("a b".into(), true));
    let high = changed(&good, 0, "é".as_bytes());
    let signed: i32 = (0..BLOCK)
        .map(|i| if (148..156).contains(&i) { 32 } else { i32::from(high[i].cast_signed()) })
        .sum();
    let mut old = high;
    old[148..156].copy_from_slice(format!("{signed:06o}\0 ").as_bytes());
    assert_eq!(&*members(&old, 512, false).expect("an old sum").0[0].0.name, "é");
}

/// Members that aren't read are passed over, by a skip where that can be, and the end is found.
#[test]
fn passing_over_members() {
    let big = vec![1; 3000];
    let one =
        archive(&[(file("a", 3000), &big), (file("b", 512), &big[..512]), (file("c", 0), b"")]);
    for can_skip in [false, true] {
        let mut reader = Reader::new(Bytes { bytes: &one, piece: 512, can_skip }, false);
        let mut names = Vec::new();
        while let Some(member) = reader.next_member().expect("an archive") {
            names.push(member.name);
        }
        assert_eq!(names, ["a", "b", "c"]);
        assert_eq!(reader.end(), (1 + 6 + 1 + 1 + 1) * 512);
        let cut = Bytes { bytes: &one[..3000], piece: 512, can_skip };
        let mut reader = Reader::new(cut, false);
        assert!(reader.next_member().is_ok());
        assert!(reader.next_member().is_err());
        let full = archive_of_blocks();
        let mut reader = Reader::new(Bytes { bytes: &full[..1535], piece: 512, can_skip }, false);
        assert!(reader.next_member().is_ok());
        assert!(reader.next_member().is_err(), "the last byte is missing");
    }
}

#[test]
fn the_end_fills_a_record() {
    for (len, wanted) in [(0, 20), (1, 19), (18, 2), (19, 21), (20, 20)] {
        assert_eq!(end(len * BLOCK as u64).len(), wanted * BLOCK);
    }
}

#[test]
fn names_that_are_asked_for() {
    for (name, asked, wanted) in [
        ("a/b", "a", true),
        ("a/b/", "a/b", true),
        ("./a//b", "a/b/", true),
        ("a/b", "a/b/c", false),
        ("ab", "a", false),
        ("a", ".", true),
        ("/a", "a", false),
        ("a", "/a", false),
        ("/a", "/", true),
    ] {
        assert_eq!(is_asked_for(name, asked), wanted, "{name} {asked}");
    }
}

#[test]
fn where_members_go() {
    for (name, wanted) in [
        ("a/b", Some("a/b")),
        ("./a//b/", Some("a/b")),
        ("/etc/x", Some("etc/x")),
        ("//a", Some("a")),
        ("#c/x", Some("./#c/x")),
        ("/#c", Some("./#c")),
        ("./#c", Some("./#c")),
        ("a/#c", Some("a/#c")),
        ("", Some(".")),
        ("/", Some(".")),
        ("..", None),
        ("a/../../b", None),
        ("a/..", None),
        ("a/..b", Some("a/..b")),
    ] {
        assert_eq!(destination(name, false).as_deref(), wanted, "{name}");
        assert_eq!(destination(name, true).as_deref(), Some(name));
    }
}

#[test]
fn the_letters() {
    let parse = |words: &'static [&str]| {
        let mut args = words.iter().copied();
        Options::parse(&mut args).map(|options| (options, args.collect::<Vec<_>>()))
    };
    let (options, rest) = parse(&["cvf", "a.tar", "x", "y"]).expect("right");
    assert_eq!((options.verb, options.archive), (Verb::Create, Some("a.tar")));
    assert!(options.is_verbose && options.format.is_posix && !options.is_compressed);
    assert_eq!(rest, ["x", "y"]);
    let (options, rest) = parse(&["-xufgkTRsiP", "3", "a.tgz", "4"]).expect("right");
    assert_eq!((options.verb, options.archive, rest.len()), (Verb::Extract, Some("a.tgz"), 0));
    assert_eq!(options.format, Format { is_posix: false, user_number: 3, group_number: 4 });
    assert!(options.is_keeping && options.sets_times && options.is_free);
    assert!(options.skips_damage && options.ignores_errors && options.is_compressed);
    assert!(!parse(&["cf", "a.tgz"]).expect("right").0.is_compressed);
    assert!(parse(&["cPp"]).expect("right").0.format.is_posix);
    assert!(!parse(&["xTm"]).expect("right").0.sets_times);
    for both in [&["cr"], &["rc"]] {
        assert_eq!(parse(both).expect("right").0.verb, Verb::Create);
    }
    for wrong in [
        &[][..],
        &[""],
        &["-"],
        &["f", "a"],
        &["cx"],
        &["tx"],
        &["xr"],
        &["xf"],
        &["cq"],
        &["cu", "x"],
        &["cu", "2097152"],
    ] {
        assert_eq!(parse(wrong), None, "{wrong:?}");
    }
}

/// The host's `tar` reads what this writes, and this reads what the host's writes in its formats.
#[test]
#[cfg_attr(miri, ignore = "runs a program")]
fn the_host_understands() {
    let dir = env::temp_dir().join(format!("tar-test-{}", std::process::id()));
    let _ = fs::remove_dir_all(&dir);
    let names = [
        "short".to_string(),
        "d".repeat(120) + "/x",
        format!("{}/{}", "e".repeat(200), "f".repeat(150)),
    ];
    let bytes = vec![b'q'; 777];
    let written: Vec<_> = names.iter().map(|name| (file(name, 777), &bytes[..])).collect();
    fs::create_dir_all(dir.join("out")).expect("a directory");
    fs::write(dir.join("a.tar"), archive(&written)).expect("an archive");
    let tar = |args: &[&str]| {
        let done = Command::new("tar").args(args).current_dir(&dir).stdin(Stdio::null()).output();
        let done = done.expect("the host has tar");
        assert!(done.status.success() && done.stderr.is_empty(), "{done:?}");
    };
    tar(&["-xf", "a.tar", "-C", "out"]);
    for name in &names {
        assert_eq!(fs::read(dir.join("out").join(name)).expect("the file"), bytes);
    }
    for format in ["v7", "ustar", "gnu", "pax"] {
        let long = &names[if format == "v7" {
            0
        } else if format == "ustar" {
            1
        } else {
            2
        }];
        tar(&["-cf", "b.tar", "-C", "out", &format!("--format={format}"), long]);
        let archive = fs::read(dir.join("b.tar")).expect("an archive");
        let (found, has_end) = members(&archive, 512, false).expect("an archive");
        assert!(has_end);
        let found: Vec<_> = found.iter().map(|(member, bytes)| (&*member.name, bytes)).collect();
        assert!(found == [(&**long, &bytes)], "{format}");
    }
    fs::remove_dir_all(&dir).expect("it was there");
}
