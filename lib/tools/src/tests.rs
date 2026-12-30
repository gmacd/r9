//! What `spike/reference/tools.md` says, tried.  Input is given in blocks of several sizes, as
//! nothing may depend on them.

use alloc::string::{String, ToString};
use alloc::vec::Vec;
use alloc::{format, vec};

use command::{Date, Error, OwnedStat};
use ninep::Stat;

use crate::{cal, chmod, comm, dd, diff, dump, join, split, strings, sum, tail, tr, usage};

/// The lengths of the blocks that input is given in.
const STEPS: [usize; 6] = [1, 2, 3, 5, 16, 100_000];

fn words(line: &str) -> Vec<&str> {
    line.split(' ').filter(|word| !word.is_empty()).collect()
}

fn text(bytes: &[u8]) -> String {
    String::from_utf8_lossy(bytes).into_owned()
}

/// The lines of `text`, one at a time.
fn lines(text: &str) -> impl FnMut(&mut Vec<u8>) -> bool {
    let mut lines = text.lines();
    move |line| {
        line.clear();
        lines.next().map(|next| line.extend(next.bytes())).is_some()
    }
}

fn tail_of(line: &str, input: &str) -> String {
    let (options, _) = tail::Options::parse(words(line).into_iter()).expect(line);
    let results = STEPS.map(|step| {
        let mut out = Vec::new();
        if options.is_from_start {
            let mut skip = tail::Skip::new(options.count, options.unit);
            input.as_bytes().chunks(step).for_each(|block| out.extend(skip.push(block)));
            return text(&out);
        }
        let mut keep = tail::Keep::new(options.count, options.unit);
        input.as_bytes().chunks(step).for_each(|block| keep.push(block).expect("memory"));
        if options.is_reverse {
            keep.reversed().for_each(|line| out.extend([line, b"\n"].concat()));
        } else {
            out.extend(keep.end());
        }
        text(&out)
    });
    assert!(results.iter().all(|result| *result == results[0]), "{line}: {results:?}");
    results[0].clone()
}

#[test]
fn tail_prints_from_the_place() {
    let abc = "a\nb\nc\n";
    for (line, input, output) in [
        ("-2", abc, "b\nc\n"),
        ("-2l", abc, "b\nc\n"),
        ("-n2", abc, "b\nc\n"),
        ("-n 2", abc, "b\nc\n"),
        ("-n -2", abc, "b\nc\n"),
        ("-n +2", abc, "b\nc\n"),
        ("+2", abc, "b\nc\n"),
        ("+1", abc, abc),
        ("+0", abc, abc),
        ("+4", abc, ""),
        ("+9", abc, ""),
        ("-0", abc, ""),
        ("-3", abc, abc),
        ("-4", abc, abc),
        ("-1", "a\nb", "b"),
        ("-1", "a\n\n", "\n"),
        ("-1", "", ""),
        ("-3c", abc, "\nc\n"),
        ("-c3", abc, "\nc\n"),
        ("-c 9", abc, abc),
        ("+4c", abc, "c\n"),
        ("+0c", abc, abc),
        ("-c +9", abc, ""),
        ("-0c", abc, ""),
        ("-r", abc, "c\nb\na\n"),
        ("-r", "a\nb", "b\na\n"),
        ("-r", "a\n\nb\n", "b\n\na\n"),
        ("-r", "\n", "\n"),
        ("-r", "", ""),
        ("-2r", abc, "c\nb\n"),
        ("-r -n 2", abc, "c\nb\n"),
        ("-0r", abc, ""),
    ] {
        assert_eq!(tail_of(line, input), output, "{line} {input:?}");
    }
}

/// What isn't wanted any more is dropped now and then, and the end stays right.
#[test]
#[cfg_attr(miri, ignore = "slow")]
fn tail_drops_what_is_not_wanted() {
    let input: String = (0..40_000).map(|n| format!("{n}\n")).collect();
    let lines: Vec<&str> = input.lines().collect();
    for count in [1, 10, 39_999, 40_000, 40_001] {
        let end = lines[lines.len().saturating_sub(count)..].join("\n") + "\n";
        let mut keep = tail::Keep::new(count as u64, tail::Unit::Lines);
        let mut most = 0;
        for block in input.as_bytes().chunks(8192) {
            keep.push(block).expect("memory");
            most = most.max(keep.end().len());
        }
        assert!(keep.end() == end.as_bytes(), "{count} lines");
        assert!(count > 10 || most < 1000);
    }
    let bytes = tail_of("-c 70000", &input);
    assert!(bytes == input[input.len() - 70_000..]);
    let many: String = (0..50_000).map(|n| format!("{n}\n")).collect();
    let last = |count| (50_000 - count..50_000).map(|n| format!("{n}\n")).collect::<String>();
    assert_eq!(tail_of("", &many), last(10));
    assert_eq!(tail_of("-30000", &many), last(30_000));
    assert_eq!(tail_of("-2b", &many), many[many.len() - 2048..]);
    assert_eq!(tail_of("+2b", &many), many[2048..]);
}

#[test]
fn tail_knows_when_it_has_enough() {
    for (count, unit, input, is_full) in [
        (2, tail::Unit::Lines, "a\nb\n", false),
        (2, tail::Unit::Lines, "\nb\nc", true),
        (2, tail::Unit::Lines, "x\nb\nc\n", true),
        (3, tail::Unit::Bytes, "ab", false),
        (3, tail::Unit::Bytes, "abc", true),
    ] {
        let mut keep = tail::Keep::new(count, unit);
        keep.push(input.as_bytes()).expect("memory");
        assert_eq!(keep.is_full(), is_full, "{count} {unit:?} {input:?}");
    }
}

#[test]
fn tail_reads_its_command_line() {
    let parse = |line| tail::Options::parse(words(line).into_iter());
    for (line, is_follow, file) in [
        ("-f x", true, Some("x")),
        ("+0f x", true, Some("x")),
        ("-5f", true, None),
        ("-5 -f -- -x", true, Some("-x")),
        ("-n5 -", false, Some("-")),
        ("-fn 5 x", true, Some("x")),
    ] {
        let (options, found) = parse(line).expect(line);
        assert_eq!((options.is_follow, found), (is_follow, file), "{line}");
    }
    for line in [
        "-x",
        "+x",
        "-5x",
        "-5lx",
        "-5lrf",
        "-n",
        "-n x",
        "-c",
        "-n 5l",
        "-1 -2",
        "-1 -n 2",
        "-fr",
        "+1r",
        "-5cr",
        "-r -c 5",
        "a b",
        "-99999999999999999999",
        "-99999999999999999b",
    ] {
        assert_eq!(parse(line), None, "{line}");
    }
}

fn tr_bytes(args: &[&str], input: &[u8]) -> Vec<u8> {
    let results = STEPS.map(|step| {
        let mut translator = tr::parse(args.iter().copied()).expect("a command line");
        let mut out = Vec::new();
        for block in input.chunks(step) {
            translator.push(block, &mut out).expect("memory");
        }
        translator.finish(&mut out);
        out
    });
    assert!(results.iter().all(|result| *result == results[0]), "{args:?}: {results:?}");
    results[0].clone()
}

#[test]
fn tr_translates_deletes_and_squeezes() {
    for (args, input, output) in [
        (&["a-z", "A-Z"][..], "hello, wörld", "HELLO, WöRLD"),
        (&["abc", "xy"], "aabbcc", "xxyyyy"),
        (&["a-c", "é"], "abcd", "éééd"),
        (&["é", "e"], "été", "ete"),
        (&["aa", "xy"], "a", "x"),
        (&["--", "-a", "x"], "-ab", "xxb"),
        (&["a-", "xy"], "a-b", "xyb"),
        (&["a\\-c", "xyz"], "a-bc", "xybz"),
        (&["a-c-e", "1-5"], "abcdef-", "12345f-"),
        (&["c-a", "x"], "abc", "abx"),
        (&["\\141\\x62\\q\\\\", "1-4"], "abq\\", "1234"),
        (&["\\1012", "xy"], "A2", "xy"),
        (&["\\xz", "12"], "xz", "12"),
        (&["\\x1F600", "x"], "😀", "x"),
        (&["a", "\\"], "a", "\\"),
        (&["\\0", "0"], "a\0b", "a0b"),
        (&["-d", "a-c"], "abcdé", "dé"),
        (&["-cd", "a-c\n"], "abxécd\n", "abc\n"),
        (&["-s", "a-z", "A-Z"], "aabbA  A", "ABA  A"),
        (&["-s", "a", "a"], "aaabba", "abba"),
        (&["-s", "x", "ab"], "xabb", "ab"),
        (&["-ds", "a", "b"], "babba", "b"),
        (&["-cs", "A-Za-z", "\n"], "one, two  three!", "one\ntwo\nthree\n"),
        (&["-c", "b-z", "\\0-\\141-"], "ab", "ab"),
        (&["-c", "\\0-`b-\\xff", "XY"], "a\u{100}\u{101}c", "XYYc"),
        (&["", ""], "abc", "abc"),
    ] {
        assert_eq!(text(&tr_bytes(args, input.as_bytes())), output, "{args:?} {input:?}");
    }
}

#[test]
fn tr_leaves_out_what_is_no_character() {
    assert_eq!(tr_bytes(&["\\xd7ff-\\xe000", "ab"], "\u{d7ff}\u{e000}".as_bytes()), b"ab");
    assert_eq!(tr_bytes(&["-c", "\\0-\\xd7ff", "ab"], "\u{e000}\u{e001}".as_bytes()), b"ab");
}

#[test]
fn tr_keeps_bytes_that_are_no_rune() {
    let broken = b"a\xffb\xc3 \xe2\x82";
    assert_eq!(tr_bytes(&["a", "x"], broken), b"x\xffb\xc3 \xe2\x82");
    assert_eq!(tr_bytes(&["\\xfffd", "?"], broken), b"a?b? ??");
    assert_eq!(tr_bytes(&["-cd", "a-z"], broken), b"ab");
    assert_eq!(tr_bytes(&["-c", "a-z", "?"], broken), b"a?b????");
}

#[test]
fn tr_refuses_wrong_command_lines() {
    for args in [
        &[][..],
        &["a"],
        &["-d"],
        &["-d", "a", "b"],
        &["-ds", "a"],
        &["-s", "a"],
        &["a", ""],
        &["-c", "", ""],
        &["a", "b", "c"],
        &["-x", "a", "b"],
        &["\\xd800", "a"],
        &["\\x110000", "a"],
    ] {
        assert!(tr::parse(args.iter().copied()).is_none(), "{args:?}");
    }
}

fn strings_of(least: usize, input: &[u8]) -> Vec<String> {
    let results = STEPS.map(|step| {
        let mut out = Vec::new();
        let mut write = |at: u64, text: &str, is_longer: bool| {
            out.push(format!("{at}:{text}{}", if is_longer { "..." } else { "" }));
        };
        let mut strings = strings::Strings::new(least);
        for block in input.chunks(step) {
            strings.push(block, &mut write).expect("memory");
        }
        strings.finish(&mut write);
        out
    });
    assert!(results.iter().all(|result| *result == results[0]), "{results:?}");
    results[0].clone()
}

#[test]
fn strings_are_found_with_their_offsets() {
    assert_eq!(strings_of(6, b"\0\x01sixsix\0fives\nseven77"), ["2:sixsix", "15:seven77"]);
    assert_eq!(
        strings_of(3, "é~ \u{7f}\u{a0}ab\u{9f}x😀y".as_bytes()),
        ["0:é~ ", "5:\u{a0}ab", "11:x😀y"]
    );
    assert_eq!(strings_of(2, b"ab\xffcd\xc3ef\xe2\x82"), ["0:ab", "3:cd", "6:ef"]);
    assert_eq!(strings_of(1, b"a\tb"), ["0:a", "2:b"]);
    assert!(strings_of(1, b"").is_empty());
}

#[test]
fn a_long_string_goes_on_in_the_next_line() {
    let line = "é".repeat(70);
    assert_eq!(strings_of(6, line.as_bytes()), [format!("0:{line}")]);
    let longer = format!("\0{line}{line}abc");
    let want = [format!("1:{line}..."), format!("141:{line}..."), "281:abc".into()];
    assert_eq!(strings_of(6, longer.as_bytes()), want);
    assert_eq!(strings_of(143, longer.as_bytes()), want);
    assert!(strings_of(144, longer.as_bytes()).is_empty());
}

fn sum_of(algorithm: sum::Algorithm, input: &[u8]) -> String {
    let results = STEPS.map(|step| {
        let mut sum = sum::Sum::new(algorithm);
        input.chunks(step).for_each(|block| sum.push(block));
        sum.to_string()
    });
    assert!(results.iter().all(|result| *result == results[0]));
    results[0].clone()
}

/// The remainder of the bits of `bytes`, lowest first, by long division.
fn remainder(bytes: &[u8]) -> u32 {
    let bits = bytes.iter().flat_map(|byte| (0..8).map(move |bit| u32::from(byte >> bit & 1)));
    bits.fold(0, |value, bit| {
        let is_odd = (value ^ bit) & 1 == 1;
        value >> 1 ^ if is_odd { 0xedb8_8320 } else { 0 }
    })
}

#[test]
fn sums_are_those_of_the_sheet() {
    use sum::Algorithm::{Adding, Crc, Rotating};
    let text = b"the quick brown fox\n".repeat(200);
    for len in [0, 1, 2, 511, 512, 513, 1024, 1025, 4000] {
        let input = &text[..len];
        let mut all = input.to_vec();
        all.extend([(len >> 24) as u8 ^ 0xcc, (len >> 16) as u8 ^ 0x55]);
        all.extend([(len >> 8) as u8 ^ 0xcc, len as u8 ^ 0x55]);
        assert_eq!(sum_of(Crc, input), format!("{:08x} {len:6}", remainder(&all)));
    }
    assert_eq!(sum_of(Rotating, b""), "00000     0");
    assert_eq!(sum_of(Rotating, b"abc"), "16556     1");
    assert_eq!(sum_of(Adding, b"abc"), "00294     1");
    assert_eq!(sum_of(Adding, &[0xff; 1025]), "64770     3");
    assert_eq!(sum_of(Adding, &[&[0xff; 514][..], &[1]].concat()), "00001     2");
    assert_eq!(sum_of(Rotating, &[0; 1025]), "00000     2");
}

#[test]
#[cfg_attr(miri, ignore = "slow")]
fn a_checksum_has_all_of_the_length() {
    let long = [b"\x01".as_slice(), &[0; 0x1_0000]].concat();
    let end = [0xcc, 0x55 ^ 1, 0xcc, 0x55 ^ 1];
    assert_eq!(
        sum_of(sum::Algorithm::Crc, &long),
        format!("{:08x}  65537", remainder(&[&long[..], &end].concat()))
    );
}

fn comm_of(columns: comm::Columns, a: &str, b: &str) -> String {
    let mut out = String::new();
    comm::compare([&mut lines(a), &mut lines(b)], columns, |tabs, line| {
        out += &format!("{}{}\n", ">".repeat(tabs), text(line));
    });
    out
}

#[test]
fn comm_has_three_columns() {
    let (a, b) = ("a\nb\nb\nd\n", "b\nc\nd\ne\nf\n");
    assert_eq!(comm_of([true; 3], a, b), "a\n>>b\nb\n>c\n>>d\n>e\n>f\n");
    assert_eq!(comm_of([true, true, false], a, b), "a\nb\n>c\n>e\n>f\n");
    assert_eq!(comm_of([false, true, true], a, b), ">b\nc\n>d\ne\nf\n");
    assert_eq!(comm_of([false, false, true], a, b), "b\nd\n");
    assert_eq!(comm_of([true, false, true], b, a), ">b\nc\n>d\ne\nf\n");
    assert_eq!(comm_of([true; 3], "", "a\n"), ">a\n");
    assert_eq!(comm_of([true; 3], "a\nb\n", ""), "a\nb\n");
    assert_eq!(comm_of([true; 3], "é\n", "z\n"), ">z\né\n");
    assert_eq!(comm_of([true; 3], "", ""), "");
}

fn join_of(args: &[&str], a: &str, b: &str) -> String {
    let args = [args, &["one", "two"]].concat();
    let (options, files) = join::Options::parse(&args).expect("a command line");
    assert_eq!(files, ["one", "two"]);
    let mut out = Vec::new();
    let joined = join::join([&mut lines(a), &mut lines(b)], &options, |text| out.extend(text));
    joined.expect("memory");
    text(&out)
}

#[test]
fn join_pairs_the_lines() {
    let (a, b) = ("a 1\nb  2 3\nb\t4\nd 5\n", "b x\nb y z\nc q\nd w\n");
    let all = "b 2 3 x\nb 2 3 y z\nb 4 x\nb 4 y z\nd 5 w\n";
    assert_eq!(join_of(&[], a, b), all);
    assert_eq!(join_of(&["-a", "1"], a, b), format!("a 1\n{all}"));
    assert_eq!(join_of(&["-a1", "-a2"], a, b), format!("a 1\n{}", all.replace("d", "c q\nd")));
    assert_eq!(join_of(&["-v", "2"], a, b), "c q\n");
    assert_eq!(join_of(&["-v1", "-v2"], a, b), "a 1\nc q\n");
    assert_eq!(join_of(&["-a1"], "x 1\n", ""), "x 1\n");
    assert_eq!(join_of(&["-a2"], "", "x 1\ny\n"), "x 1\ny\n");
    assert_eq!(join_of(&["-a1"], "", "x 1\n"), "");
    assert_eq!(join_of(&["-1", "2", "-j2", "3"], "x k y\n", "1 2 k 4\n"), "k x y 1 2 4\n");
    assert_eq!(join_of(&["-j", "2"], "x k y\n", "1 k\n"), "k x y 1\n");
}

#[test]
fn join_prints_the_fields_asked_for() {
    let (a, b) = ("a 1\nb 2 3\n", "b x\nc y\n");
    assert_eq!(join_of(&["-o", "2.2,0,1.3"], a, b), "x b 3\n");
    assert_eq!(join_of(&["-o", "2.2", "0", "1.3"], a, b), "x b 3\n");
    assert_eq!(join_of(&["-o0"], a, b), "b\n");
    let every = ["-a1", "-a2", "-e", "-", "-o", "0,1.2,2.2,2.9"];
    assert_eq!(join_of(&every, a, b), "a 1 - -\nb 2 x -\nc - y -\n");
}

#[test]
fn join_separates_by_a_character() {
    assert_eq!(join_of(&["-t:"], "a::1\n", "a: x:\n"), "a::1: x:\n");
    assert_eq!(join_of(&["-t", ":", "-e", "?"], "a::1\n", "a:x:\n"), "a:?:1:x:?\n");
    assert_eq!(join_of(&["-té"], "aéb\n", "aéc\n"), "aébéc\n");
    assert_eq!(join_of(&["-t:", "-1", "2"], "x\ny:k\n", "\nk:z\n"), ":x\nk:y:z\n");
}

#[test]
fn join_refuses_wrong_command_lines() {
    for line in [
        "",
        "a",
        "a b c",
        "-a 3 a b",
        "-a 0 a b",
        "-a",
        "-1 0 a b",
        "-1 x a b",
        "-t ab a b",
        "-o 1 a b",
        "-o 3.1 a b",
        "-o 1.0 a b",
        "-o 1.1, a b",
        "-x a b",
        "-j3 1 a b",
    ] {
        assert!(join::Options::parse(&words(line)).is_none(), "{line}");
    }
    let args = ["-t:", "--", "-", "b"];
    assert_eq!(join::Options::parse(&args).map(|parsed| parsed.1), Some(["-", "b"]));
}

/// Join by looking at every pair.
fn join_slowly(a: &[(u32, usize)], b: &[(u32, usize)], unpaired: [bool; 2]) -> Vec<String> {
    let mut out = Vec::new();
    for (key, x) in a {
        let pairs = b.iter().filter(|other| other.0 == *key);
        let pairs: Vec<_> = pairs.map(|(_, y)| format!("{key} {x} {y}")).collect();
        if pairs.is_empty() && unpaired[0] {
            out.push(format!("{key} {x}"));
        }
        out.extend(pairs);
    }
    let alone = b.iter().filter(|(key, _)| unpaired[1] && a.iter().all(|other| other.0 != *key));
    out.extend(alone.map(|(key, y)| format!("{key} {y}")));
    out.sort();
    out
}

#[test]
fn join_finds_the_pairs_that_a_search_of_all_does() {
    let mut seed = 1u32;
    let mut random = |below: u32| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
        (seed >> 16) % below
    };
    for _ in 0..if cfg!(miri) { 20 } else { 2000 } {
        let mut file = || {
            let mut keys: Vec<u32> = (0..random(7)).map(|_| random(5)).collect();
            keys.sort_unstable();
            keys.into_iter().zip(0..).collect::<Vec<_>>()
        };
        let (a, b) = (file(), file());
        let print = |file: &[(u32, usize)]| -> String {
            file.iter().map(|(key, n)| format!("{key} {n}\n")).collect()
        };
        for (args, unpaired) in
            [(&[][..], [false; 2]), (&["-a1"], [true, false]), (&["-a1", "-a2"], [true; 2])]
        {
            let out = join_of(args, &print(&a), &print(&b));
            let mut out: Vec<_> = out.lines().map(String::from).collect();
            out.sort();
            assert_eq!(out, join_slowly(&a, &b, unpaired), "{a:?} {b:?}");
        }
    }
}

#[test]
fn pieces_have_their_names() {
    let parse = |line| split::Options::parse(words(line).into_iter());
    let (options, file) = parse("-f Part x").expect("it is right");
    assert_eq!(file, Some("x"));
    assert!(matches!(options.cut, split::Cut::Lines(1000)));
    let names = [0, 1, 25, 26, 675, 676].map(|n| options.name(n));
    let want = ["aa", "ab", "az", "ba", "zz"].map(|end| Some(format!("Part{end}")));
    assert_eq!(names[..5], want);
    assert_eq!((names[5].as_ref(), options.name(u16::MAX)), (None, None));
    assert!(matches!(parse("-l 5").expect("it is right").0.cut, split::Cut::Lines(5)));
    assert_eq!(parse("-i -f Part").expect("it is right").0.name(0), Some("partaa".into()));
    for line in ["-n 0", "-n x", "-n", "-z", "a b"] {
        assert!(matches!(parse(line), Err(split::Fault::Usage)), "{line}");
    }
    assert!(matches!(parse("-e ("), Err(split::Fault::Expression("(", _))));
}

#[test]
fn a_piece_starts_where_a_line_matches() {
    let starts = |line: &str, text: &str| {
        let (options, _) = split::Options::parse(words(line).into_iter()).expect("it is right");
        options.starts(text.as_bytes())
    };
    let is = |name: &str| Some(split::Name::Is(name.into()));
    assert_eq!(starts("-e ^a", "abc"), Some(split::Name::Next));
    assert_eq!(starts("-e ^a", "bac"), None);
    assert_eq!(starts("-e ^a -e c$", "bac"), Some(split::Name::Next));
    assert_eq!(starts("-s .c -e ^(.*)_x -e ^=(.*)", "=Main"), is("Main.c"));
    assert_eq!(starts("-i -s .C -e ^fn.([a-z]*)", "FN Main x"), is("main.C"));
    assert_eq!(starts("-n 3", "x"), None);
}

/// The output of `dd`, with `|` after each block, and its counts.
fn dd_of(line: &str, blocks: &[&[u8]]) -> (String, String) {
    let options = dd::Options::parse(words(line).into_iter()).expect(line);
    let mut converter = dd::Converter::new(&options).expect("memory");
    let mut out = Vec::new();
    let mut write = |block: &[u8]| {
        out.extend([block, b"|"].concat());
        Ok::<(), Error>(())
    };
    let mut buffer = vec![b'?'; options.input_block];
    for block in blocks {
        buffer[..block.len()].copy_from_slice(block);
        converter.push(&mut buffer, block.len(), &mut write).expect("it is written");
    }
    converter.finish(&mut write).expect("it is written");
    let counts = format!("{} {} {}", converter.read, converter.written, converter.truncated);
    (text(&out), counts)
}

#[test]
fn dd_makes_new_blocks() {
    for (line, blocks, output, counts) in [
        ("-ibs 4 -obs 3", &[&b"abcd"[..], b"ef", b"gh"][..], "abc|def|gh|", "1+2 2+1 0"),
        ("-bs 4", &[b"abcd", b"ef", b"gh"], "abcd|ef|gh|", "1+2 1+2 0"),
        ("-ibs 4 -obs 4", &[b"abcd", b"ef", b"gh"], "abcd|efgh|", "1+2 2+0 0"),
        ("-bs 4 -conv ucase", &[b"ab", b"cd", b"ef"], "ABCD|EF|", "0+3 1+1 0"),
        ("-ibs 9 -obs 9 -cbs 3 -conv block", &[b"abcdefg\nh"], "abch  |", "1+0 0+1 1"),
        ("-bs 4 -conv sync", &[b"abcd", b"ef", b""], "abcd|ef\0\0|\0\0\0\0|", "1+2 3+0 0"),
        ("-bs 5 -conv lcase,swab", &[b"ABCDE", b"FG"], "badce|gf|", "1+1 1+1 0"),
        ("-ibs 9 -obs 5 -cbs 3 -conv block", &[b"a\nbcde\n\nf"], "a  bc|d   f|  |", "1+0 2+1 1"),
        ("-ibs 9 -obs 9 -cbs 3 -conv unblock", &[b"a   b c", b"  "], "a\n b\nc\n|", "0+2 0+1 0"),
        ("-bs 9 -conv block,unblock", &[b"a\nb"], "a\nb|", "0+1 0+1 0"),
        ("", &[], "", "0+0 0+0 0"),
        ("-bs 4", &[b""], "", "0+1 0+0 0"),
    ] {
        let result = dd_of(line, blocks);
        assert_eq!(result, (output.into(), counts.into()), "{line}");
    }
}

#[test]
fn dd_reads_its_command_line() {
    fn parse(line: &str) -> Result<dd::Options<'_>, dd::Fault<'_>> {
        dd::Options::parse(words(line).into_iter())
    }
    let options = parse(
        "-if a -of b -bs 2x1k -skip 3 -iseek 2 -oseekb 5 -count 0 -files 2 -trunc 0 -quiet 1 -conv noerror",
    )
    .expect("it is right");
    assert_eq!((options.input, options.output), (Some("a"), Some("b")));
    assert_eq!((options.input_block, options.output_block), (2048, 2048));
    assert_eq!((options.skip, options.input_start, options.output_start), (3, 4096, 5));
    assert_eq!((options.count, options.files), (Some(0), 2));
    assert!(!options.is_truncating && options.is_quiet && options.is_tolerant);
    let plain = parse("").expect("it is right");
    assert_eq!((plain.input_block, plain.output_block, plain.count), (512, 512, None));
    assert!(plain.is_truncating && !plain.is_quiet && !plain.is_tolerant);
    for (number, bytes) in [("3b", 1536), ("1m", 1 << 20), ("2kx3x2b", 6 << 20)] {
        let line = format!("-ibs {number}");
        assert_eq!(parse(&line).expect(number).input_block, bytes);
    }
    for (line, what, why) in [
        ("if=a", "if=a", "not an option"),
        ("-x 1", "-x", "not an option"),
        ("-bs", "-bs", "missing value"),
        ("-bs 0", "0", "bad block size"),
        ("-bs k", "k", "bad number"),
        ("-bs 1k2", "1k2", "bad number"),
        ("-bs +1", "+1", "bad number"),
        ("-bs 2x", "2x", "bad number"),
        ("-count 99999999999999999999", "99999999999999999999", "bad number"),
        ("-oseekb 9223372036854775808", "9223372036854775808", "bad number"),
        ("-iseek 9223372036854775807", "-iseek", "bad number"),
        ("-conv x", "x", "not a conversion"),
        ("-conv lcase,ebcdic", "ebcdic", "no EBCDIC here"),
    ] {
        assert_eq!(parse(line), Err(dd::Fault(what, why)), "{line}");
    }
}

fn xd_of(line: &str, input: &[u8]) -> String {
    let (options, _) = dump::Options::parse(words(line).into_iter()).expect(line);
    let results = STEPS.map(|step| {
        let (mut dump, mut out) = (dump::Dump::new(&options), String::new());
        for block in input.chunks(step) {
            dump.push(block, &mut out).expect("a string takes all");
        }
        dump.finish(&mut out).expect("a string takes all");
        out
    });
    assert!(results.iter().all(|result| *result == results[0]), "{line}: {results:?}");
    results[0].clone()
}

#[test]
fn xd_prints_numbers() {
    let bytes: Vec<u8> = (0..18).collect();
    assert_eq!(
        xd_of("", &bytes),
        "0000000  00010203 04050607 08090a0b 0c0d0e0f\n0000010  10110000\n0000012\n"
    );
    assert_eq!(xd_of("", b""), "0000000\n");
    for (format, line) in [
        ("-b", " 61 ff 00 0a"),
        ("-1o", " 141 377 000 012"),
        ("-1d", " 097 255 000 010"),
        ("-2", " 61ff 000a"),
        ("-wo", " 060777 000012"),
        ("-2d", " 25087 00010"),
        ("-x", " 61ff000a"),
        ("-lo", " 14177600012"),
        ("-4d", " 1644101642"),
        ("-8", " 61ff000a00000000"),
        ("-vo", " 0607770000500000000000"),
        ("-8d", " 07061362783689900032"),
    ] {
        let number = xd_of(format, b"a\xff\0\n");
        assert_eq!(number, format!("0000000 {line}\n0000004\n"), "{format}");
    }
}

#[test]
fn xd_prints_characters() {
    assert_eq!(
        xd_of("-c", b"a~ \t\r\n\x08\0\x7f\xe9"),
        "0000000   a  ~    \\t \\r \\n \\b 00 7f e9\n000000a\n"
    );
    assert_eq!(
        xd_of("-R", "é€\n\u{85}".as_bytes()),
        "0000000   é     €       \\n c2 85\n0000008\n"
    );
    let across = [&[b'.'; 15][..], "€x".as_bytes()].concat();
    let dots = "  .".repeat(15);
    assert_eq!(xd_of("-R", &across), format!("0000000 {dots}  €\n0000010         x\n0000013\n"));
    let cut = [&[b'.'; 15][..], b"\xe2\x82"].concat();
    assert_eq!(xd_of("-R", &cut), format!("0000000 {dots} e2\n0000010  82\n0000011\n"));
}

#[test]
fn xd_has_a_line_for_each_format() {
    let input = [b'a'; 17];
    let units = |unit: &str, count| format!(" {unit}").repeat(count);
    assert_eq!(
        xd_of("-ad -4x -1x", &input),
        format!(
            "0000000 {}\n      0 {}\n0000016  61000000\n     16  61\n0000017\n",
            units("61616161", 4),
            units("61", 16)
        )
    );
    assert!(xd_of("-ao", &input).ends_with("\n0000020  61000000\n0000021\n"));
}

#[test]
fn xd_leaves_out_equal_lines() {
    let line = |text: &str| text.repeat(16);
    let input = [line("a"), line("a"), line("a"), line("b"), line("a"), "a".into()].concat();
    let units = |unit: &str| format!(" {unit}").repeat(4);
    let (a, b) = (units("61616161"), units("62626262"));
    assert_eq!(
        xd_of("-r", input.as_bytes()),
        format!("0000000 {a}\n*\n0000030 {b}\n0000040 {a}\n0000050  61000000\n0000051\n")
    );
    assert_eq!(xd_of("", input.as_bytes()).lines().count(), 7);
    let twice = [line("a"), line("a"), line("b"), line("b"), "b".into()].concat();
    assert_eq!(
        xd_of("-r", twice.as_bytes()),
        format!("0000000 {a}\n*\n0000020 {b}\n*\n0000040  62000000\n0000041\n")
    );
    let zeros = [&[b'a'; 1][..], &[0; 15], b"a"].concat();
    assert!(xd_of("-r", &zeros).ends_with("\n0000010  61000000\n0000011\n"));
}

/// The rest of a rune is left blank after a line that was left out, too.
#[test]
fn xd_knows_the_runes_of_lines_left_out() {
    let line = ["\u{e9}".as_bytes()[1..].as_ref(), &[b'a'; 14], &"\u{e9}".as_bytes()[..1]].concat();
    let input = [&line[..], &line, &line, "\u{e9}b".as_bytes()[1..].as_ref()].concat();
    let dump = xd_of("-r -R", &input);
    let lines: Vec<&str> = dump.lines().collect();
    assert_eq!((lines[1], lines[2]), ("*", "0000030      b"), "{dump}");
}

#[test]
fn xd_reverses_groups_of_four() {
    let input = b"\x01\x02\x03\x04\x05\x06";
    let last = "\n0000006\n";
    assert_eq!(xd_of("-s", input), format!("0000000  04030201 00000605{last}"));
    assert_eq!(xd_of("-s -1", input), format!("0000000  04 03 02 01 00 00 06 05{last}"));
    assert_eq!(xd_of("-2 -s", input), format!("0000000  0403 0201 0000 0605{last}"));
}

#[test]
fn xd_refuses_wrong_command_lines() {
    for line in ["-z", "-3x", "-4y", "-a", "-ay", "-ck", "-rs", "-4x2d"] {
        assert!(dump::Options::parse(words(line).into_iter()).is_none(), "{line}");
    }
    for (line, files) in
        [("-u -r a b", &["a", "b"][..]), ("-- -c", &["-c"]), ("- -c", &["-", "-c"])]
    {
        let (_, found) = dump::Options::parse(words(line).into_iter()).expect(line);
        assert_eq!(found.collect::<Vec<_>>(), files, "{line}");
    }
}

fn du_line(line: &str, length: u64) -> String {
    let (options, _) = usage::Options::parse(line.split(' ').skip(1)).expect(line);
    let mut stat = OwnedStat::from(&Stat { length, atime: 7, mtime: 5000, ..Stat::unchanged() });
    stat.qid.path = 0x2a;
    options.line(&stat, options.size(&stat), "x").to_string()
}

#[test]
fn du_prints_sizes_as_asked() {
    for (line, length, output) in [
        ("du", 0, "0"),
        ("du", 1, "1"),
        ("du", 1024, "1"),
        ("du", 1025, "2"),
        ("du -b 4096", 1, "4"),
        ("du -b4k", 4097, "8"),
        ("du -b 1", 1, "1"),
        ("du -n", 1025, "1025"),
        ("du -p m", 1 << 20, "1"),
        ("du -p M", (1 << 20) + 1, "2"),
        ("du -p ", 1, "1024"),
        ("du -e", 1500, "2"),
        ("du -e -b 1", 1536, "1.5"),
        ("du -e -p g", 747_340_800, "0.696015"),
        ("du -e -p ", 747_340_800, "7.47341e+08"),
        ("du -h", 1, "1k"),
        ("du -h", 1_600_000, "1.52637M"),
        ("du -hn", 1000, "1000"),
        ("du -he", 1_600_000, "1.52637M"),
        ("du -h", 0, "0"),
        ("du -t", 9, "5000"),
        ("du -tu", 9, "7"),
        ("du -ut", 9, "7"),
        ("du -u", 9, "7"),
        ("du -q", 9, "000000000000002a"),
    ] {
        assert_eq!(du_line(line, length), format!("{output}\tx"), "{line} {length}");
    }
}

#[test]
fn du_reads_its_command_line() {
    let parse = |line| usage::Options::parse(words(line).into_iter());
    let (options, files) = parse("-nsf a b").expect("it is right");
    assert!(options.is_all && options.is_summary && options.is_quiet);
    assert_eq!(files, ["a", "b"]);
    for line in ["-b", "-b 0", "-b x", "-b 1m", "-p x", "-p", "-z", "-b k"] {
        assert!(parse(line).is_none(), "{line}");
    }
}

fn cal_of(line: &str) -> String {
    let calendar = cal::Calendar::parse(words(line).into_iter(), || (12, 2026));
    calendar.expect(line).to_string()
}

#[test]
fn cal_prints_a_month() {
    let sep = "   Sep 1752\n S  M Tu  W Th  F  S\n       1  2 14 15 16\n17 18 19 20 21 22 23\n24 25 26 27 28 29 30\n";
    for line in ["sep 1752", "SEP 1752", "Sept 1752", "9 1752", "september 1752", "sept 1752"] {
        assert_eq!(cal_of(line), sep, "{line}");
    }
    let dec = "   Dec 2026\n S  M Tu  W Th  F  S\n       1  2  3  4  5\n 6  7  8  9 10 11 12\n13 14 15 16 17 18 19\n20 21 22 23 24 25 26\n27 28 29 30 31\n";
    for line in ["", "12", "dec", "december 2026"] {
        assert_eq!(cal_of(line), dec, "{line}");
    }
    let monday = " M Tu  W Th  F  S  S\n    1  2  3  4  5  6\n 7  8  9";
    assert!(cal_of("-s 1").contains(monday));
    assert_eq!(cal_of("-s7"), dec);
    assert!(cal_of("aug 2026").ends_with("\n30 31\n"));
}

#[test]
fn cal_prints_a_year() {
    let year = cal_of("2026");
    let lines: Vec<&str> = year.lines().collect();
    assert_eq!(lines[0], format!("{}2026", " ".repeat(32)));
    assert_eq!(lines[1], "");
    assert_eq!(lines[2], "         Jan                    Feb                    Mar");
    assert_eq!(lines[3], [" S  M Tu  W Th  F  S"; 3].join("   "));
    assert_eq!(lines[4], "             1  2  3    1  2  3  4  5  6  7    1  2  3  4  5  6  7");
    assert_eq!(lines[8], "25 26 27 28 29 30 31                          29 30 31");
    assert_eq!((lines[9], lines.iter().filter(|line| line.is_empty()).count()), ("", 4));
    assert!(lines.iter().all(|line| line.trim_end() == *line));
}

/// The day of the week in which each month starts, by the calendar of `date`, and by a count from
/// the start of the Gregorian calendar back.
#[test]
#[cfg_attr(miri, ignore = "slow")]
fn every_month_starts_where_the_last_ended() {
    let first = |text: &str| -> usize {
        let line = text.lines().nth(2).expect("a week");
        (line.len() - line.trim_start().len()) / 3
    };
    let mut start = 6;
    for year in 1..=9999 {
        for month in 1..=12 {
            let text = cal_of(&format!("{month} {year}"));
            assert_eq!(first(&text), start, "{month} {year}");
            let count = text.lines().skip(2).flat_map(str::split_ascii_whitespace).count();
            start = (start + count) % 7;
            if year >= 1970 && month == 1 {
                let days = (1970..year)
                    .map(|y| 365 + i64::from(y % 4 == 0 && (y % 100 != 0 || y % 400 == 0)));
                let date = Date::from_seconds(days.sum::<i64>() * 86400);
                assert_eq!((date.year, usize::from(date.weekday)), (i64::from(year), first(&text)));
            }
        }
    }
}

#[test]
fn cal_refuses_wrong_command_lines() {
    let parse = |line| cal::Calendar::parse(words(line).into_iter(), || (1, 2000));
    for line in
        ["0", "10000", "x", "se", "13 2000", "1 0", "1 x", "1 2 3", "-s", "-s 0", "-s 8", "-x"]
    {
        assert_eq!(parse(line), None, "{line}");
    }
    assert_eq!(parse("13").map(|calendar| (calendar.year, calendar.month)), Some((13, None)));
}

#[test]
fn chmod_changes_the_bits_asked_for() {
    use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP};
    for (change, mode, new) in [
        ("644", 0o777, 0o644),
        ("0", DMDIR | DMAPPEND | 0o777, DMDIR | DMAPPEND),
        ("0777", 0, 0o777),
        ("+x", 0o644, 0o755),
        ("-w", 0o666, 0o444),
        ("go-rwx", 0o755, 0o700),
        ("u+w", 0o444, 0o644),
        ("a+w", 0o444, 0o666),
        ("o=r", 0o777, 0o774),
        ("=r", DMDIR | DMAPPEND | 0o777, DMDIR | 0o444),
        ("ug=", 0o777, 0o007),
        ("+a", 0o644, DMAPPEND | 0o644),
        ("u+l", 0, DMEXCL),
        ("-at", DMAPPEND | DMTMP | 0o6, 0o6),
        ("+", 0o12, 0o12),
    ] {
        let changed = chmod::Change::parse(change).map(|change| change.apply(mode));
        assert_eq!(changed, Some(new), "{change} {mode:o}");
    }
    for wrong in ["", "8", "1000", "77777777777777", "u", "x+r", "+z", "u+r,g+w", "+r-w", "é"] {
        assert_eq!(chmod::Change::parse(wrong), None, "{wrong}");
    }
}

/// The output of `diff` with the flags of `line` for two texts.
fn diff_of(line: &str, old: &str, new: &str) -> String {
    let line = format!("{line} a b");
    let (options, names) = diff::Options::parse(words(&line).into_iter()).expect("it is right");
    let [old, new] = [old, new].map(|text| diff::lines(text.as_bytes()).expect("memory"));
    let changes = diff::changes(&old, &new, options.blanks).expect("memory");
    let printer =
        diff::Printer { names: [names[0], names[1]], old: &old, new: &new, changes: &changes };
    let mut out = Vec::new();
    printer.print(options.form, &mut |bytes| out.extend(bytes));
    text(&out)
}

#[test]
fn diff_prints_each_kind_of_change() {
    let (old, new) = ("1\n2\n3\n4\n5\n6\n", "0\n1\n2\nx\ny\n5\n");
    for (flags, output) in [
        ("", "0a1\n> 0\n3,4c4,5\n< 3\n< 4\n---\n> x\n> y\n6d6\n< 6\n"),
        ("-n", "a:0 a b:1\n> 0\na:3,4 c b:4,5\n< 3\n< 4\n---\n> x\n> y\na:6 d b:6\n< 6\n"),
        ("-e", "6d\n3,4c\nx\ny\n.\n0a\n0\n.\n"),
        ("-f", "a0\n0\n.\nc3 4\nx\ny\n.\nd6\n"),
        ("-c", "a:1,6 - b:1,6\n+ 0\n  1\n  2\n- 3\n- 4\n+ x\n+ y\n  5\n- 6\n"),
        ("-u", "--- a\n+++ b\n@@ -1,6 +1,6 @@\n+0\n 1\n 2\n-3\n-4\n+x\n+y\n 5\n-6\n"),
    ] {
        assert_eq!(diff_of(flags, old, new), output, "{flags}");
        assert_eq!(diff_of(flags, old, old), "", "{flags}");
    }
    assert_eq!(diff_of("", "", "a\nb"), "0a1,2\n> a\n> b\n");
    assert_eq!(diff_of("", "a\n", ""), "1d0\n< a\n");
    assert_eq!(diff_of("-u", "", "a\n"), "--- a\n+++ b\n@@ -0,0 +1,1 @@\n+a\n");
    assert_eq!(diff_of("", "a\n", "a"), "");
    assert_eq!(diff_of("", "a\n", "a\n\n"), "1a2\n> \n");
}

#[test]
fn diff_joins_changes_whose_contexts_overlap() {
    let numbers = |changed: &[usize]| -> String {
        (1..=30)
            .map(|n| if changed.contains(&n) { "x\n".into() } else { format!("{n}\n") })
            .collect()
    };
    let old = numbers(&[]);
    let headers = |flags, changed: &[usize]| -> Vec<String> {
        let out = diff_of(flags, &old, &numbers(changed));
        out.lines().filter(|line| line.starts_with("a:")).map(String::from).collect()
    };
    assert_eq!(headers("-c", &[10]), ["a:7,13 - b:7,13"]);
    assert_eq!(headers("-c", &[10, 16]), ["a:7,19 - b:7,19"]);
    assert_eq!(headers("-c", &[10, 17]), ["a:7,13 - b:7,13", "a:14,20 - b:14,20"]);
    assert_eq!(headers("-c", &[1, 30]), ["a:1,4 - b:1,4", "a:27,30 - b:27,30"]);
    assert_eq!(headers("-a", &[1, 30]), ["a:1,30 - b:1,30"]);
    assert_eq!(diff_of("-a", &old, &numbers(&[2])).lines().count(), 32);
}

#[test]
fn diff_can_pass_over_white_space() {
    let same = |flags, old, new| diff_of(flags, old, new).is_empty();
    for (old, new, is_squeezed, is_ignored) in [
        ("a b", "a \t b", true, true),
        ("a ", "a", true, true),
        (" a", "a", false, true),
        (" a", "\t\ta", true, true),
        ("ab", "a b", false, true),
        ("  \n", "\n", true, true),
        ("a\r", "a", false, true),
        ("a\x0b", "a", false, true),
        ("a", "b", false, false),
    ] {
        assert!(!same("", old, new));
        assert_eq!(same("-b", old, new), is_squeezed, "{old:?} {new:?}");
        assert_eq!(same("-w", old, new), is_ignored, "{old:?} {new:?}");
        assert_eq!(same("-wb", old, new), is_ignored, "{old:?} {new:?}");
    }
    assert_eq!(diff_of("-cb", "a  1\nb\n", "a 1\nc\n"), "a:1,2 - b:1,2\n  a  1\n- b\n+ c\n");
}

/// The length of the longest text that both have in common, by the table of all pairs.
fn common(old: &[&[u8]], new: &[&[u8]]) -> usize {
    let mut row = vec![0; new.len() + 1];
    for a in old {
        let mut corner = 0;
        for (at, b) in new.iter().enumerate() {
            let next = if a == b { corner + 1 } else { row[at + 1].max(row[at]) };
            corner = core::mem::replace(&mut row[at + 1], next);
        }
    }
    row[new.len()]
}

#[test]
fn diff_finds_the_fewest_changes_and_they_are_right() {
    let mut seed = 7u32;
    let mut random = |below: u32| {
        seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12345);
        (seed >> 16) % below
    };
    for round in 0..if cfg!(miri) { 100 } else { 30_000 } {
        let letters = 1 + random(6);
        let most = if round % 100 == 0 { 120 } else { 12 };
        let mut file =
            || -> String { (0..random(most)).map(|_| format!("{}\n", random(letters))).collect() };
        let (old, new) = (file(), file());
        let [a, b] = [&old, &new].map(|text| diff::lines(text.as_bytes()).expect("memory"));
        let changes = diff::changes(&a, &b, diff::Blanks::Kept).expect("memory");
        let (mut made, mut at) = (Vec::<&[u8]>::new(), 0);
        for change in &changes {
            assert!(!change.old.is_empty() || !change.new.is_empty());
            assert!(at == 0 || change.old.start > at, "two changes touch");
            made.extend(&a[at..change.old.start]);
            assert_eq!(made.len(), change.new.start);
            made.extend(&b[change.new.clone()]);
            at = change.old.end;
        }
        made.extend(&a[at..]);
        assert_eq!(made, b, "{old:?} {new:?}");
        let count: usize = changes.iter().map(|change| change.old.len() + change.new.len()).sum();
        assert_eq!(count, a.len() + b.len() - 2 * common(&a, &b), "{old:?} {new:?}");
    }
}

#[test]
fn diff_knows_text() {
    assert!(diff::is_text(b"") && diff::is_text("é\n\x07".as_bytes()));
    assert!(!diff::is_text(b"a\0") && !diff::is_text(b"\xff") && !diff::is_text(b"a\xc3"));
    let long = [&[b'a'; 8191][..], "é".as_bytes(), b"\0"].concat();
    assert!(diff::is_text(&long));
}

#[test]
fn diff_reads_its_command_line() {
    fn parse(line: &str) -> Option<(diff::Options, Vec<&str>)> {
        diff::Options::parse(words(line).into_iter())
    }
    let (options, files) = parse("-rm -cu - x").expect("it is right");
    assert!(options.is_recursive && options.has_header);
    assert_eq!((options.form, files), (diff::Form::Unified, vec!["-", "x"]));
    assert_eq!(options.header(["a", "b"]), "diff -u a b\n");
    let (options, _) = parse("a b c").expect("it is right");
    assert!(options.has_header);
    assert_eq!(options.header(["a", "b"]), "diff a b\n");
    for form in ["-n", "-e", "-f", "-c", "-a", "-u"] {
        let (options, _) = parse(&[form, " a b"].concat()).map(|(o, f)| (o, f.len())).expect(form);
        assert_eq!(options.header(["a", "b"]), format!("diff {form} a b\n"));
    }
    assert!(!parse("a b").expect("it is right").0.has_header);
    for line in ["", "a", "-x a b", "-h a b"] {
        assert_eq!(parse(line), None, "{line}");
    }
}
