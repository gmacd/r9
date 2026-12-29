extern crate std;

use alloc::string::String;
use alloc::vec::Vec;
use alloc::{format, vec};
use core::cell::Cell;
use core::cmp::Ordering;
use std::alloc::{GlobalAlloc, Layout, System};

use super::*;
use crate::order::{Key, Kind, Position, Rules};
use crate::uniq::{Options, Run};

/// The host's allocator, which a test can tell to run out.
struct Limited;

#[global_allocator]
static ALLOCATOR: Limited = Limited;

std::thread_local! {
    static LEFT: Cell<usize> = const { Cell::new(usize::MAX) };
}

// SAFETY: every block comes from and goes back to the host's allocator.
unsafe impl GlobalAlloc for Limited {
    unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
        let left = LEFT.get();
        if left == 0 && !std::thread::panicking() {
            return core::ptr::null_mut();
        }
        LEFT.set(left.saturating_sub(1));
        // SAFETY: the caller keeps to the allocator's contract.
        unsafe { System.alloc(layout) }
    }

    unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
        // SAFETY: the block came from the host's allocator.
        unsafe { System.dealloc(ptr, layout) }
    }
}

/// Run `f` with memory for no more than `count` allocations.
fn with_allocations<R>(count: usize, f: impl FnOnce() -> R) -> R {
    let before = LEFT.replace(count);
    let result = f();
    LEFT.set(before);
    result
}

fn command<'a>(args: &[&'a str]) -> Command<'a> {
    let (command, mut files) = parse(args.iter().copied()).expect("the arguments are right");
    assert_eq!(files.next(), None, "{args:?}");
    command
}

fn text(files: &[&[u8]], order: &Order) -> Text {
    let mut text = Text::new();
    for file in files {
        file.chunks(3).for_each(|piece| text.add(piece).unwrap());
        text.end_file().unwrap();
    }
    text.split(order).unwrap();
    text
}

fn written(text: &Text) -> Vec<u8> {
    let mut all = Vec::new();
    text.write(|block| {
        all.extend_from_slice(block);
        Ok(())
    })
    .unwrap();
    all
}

fn sorted(args: &[&str], files: &[&[u8]]) -> Vec<u8> {
    let command = command(args);
    let mut text = text(files, &command.order);
    text.sort(&command.order, command.is_unique);
    assert_eq!(text.disorder(&command.order, command.is_unique), None, "{args:?}");
    written(&text)
}

/// Sort lines that are given with a `|` after each but the last.
#[track_caller]
fn check(rows: &[(&str, &str, &str)]) {
    let mut wrong = String::new();
    for (args, lines, expected) in rows {
        let args: Vec<_> = args.split(' ').filter(|arg| !arg.is_empty()).collect();
        let found = sorted(&args, &[lines.replace('|', "\n").as_bytes()]);
        let found = String::from_utf8(found).unwrap().trim_end_matches('\n').replace('\n', "|");
        if found != *expected {
            wrong += &format!("{args:?} on {lines:?}: {found:?}, not {expected:?}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

#[test]
fn whole_lines() {
    check(&[
        ("", "b|a|c", "a|b|c"),
        ("", "b|B|a|A", "A|B|a|b"),
        ("", "ab|a|a b|", "a|a b|ab"),
        ("", "b||a", "|a|b"),
        ("", "é|z|e|\u{10000}|\u{ffff}", "e|z|é|\u{ffff}|\u{10000}"),
        ("-r", "b|a|c", "c|b|a"),
        ("-u", "b|a|b|a", "a|b"),
        ("-m", "a|b", "a|b"),
        ("-T /tmp", "b|a", "a|b"),
        ("-b", "  b| a|c", " a|  b|c"),
        ("-b", "b|\tb| b", "\tb| b|b"),
    ]);
}

#[test]
fn what_counts_in_text() {
    check(&[
        ("-f", "b|B|a|C", "a|B|b|C"),
        ("-f", "éb|Ea|ec|ñ|O|n", "Ea|éb|ec|n|ñ|O"),
        ("-fu", "É|e|E|ế|ǻ", "ǻ|É"),
        ("-fu", "\u{1e9b}|s|ſ|\u{1e61}|\u{1e60}", "\u{1e9b}"),
        ("-fu", "ß|SS|ø|Ø|æ|ǽ|я|Я", "SS|æ|ø|ß|я"),
        ("-d", "a-c|ab|a.a", "a.a|ab|a-c"),
        ("-du", "a-b|ab|a b|a\u{301}b", "a b|a-b"),
        ("-du", "é1|e1|é.1|1", "1|e1|é1"),
        ("-iu", "a\u{1}b|ab|aéb|a\tb|a b", "a b|a\u{1}b"),
        ("-wu", "a b|ab|a\tb|a.b", "a.b|a b"),
        ("-df", "b|_A|-a", "-a|_A|b"),
        ("-r", "a|B", "a|B"),
        ("-fr", "a|B|A", "B|a|A"),
    ]);
}

#[test]
fn numbers() {
    check(&[
        ("-n", "10|9|-1|+2|x|-10", "-10|-1|x|+2|9|10"),
        ("-n", " 3|\t2|1", "1|\t2| 3"),
        ("-nu", "0|-0|+0|.|-|x||0.0|00", "0"),
        ("-nu", "1|01|1.|1.0|+1.00x|1 2", "1"),
        ("-n", ".5|.25|0.3|-.5|-.25", "-.5|-.25|.25|0.3|.5"),
        ("-n", "1.5.9|1.5|1.45", "1.45|1.5|1.5.9"),
        (
            "-n",
            "100000000000000000000000000002|100000000000000000000000000001|1.00000000000000000000001|1",
            "1|1.00000000000000000000001|100000000000000000000000000001|100000000000000000000000000002",
        ),
        ("-nr", "1|3|2|2x", "3|2x|2|1"),
        ("-n", "1e3|2", "1e3|2"),
        ("-g", "1e3|2|5e-1|-1e9|.1E1", "-1e9|5e-1|.1E1|2|1e3"),
        ("-gu", "100|1e2|1e+2|.01e4|1000e-1", "100"),
        ("-gu", "1|1e|1e+|1ex", "1"),
        (
            "-g",
            "1e99999999999999999999|2|1e-99999999999999999999|0",
            "0|1e-99999999999999999999|2|1e99999999999999999999",
        ),
        ("-g", "e5|-1|1", "-1|e5|1"),
        ("-M", "MAR|jan|Febr| dec||x|may", "|x|jan|Febr|MAR|may| dec"),
        ("-Mu", "x|ja|j|jan|JANUARY", "x|jan"),
        ("-Mu", "ÿan|x", "ÿan"),
        ("-nM", "2|1|jan", "1|2|jan"),
        ("-ndf", "-1|1", "-1|1"),
    ]);
}

#[test]
fn keys() {
    check(&[
        ("-t: +1", "a:2|b:1|c", "c|b:1|a:2"),
        ("+1", "a  y|b x|c", "c|a  y|b x"),
        ("+1b", "a  y|b x|c", "c|b x|a  y"),
        ("-b +1", "a  y|b x|c", "c|b x|a  y"),
        ("-t: -k 2", "a:2|b:1", "b:1|a:2"),
        ("-t: -k2,2 -k1,1r", "a:1:z|b:1:a|c:0", "c:0|b:1:a|a:1:z"),
        ("-t: +0 -1", "a-b:1|a:2|a:1", "a:1|a:2|a-b:1"),
        ("-t: -u +0 -1", "a:2|a:1", "a:2"),
        ("-tx +1n", "ax10|bx9", "bx9|ax10"),
        ("-té +1", "aé2|bé1", "bé1|aé2"),
        ("-t é +1", "aé2|bé1", "bé1|aé2"),
        ("-t: +1 -2 -u", "a::x|b:1|c", "a::x|b:1"),
        ("+0.1", "a2|b1", "b1|a2"),
        ("+0.1 -0.2 -u", "a2x|b2y|c1", "c1|a2x"),
        ("-k1.2,1.2 -u", "a2x|b2y|c1", "c1|a2x"),
        ("-k1.2,1 -t: -u", "a2:x|b2:y|c1", "c1|a2:x"),
        ("-k1.2,1.0 -t: -u", "a2:x|b2:y|c1", "c1|a2:x"),
        ("-k2.2b,2.2b -u", "a  xy|b zy|c qa", "c qa|a  xy"),
        ("+0.1 -0.2 -u", "ñé|né|n", "n|ñé"),
        ("-t: +0.3", "a:9|b:1", "a:9|b:1"),
        ("-t: +0.2", "a:9|b:1", "b:1|a:9"),
        ("+2 -1 -u", "a b c|d e f", "a b c"),
        ("+0 -0 -u", "a|b", "a"),
        ("-n +0r -1", "2|10", "2|10"),
        ("-r -k1,1n", "2 a|10|2 b", "2 b|2 a|10"),
        ("-k1,1rn", "2 a|10|2 b", "10|2 a|2 b"),
        ("-r -t: -k2,2", "a:1|b:2|c:1", "b:2|c:1|a:1"),
        ("+1 -n", "a 10|b 9", "b 9|a 10"),
        ("-k 1,1n -k 2,2M", "1 feb|1 jan|0 dec", "0 dec|1 jan|1 feb"),
        ("+99999999999", "b|a", "a|b"),
        ("+0.99999999999", "b|a", "a|b"),
    ]);
}

/// What the page of the manual gives as examples.
#[test]
fn examples() {
    check(&[
        ("-u +0f +0", "the|The|cat|the|Cat", "Cat|cat|The|the"),
        ("-t: +1", "2:rob:x|1:ken:y", "1:ken:y|2:rob:x"),
        ("-umM", "Jan 3|Jan 1|Feb 9|Mar 4|Mar 1", "Jan 3|Feb 9|Mar 4"),
        ("-t: +1f +0n", "1:b|2:a|3:B|10:A|11:b", "2:a|10:A|1:b|3:B|11:b"),
    ]);
}

#[test]
fn arguments() {
    let output = |args| command(args).output;
    assert_eq!(output(&["-o", "x"]), Some("x"));
    assert_eq!(output(&["-uox"]), Some("x"));
    assert_eq!(command(&["-cu", "-n"]), command(&["-c", "-u", "-n"]));
    assert_eq!(command(&["-k1.2,3.4"]), command(&["-k", "1.2,3.4"]));
    assert_eq!(command(&["-k2.3,4.5"]), command(&["+1.2", "-3.5"]));
    assert_eq!(command(&["-k2,4"]), command(&["+1", "-4"]));
    assert_eq!(command(&["-k2b,4.1fb"]), command(&["+1fb", "-3.1b"]));
    assert_eq!(command(&["-bf", "-k2"]).order.keys, command(&["-k2bf"]).order.keys);
    let blank = Position { skips_blanks: true, ..Position::default() };
    let fold = Rules { fold: true, ..Rules::default() };
    assert_eq!(command(&["-bf"]).order.keys, [Key { start: blank, end: None, rules: fold }]);

    let files = |args: &[&'static str]| -> Vec<_> {
        parse(args.iter().copied()).expect("the arguments are right").1.collect()
    };
    assert_eq!(files(&["-u", "a", "-r"]), ["a", "-r"]);
    assert_eq!(files(&["--", "-a", "+1"]), ["-a", "+1"]);
    assert_eq!(files(&["+1", "-", "-2"]), ["-", "-2"]);
    assert_eq!(files(&["+x", "a"]), ["+x", "a"]);
    assert_eq!(files(&[""]), [""]);
}

#[test]
fn wrong_arguments() {
    let fault = |args: &[&'static str]| parse(args.iter().copied()).map(|_| ()).unwrap_err();
    for args in [&["-z"][..], &["-o"], &["-k"], &["-t"], &["-T"], &["-1"], &["--u"], &["-n", "-1"]]
    {
        assert_eq!(fault(args), Fault::Usage, "{args:?}");
    }
    for value in ["", "0", "x", "1.", "1.x", "1.0", "1,", "1,0", ",1", "1,2,3", "1z", "-1", "1u"] {
        assert_eq!(fault(&["-k", value]), Fault::Argument(value, "bad position".into()));
    }
    for [start, end] in [
        ["+1.", "-1."],
        ["+1x", "-1x"],
        ["+1,2", "-1,2"],
        ["+99999999999999999999999", "-99999999999999999999999"],
        ["+1é", "-1é"],
    ] {
        assert_eq!(fault(&[start]), Fault::Argument(start, "bad position".into()));
        assert_eq!(fault(&["+0", end]), Fault::Argument(end, "bad position".into()));
    }
    for args in [&["-t", ""][..], &["-tab"], &["-t:n"]] {
        let value = args[args.len() - 1].trim_start_matches("-t");
        assert_eq!(fault(args), Fault::Argument(value, "not one character".into()));
    }
}

#[test]
fn bytes_stay_as_they_are() {
    let lines = b"\xff\n\0\n\xc3\xa9\n\xc3\na\0b\na\r\na";
    assert_eq!(sorted(&[], &[lines]), b"\0\na\na\0b\na\r\n\xc3\n\xc3\xa9\n\xff\n");
    assert_eq!(sorted(&["-fu"], &[b"\xffa\n\xffA\n\xe9\n"]), b"\xe9\n\xffa\n");
    assert_eq!(sorted(&["+0.1"], &[b"\xff2\n\xc3\xa91\n"]), b"\xc3\xa91\n\xff2\n");
    let long = vec![b'x'; 3 * 8192];
    let file = [&long[..], b"y\n", &long, b"\nb\n", &long].concat();
    let expected = [b"b\n", &long[..], b"\n", &long, b"\n", &long, b"y\n"].concat();
    assert_eq!(sorted(&[], &[&file]), expected);
}

#[test]
fn files_are_ended_and_may_be_empty() {
    assert_eq!(sorted(&[], &[]), b"");
    assert_eq!(sorted(&[], &[b"", b""]), b"");
    assert_eq!(sorted(&[], &[b"\n"]), b"\n");
    assert_eq!(sorted(&[], &[b"b", b"", b"a", b"c\n"]), b"a\nb\nc\n");
    assert_eq!(sorted(&["-fu"], &[b"b", b"B", b"a\nb"]), b"a\nb\n");
}

#[test]
fn disorder_is_found() {
    let disorder = |args: &[&str], lines: &str| {
        let command = command(args);
        text(&[lines.as_bytes()], &command.order).disorder(&command.order, command.is_unique)
    };
    assert_eq!(disorder(&["-c"], "a\nb\nb\nc"), None);
    assert_eq!(disorder(&["-c"], "a\nc\nb\na"), Some(3));
    assert_eq!(disorder(&["-cu"], "a\nb\nb\nc"), Some(3));
    assert_eq!(disorder(&["-cf"], "B\nb\nC"), None);
    assert_eq!(disorder(&["-cf"], "b\nB"), Some(2));
    assert_eq!(disorder(&["-cr"], "b\na\nb"), Some(3));
    assert_eq!(disorder(&["-c"], ""), None);
}

#[test]
fn a_failed_write_ends_the_writing() {
    let text = text(&[&[b'\n'; 20_000]], &command(&[]).order);
    let mut writes = 0;
    let result = text.write(|_| {
        writes += 1;
        if writes == 2 { Err("file system full".into()) } else { Ok(()) }
    });
    assert_eq!((result, writes), (Err("file system full".into()), 2));
}

#[test]
fn no_memory_is_an_error() {
    let mut text = Text::new();
    assert_eq!(with_allocations(0, || text.add(b"b\na")), Err("out of memory".into()));
    text.add(b"b\na").unwrap();
    assert_eq!(text.reserve(usize::MAX), Err("out of memory".into()));
    text.end_file().unwrap();
    let order = command(&["-u"]).order;
    let split = with_allocations(0, || text.split(&order));
    assert_eq!(split, Err("out of memory".into()));
    text.split(&order).unwrap();
    with_allocations(0, || {
        text.sort(&order, true);
        assert_eq!(text.write(|_| Ok(())), Ok(()));
    });
    assert_eq!(written(&text), b"a\nb\n");
    for count in 0..2 {
        let parsed = with_allocations(count, || parse(["-r"].into_iter()).map(|_| ()));
        assert_eq!(parsed, Err(Fault::Argument("arguments", "out of memory".into())));
    }
    let mut run = Run::new(Options::default());
    let line = with_allocations(0, || run.line(b"a", |_, _| ()));
    assert_eq!(line, Err("out of memory".into()));
}

struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % limit
    }

    fn is(&mut self) -> bool {
        self.below(2) == 0
    }

    fn line(&mut self) -> Vec<u8> {
        const PIECES: [&[u8]; 34] = [
            b"a",
            b"A",
            b"b",
            b"B",
            b"z",
            b" ",
            b"  ",
            b"\t",
            b":",
            b":",
            b"0",
            b"1",
            b"2",
            b"10",
            b".",
            b"-",
            b"+",
            b"e",
            b"E2",
            b"e-1",
            b"jan",
            b"FEB",
            b"Dec",
            "é".as_bytes(),
            "É".as_bytes(),
            "ñ".as_bytes(),
            "ß".as_bytes(),
            "ж".as_bytes(),
            "\u{301}".as_bytes(),
            b"\xc3",
            b"\xff",
            b"\0",
            b"_",
            b"\x7f",
        ];
        (0..self.below(9)).flat_map(|_| PIECES[self.below(PIECES.len())]).copied().collect()
    }

    fn position(&mut self) -> Position {
        let characters = if self.is() { 0 } else { self.below(4) };
        Position { fields: self.below(4), characters, skips_blanks: self.below(4) == 0 }
    }

    fn rules(&mut self) -> Rules {
        let kind = [Kind::Text, Kind::Text, Kind::Number, Kind::Exponent, Kind::Month];
        Rules {
            kind: kind[self.below(5)],
            dictionary: self.below(4) == 0,
            fold: self.below(3) == 0,
            printable: self.below(5) == 0,
            no_blanks: self.below(5) == 0,
            reverse: self.below(4) == 0,
        }
    }
}

/// `rules` as flags.
fn letters(rules: &Rules) -> String {
    let kind = match rules.kind {
        Kind::Text => "",
        Kind::Number => "n",
        Kind::Exponent => "g",
        Kind::Month => "M",
    };
    let flags = [
        (rules.dictionary, 'd'),
        (rules.fold, 'f'),
        (rules.printable, 'i'),
        (rules.no_blanks, 'w'),
        (rules.reverse, 'r'),
    ];
    kind.chars().chain(flags.iter().filter(|flag| flag.0).map(|flag| flag.1)).collect()
}

/// `key` in one of the two notations.  A key that ends where the line starts is only possible in
/// the first.
fn notation(key: &Key, is_posix: bool) -> Vec<String> {
    let is_posix = is_posix && key.end.is_none_or(|end| end.fields + end.characters > 0);
    let blank = |position: &Position| if position.skips_blanks { "b" } else { "" };
    let (start, rules) = (&key.start, letters(&key.rules));
    if !is_posix {
        let first = format!("+{}.{}{}{rules}", start.fields, start.characters, blank(start));
        let last = key.end.map(|end| format!("-{}.{}{}", end.fields, end.characters, blank(&end)));
        return [first].into_iter().chain(last).collect();
    }
    let mut value = format!("{}.{}{}", start.fields + 1, start.characters + 1, blank(start));
    match &key.end {
        None => value += &rules,
        Some(end) if end.characters == 0 => {
            value += &format!(",{}{}{rules}", end.fields, blank(end));
        }
        Some(end) => {
            value += &format!(",{}.{}{}{rules}", end.fields + 1, end.characters, blank(end));
        }
    }
    vec!["-k".into(), value]
}

/// The order as the manual's page has it, done in the plainest way: a line is its characters.
mod model {
    use super::*;

    pub type Line = Vec<Vec<u8>>;

    pub fn characters(line: &[u8]) -> Line {
        line.utf8_chunks()
            .flat_map(|chunk| {
                let runes = chunk.valid().chars().map(|rune| String::from(rune).into_bytes());
                let strays = chunk.invalid().iter().map(|&byte| vec![byte]);
                runes.chain(strays).collect::<Vec<_>>()
            })
            .collect()
    }

    fn is_blank(character: &[u8]) -> bool {
        character == b" " || character == b"\t"
    }

    /// The first and last place of each field.
    fn fields(line: &Line, separator: Option<char>) -> Vec<(usize, usize)> {
        let mut fields = Vec::new();
        let mut start = 0;
        for at in 0..=line.len() {
            let is_end = match separator {
                Some(separator) => {
                    at == line.len() || line[at] == String::from(separator).into_bytes()
                }
                None => {
                    at > start
                        && (at == line.len() || is_blank(&line[at]) && !is_blank(&line[at - 1]))
                }
            };
            if is_end {
                fields.push((start, at));
                start = if separator.is_some() { at + 1 } else { at };
            }
        }
        fields
    }

    fn place(line: &Line, separator: Option<char>, position: &Position) -> usize {
        let fields = fields(line, separator);
        let mut at = fields.get(position.fields).map_or(line.len(), |field| field.0);
        while position.skips_blanks && at < line.len() && is_blank(&line[at]) {
            at += 1;
        }
        line.len().min(at + position.characters)
    }

    fn key(line: &Line, separator: Option<char>, key: &Key) -> Line {
        let start = place(line, separator, &key.start);
        let end = match &key.end {
            None => line.len(),
            Some(end) if end.characters > 0 => place(line, separator, end),
            Some(end) if end.fields == 0 => 0,
            Some(end) => {
                fields(line, separator).get(end.fields - 1).map_or(line.len(), |field| field.1)
            }
        };
        if start < end { line[start..end].to_vec() } else { Line::new() }
    }

    /// The number as its sign and its digits, with as many places before the point as after it.
    fn number(key: &Line, has_exponent: bool) -> (i32, Vec<u8>) {
        let text: String = key
            .iter()
            .map(|c| if c.len() == 1 && c[0] < 128 { c[0] as char } else { '?' })
            .collect();
        let text = text.trim_start_matches([' ', '\t']);
        let sign = if text.starts_with('-') { -1 } else { 1 };
        let text = text.strip_prefix(['-', '+']).unwrap_or(text);
        let end = |text: &str| text.find(|c: char| !c.is_ascii_digit()).unwrap_or(text.len());
        let (whole, rest) = text.split_at(end(text));
        let (part, rest) = match rest.strip_prefix('.') {
            Some(rest) => rest.split_at(end(rest)),
            None => ("", rest),
        };
        let mut exponent = 0;
        if has_exponent && let Some(rest) = rest.strip_prefix(['e', 'E']) {
            let is_negative = rest.starts_with('-');
            let rest = rest.strip_prefix(['-', '+']).unwrap_or(rest);
            exponent = rest[..end(rest)].parse::<i32>().unwrap_or(0);
            exponent = if is_negative { -exponent } else { exponent }.clamp(-9000, 9000);
        }
        let places = if has_exponent { 15_000 } else { 40 };
        let mut digits = vec![b'0'; 2 * places];
        for (at, digit) in (0..).zip(whole.bytes().chain(part.bytes())) {
            digits[(places as i32 - whole.len() as i32 + at - exponent) as usize] = digit;
        }
        let is_zero = digits.iter().all(|&digit| digit == b'0');
        (if is_zero { 0 } else { sign }, digits)
    }

    fn month(key: &Line) -> usize {
        let name = key.iter().skip_while(|c| is_blank(c)).take(3).flatten();
        let name = String::from_utf8_lossy(&name.copied().collect::<Vec<_>>()).to_uppercase();
        let months = "JAN FEB MAR APR MAY JUN JUL AUG SEP OCT NOV DEC";
        if name.len() != 3 || name.contains(' ') {
            return 0;
        }
        months.split(' ').position(|month| month == name).map_or(0, |at| at + 1)
    }

    fn significant(key: &Line, rules: &Rules) -> Vec<u8> {
        let mut all = Vec::new();
        for character in key {
            let rune = core::str::from_utf8(character).ok().and_then(|text| text.chars().next());
            let is_letter = rune.is_some_and(char::is_alphanumeric);
            let is_ascii = character.len() == 1 && (0o40..=0o176).contains(&character[0]);
            if rules.dictionary && !is_letter && !is_blank(character)
                || rules.printable && !is_ascii
                || rules.no_blanks && is_blank(character)
            {
                continue;
            }
            match rune {
                Some('é' | 'É') if rules.fold => all.push(b'E'),
                Some('ñ') if rules.fold => all.push(b'N'),
                Some('ж') if rules.fold => all.extend("Ж".bytes()),
                Some('a'..='z') if rules.fold => all.push(character[0] - 32),
                _ => all.extend(character),
            }
        }
        all
    }

    pub fn compare(one: &Line, other: &Line, order: &Order) -> Ordering {
        for given in &order.keys {
            let [one, other] = [one, other].map(|line| key(line, order.separator, given));
            let numbers = |has_exponent| {
                let (one, other) = (number(&one, has_exponent), number(&other, has_exponent));
                let sizes = || if one.0 < 0 { other.1.cmp(&one.1) } else { one.1.cmp(&other.1) };
                one.0.cmp(&other.0).then_with(sizes)
            };
            let rules = &given.rules;
            let result = match rules.kind {
                Kind::Text => significant(&one, rules).cmp(&significant(&other, rules)),
                Kind::Number => numbers(false),
                Kind::Exponent => numbers(true),
                Kind::Month => month(&one).cmp(&month(&other)),
            };
            if result.is_ne() {
                return if rules.reverse { result.reverse() } else { result };
            }
        }
        Ordering::Equal
    }

    /// Put each line in its place, after those that are equal, or leave it out.
    pub fn sort(lines: &[Vec<u8>], order: &Order, is_unique: bool) -> Vec<Vec<u8>> {
        let mut sorted: Vec<Line> = Vec::new();
        for line in lines {
            let line = characters(line);
            let bytes = |line: &Line| line.concat();
            let compared = |other: &Line| {
                compare(other, &line, order).then_with(|| match (is_unique, order.reverse) {
                    (true, _) => Ordering::Equal,
                    (_, false) => bytes(other).cmp(&bytes(&line)),
                    (_, true) => bytes(&line).cmp(&bytes(other)),
                })
            };
            let at = sorted.iter().position(|other| compared(other).is_gt());
            let at = at.unwrap_or(sorted.len());
            if !is_unique || at == 0 || compared(&sorted[at - 1]).is_ne() {
                sorted.insert(at, line);
            }
        }
        sorted.iter().map(|line| line.concat()).collect()
    }
}

/// Random lines, flags and keys, given as arguments, against the model.
#[test]
fn as_the_model_sorts() {
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    for round in 0..if cfg!(miri) { 5 } else { 6000 } {
        let separator = [None, None, Some(':'), Some('é')][random.below(4)];
        let is_unique = random.below(3) == 0;
        let rules = if random.is() { random.rules() } else { Rules::default() };
        let is_blank = random.below(4) == 0;
        let mut args: Vec<String> = Vec::new();
        args.extend(separator.map(|separator| format!("-t{separator}")));
        args.extend(is_unique.then(|| "-u".into()));
        args.extend(is_blank.then(|| "-b".into()));
        let flags = letters(&rules);
        args.extend((!flags.is_empty()).then(|| format!("-{flags}")));

        let mut order = Order { separator, keys: Vec::new(), reverse: rules.reverse };
        for _ in 0..random.below(4) {
            let mut key = Key {
                start: random.position(),
                end: random.is().then(|| random.position()),
                rules: if random.is() { random.rules() } else { Rules::default() },
            };
            args.extend(notation(&key, random.is()));
            let blanks = key.start.skips_blanks || key.end.is_some_and(|end| end.skips_blanks);
            if key.rules == Rules::default() && !blanks {
                key.rules = rules;
                key.start.skips_blanks = is_blank;
                key.end = key.end.map(|end| Position { skips_blanks: is_blank, ..end });
            }
            order.keys.push(key);
        }
        if order.keys.is_empty() {
            let start = Position { skips_blanks: is_blank, ..Position::default() };
            order.keys.push(Key { start, end: None, rules });
        }
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        assert_eq!(command(&args).order, order, "{args:?}");

        let lines: Vec<Vec<u8>> = (0..random.below(12)).map(|_| random.line()).collect();
        let join = |lines: &[Vec<u8>]| -> Vec<u8> {
            lines.iter().flat_map(|line| line.iter().copied().chain(*b"\n")).collect()
        };
        let expected = join(&model::sort(&lines, &order, is_unique));
        let shown = lines.iter().map(|line| line.escape_ascii());
        let shown: Vec<_> = shown.map(|line| format!("{line}")).collect();
        let found = sorted(&args, &[&join(&lines)]);
        assert!(
            found == expected,
            "round {round}: {args:?} on {shown:?}\n{}\nnot\n{}",
            found.escape_ascii(),
            expected.escape_ascii()
        );
    }
}

/// Arguments made of what may be in them never panic, and what is taken sorts.
#[test]
fn random_arguments() {
    const PIECES: [&str; 30] = [
        "-",
        "+",
        "-k",
        "-t",
        "-o",
        "-T",
        "--",
        ",",
        ".",
        "0",
        "1",
        "2",
        "9999999999999999999",
        "b",
        "c",
        "d",
        "f",
        "g",
        "i",
        "m",
        "M",
        "n",
        "r",
        "u",
        "w",
        "x",
        "é",
        "",
        " ",
        "\u{10ffff}",
    ];
    let mut random = Random(77);
    let (mut right, mut wrong) = (0, 0);
    for _ in 0..if cfg!(miri) { 300 } else { 200_000 } {
        let args: Vec<String> = (0..random.below(5))
            .map(|_| (0..random.below(6)).map(|_| PIECES[random.below(PIECES.len())]).collect())
            .collect();
        match parse(args.iter().map(String::as_str)) {
            Ok((command, files)) => {
                right += 1;
                assert!(files.count() <= args.len() && !command.order.keys.is_empty());
                let mut text =
                    text(&[&random.line(), &random.line(), &random.line()], &command.order);
                text.sort(&command.order, command.is_unique);
                assert_eq!(text.disorder(&command.order, command.is_unique), None);
            }
            Err(Fault::Argument(arg, _)) => {
                wrong += 1;
                assert!(args.iter().any(|given| given.ends_with(arg)));
            }
            Err(Fault::Usage) => wrong += 1,
        }
        Options::parse(args.iter().map(String::as_str));
    }
    assert!(cfg!(miri) || right > 10_000 && wrong > 10_000, "{right} {wrong}");
}

/// Rows of lines that are the worst for a simple sort.
#[test]
fn many_lines() {
    let count = if cfg!(miri) { 40 } else { 50_000 };
    let mut random = Random(5);
    let numbers: [Vec<usize>; 5] = [
        (0..count).collect(),
        (0..count).rev().collect(),
        (0..count).map(|at| at % 7).collect(),
        (0..count).map(|at| if at % 2 == 0 { at } else { count - at }).collect(),
        (0..count).map(|_| random.below(count)).collect(),
    ];
    for mut numbers in numbers {
        let lines = |numbers: &[usize]| -> Vec<u8> {
            numbers.iter().flat_map(|number| format!("{number}\n").into_bytes()).collect()
        };
        let input = lines(&numbers);
        numbers.sort();
        assert!(sorted(&["-n"], &[&input]) == lines(&numbers));
        numbers.dedup();
        assert!(sorted(&["-nu"], &[&input]) == lines(&numbers));
    }
}

/// Of many lines whose keys are equal `-u` keeps the first.
#[test]
fn the_first_of_equal_lines_stays() {
    let numbers = if cfg!(miri) { 0..60 } else { 0..5000 };
    let input: String = numbers.map(|at| format!("{} {at}\n", at * 7 % 10)).collect();
    let expected: String = (0..10)
        .map(|key| (0..10).find(|at| at * 7 % 10 == key).unwrap())
        .enumerate()
        .map(|(key, at)| format!("{key} {at}\n"))
        .collect();
    assert_eq!(sorted(&["-u", "-k1,1n"], &[input.as_bytes()]), expected.as_bytes());
}

#[track_caller]
fn uniq(args: &[&str], lines: &[u8]) -> Vec<u8> {
    let (options, file) = Options::parse(args.iter().copied()).expect("the arguments are right");
    assert_eq!(file, None);
    let mut run = Run::new(options);
    let mut all = Vec::new();
    let mut out = |count: Option<usize>, line: &[u8]| {
        all.extend(count.map(|count| format!("{count}\t")).unwrap_or_default().bytes());
        all.extend([line, b"\n"].concat());
    };
    for line in lines.strip_suffix(b"\n").unwrap_or(lines).split(|&byte| byte == b'\n') {
        run.line(line, &mut out).unwrap();
    }
    run.end(&mut out);
    all
}

#[test]
fn uniq_writes_what_is_asked() {
    for (args, lines, expected) in [
        (&[][..], "a\na\nb\na\n", "a\nb\na\n"),
        (&["-u"], "a\na\nb\na\n", "b\na\n"),
        (&["-d"], "a\na\na\nb\nc\nc", "a\nc\n"),
        (&["-ud"], "a\na\nb\n", "a\nb\n"),
        (&["-c"], "a\na\nb\n", "2\ta\n1\tb\n"),
        (&["-cu"], "a\na\nb\n", "2\ta\n1\tb\n"),
        (&["-c", "-d"], "a\na\nb\n", "2\ta\n1\tb\n"),
        (&[], "\n\n\na\n", "\na\n"),
        (&["-1"], "1 x\n2 x\n3  x\n4\n5\n", "1 x\n3  x\n4\n"),
        (&["-1", "+1"], "1 x\n2\tx\n3 y\n", "1 x\n3 y\n"),
        (&["+1"], "ax\nbx\néx\nx\n\n", "ax\nx\n"),
        (&["-2"], " a b c\nd e c\n", " a b c\n"),
        (&["-99999999999", "+99999999999"], "a\nb\n", "a\n"),
    ] {
        let found = uniq(args, lines.as_bytes());
        assert_eq!(String::from_utf8(found).unwrap(), expected, "{args:?} {lines:?}");
    }
    assert_eq!(uniq(&["+1"], b"\xffa\n\xc3\xa9a\n\0a\nb\0\n"), b"\xffa\nb\0\n");
}

#[test]
fn arguments_of_uniq() {
    let parse = |args: &[&'static str]| Options::parse(args.iter().copied());
    let options = Options { unique: true, counts: true, fields: 2, ..Options::default() };
    assert_eq!(parse(&["-cu", "-2", "a"]), Some((options, Some("a"))));
    assert_eq!(parse(&["--", "-a"]), Some((Options::default(), Some("-a"))));
    assert_eq!(parse(&["+a"]), Some((Options::default(), Some("+a"))));
    assert_eq!(parse(&["-"]), Some((Options::default(), Some("-"))));
    for args in [&["-x"][..], &["-1x"], &["-u1"], &["+1x"], &["a", "b"], &["-99999999999999999999"]]
    {
        assert_eq!(parse(args), None, "{args:?}");
    }
}

/// `uniq` against runs found by comparing every line with the one before it.
#[test]
fn as_the_model_does_uniq() {
    let mut random = Random(3);
    for _ in 0..if cfg!(miri) { 50 } else { 20_000 } {
        let [unique, repeated, counts] = [(); 3].map(|()| random.below(3) == 0);
        let (fields, characters) = (random.below(3), random.below(3));
        let mut args = vec![format!("-{fields}"), format!("+{characters}")];
        args.extend(unique.then(|| "-u".into()));
        args.extend(repeated.then(|| "-d".into()));
        args.extend(counts.then(|| "-c".into()));
        let lines: Vec<Vec<u8>> = (0..1 + random.below(8))
            .map(|_| [b"a", b"b", b" ", "é".as_bytes()].map(|c| c.repeat(random.below(2))).concat())
            .collect();
        let rest = |line: &Vec<u8>| {
            let mut line = model::characters(line);
            for _ in 0..fields {
                while line.first().is_some_and(|c| *c == b" ") {
                    line.remove(0);
                }
                while line.first().is_some_and(|c| *c != b" ") {
                    line.remove(0);
                }
            }
            line.into_iter().skip(characters).collect::<Vec<_>>()
        };
        let mut expected = Vec::new();
        for run in lines.chunk_by(|one, other| rest(one) == rest(other)) {
            if counts {
                expected.extend(format!("{}\t", run.len()).into_bytes());
            }
            if counts || unique == repeated || unique && run.len() == 1 || repeated && run.len() > 1
            {
                expected.extend([&run[0][..], b"\n"].concat());
            }
        }
        let args: Vec<&str> = args.iter().map(String::as_str).collect();
        let input = lines.iter().flat_map(|line| [&line[..], b"\n"].concat()).collect::<Vec<_>>();
        assert_eq!(uniq(&args, &input), expected, "{args:?} {}", input.escape_ascii());
    }
}
