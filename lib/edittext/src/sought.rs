//! Addresses by the words of `sam(1)`, and compared with a slow way to find them.

extern crate std;

use std::format;
use std::ops::Range;
use std::string::{String, ToString};
use std::vec::Vec;

use crate::address::AddressError::{self, *};
use crate::address::{Address, Patterns, delimited};
use crate::testalloc::with_allocations;
use crate::tests::{LARGE, Random, rounds, starts, text, time};
use crate::{Text, name_start};

fn find(text: &mut Text, address: &str, dot: Range<usize>) -> Result<Range<usize>, AddressError> {
    let parsed = Address::parse(address.as_bytes()).unwrap();
    assert_eq!(parsed.as_bytes(), address.as_bytes());
    text.find_address(&parsed, dot, Some(1..2), &mut Patterns::default())
}

/// Expect each address to be the text between the brackets in a copy of `plain`, when dot is
/// `dot`.
fn check(plain: &str, dot: Range<usize>, rows: &[(&str, &str)]) {
    for (address, marked) in rows {
        let start = marked.find('[').unwrap();
        let end = marked.find(']').unwrap() - 1;
        assert_eq!(marked.replace(['[', ']'], ""), plain, "{address}");
        let found = find(&mut text(plain), address, dot.clone());
        assert_eq!(found, Ok(start..end), "{address}");
    }
}

#[test]
fn addresses_are_as_in_the_manual() {
    let plain = "one\ntwo\nthree\ntwo\n";
    check(
        plain,
        5..6,
        &[
            ("#0", "[]one\ntwo\nthree\ntwo\n"),
            ("#5", "one\nt[]wo\nthree\ntwo\n"),
            ("0", "[]one\ntwo\nthree\ntwo\n"),
            ("1", "[one\n]two\nthree\ntwo\n"),
            ("5", "one\ntwo\nthree\ntwo\n[]"),
            ("$", "one\ntwo\nthree\ntwo\n[]"),
            (".", "one\nt[w]o\nthree\ntwo\n"),
            ("'", "o[n]e\ntwo\nthree\ntwo\n"),
            ("/two/", "one\ntwo\nthree\n[two]\n"),
            ("0/two/", "one\n[two]\nthree\ntwo\n"),
            ("?two?", "one\ntwo\nthree\n[two]\n"),
            ("?one?", "[one]\ntwo\nthree\ntwo\n"),
            ("/o\\nt/", "one\ntw[o\nt]hree\ntwo\n"),
            ("/one", "[one]\ntwo\nthree\ntwo\n"),
            ("/two///", "one\n[two]\nthree\ntwo\n"),
            ("./t///", "one\ntwo\nthree\n[t]wo\n"),
            (".,/th/", "one\nt[wo\nth]ree\ntwo\n"),
            (",", "[one\ntwo\nthree\ntwo\n]"),
            ("0,$", "[one\ntwo\nthree\ntwo\n]"),
            ("2,", "one\n[two\nthree\ntwo\n]"),
            (",2", "[one\ntwo\n]three\ntwo\n"),
            ("2,3", "one\n[two\nthree\n]two\n"),
            ("1;+", "[one\ntwo\n]three\ntwo\n"),
            ("1,+", "[one\ntwo\nthree\n]two\n"),
            ("0;/two/", "[one\ntwo]\nthree\ntwo\n"),
            ("+", "one\ntwo\n[three\n]two\n"),
            ("-", "[one\n]two\nthree\ntwo\n"),
            ("+-", "one\n[two\n]three\ntwo\n"),
            ("-+", "one\n[two\n]three\ntwo\n"),
            ("1-+", "[one\n]two\nthree\ntwo\n"),
            ("+0", "one\ntw[o\n]three\ntwo\n"),
            ("-0", "one\n[t]wo\nthree\ntwo\n"),
            ("-0,+0", "one\n[two\n]three\ntwo\n"),
            ("--", "[]one\ntwo\nthree\ntwo\n"),
            ("++", "one\ntwo\nthree\n[two\n]"),
            ("+2", "one\ntwo\nthree\n[two\n]"),
            ("2+#1", "one\ntwo\nt[]hree\ntwo\n"),
            ("2#1", "one\ntwo\nt[]hree\ntwo\n"),
            ("2-#", "one[]\ntwo\nthree\ntwo\n"),
            ("-#1,+#1", "one\n[two]\nthree\ntwo\n"),
            ("$-/t/", "one\ntwo\nthree\n[t]wo\n"),
            ("3-/t/", "one\n[t]wo\nthree\ntwo\n"),
            ("3+?t?", "one\n[t]wo\nthree\ntwo\n"),
            ("3-?t?", "one\ntwo\nthree\n[t]wo\n"),
            ("3/t/", "one\ntwo\nthree\n[t]wo\n"),
            ("/three/+", "one\ntwo\nthree\n[two\n]"),
            ("/^/", "one\ntwo\n[]three\ntwo\n"),
            ("0/^/", "[]one\ntwo\nthree\ntwo\n"),
        ],
    );
    check("a?b/c", 0..0, &[("?[?]?", "a[?]b/c"), ("/[/]/", "a?b[/]c"), ("/\\//", "a?b[/]c")]);
    check("a\nb", 3..3, &[("+-", "a\n[b]"), ("+", "a\nb[]"), ("-+", "a\n[b]"), ("2+", "a\nb[]")]);
    check("a\nb", 0..0, &[("$-", "[a\n]b"), ("$+-", "a\n[b]")]);
    check(
        "",
        0..0,
        &[("0", "[]"), ("1", "[]"), ("$", "[]"), (",", "[]"), ("+", "[]"), ("/^/", "[]")],
    );
    check("é\u{20ac}x", 0..0, &[("#1", "é[]€x"), ("#2,#3", "é€[x]"), ("$-#1", "é€[]x")]);
}

/// Matches are in the limit wherever dot is, and lines are counted in all of the text.
#[test]
fn expressions_are_looked_for_in_a_limit() {
    let plain = "a1\na2\na3\na4\n";
    let find = |address: &str, dot: Range<usize>, limit: Range<usize>| {
        let parsed = Address::parse(address.as_bytes()).unwrap();
        text(plain).find_address_in(&parsed, dot, limit, &mut Patterns::default())
    };
    for (address, dot, want) in [
        ("/a./", 0..0, Ok(3..5)),
        ("/a./", 3..5, Ok(6..8)),
        ("/a./", 6..8, Ok(3..5)),
        ("/a./", 11..11, Ok(3..5)),
        ("?a.?", 0..0, Ok(6..8)),
        ("?a.?", 6..8, Ok(3..5)),
        ("?a.?", 3..5, Ok(6..8)),
        ("?a.?", 11..11, Ok(6..8)),
        ("/a.\\n/", 3..5, Ok(3..6)),
        ("/a.\\na/", 0..0, Ok(3..7)),
        ("/a4/", 0..0, Err(NoMatch)),
        ("?a1?", 11..11, Err(NoMatch)),
        ("4", 0..0, Ok(9..12)),
        (",", 0..0, Ok(0..12)),
        ("#1", 0..0, Ok(1..1)),
    ] {
        assert_eq!(find(address, dot, 3..8), want, "{address}");
    }
    assert_eq!(find("/a1/", 3..3, 0..12), Ok(0..2));
    assert_eq!(find("/x*/", 5..5, 5..5), Ok(5..5));
    for start in 0..=plain.len() {
        for end in start..=plain.len() {
            for (address, dot) in
                ["/a/", "?a?", "/a.\\n/", "?^?", "/$/"].iter().zip([0, 4, 12, 5, 3])
            {
                if let Ok(found) = find(address, dot..dot, start..end) {
                    assert!(start <= found.start && found.end <= end, "{address} {start} {end}");
                }
            }
        }
    }
}

#[test]
fn what_is_not_there_is_an_error() {
    let expression = |error| Expression(error);
    for (address, want) in [
        ("4", NoLine),
        ("99999999999999999999999", NoLine),
        ("2+2", NoLine),
        ("$+2", NoLine),
        ("1-2", NoLine),
        ("+99999999999999999999999", NoLine),
        ("-99999999999999999999999", NoLine),
        ("#9", NoCharacter),
        ("1-#1", NoCharacter),
        ("$+#99999999999999999999999", NoCharacter),
        ("/x/", NoMatch),
        ("?x?", NoMatch),
        ("//", NoExpression),
        ("??", NoExpression),
        ("#5,#2", Backwards),
        ("$;0", Backwards),
        ("/(/", expression(regexp::Error::UnmatchedOpen)),
        ("?[?", expression(regexp::Error::UnmatchedOpenBracket)),
        ("/a\\", expression(regexp::Error::TrailingBackslash)),
    ] {
        assert_eq!(find(&mut text("one\ntwo"), address, 0..0), Err(want), "{address}");
    }
    let mark = Address::parse(b"'").unwrap();
    let mut patterns = Patterns::default();
    assert_eq!(text("one").find_address(&mark, 0..0, None, &mut patterns), Err(NoMark));
}

#[test]
fn an_address_ends_where_the_command_begins() {
    for (source, want) in [
        ("5s/a/b/", "5"),
        ("/a/d", "/a/"),
        ("/a/,/b/c/x/", "/a/,/b/"),
        (",x/a/", ","),
        ("12.", "12"),
        ("12 ,", "12"),
        ("/a b\nc/", "/a b"),
        ("#3#4x", "#3#4"),
        ("+#x", "+#"),
        ("5#x", "5"),
        ("$$", "$"),
        ("$+$", "$+$"),
        ("p", ""),
        ("#", ""),
        ("\"a\"", ""),
        ("", ""),
        ("\n", ""),
    ] {
        let found = Address::parse(source.as_bytes()).map_or(&b""[..], |found| found.as_bytes());
        assert_eq!(found, want.as_bytes(), "{source}");
    }
    let open = |source: &str| Address::parse(source.as_bytes()).unwrap().open();
    assert_eq!(
        [open("5/a"), open("5/a/"), open("/a/?"), open("/")],
        [Some(1), None, Some(3), Some(0)]
    );
    assert_eq!(delimited(b"a\\/[/]b/c", b'/'), (7, true));
    assert_eq!(delimited(b"a\\", b'/'), (2, false));
}

#[test]
fn an_empty_expression_is_the_last_right_one() {
    let mut text = text("ab ab ab");
    let mut patterns = Patterns::default();
    let mut find = |address: &str, dot| {
        let address = Address::parse(address.as_bytes()).unwrap();
        text.find_address(&address, dot, None, &mut patterns)
    };
    assert_eq!(find("/b/", 0..0), Ok(1..2));
    assert!(find("/(/", 0..0).is_err());
    assert_eq!(find("//", 1..2), Ok(4..5));
    assert_eq!(find("??", 1..2), Ok(7..8));
    assert_eq!(find("//", 7..8), Ok(1..2));
}

/// What would take minutes in a large text is an error after a while.
#[test]
#[cfg_attr(miri, ignore = "takes too long")]
fn a_long_search_is_given_up() {
    let mut text = text("a word and\n".repeat(200_000) + "zebra");
    let mut patterns = Patterns::default();
    let mut find = |source: &str| {
        let address = Address::parse(source.as_bytes()).unwrap();
        text.find_address(&address, 0..0, None, &mut patterns)
    };
    assert!(find("/zebra/").is_ok());
    assert!(find("/no zebra/").is_err_and(|error| error == NoMatch));
    let slow = Err(Expression(regexp::Error::TooSlow));
    assert_eq!(find(&("/zebra/".to_string() + &"//".repeat(400))), slow);
    assert_eq!(find(&format!("/{}Z/", "[a-z]?".repeat(200))), slow);
    assert_eq!(find(&format!("-/Z{}/", "[a-z]?".repeat(200))), slow);
    assert_eq!(find(&"+-".repeat(200_000)), slow);
    assert!(find("//").is_err_and(|error| error != NoExpression));
    assert!(find("/zebra/").is_ok());
}

/// Without memory for an expression nothing is lost, and it can be asked for again.
#[test]
fn no_memory_for_an_expression_is_an_error() {
    let mut text = text("ab ab");
    let mut patterns = Patterns::default();
    let mut find = |source: &str, memory| {
        let address = Address::parse(source.as_bytes()).unwrap();
        with_allocations(memory, || text.find_address(&address, 0..0, None, &mut patterns))
    };
    assert_eq!(find("/b/", usize::MAX), Ok(1..2));
    let mut count = 0;
    while let Err(error) = find("?b a?", count) {
        assert_eq!(error, Expression(regexp::Error::NoMemory));
        assert_eq!(find("//", usize::MAX), Ok(1..2));
        count += 1;
    }
    assert!(count > 5);
    assert_eq!(find("//", usize::MAX), Ok(1..4));
}

#[test]
fn a_name_is_found_before_a_place() {
    for (bytes, want) in [
        (&b"see /a/b-c.rs"[..], 4),
        (b"see ", 4),
        ("(né".as_bytes(), 1),
        (b"a\xffb", 2),
        (b"a\xc3", 2),
        (b"", 0),
    ] {
        assert_eq!(name_start(bytes), want, "{bytes:?}");
    }
}

/// Whether an expression matches all of a range of a text.
type Matches = fn(&[u8], Range<usize>) -> bool;

/// The expressions that the slow way knows, each with whether it matches all of `range`.
const EXPRESSIONS: [(&str, Matches); 7] = [
    ("a", |text, range| text[range] == *b"a"),
    ("b\\n", |text, range| text[range] == *b"b\n"),
    ("a*", |text, range| text[range].iter().all(|&b| b == b'a')),
    ("b+", |text, range| !range.is_empty() && text[range].iter().all(|&b| b == b'b')),
    ("^", |text, range| range.is_empty() && (range.start == 0 || text[range.start - 1] == b'\n')),
    ("$", |text, range| range.is_empty() && text.get(range.end).is_none_or(|&b| b == b'\n')),
    ("a.", |text, range| {
        let starts = starts(&text[range.clone()]);
        text[range.clone()].starts_with(b"a") && starts.len() == 3 && !text[range].ends_with(b"\n")
    }),
];

/// A slow and simple way to find an address, in a copy of the text that always ends with a
/// newline.
struct Slow {
    text: Vec<u8>,
    ended: Vec<u8>,
    dot: Range<usize>,
}

/// A place, and whether it is dot or a match.
type Found = Option<(Range<usize>, bool)>;

impl Slow {
    /// The lines of the copy, the last of which is empty.
    fn lines(&self) -> Vec<Range<usize>> {
        let mut at = 0;
        let mut lines: Vec<_> = self
            .ended
            .split_inclusive(|&b| b == b'\n')
            .map(|line| {
                at += line.len();
                at - line.len()..at
            })
            .collect();
        lines.push(at..at);
        lines
    }

    /// The end of a line that isn't the empty one after the last is in the text.
    fn whole(&self, line: Range<usize>) -> Range<usize> {
        if line.is_empty() { line } else { line.start..line.end.min(self.text.len()) }
    }

    fn matches(&self, expression: usize) -> Vec<Range<usize>> {
        let starts = starts(&self.text);
        let all = starts.iter().flat_map(|&s| starts.iter().map(move |&e| s..e));
        let is_match = EXPRESSIONS[expression].1;
        all.filter(|range| range.start <= range.end && is_match(&self.text, range.clone()))
            .collect()
    }

    /// Take a random simple address after `base`, write it to `out`, and return where it is.
    fn simple(&self, random: &mut Random, base: Found, is_back: bool, out: &mut String) -> Found {
        let is_alone = base.is_none();
        let (from, is_found) = base.unwrap_or((self.dot.clone(), true));
        let n = random.below(4);
        let lines = self.lines();
        match random.below(8) {
            0..=2 => {
                *out += &n.to_string();
                let line = match (n, is_alone, is_back) {
                    (0, true, _) => 0..0,
                    (_, true, _) => {
                        let is_ended = self.text.len() == self.ended.len();
                        let count = lines.len() - usize::from(!is_ended);
                        lines[..count].get(n - 1)?.clone()
                    }
                    (0, _, false) => {
                        let end = lines.iter().find(|line| line.start >= from.end)?.start;
                        from.end..if from.end > self.text.len() {
                            end
                        } else {
                            end.min(self.text.len())
                        }
                    }
                    (0, _, true) => {
                        let line = lines.iter().rfind(|line| line.start <= from.start)?;
                        line.start..from.start
                    }
                    (_, _, false) => {
                        let mut lines = lines.iter().filter(|line| line.start >= from.end);
                        lines.nth(n - 1)?.clone()
                    }
                    (_, _, true) => {
                        let is_before =
                            |line: &&Range<usize>| line.end <= from.start && !line.is_empty();
                        let before: Vec<_> = lines.iter().filter(is_before).cloned().collect();
                        core::iter::once(0..0).chain(before).rev().nth(n - 1)?
                    }
                };
                Some((self.whole(line), false))
            }
            3 | 4 => {
                *out += &format!("#{n}");
                let starts = starts(&self.text);
                let nth =
                    |at: usize| starts.iter().position(|&start| start == at.min(self.text.len()));
                let to = match (is_alone, is_back) {
                    (true, _) => n,
                    (_, false) => nth(from.end)? + n,
                    (_, true) => nth(from.start)?.checked_sub(n)?,
                };
                let at = *starts.get(to)?;
                Some((at..at, false))
            }
            _ => {
                let expression = random.below(EXPRESSIONS.len());
                let is_question = random.below(2) == 0;
                let delimiter = if is_question { "?" } else { "/" };
                *out += &format!("{delimiter}{}{delimiter}", EXPRESSIONS[expression].0);
                let all = self.matches(expression);
                let len = self.text.len();
                let (start, end) = (from.start.min(len), from.end.min(len));
                let first = |from: usize, but: Option<usize>| {
                    let all = all
                        .iter()
                        .filter(|m| m.start >= from && but.is_none_or(|but| **m != (but..but)));
                    all.min_by_key(|m| (m.start, len - m.end)).cloned()
                };
                let last = |to: usize, but: Option<usize>| {
                    let all = all
                        .iter()
                        .filter(|m| m.end <= to && but.is_none_or(|but| **m != (but..but)));
                    all.min_by_key(|m| (len - m.end, m.start)).cloned()
                };
                let found = if is_back == is_question {
                    first(end, is_found.then_some(end)).or_else(|| first(0, None))
                } else {
                    last(start, is_found.then_some(start)).or_else(|| last(len, None))
                };
                Some((found?, true))
            }
        }
    }

    /// Write a random address without `,` or `;` to `out`, and return where it is.
    fn chain(&self, random: &mut Random, out: &mut String) -> Found {
        let mut found = Some((0..0, false));
        let mut is_failed = false;
        for n in 0..1 + random.below(3) {
            let sign =
                if n == 0 && random.below(2) == 0 { "" } else { ["+", "-"][random.below(2)] };
            *out += sign;
            let base = match (n, sign) {
                (0, "") => None,
                (0, _) => Some((self.dot.clone(), true)),
                _ => found,
            };
            found = self.simple(random, base, sign == "-", out);
            is_failed |= found.is_none();
            found = found.or(Some((0..0, false)));
        }
        found.filter(|_| !is_failed)
    }
}

#[test]
fn random_addresses_are_where_the_slow_way_finds_them() {
    let mut random = Random::new(11);
    let mut found = 0;
    let count = rounds(60_000, 200);
    for _ in 0..count {
        let parts = random.below(8);
        let mut bytes = Vec::new();
        for _ in 0..parts {
            let parts = [&b"a"[..], b"b", b"\n", b"a\n", "é".as_bytes(), b"\xff", b"b\n"];
            bytes.extend_from_slice(parts[random.below(parts.len())]);
        }
        let places = starts(&bytes);
        let mut place = || places[random.below(places.len())];
        let (start, end) = (place(), place());
        let dot = start.min(end)..start.max(end);
        let is_ended = bytes.last().is_none_or(|&b| b == b'\n');
        let ended = if is_ended { bytes.clone() } else { [&bytes[..], b"\n"].concat() };
        let mut slow = Slow { text: bytes.clone(), ended, dot: dot.clone() };
        let mut source = String::new();
        let mut want = slow.chain(&mut random, &mut source).map(|(range, _)| range);
        if random.below(3) == 0 {
            let separator = [",", ";"][random.below(2)];
            source += separator;
            if separator == ";" {
                slow.dot = want.clone().unwrap_or(0..0);
            }
            let second = slow.chain(&mut random, &mut source);
            want = want.zip(second).map(|(first, (second, _))| first.start..second.end);
        }
        let len = bytes.len();
        let want = want.map(|want| want.start.min(len)..want.end.min(len));
        let mut text = Text::new(bytes.clone(), LARGE).unwrap();
        let gap = places[random.below(places.len())];
        text.change(gap..gap, b"x").unwrap();
        text.undo(|_| ());
        let address = Address::parse(source.as_bytes()).unwrap();
        assert_eq!(address.as_bytes(), source.as_bytes());
        let got = text.find_address(&address, dot.clone(), None, &mut Patterns::default()).ok();
        let want = want.filter(|want| want.start <= want.end);
        let shown = String::from_utf8_lossy(&bytes);
        assert_eq!(got, want, "{source} in {shown:?} from {dot:?}");
        found += u64::from(got.is_some());
    }
    assert!(found > count / 4 && found < count, "{found}");
}

/// Whatever bytes are read as an address, it is the start of them, is read again as the same, and
/// is a place of the text or an error.
#[test]
fn random_bytes_are_an_address_or_none() {
    let mut random = Random::new(12);
    let parts = b"0123#/?$.',;+-ab\\[]*(\n \xc3\xa9";
    for _ in 0..rounds(200_000, 300) {
        let source: Vec<u8> =
            (0..random.below(12)).map(|_| parts[random.below(parts.len())]).collect();
        let Some(address) = Address::parse(&source) else { continue };
        let read = address.as_bytes();
        assert!(source.starts_with(read) && !read.is_empty());
        assert_eq!(Address::parse(read), Some(address));
        assert!(address.open().is_none_or(|open| b"/?".contains(&read[open])));
        let bytes = random.bytes(6);
        let places = starts(&bytes);
        let (from, to) = (random.below(20), random.below(20));
        let mut patterns = Patterns::default();
        if let Ok(range) =
            text(&bytes).find_address(&address, from..to, Some(to..from), &mut patterns)
        {
            assert!(range.start <= range.end);
            assert!(places.contains(&range.start) && places.contains(&range.end));
        }
    }
}

#[test]
#[ignore = "measures, in a release build"]
fn speed_of_addresses() {
    let line = "The quick brown fox jumps over the lazy d\u{f6}g (once), and\n";
    let bytes = line.repeat(10_000_000 / line.len()).into_bytes();
    let len = bytes.len();
    let mut text = Text::new(bytes, 1 << 24).unwrap();
    let mut patterns = Patterns::default();
    for source in
        ["/dodo/", "?dodo?", "/[a-z]+ing/", "170000", "#9000000", "$-1000", "/(/", "0/once/"]
    {
        let address = Address::parse(source.as_bytes()).unwrap();
        time(source, 5, |_| {
            text.change(len / 2..len / 2, b"").unwrap();
            let _ = text.find_address(&address, len / 2..len / 2, None, &mut patterns);
        });
    }
}
