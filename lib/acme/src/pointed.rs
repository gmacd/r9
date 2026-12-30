//! The file and the place in it that button 3 points at.
//!
//! # A click
//!
//! It takes the first of these that it is in or at an edge of, on its line:
//!
//! - A name with a `:` and an address after it, as [`Address`] has them.  The name is of the
//!   characters that [`name_start`] knows.
//! - A `:` and an address, at the start of the line or after a blank or a `(`.  It is a place in
//!   the window itself.  After a quote or another bracket it is part of a program, as in `x[:12]`.
//! - The name or the word there, for which there is nothing to do here.
//!
//! An address goes on as long as it can.  But `,`, `;`, `+`, `-` and `'` at its end are taken for
//! those of the sentence, and it is none when a letter, a digit, `_` or `/` follows, as in
//! `a:5th`, unless a `,`, `;` or `:` is between.  An expression must have its last delimiter, since
//! a `?` or `/` may also be something else, and a `?` before a blank ends a question.  Only an
//! expression without a name may go on without the delimiter, to the next blank.
//!
//! What compilers print, `name:12:5` or `name:12.5`, is character 5 of line 12, and where that goes
//! on to another place, as in `name:12.5-12.9` and `name:12:5-9`, it is where it begins.
//! `name:12-14` is those lines, if the second isn't before the first: in `sam` it would be
//! before the start of the text.  So a line of `grep -n` whose text begins with a number, as
//! `name:12:5 apples`, is taken for the character 5 too.
//!
//! # A sweep
//!
//! All of it is a name, or one with an address: `name:/a b` is the expression `a b`.  When there is
//! more after the address, as in a whole line of `grep -n`, that is as for a click.  When no
//! address is after the `:`, it is a text to be searched for.

use core::ops::Range;

use edittext::{Address, name_start};

/// The bytes on each side of a click that are looked at.
pub const REACH: usize = 1024;

/// A file, and what is said of the place in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Target<'a> {
    /// The name of the file, or nothing for the window itself.
    pub name: &'a [u8],
    pub place: Place<'a>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place<'a> {
    Unsaid,
    /// An address, and the number of a character in the line that it is, from 1.
    At(Address<'a>, Option<usize>),
    /// From a line to another.
    Lines(Address<'a>, Address<'a>),
}

/// What a click at the offset `at` in `text` points at, if there is a `:`, and where all of that is.
pub fn clicked(text: &[u8], at: usize) -> Option<(Target<'_>, Range<usize>)> {
    let is_newline = |&byte: &u8| byte == b'\n';
    let start = text[..at].iter().rposition(is_newline).map_or(0, |newline| newline + 1);
    let end = text[at..].iter().position(is_newline).map_or(text.len(), |len| at + len);
    let line = &text[start..end];
    let at = at - start;
    let colons = (0..line.len()).filter(|&colon| line[colon] == b':');
    let targets = colons.map(|colon| (name_start(&line[..colon]), colon));
    targets.take_while(|&(name, _)| name <= at).find_map(|(name, colon)| {
        let is_own = name == colon;
        if is_own && !line[..colon].last().is_none_or(is_opening) {
            return None;
        }
        let (place, len) = place(&line[colon + 1..], is_own)?;
        let is_in = at <= colon + 1 + len;
        let range = start + name..start + colon + 1 + len;
        is_in.then_some((Target { name: &line[name..colon], place }, range))
    })
}

/// What all of `text` points at, if there is a `:` and it may be meant so.
pub fn swept(text: &[u8]) -> Option<Target<'_>> {
    let colon = text.iter().position(|&byte| byte == b':')?;
    let (name, rest) = (&text[..colon], &text[colon + 1..]);
    let whole = || {
        let whole = Address::parse(rest).filter(|address| address.as_bytes() == rest);
        whole.map(|whole| (Place::At(whole, None), rest.len()))
    };
    let first = printed(rest).or_else(whole).or_else(|| place(rest, false));
    let is_mark = |byte: &u8| b".,:;".contains(byte);
    let place = match first {
        Some((_, len)) if name.is_empty() && !rest[len..].iter().all(is_mark) => return None,
        Some((place, _)) => place,
        None if rest.is_empty() && !name.is_empty() => Place::Unsaid,
        None => return None,
    };
    Some(Target { name, place })
}

/// A name without what may end a sentence after it, or be the start of an arrow.
pub fn trimmed(name: &[u8]) -> &[u8] {
    let len = name.iter().rposition(|byte| !b".-".contains(byte)).map_or(name.len(), |at| at + 1);
    &name[..len]
}

/// The place that `text` begins with, and its length.  `may_be_open` says whether an expression may
/// lack its last delimiter.
fn place(text: &[u8], may_be_open: bool) -> Option<(Place<'_>, usize)> {
    if let Some(printed) = printed(text) {
        return Some(printed);
    }
    let is_question = |pair: &[u8]| pair[0] == b'?' && pair[1].is_ascii_whitespace();
    let question = text.windows(2).position(is_question).unwrap_or(text.len());
    let mut address = Address::parse(&text[..question])?;
    if let Some(open) = address.open() {
        let source = address.as_bytes();
        let is_blank = |byte: &u8| byte.is_ascii_whitespace();
        let end = source[open..].iter().position(is_blank).map_or(source.len(), |len| open + len);
        let is_taken = may_be_open && end > open + 1;
        address = Address::parse(&source[..if is_taken { end } else { open }])?;
    }
    if address.open().is_none() {
        let is_of_sentence = |byte: &u8| b",;+-'".contains(byte);
        let source = address.as_bytes();
        let end = source.iter().rposition(|byte| !is_of_sentence(byte))? + 1;
        let is_dot = source[..end] == *b".";
        address = Address::parse(&source[..end]).filter(|_| !is_dot)?;
    }
    let len = address.as_bytes().len();
    is_end(&text[len..]).then_some((Place::At(address, None), len))
}

/// The place that `text` begins with as compilers print one, with the number of a character or
/// from one line to another, and its length.
fn printed(text: &[u8]) -> Option<(Place<'_>, usize)> {
    let (line, len) = number(text)?;
    let address = Address::parse(&text[..len])?;
    let after = |start: usize, marks: &[u8]| {
        let (mark, rest) = text[start..].split_first()?;
        let (n, len) = number(rest).filter(|_| marks.contains(mark))?;
        Some((n, start + 1 + len))
    };
    if let Some((column, end)) = after(len, b":.") {
        let to = after(end, b"-").map(|(_, end)| after(end, b":.").map_or(end, |(_, end)| end));
        let end = [to, Some(end)].into_iter().flatten().find(|&end| is_end(&text[end..]))?;
        return Some((Place::At(address, Some(column)), end));
    }
    let (last, end) =
        after(len, b"-").filter(|&(last, end)| last >= line && is_end(&text[end..]))?;
    let last = Address::parse(&text[len + 1..end]).filter(|_| last > 0)?;
    Some((Place::Lines(address, last), end))
}

/// The number that `text` begins with, and its length.
fn number(text: &[u8]) -> Option<(usize, usize)> {
    let len = text.iter().take_while(|byte| byte.is_ascii_digit()).count();
    Some((core::str::from_utf8(&text[..len]).ok()?.parse().ok()?, len))
}

/// Whether an address may end where `rest` follows.
fn is_end(rest: &[u8]) -> bool {
    let after = rest.iter().find(|byte| !b".+-'\"".contains(byte));
    after.is_none_or(|&byte| !(byte.is_ascii_alphanumeric() || b"_/#".contains(&byte)))
}

/// Whether what follows `byte` is not a part of what is before it.
fn is_opening(byte: &u8) -> bool {
    byte.is_ascii_whitespace() || *byte == b'('
}

#[cfg(test)]
mod tests {
    extern crate std;

    use super::*;
    use std::string::String;
    use std::vec::Vec;
    use std::{format, vec};

    fn show(target: Option<Target>) -> String {
        let lossy = |bytes| String::from_utf8_lossy(bytes).into_owned();
        let Some(Target { name, place }) = target else { return "none".into() };
        let place = match place {
            Place::Unsaid => String::new(),
            Place::At(address, None) => lossy(address.as_bytes()),
            Place::At(address, Some(column)) => format!("{} {column}", lossy(address.as_bytes())),
            Place::Lines(first, last) => {
                format!("{} to {}", lossy(first.as_bytes()), lossy(last.as_bytes()))
            }
        };
        format!("{}|{place}", lossy(name))
    }

    /// Each text has the places in brackets where a click gives the same, and all others give none.
    #[test]
    fn a_click_takes_a_name_with_an_address() {
        for (marked, want) in [
            ("[main.rs:12]", "main.rs|12"),
            ("see [main.rs:12].", "main.rs|12"),
            ("see [main.rs:12], and", "main.rs|12"),
            ("([main.rs:12])", "main.rs|12"),
            ("'[main.rs:12]'", "main.rs|12"),
            ("\"[main.rs:12]\"", "main.rs|12"),
            ("in [main.rs:12]?", "main.rs|12"),
            ("in [main.rs:12]? no?", "main.rs|12"),
            ("[main.rs:12]: text", "main.rs|12"),
            ("[main.rs:12]:text:3x", "main.rs|12"),
            ("[main.rs:12]:\tlet x", "main.rs|12"),
            ("  --> [src/main.rs:12:5]", "src/main.rs|12 5"),
            ("[/a/b.c:12:5]: error: no", "/a/b.c|12 5"),
            ("[a.c:12:5].", "a.c|12 5"),
            ("[a.y:12.3]: x", "a.y|12 3"),
            ("[a.y:12.3-12.9]: x", "a.y|12 3"),
            ("[a.y:12.3-9]: x", "a.y|12 3"),
            ("[a.c:12:3-9]: x", "a.c|12 3"),
            ("[a.c:12:3-14:9]: x", "a.c|12 3"),
            ("[a.c:12]:3-x", "a.c|12"),
            ("[a.c:12-14]: x", "a.c|12 to 14"),
            ("[a.c:12-12].", "a.c|12 to 12"),
            ("[a.c:14-12]", "a.c|14-12"),
            ("[a.c:12-#1]", "a.c|12-#1"),
            ("“[a.c:2]”", "a.c|2"),
            ("[a.c:2]é", "a.c|2"),
            ("[a.c:12]:5x", "a.c|12"),
            ("[a.c:12,14] is", "a.c|12,14"),
            ("[a.c:12,14]; is", "a.c|12,14"),
            ("[a.c:12],b.c", "a.c|12"),
            ("[a.c:/fn main/] is", "a.c|/fn main/"),
            ("[a.c:/fn/+2]", "a.c|/fn/+2"),
            ("[a.c:$]", "a.c|$"),
            ("[a.c:#123]", "a.c|#123"),
            ("[a.c:0/x/,/y/]\nb", "a.c|0/x/,/y/"),
            ("a\n[é.c:7]\nb", "é.c|7"),
            ("[:12]", "|12"),
            ("go to [:/fn] main", "|/fn"),
            ("([:/a b/])", "|/a b/"),
            ("[:/a] b", "|/a"),
        ] {
            let text = marked.replace(['[', ']'], "");
            let start = marked.find('[').unwrap();
            let end = marked.find(']').unwrap() - 1;
            for at in (0..=text.len()).filter(|&at| text.is_char_boundary(at)) {
                let clicked = clicked(text.as_bytes(), at);
                assert!(
                    clicked.as_ref().is_none_or(|(_, range)| *range == (start..end)),
                    "{marked}"
                );
                let found = show(clicked.map(|(target, _)| target));
                let want = if (start..=end).contains(&at) { want } else { "none" };
                assert_eq!(found, want, "{marked} at {at}");
            }
        }
    }

    #[test]
    fn a_click_elsewhere_takes_none() {
        for text in [
            "",
            ":",
            "a: b",
            "a:b",
            "a::b",
            "a::12",
            "a:5th",
            "a:1.5x",
            "\"a\":12",
            "x[:12]",
            "{:12}",
            "':2'",
            "a:1/b",
            "a:.",
            "a:,",
            "a:-",
            "a:'b'",
            "/bin:/usr/bin",
            "http://a",
            "a:/b",
            "a:?",
            "x ? y :z",
            ":/",
            "a\n:b",
        ] {
            for at in 0..=text.len() {
                assert!(clicked(text.as_bytes(), at).is_none(), "{text} at {at}");
            }
        }
        assert_eq!(show(clicked(b"a:1 b:2", 6).map(|(target, _)| target)), "b|2");
        assert_eq!(show(clicked(b"a:1 b:2", 3).map(|(target, _)| target)), "a|1");
        assert_eq!(show(clicked(b"a:1\nb:2", 4).map(|(target, _)| target)), "b|2");
    }

    #[test]
    fn a_sweep_is_taken_as_it_is() {
        for (text, want) in [
            ("a.c:12", "a.c|12"),
            ("a.c:12,", "a.c|12,"),
            ("a.c:12:", "a.c|12"),
            ("a.c:12:5", "a.c|12 5"),
            ("a.c:12: a = b;", "a.c|12"),
            ("a.c:12:a = b;", "a.c|12"),
            ("a.c:/fn a", "a.c|/fn a"),
            ("a.c:/fn a/", "a.c|/fn a/"),
            ("a.c:'", "a.c|'"),
            ("a.c:", "a.c|"),
            ("a.c:foo", "none"),
            ("a.c:12-14", "a.c|12 to 14"),
            ("a.c:12.3-12.9: x", "a.c|12 3"),
            ("a.c:12x", "none"),
            ("a.c: foo", "none"),
            ("a::b", "none"),
            ("a.c", "none"),
            (":12", "|12"),
            (":12.", "|12"),
            (":12:5", "|12 5"),
            (":/a b", "|/a b"),
            (":12 a", "none"),
            (":foo", "none"),
            (":", "none"),
            ("", "none"),
        ] {
            assert_eq!(show(swept(text.as_bytes())), want, "{text}");
        }
    }

    #[test]
    fn a_name_is_left_without_what_ends_a_sentence() {
        for (name, want) in [
            ("a.c.", "a.c"),
            ("a.c", "a.c"),
            ("foo-", "foo"),
            ("...", "..."),
            ("s/", "s/"),
            ("a--.", "a"),
            ("C++", "C++"),
            ("", ""),
        ] {
            assert_eq!(trimmed(name.as_bytes()), want.as_bytes(), "{name}");
        }
    }

    /// Wherever and whatever is clicked, what is taken is there and about the click.
    #[test]
    fn random_texts_are_taken_apart() {
        let mut random = crate::tests::Random::new(21);
        let parts = [
            "a", ".", ":", "12", "/", "?", ",", " ", "\n", "'", "\\", "[", "+", "-", "$", "é", "#",
            "(",
        ];
        let mut count = 0;
        for _ in 0..if cfg!(miri) { 300 } else { 100_000 } {
            let mut text: Vec<u8> = vec![];
            for _ in 0..random.below(12) {
                text.extend_from_slice(parts[random.below(parts.len())].as_bytes());
                if random.below(20) == 0 {
                    text.push(0xc3);
                }
            }
            let at = random.below(text.len() + 1);
            swept(&text);
            if let Some((Target { name, place: Place::At(address, _) }, _)) = clicked(&text, at) {
                let whole = [name, b":", address.as_bytes()].concat();
                let is_there = |start: usize| text[start..].starts_with(&whole);
                assert!((0..=at).any(is_there), "{text:?} at {at}");
                assert!(!whole.contains(&b'\n'));
                count += 1;
            }
        }
        assert!(cfg!(miri) || count > 1000, "{count}");
    }
}
