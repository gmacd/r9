extern crate std;

use std::vec::Vec;
use std::{format, vec};

use crate::testalloc::with_allocations;
use crate::*;

const EMPTY: &[u8] = b"\n\n\n\n\n0\n";
const CLICKED: &[u8] = b"plumb\n\n/usr/ann\ntext\nclick=3 addr='a b'\n7\nx.rs:12";
const LINES: &[u8] = b"db\nedit\n/tmp\ntext\nname='it''s' eq='a=b' none=\n6\na\nb\nc\n";

pub(crate) fn message(fields: [&str; 4], attributes: &[(&str, &str)], data: &[u8]) -> Message {
    let [src, dst, wdir, kind] = fields.map(|field| field.as_bytes().to_vec());
    let mut message = Message { src, dst, wdir, kind, data: data.to_vec(), ..Message::default() };
    for (name, value) in attributes {
        message.attributes.set(name.as_bytes(), value.as_bytes()).unwrap();
    }
    message
}

/// The packed forms that the sheet has, but for a zero byte.
#[test]
fn packed_forms() {
    let clicked =
        message(["plumb", "", "/usr/ann", "text"], &[("click", "3"), ("addr", "a b")], b"x.rs:12");
    let attributes = [("name", "it's"), ("eq", "a=b"), ("none", "")];
    let lines = message(["db", "edit", "/tmp", "text"], &attributes, b"a\nb\nc\n");
    for (message, packed) in [(Message::default(), EMPTY), (clicked, CLICKED), (lines, LINES)] {
        assert_eq!(message.pack().unwrap(), packed);
        assert_eq!(Message::unpack(packed), Ok(message));
    }
    assert_eq!((EMPTY.len(), CLICKED.len()), (7, 49));
}

#[test]
fn a_message_comes_in_any_pieces() {
    for packed in [EMPTY, CLICKED, LINES] {
        let whole = Message::unpack(packed).unwrap();
        for piece in 1..=packed.len() {
            let mut reader = Reader::default();
            for _ in 0..2 {
                assert!(reader.is_empty());
                let (last, rest) = packed.chunks(piece).collect::<Vec<_>>().pop_last();
                for bytes in rest {
                    assert_eq!(reader.read(bytes), Ok(None));
                    assert_eq!(reader.read(b""), Ok(None));
                }
                assert_eq!(reader.read(last), Ok(Some(whole.clone())));
            }
        }
        for len in 0..packed.len() {
            assert_eq!(Message::unpack(&packed[..len]), Err(ERR_UNFINISHED));
        }
    }
}

trait PopLast<T> {
    fn pop_last(self) -> (T, Vec<T>);
}

impl<T> PopLast<T> for Vec<T> {
    fn pop_last(mut self) -> (T, Vec<T>) {
        (self.pop().unwrap(), self)
    }
}

#[test]
fn numbers_of_bytes() {
    let cases = [
        ("1", Ok(())),
        ("", Err(ERR_NUMBER)),
        ("01", Err(ERR_NUMBER)),
        ("00", Err(ERR_NUMBER)),
        ("0x1", Err(ERR_NUMBER)),
        ("+1", Err(ERR_NUMBER)),
        ("-1", Err(ERR_NUMBER)),
        (" 1", Err(ERR_NUMBER)),
        ("1 ", Err(ERR_NUMBER)),
        ("0", Err(ERR_MORE)),
        ("2", Err(ERR_UNFINISHED)),
        ("65536", Err(ERR_LONG)),
        ("18446744073709551615", Err(ERR_LONG)),
        ("18446744073709551616", Err(ERR_LONG)),
    ];
    for (number, result) in cases {
        let packed = format!("\n\n\n\n\n{number}\na");
        assert_eq!(Message::unpack(packed.as_bytes()).map(drop), result, "{number:?}");
    }
}

/// What is wrong is told as soon as it has come, and another message can begin after it.
#[test]
fn an_error_ends_the_message() {
    let mut reader = Reader::default();
    for (first, second, why) in [
        (&b"\n\n\n\n\n1\n"[..], &b"ab"[..], ERR_MORE),
        (b"\n\n\n\n\n1", b"x\n", ERR_NUMBER),
        (b"a\n", b"\0\n", ERR_ZERO),
        (b"\n\n\n\nb\n0", b"\n", ERR_ATTRIBUTE),
        (b"\n\n\n\nb=1 b=2\n0", b"\n", ERR_TWICE),
        (&[b'x'; 8192], b"x", ERR_LONG),
        (b"\n\n\n\n\n65529", b"\n", ERR_LONG),
    ] {
        assert_eq!(reader.read(first), Ok(None));
        assert_eq!(reader.read(second), Err(why));
        assert_eq!(reader.read(EMPTY), Ok(Some(Message::default())));
    }
}

#[test]
fn attributes_as_they_are_written() {
    let good: [(&str, &[(&str, &str)]); 11] = [
        ("", &[]),
        (" \t ", &[]),
        ("a=1  b=2", &[("a", "1"), ("b", "2")]),
        (" a=1\tb=2 ", &[("a", "1"), ("b", "2")]),
        ("\r=1\r \rb=2", &[("\r", "1\r"), ("\rb", "2")]),
        ("a= b=''", &[("a", ""), ("b", "")]),
        ("a='x y'z", &[("a", "x yz")]),
        ("c='it''s'", &[("c", "it's")]),
        ("c=''''", &[("c", "'")]),
        ("a=b=c", &[("a", "b=c")]),
        ("a=\"$x\"#", &[("a", "\"$x\"#")]),
    ];
    for (text, pairs) in good {
        let attributes = Attributes::parse(text.as_bytes()).unwrap();
        let pairs: Vec<_> = pairs.iter().map(|(n, v)| (n.as_bytes(), v.as_bytes())).collect();
        assert_eq!(attributes.iter().collect::<Vec<_>>(), pairs, "{text:?}");
    }
    let bad = ["a", "a=1 b c=3", "a = b", "'a b'=1", "'a'=1", "=x", "a='x y", "a='x''", "a=1\nb=2"];
    for text in bad {
        assert!(Attributes::parse(text.as_bytes()).is_err(), "{text:?}");
    }
    assert_eq!(Attributes::parse(b"a=1 b=2 a=1"), Err(ERR_TWICE));
}

#[test]
fn attributes_change_in_their_places() {
    let mut attributes = Attributes::parse(b"a=1 b=2 c=3").unwrap();
    attributes.set(b"b", b"x y").unwrap();
    attributes.set(b"d", b"").unwrap();
    assert!(attributes.remove(b"a") && !attributes.remove(b"a"));
    assert_eq!((attributes.get(b"b"), attributes.get(b"a")), (Some(&b"x y"[..]), None));
    let before = attributes.clone();
    for (name, value) in [
        ("a\n", "1"),
        ("a\0", "1"),
        ("", "1"),
        ("a b", "1"),
        ("a=", "1"),
        ("a'", ""),
        ("e", "\n"),
        ("b", "\0"),
    ] {
        assert!(attributes.set(name.as_bytes(), value.as_bytes()).is_err(), "{name:?} {value:?}");
    }
    assert_eq!(attributes, before);
    let mut text = vec![];
    attributes.write(&mut text).unwrap();
    assert_eq!(text, b"b='x y' c=3 d=");
}

/// What can't be read again isn't packed.
#[test]
fn what_is_not_packed() {
    let with = |change: fn(&mut Message)| {
        let mut message = Message::unpack(CLICKED).unwrap();
        change(&mut message);
        message.pack().map(drop)
    };
    assert_eq!(with(|message| message.src = b"a\nb".to_vec()), Err(ERR_NEWLINE));
    assert_eq!(with(|message| message.wdir = b"a\0b".to_vec()), Err(ERR_ZERO));
    assert_eq!(with(|message| message.data = b"a\0b".to_vec()), Err(ERR_ZERO));
    assert_eq!(with(|message| message.kind = vec![b'x'; 8192]), Err(ERR_LONG));
    assert_eq!(with(|message| message.data = vec![b'x'; 65536]), Err(ERR_LONG));
}

/// The longest header and the longest message are taken, and none longer.
#[test]
fn limits() {
    for more in 0..2 {
        let header = message([&"x".repeat(8192 - 7 + more), "", "", ""], &[], b"");
        let data = message(["", "", "", ""], &[], &vec![b'x'; 65536 - 11 + more]);
        for (message, len) in [(header, 8192), (data, 65536)] {
            let (src, data) = (&message.src, &message.data);
            let mut packed = [src, &b"\n\n\n\n\n"[..]].concat();
            packed.extend(format!("{}\n", data.len()).bytes().chain(data.iter().copied()));
            assert_eq!(packed.len(), len + more);
            if more == 0 {
                assert_eq!(message.pack().unwrap(), packed);
                assert_eq!(Message::unpack(&packed), Ok(message));
            } else {
                assert_eq!(message.pack(), Err(ERR_LONG));
                assert_eq!(Message::unpack(&packed), Err(ERR_LONG));
            }
        }
    }
}

pub(crate) struct Random(u64);

impl Random {
    pub(crate) fn new(seed: u64) -> Random {
        Random((seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// A number below `limit`.
    pub(crate) fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % limit as u64) as usize
    }

    /// Up to `most` bytes, mostly of those that mean something.
    fn bytes(&mut self, most: usize, among: &[u8]) -> Vec<u8> {
        let len = self.below(most + 1);
        (0..len)
            .map(|_| match self.below(6) {
                0 => self.below(256) as u8,
                _ => among[self.below(among.len())],
            })
            .collect()
    }

    pub(crate) fn message(&mut self) -> Message {
        let mut line = |most| {
            let mut bytes = self.bytes(most, b" \t'=ab/$#\r\xc3\xa9");
            bytes.retain(|byte| !b"\0\n".contains(byte));
            bytes
        };
        let (src, dst, wdir, kind) = (line(6), line(6), line(20), line(4));
        let mut attributes = Attributes::default();
        for _ in 0..3 {
            let _ = attributes.set(&line(3), &line(9));
        }
        let mut data = self.bytes(40, b"ab\n:1 ");
        data.retain(|&byte| byte != 0);
        Message { src, dst, wdir, kind, attributes, data }
    }
}

/// How many random runs a test does: the number in the variable `PLUMB_ROUNDS` if there is
/// one, and `usual` if not, or `few` under Miri.
pub(crate) fn rounds(usual: u64, few: u64) -> u64 {
    match std::env::var("PLUMB_ROUNDS") {
        Ok(text) => text.parse().unwrap(),
        Err(_) if cfg!(miri) => few,
        Err(_) => usual,
    }
}

/// What a reader makes of `packed` in random pieces, up to the first message or error.
fn in_pieces(random: &mut Random, mut packed: &[u8]) -> Result<Option<Message>, &'static str> {
    let mut reader = Reader::default();
    while !packed.is_empty() {
        let (piece, rest) = packed.split_at(random.below(packed.len().min(20) + 1));
        packed = rest;
        match reader.read(piece) {
            Ok(None) => {}
            Ok(Some(_)) if !rest.is_empty() => return Err(ERR_MORE),
            result => return result,
        }
    }
    Ok(None)
}

/// Any message comes out as it went in, in any pieces.  One that was damaged is read or refused the
/// same whatever the pieces, and what is read of it can be packed and read again.
#[test]
fn random_messages() {
    let (mut good, mut bad) = (0, 0);
    for seed in 0..rounds(20_000, 50) {
        let mut random = Random::new(seed);
        let message = random.message();
        let mut packed = message.pack().unwrap();
        assert_eq!(Message::unpack(&packed).as_ref(), Ok(&message), "{seed}");
        assert_eq!(in_pieces(&mut random, &packed), Ok(Some(message)), "{seed}");
        for _ in 0..1 + random.below(3) {
            let at = random.below(packed.len() + 1);
            let end = (at + random.below(3)).min(packed.len());
            let new = random.bytes(2, b"\n0123456789'= \0");
            packed.splice(at..end, new);
        }
        let read = Message::unpack(&packed);
        let pieces = in_pieces(&mut random, &packed).and_then(|read| read.ok_or(ERR_UNFINISHED));
        assert_eq!(read.is_ok(), pieces.is_ok(), "{seed}: {packed:?}");
        let Ok(message) = read else {
            bad += 1;
            continue;
        };
        good += 1;
        assert_eq!(pieces.as_ref(), Ok(&message), "{seed}");
        assert_eq!(Message::unpack(&message.pack().unwrap()), Ok(message), "{seed}");
    }
    assert!(good > 0 && bad > 0, "{good} {bad}");
}

/// Without memory there is an error and no half message, and with enough of it all is well.
#[test]
fn without_memory() {
    let message = Message::unpack(LINES).unwrap();
    for memory in 0.. {
        let packed = with_allocations(memory, || message.pack());
        let read = with_allocations(memory, || Message::unpack(LINES));
        let is_enough = packed.is_ok() && read.is_ok();
        assert!(packed == Err(ERR_NOMEM) || packed == Ok(LINES.to_vec()));
        assert!(read == Err(ERR_NOMEM) || read.as_ref() == Ok(&message));
        if is_enough {
            assert!(memory > 3);
            break;
        }
    }
}
