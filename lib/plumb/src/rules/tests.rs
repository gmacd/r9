extern crate std;

use std::string::{String, ToString};
use std::vec::Vec;
use std::{format, vec};

use super::*;
use crate::ERR_ZERO;
use crate::testalloc::with_allocations;
use crate::tests::{Random, message, rounds};

/// The rules that come with r9, but that these find `/src` with a rule of its own.
const BASIC: &str = r##"
c='[^ 	:,;()<>|"''“”‘’`=\[\]{}]'
e='[^ 	:,;()<>|"''“”‘’`=\[\]{}.]'
a='(#?[0-9]+|/[^/]+/|\$)'

type is text
data matches '([a-zA-Z0-9_][a-zA-Z0-9_.\-]*)\(([1-9])\)'
arg isfile /lib/man/$2/$1
plumb to man
plumb start plumbman $2 $1

type is text
data matches '('$c'*'$e'):([0-9]+):([0-9]+):?'
arg isfile $1
data set $file
attr add addr=$2:$3
plumb to edit
plumb client window acme

type is text
data matches '('$c'*'$e'):([0-9]+):([0-9]+):?'
arg isfile /src/$1
data set $file
attr add addr=$2:$3
plumb to edit
plumb client window acme

type is text
data matches '('$c'*'$e'):'$a':?'
arg isfile $1
data set $file
attr add addr=$2
plumb to edit
plumb client window acme

type is text
data matches '('$c'*'$e'):'$a':?'
arg isfile /src/$1
data set $file
attr add addr=$2
plumb to edit
plumb client window acme

type is text
data matches $c'*'$e
arg isfile $0
data set $file
plumb to edit
plumb client window acme

type is text
data matches $c'*'$e
arg isdir $0
data set $dir
plumb to edit
plumb client window acme

type is text
data matches $c'*'$e
arg isfile /src/$0
data set $file
plumb to edit
plumb client window acme
"##;

/// A tree of files, and what was told of sets that didn't fit.
#[derive(Default)]
struct World {
    files: Vec<String>,
    asked: Vec<String>,
    missed: Vec<(usize, &'static str)>,
}

impl World {
    fn new(files: &[&str]) -> World {
        let files = files.iter().map(|file| file.to_string()).collect();
        World { files, ..World::default() }
    }
}

impl Host for World {
    fn kind(&mut self, path: &str) -> Option<FileKind> {
        self.asked.push(path.into());
        let dir = format!("{}/", path.trim_end_matches('/'));
        if self.files.iter().any(|file| file == path) {
            Some(FileKind::File)
        } else {
            let is_dir = self.files.iter().any(|file| file.starts_with(&dir));
            is_dir.then_some(FileKind::Dir)
        }
    }

    fn missed(&mut self, place: Place, why: &'static str) {
        self.missed.push((place.line, why));
    }
}

fn no_files(_: &str) -> Result<Vec<u8>, &'static str> {
    Err("file does not exist")
}

fn rules(text: &str) -> Rules {
    let mut rules = Rules::default();
    rules.add("rules", 1, text.as_bytes(), &mut no_files).unwrap_or_else(|fault| panic!("{fault}"));
    rules
}

fn fault(text: &str) -> (usize, &'static str) {
    let mut rules = Rules::default();
    let fault = rules.add("rules", 1, text.as_bytes(), &mut no_files).expect_err(text);
    assert_eq!(fault.file, "rules");
    (fault.line, fault.why)
}

fn plain(data: &str) -> Message {
    message(["test", "", "/w", "text"], &[], data.as_bytes())
}

/// The message for a text in which `^` is the click, cut at blanks as a window cuts it, or with no
/// `^` one that was swept.
fn clicked(text: &str) -> Message {
    let Some((before, after)) = text.split_once('^') else { return plain(text) };
    let blank = |c: char| c.is_whitespace();
    let before = before.rsplit(blank).next().unwrap();
    let after = after.split(blank).next().unwrap();
    let mut message = plain(&format!("{before}{after}"));
    message.attributes.set(b"click", before.chars().count().to_string().as_bytes()).unwrap();
    message
}

fn text(bytes: &[u8]) -> &str {
    core::str::from_utf8(bytes).unwrap()
}

/// What `rules` make of `message`: the port, the data and the attributes, and what is started.
fn made(rules: &Rules, message: &Message, world: &mut World) -> String {
    let fit = match rules.apply(message, world) {
        Ok(fit) => fit,
        Err(why) => return format!("error: {why}"),
    };
    let mut attributes = vec![];
    fit.message.attributes.write(&mut attributes).unwrap();
    let parts = [&fit.message.dst[..], &fit.message.data, &attributes].map(text);
    let mut made = parts.join("|");
    if let Some(start) = fit.start {
        made += if start.is_client { "|client" } else { "|start" };
        match start.args {
            Ok(args) => args.iter().for_each(|arg| made += &format!(" [{}]", text(arg))),
            Err(why) => made += &format!(" error: {why}"),
        }
    }
    made
}

/// The texts of the review, and what a click on them does with the rules that come with r9.
#[test]
fn the_texts_on_a_screen() {
    let world = [
        "/w/src/main.rs",
        "/w/a.rs",
        "/w/b.rs",
        "/w/12",
        "/w/ls",
        "/w/café.rs",
        "/w/日本.rs",
        "/w/x😀.rs",
        "/w/C++",
        "/w/-1",
        "/w/Makefile",
        "/w/a b.rs",
        "/w/it's.rs",
        "/w/a=b.rs",
        "/w/e\u{202e}sr.rs",
        "/usr/x/secret",
        "/src/lib/rc/src/shell/mod.rs",
        "/src/port/src/devmnt.rs",
        "/lib/man/1/ls",
    ];
    let main = "/w/src/main.rs addr=12:5";
    let none = "";
    let cases = [
        ("^src/main.rs:12:5", main),
        ("src/ma^in.rs:12:5", main),
        ("src/main.rs^:12:5", main),
        ("src/main.rs:1^2:5", main),
        ("src/main.rs:12:5^", main),
        ("^ --> src/main.rs:12:5", none),
        (" --> src/main.r^s:12:5", main),
        ("a.c: a.r^s:12:5: error", "/w/a.rs addr=12:5"),
        ("panicked at lib/rc/src/shell/mod.rs^:12:5:", "/src/lib/rc/src/shell/mod.rs addr=12:5"),
        ("main+0x4c port/src/devmnt.rs:120^", "/src/port/src/devmnt.rs addr=120"),
        ("main+0x4c^", none),
        ("a.rs:12:	let x = b.rs^;", "/w/b.rs"),
        ("-rw-r--r-- 5 ann 40 a.r^s", "/w/a.rs"),
        ("12^:30", "/w/12 addr=30"),
        ("host^:80", none),
        ("localhost:8^0", none),
        ("http://a.rs^/x", none),
        ("(a.rs^)", "/w/a.rs"),
        ("'a.rs^'", "/w/a.rs"),
        ("\"a.rs^\",", "/w/a.rs"),
        ("[a.rs^]", "/w/a.rs"),
        ("“a.rs^”", "/w/a.rs"),
        ("a.rs:12^.", "/w/a.rs addr=12"),
        ("see a.rs^.", "/w/a.rs"),
        ("a.rs:12.^", none),
        ("a.rs.^", none),
        ("ls(1).^", none),
        ("a.rs^ b.rs", "/w/a.rs"),
        ("a ^b.rs", "/w/b.rs"),
        ("a.rs^,b.rs", "/w/a.rs"),
        ("a.rs,^b.rs", "/w/b.rs"),
        ("a b.rs", none),
        ("it's^.rs", none),
        ("a=b^.rs", "/w/b.rs"),
        ("--file=a.rs^:3", "/w/a.rs addr=3"),
        ("caf^é.rs:3", "/w/café.rs addr=3"),
        ("日本.rs:3:1^", "/w/日本.rs addr=3:1"),
        ("x😀^.rs:7", "/w/x😀.rs addr=7"),
        ("C++^", "/w/C++"),
        ("e\u{202e}sr.r^s", none),
        ("e\u{202e}sr.rs", none),
        ("-1^", "/w/-1"),
        ("-- -^1", "/w/-1"),
        ("$file^", none),
        ("/bin:/usr^/bin", none),
        ("../usr/x/secret^", "/usr/x/secret"),
        ("./a.rs", "/w/a.rs"),
        ("//w//a.rs:3", "/w/a.rs addr=3"),
        ("a.rs:/fn/^", "/w/a.rs addr=/fn/"),
        ("a.rs:$^", "/w/a.rs addr=$"),
        ("a.rs:#3^", "/w/a.rs addr=#3"),
        ("a.rs:/it's/^", "/w/a.rs addr='/it''s/'"),
        ("a.rs:/fn ma^in/", none),
        ("a.rs^:/fn main/", "/w/a.rs"),
        ("a.rs^:12-14", "/w/a.rs addr=12"),
        ("a.rs^:12,14", "/w/a.rs addr=12"),
        ("a.rs^:12.5", "/w/a.rs addr=12"),
        ("a.rs:12-14^", none),
        ("a.rs:12,1^4", none),
        ("a.rs:12:5-9^", none),
        ("a.rs:12:5", "/w/a.rs addr=12:5"),
        ("a.rs:12:5:", "/w/a.rs addr=12:5"),
        ("a.rs:/a action=showdata/", "/w/a.rs addr='/a action=showdata/'"),
        ("Makefile^:7:", "/w/Makefile addr=7"),
        ("nothere(1)^", none),
        ("f(2)^", none),
        ("s^rc", "/w/src"),
        ("/usr^", "/usr"),
        ("src/port^", none),
        ("port/src/devmnt.rs^", "/src/port/src/devmnt.rs"),
    ];
    let basic = rules(BASIC);
    for (text, does) in cases {
        let made = made(&basic, &clicked(text), &mut World::new(&world));
        let expected = match does.split_once(' ') {
            _ if does.is_empty() => format!("error: {ERR_NO_RULE}"),
            None => format!("edit|{does}||client [window] [acme]"),
            Some((file, addr)) => format!("edit|{file}|{addr}|client [window] [acme]"),
        };
        assert_eq!(made, expected, "{text}");
    }
    for text in ["ls^(1)", "ls(1^)", "see ls(1)^."] {
        let made = made(&basic, &clicked(text), &mut World::new(&world));
        assert_eq!(made, "man|ls(1)||start [plumbman] [1] [ls]", "{text}");
    }
}

/// How the argument of a verb is read.
#[test]
fn words() {
    let cases = [
        ("a", "a"),
        ("a # note", "a"),
        ("a #note", "a"),
        ("a#b", "a#b"),
        ("#", "#"),
        ("''", ""),
        ("'a b'c", "a bc"),
        ("'it''s'", "it's"),
        ("a'$data'b", "a$datab"),
        ("\"x\"", "\"x\""),
        ("$data.", "x y."),
        ("$src-$dst-$wdir-$type", "test--/w-text"),
        ("$data'x'", "x yx"),
        ("$0$1", ""),
        ("$0x", "x"),
        ("$10", "0"),
        ("$own", "$data v"),
        ("$own.", "$data v."),
        ("$attr", "k='a b'"),
        ("a$", "a$"),
        ("$$own", "$$data v"),
        ("a$'x'", "a$x"),
        ("$-", "$-"),
        ("a\\b", "a\\b"),
        ("x\r", "x\r"),
    ];
    for (word, value) in cases {
        let rules =
            rules(&format!("own = '$data v' # note\ntype is text\ndata set {word}\nplumb to p"));
        let mut message = plain("x y");
        message.attributes.set(b"k", b"a b").unwrap();
        let fit = rules.apply(&message, &mut World::default()).unwrap();
        assert_eq!(text(&fit.message.data), value, "{word}");
    }
}

/// Each line that is wrong is told by its number, and nothing of the rules is taken.
#[test]
fn faults() {
    let set = |line: &str| format!("\ntype is text\n{line}\nplumb to p\n");
    for (line, why) in [
        ("data is 'a", ERR_QUOTE),
        ("data is a b", ERR_WORDS),
        ("data is a b # note", ERR_WORDS),
        ("data is", ERR_ARGUMENT),
        ("data is ", ERR_ARGUMENT),
        ("data", ERR_RULE),
        ("nothing is a", ERR_OBJECT),
        ("data has a", ERR_VERB),
        ("data is $nope", ERR_VARIABLE),
        ("data set $nope", ERR_VARIABLE),
        ("data is $data", ERR_VARIABLE),
        ("data matches $1", ERR_VARIABLE),
        ("data matches a$b", ERR_VARIABLE),
        ("src isfile a", ERR_NEVER),
        ("attr is a", ERR_NEVER),
        ("attr set a", ERR_NEVER),
        ("arg is a", ERR_NEVER),
        ("arg set a", ERR_NEVER),
        ("data add a=1", ERR_NEVER),
        ("data to a", ERR_NEVER),
        ("plumb is a", ERR_NEVER),
        ("attr add a", ERR_PAIRS),
        ("attr add ''", ERR_PAIRS),
        ("attr add 'a=1 b'", ERR_PAIRS),
        ("attr add 'addr=a b'", ERR_PAIRS),
        ("attr add 'a=''x'", ERR_PAIRS),
        ("attr add $data", ERR_PAIRS),
        ("attr add $1=a", ERR_PAIRS),
        ("attr add 'a=1 a=2'", ERR_TWICE_ADDED),
        ("attr delete 'a b'", ERR_NAME),
        ("attr delete ''", ERR_NAME),
        ("attr delete 'a\tb'", ERR_NAME),
        ("attr add 'a''=1'", ERR_PAIRS),
        ("1a=x", ERR_RULE),
        ("plumb start a\u{202e}", ERR_PROGRAM),
        ("include a\u{202e}", ERR_INCLUDE),
        ("data set $file", ERR_NOT_LOOKED),
        ("data set $dir", ERR_NOT_LOOKED),
        ("data matches '('", "unmatched ("),
        ("data matches ''", "empty pattern"),
        ("plumb start ''", ERR_PROGRAM),
        ("plumb start a/b", ERR_PROGRAM),
        ("plumb start $data", ERR_PROGRAM),
        ("plumb start /bin/$1", ERR_PROGRAM),
        ("plumb start #", ERR_PROGRAM),
        ("include", ERR_INCLUDE),
        ("include a/b", ERR_INCLUDE),
        ("include '#p'", ERR_INCLUDE),
        ("include a b", ERR_WORDS),
        ("include nothing", "file does not exist"),
        ("includes = a", ERR_INCLUDE),
        ("a\0", ERR_ZERO),
    ] {
        let (at, told) = fault(&set(line));
        assert_eq!((at, told), (3, why), "{line}");
    }
    for port in [
        "send",
        "rules",
        "log",
        "trial",
        "one",
        ".",
        "..",
        "''",
        "a/b",
        "'a b'",
        "a\r",
        "a\u{202e}",
    ] {
        assert_eq!(fault(&format!("plumb to {port}")), (1, ERR_PORT), "{port}");
    }
    for (text, line, why) in [
        ("x = a b", 1, ERR_WORDS),
        ("x = $x", 1, ERR_VARIABLE),
        ("x = $data", 1, ERR_VARIABLE),
        ("\ntype is text\n\n", 2, ERR_NO_ACTION),
        ("type is text\n# note\nplumb to p", 1, ERR_NO_ACTION),
        ("type is text\nx=1\nplumb to p", 1, ERR_NO_ACTION),
        ("plumb start a", 1, ERR_NO_PATTERN),
        ("plumb to p\nplumb client a", 1, ERR_NO_PATTERN),
        ("type is text\nplumb client a", 1, ERR_NO_PORT),
        ("type is text\nplumb to p\nplumb to p", 1, ERR_TWO_PORTS),
        ("plumb to p\nplumb to q\ntype is text", 1, ERR_TWO_PORTS),
        ("type is text\nplumb start a\nplumb start a", 1, ERR_TWO_PROGRAMS),
        ("type is text\nplumb to p\nplumb start a\nplumb client a", 1, ERR_TWO_PROGRAMS),
        ("data set a\ndata matches a\nplumb to p", 2, ERR_AFTER_SET),
        ("data set $file\narg isfile a\nplumb to p", 1, ERR_NOT_LOOKED),
        ("arg isdir a\nplumb start a $file", 2, ERR_NOT_LOOKED),
    ] {
        assert_eq!(fault(text), (line, why), "{text:?}");
    }
    let args = |n: usize| format!("type is text\nplumb start{}", " a".repeat(n));
    assert_eq!(fault(&args(33)), (2, ERR_ARGS));
    rules(&args(32));
    let ports = |n: usize| (0..n).map(|n| format!("plumb to p{n}\n")).collect::<String>();
    assert_eq!(fault(&ports(65)), (65, ERR_PORTS));
    rules(&ports(64));
    let long = |n: usize| -> String {
        (0..n).map(|n| format!("x{n}={}\n", "a".repeat(4096 - 16))).collect()
    };
    assert_eq!(fault(&long(33)), (33, ERR_RULES));
    rules(&long(32));
    rules(&format!("x={}\n", "a".repeat(4000)).repeat(60));
    let empty = |n: usize| String::from("x=''\n") + &"type is ''\n".repeat(n) + "plumb to p";
    assert_eq!(fault(&empty(8192)).1, ERR_RULES);
    rules(&empty(8191));
    let variables = |n: usize| format!("data set {}\nplumb start x\n", "$0".repeat(n));
    assert_eq!(fault(&variables(820)).1, ERR_WORD);
    rules(&variables(819));
    let word = |n: usize| format!("x={}", "a".repeat(n));
    assert_eq!(fault(&word(4097)), (1, ERR_WORD));
    rules(&word(4096));
    let doubled =
        (0..40).fold(String::from("a0=xx\n"), |all, n| format!("{all}a{}=$a{n}$a{n}\n", n + 1));
    assert_eq!(fault(&doubled), (13, ERR_WORD));
}

/// Rules that are good, and what they do with a message that has `a b` as its data.
#[test]
fn sets() {
    for (text, does) in [
        ("plumb to p\nplumb to q", "error"),
        ("  data is 'a b'\nplumb to p", "p|a b|k=1"),
        ("plumb to p\ndata is 'a b'", "p|a b|k=1"),
        ("kind is text\nplumb to p", "p|a b|k=1"),
        ("data is a\nplumb to p\n\ntype is text\nplumb to q", "q|a b|k=1"),
        ("data set x\ndata is y\nplumb to p\n\ndata matches .*\nplumb to q", "q|a b|k=1"),
        ("data matches a\nplumb to p", "error"),
        ("data matches 'a|a b'\nplumb to p", "p|a b|k=1"),
        ("data matches '(x)?(a) (b)'\ndata set $1-$2-$3\nplumb to p", "p|-a-b|k=1"),
        (
            "data matches '(a).*'\nsrc matches t(.*)\nplumb start x $0 $1",
            "|a b|k=1|start [x] [test] [est]",
        ),
        ("data matches 'a (.)'\nplumb start x $1 '' $2 \"", "|a b|k=1|start [x] [b] [] [] [\"]"),
        ("wdir is /w\nwdir set /v\nplumb to p\nplumb client x $wdir", "p|a b|k=1|client [x] [/v]"),
        ("wdir set v\nplumb to p", "error"),
        ("dst set r\nplumb to p", "r|a b|k=1"),
        ("src set x\ndata matches .*\nplumb to p", "p|a b|k=1"),
        ("wdir set ''\nplumb to p", "p|a b|k=1"),
        ("attr add '\tk=2\tj=3 '\nplumb to p", "p|a b|k=2 j=3"),
        ("attr delete k\nattr delete k\nplumb to p", "p|a b|"),
        ("attr add 'k=2 j=''x '$data' y'' i='\nplumb to p", "p|a b|k=2 j='x a b y' i="),
        ("attr add i=$data$src\nplumb to p", "p|a b|k=1 i='a btest'"),
        ("file=x\nsrc matches (.*)\nsrc set $1$file\narg isfile a\nplumb to p", "fault"),
        ("file=test\nsrc is $file\nplumb to p", "p|a b|k=1"),
    ] {
        let mut parsed = Rules::default();
        let result = parsed.add("rules", 1, text.as_bytes(), &mut no_files);
        if does == "fault" {
            assert!(result.is_err(), "{text}");
            continue;
        }
        result.unwrap();
        let mut message = plain("a b");
        message.attributes.set(b"k", b"1").unwrap();
        let made = made(&parsed, &message, &mut World::default());
        let none = format!("error: {ERR_NO_RULE}");
        assert_eq!(made, if does == "error" { &none } else { does }, "{text}");
    }
}

/// A set for another port isn't tried, and with none that fits the message goes where it says.
#[test]
fn a_message_that_names_its_port() {
    let rules =
        rules("type is text\ndata set x\nplumb to p\n\nsrc is test\ndata set y\nplumb start a");
    let mut message = plain("a");
    for (dst, src, does) in [
        ("", "test", "p|x|"),
        ("p", "test", "p|x|"),
        ("q", "test", "q|y||start [a]"),
        ("q", "me", "q|a|"),
    ] {
        (message.dst, message.src) = (dst.into(), src.into());
        assert_eq!(made(&rules, &message, &mut World::default()), does, "{dst} {src}");
    }
    message.dst = b"q".to_vec();
    let mut world = World::default();
    let fit = rules.apply(&message, &mut world).unwrap();
    assert_eq!((fit.place, &fit.message), (None, &message));
    assert_eq!(world.missed, [(1, ERR_OTHER_PORT), (5, ERR_NO_FIT)]);
}

/// A click takes the first piece that touches it, from starts before it.
#[test]
fn clicks() {
    let cases: [(&str, &str, &str, Option<&str>); 19] = [
        ("[a-z]+|[0-9]+", "abc123", "3", Some("abc")),
        ("[a-z]+", "ééé abc", "5", Some("abc")),
        ("[a-z]+", "ééé abc", "4", Some("abc")),
        ("[a-z]+", "ééé abc", "3", None),
        ("[a-z]+", "abc", "0", Some("abc")),
        ("[a-z]+", "abc", "3", Some("abc")),
        ("[a-z]+", "abc", "99999999999999999999999", Some("abc")),
        ("[a-z]+", "abc ", "4", None),
        ("^b", "abc", "1", None),
        ("^b.", "a\nbc", "3", Some("bc")),
        ("b$", "ab\nc", "1", Some("b")),
        ("x*", "abc", "1", Some("")),
        ("abcd|bc", "abce", "2", Some("bc")),
        ("a[a-z]*", "ab ab", "4", Some("ab")),
        ("aba", "ababa", "4", None),
        ("a:1|1:2", "a:1:2", "5", None),
        ("[a-z]+", "abc", "18446744073709551616", Some("abc")),
        (".*", "a\nb", "2", Some("b")),
        ("a\\nb", "a\nb", "2", Some("a\nb")),
    ];
    for (pattern, data, click, piece) in cases {
        let rules = rules(&format!("data matches '{pattern}'\nplumb to p"));
        let mut message = plain(data);
        message.attributes.set(b"click", click.as_bytes()).unwrap();
        let made = made(&rules, &message, &mut World::default());
        let expected = piece.map_or(format!("error: {ERR_NO_RULE}"), |piece| format!("p|{piece}|"));
        assert_eq!(made, expected, "{pattern} {data} {click}");
    }
    let mut message = plain("a");
    for click in ["", "x", "-1", "+1", "1 ", "0x1"] {
        message.attributes.set(b"click", click.as_bytes()).unwrap();
        let rules = rules("type is text\nplumb to p");
        let made = made(&rules, &message, &mut World::default());
        assert_eq!(made, format!("error: {ERR_CLICK}"), "{click}");
    }
}

/// The data is the piece only after all patterns, and stays as it was set.
#[test]
fn the_piece_of_a_click() {
    for (text, does) in [
        (
            "data matches '[a-z]+'\nplumb to p\nplumb client x $data $attr",
            "p|bc||client [x] [bc] []",
        ),
        (
            "data matches '[a-z]+'\nsrc set $data\nplumb start x $src $0",
            "|bc||start [x] [a bc d] [bc]",
        ),
        ("data matches '[a-z]+'\nsrc matches .*\nplumb start x $0", "|bc||start [x] [test]"),
        ("data matches '[a-z]+'\ndata matches '(b)c'\nplumb start x $1", "|bc||start [x] [b]"),
        ("data matches '[a-z]+'\ndata matches b\nplumb to p", "error"),
        ("data matches '[a-z]+'\ndata set x\nplumb to p", "p|x|"),
        ("data is 'a bc d'\nplumb to p", "p|a bc d|click=3"),
        ("data is bc\nplumb to p", "error"),
    ] {
        let made = made(&rules(text), &clicked_at("a bc d", 3), &mut World::default());
        let none = format!("error: {ERR_NO_RULE}");
        assert_eq!(made, if does == "error" { &none } else { does }, "{text}");
    }
}

fn clicked_at(data: &str, at: usize) -> Message {
    let mut message = plain(data);
    message.attributes.set(b"click", at.to_string().as_bytes()).unwrap();
    message
}

/// The starts are at most 4096 bytes before the click, and where characters begin.
#[test]
fn a_click_far_from_the_start() {
    for (first, click, is_found) in
        [("x", 4096, true), ("x", 4097, false), ("é", 4095, true), ("é", 4096, false)]
    {
        let rules = rules(&format!("data matches {first}.*\nplumb to p"));
        let message = clicked_at(&format!("{first}{}", "a".repeat(5000)), click);
        let made = rules.apply(&message, &mut World::default());
        assert_eq!(made.is_ok(), is_found, "{first} {click}");
    }
}

/// The piece is the first of all matches, one after the other, that reaches the click.
#[test]
fn random_clicks() {
    let patterns = ["[ab]+", "a|ab|bab", "(a|b)*c", "b.?a", "é+a?", "a$", "^b", "ab*c|b"];
    let compiled = patterns.map(|pattern| Regexp::new(pattern).unwrap());
    for seed in 0..rounds(20_000, 50) {
        let mut random = Random::new(seed);
        let bytes: Vec<u8> = (0..random.below(14))
            .flat_map(|_| {
                [&b"a"[..], b"b", b"c", b" ", b"\n", "é".as_bytes(), b"\xff"][random.below(7)]
            })
            .copied()
            .collect();
        let mut starts = vec![0];
        while let Some((_, len)) = regexp::decode(&bytes[starts[starts.len() - 1]..]) {
            starts.push(starts[starts.len() - 1] + len);
        }
        let click = random.below(starts.len() + 2);
        let place = starts[click.min(starts.len() - 1)];
        for regexp in &compiled {
            let mut next = Some(0);
            let matches = core::iter::from_fn(|| {
                let found = regexp.find_at(&bytes, next?)?;
                let after = |&at: &usize| Some(at) > next && at >= found.end();
                next = starts.iter().copied().find(after);
                Some(found)
            });
            let naive = matches.into_iter().find(|found| place <= found.end());
            let naive = naive.filter(|found| found.start() <= place);
            let found = find_around(regexp, &bytes, place_of(&bytes, click), &mut { u64::MAX });
            assert_eq!(found, Ok(naive), "{seed}");
        }
    }
}

/// All searches for one message share a limit, beyond which the message is refused.
#[test]
fn a_text_that_takes_too_long() {
    let slow = format!("data matches '{}d'\nplumb to p\n\n", "a?".repeat(150)).repeat(10);
    let message = clicked_at(&"a".repeat(8000), 7999);
    let made = made(&rules(&slow), &message, &mut World::default());
    assert_eq!(made, format!("error: {ERR_SLOW}"));
}

/// What patterns that fit have used is counted too.
#[test]
fn patterns_that_fit_take_time() {
    let slow = format!("data matches '{}'\n", "a?".repeat(150)).repeat(200) + "plumb to p";
    let message = plain(&"a".repeat(150));
    let mut work = WORK_MAX;
    let regexp = Regexp::new("a?".repeat(150)).unwrap();
    regexp.find_within(&message.data, 0, &mut work).unwrap().unwrap();
    let most = WORK_MAX / (WORK_MAX - work);
    assert!(most > 1);
    let made = made(&rules(&slow), &message, &mut World::default());
    assert_eq!(made.starts_with("error"), most < 200, "{most}");
}

/// The rules that come with r9 are far from that limit with the longest texts.
#[test]
fn long_texts_are_no_trouble() {
    let basic = rules(BASIC);
    for unit in ["a", "abc/", "abc def ", "a:1:", "a("] {
        let message = clicked_at(&unit.repeat(60_000 / unit.len()), 30_000);
        let made = self::made(&basic, &message, &mut World::default());
        assert_eq!(made, format!("error: {ERR_NO_RULE}"), "{unit}");
    }
    for len in [1000, 4000] {
        let message = clicked_at(&format!("{},x.rs", "a".repeat(len)), len + 1);
        let made = self::made(&basic, &message, &mut World::new(&["/w/x.rs"]));
        assert_eq!(made, "edit|/w/x.rs||client [window] [acme]");
    }
}

#[test]
fn names_of_files() {
    let set = |line: &str| rules(&format!("{line}\nplumb start x"));
    let file = set("data isfile a");
    for (name, asked) in [
        ("a", "/w/a"),
        ("/a", "/a"),
        ("a/../b//c/.", "/w/b/c"),
        ("../../..", "/"),
        ("a#b", "/w/a#b"),
        ("", ""),
        ("#p/1", ""),
        ("a\nb", ""),
        ("a\u{7f}", ""),
        ("a\u{85}", ""),
        ("\u{61c}", ""),
        ("\u{200e}", ""),
        ("\u{200f}", ""),
        ("\u{202a}", ""),
        ("\u{202b}", ""),
        ("\u{202e}", ""),
        ("\u{2066}", ""),
        ("\u{2067}", ""),
        ("\u{2069}", ""),
        ("\u{2070}", "/w/\u{2070}"),
        ("\u{a0}", "/w/\u{a0}"),
    ] {
        let mut world = World::default();
        file.apply(&plain(name), &mut world).unwrap_err();
        assert_eq!(world.asked.join(","), asked, "{name:?}");
    }
    let mut world = World::default();
    file.apply(&plain(&"x".repeat(300)), &mut world).unwrap_err();
    file.apply(&plain(&"x/../".repeat(150)), &mut world).unwrap_err();
    assert_eq!(core::mem::take(&mut world.asked), ["/w"]);
    let mut message = plain("a");
    message.data = b"a\xff".to_vec();
    file.apply(&message, &mut world).unwrap_err();
    message = plain("a");
    for wdir in [&b""[..], b"w", b"/w\n", "/\u{202e}".as_bytes(), b"/w\xff"] {
        message.wdir = wdir.into();
        file.apply(&message, &mut world).unwrap_err();
    }
    assert!(world.asked.is_empty(), "{:?}", world.asked);
    message.data = b"/a".to_vec();
    file.apply(&message, &mut world).unwrap_err();
    assert_eq!(world.asked, ["/a"]);
    let mut world = World::new(&["/w/a/b"]);
    let told = |rules: &Rules, data: &str, world: &mut World| made(rules, &plain(data), world);
    let dir = "arg isfile a/b\nwdir isdir x\narg isdir a\nplumb start x $file $dir";
    assert_eq!(told(&rules(dir), "d", &mut world), "|d||start [x] [/w/a/b] [/w/a]");
    assert!(told(&set("arg isfile a"), "d", &mut world).starts_with("error"));
    assert!(told(&set("arg isdir a/b"), "d", &mut world).starts_with("error"));
    assert!(told(&set("arg isdir $1"), "d", &mut world).starts_with("error"));
}

/// What can't be packed doesn't fit, and what is too much to start is told with the message.
#[test]
fn what_is_too_much() {
    let second = "\n\ntype is text\nplumb to q";
    for line in ["src set $data", "attr add a=$data", "wdir set w", "data set $data$data$data"] {
        let rules = rules(&format!("{line}\nplumb to p{second}"));
        let message = plain(&"a\n".repeat(15_000));
        let mut world = World::default();
        let fit = rules.apply(&message, &mut world).unwrap();
        assert_eq!(fit.message.dst, b"q", "{line}");
        assert_eq!(world.missed.len(), 1);
    }
    let rules = self::rules(&format!("src set $data\nplumb to p{second}"));
    let fit = rules.apply(&plain(&"a".repeat(9000)), &mut World::default()).unwrap();
    assert_eq!(fit.message.dst, b"q");
    let quoted: String = (0..850).map(|n| format!("b{n}=x=y ")).collect();
    let packed = format!("\nq\n\n\n{}\n0\n", &quoted[..quoted.len() - 1]);
    let message = Message::unpack(packed.as_bytes()).unwrap();
    assert_eq!(rules.apply(&message, &mut World::default()).unwrap_err(), ERR_LONG);
    let client = self::rules("type is text\nplumb to p\nplumb client x $data");
    let fit = |len| client.apply(&plain(&"a".repeat(len)), &mut World::default()).unwrap();
    assert!(fit(8191).start.unwrap().args.is_ok());
    let long = fit(8192);
    assert_eq!((&long.message.dst[..], long.start.unwrap().args), (&b"p"[..], Err(ERR_ARGS)));
}

/// Files are read in the place where they are included, and an error in one names it.
#[test]
fn includes() {
    let mut asked = vec![];
    let mut files = |name: &str| {
        asked.push(name.to_string());
        Ok(match name {
            "/lib/plumb/one" => b"x=1\ntype is text".to_vec(),
            "/a/bad" => b"\n\ndata is $y".to_vec(),
            "/a/deep" => b"include /a/deep".to_vec(),
            _ => return Err("file does not exist"),
        })
    };
    let mut rules = Rules::default();
    rules.add("top", 1, b"include 'one' # note\ndata set $x\nplumb to p", &mut files).unwrap();
    assert_eq!(made(&rules, &plain("a"), &mut World::default()), "p|1|");
    let place = rules.apply(&plain("a"), &mut World::default()).unwrap().place.unwrap();
    assert_eq!((rules.file(place), place.line), ("/lib/plumb/one", 2));
    let before = rules.to_text().unwrap();
    let fault = rules.add("top", 1, b"plumb to q\n\ninclude /a/bad", &mut files).unwrap_err();
    assert_eq!(fault.to_string(), format!("/a/bad:3: {ERR_VARIABLE}"));
    let fault = rules.add("top", 1, b"include /a/deep", &mut files).unwrap_err();
    assert_eq!((&fault.file[..], fault.why), ("/a/deep", ERR_DEEP));
    assert_eq!(rules.to_text().unwrap(), before);
    let mut count = 0;
    let mut many = |_: &str| {
        count += 1;
        Ok(b"include a\n".repeat(30))
    };
    let fault = rules.add("top", 1, b"include a", &mut many).unwrap_err();
    assert!([ERR_DEEP, ERR_RULES].contains(&fault.why));
    let mut wide = |name: &str| {
        count += 1;
        let next = name.len() - "/lib/plumb/".len() + 1;
        Ok(if next > 9 {
            vec![]
        } else {
            format!("include {}\n", "a".repeat(next)).repeat(30).into()
        })
    };
    let fault = rules.add("top", 1, b"include a", &mut wide).unwrap_err();
    assert_eq!(fault.why, ERR_RULES);
    assert!(count < 20_000, "{count}");
    assert_eq!(asked.iter().filter(|name| *name == "/a/deep").count(), 10);
}

/// Rules that are added keep the variables, come after the others, and are all there or none.
#[test]
fn rules_are_added_as_a_whole() {
    let mut rules = rules("x=1\n\ndata is a\nplumb to p");
    let before = rules.to_text().unwrap();
    rules
        .add("more", 1, b"x=2\nplumb to q\n\ndata is b\nplumb to r\n\ndata is $y", &mut no_files)
        .unwrap_err();
    assert_eq!(rules.to_text().unwrap(), before);
    rules
        .add(
            "more",
            1,
            b"data is b\ndata set $x\nplumb to q\n\ndata is a\nplumb to r",
            &mut no_files,
        )
        .unwrap();
    assert_eq!(made(&rules, &plain("b"), &mut World::default()), "q|1|");
    assert_eq!(made(&rules, &plain("a"), &mut World::default()), "p|a|");
    assert_eq!(rules.ports().collect::<Vec<_>>(), ["p", "q", "r"]);
    assert_eq!(
        rules.only_ports().unwrap().to_text().unwrap(),
        b"plumb to p\nplumb to q\nplumb to r\n\n"
    );
    let long: String = (0..20).map(|n| format!("y{n}={}\n", "a".repeat(4000))).collect();
    for _ in 0..3 {
        rules.add("more", 1, format!("{long}a").as_bytes(), &mut no_files).unwrap_err();
    }
    let fault = rules.add("more", 7, b"x=1\ndata is $y", &mut no_files).unwrap_err();
    assert_eq!((fault.line, fault.why), (8, ERR_VARIABLE));
    rules.add("more", 1, long.as_bytes(), &mut no_files).unwrap();
}

/// What is read back is as in Plan 9, but with the variables put in.
#[test]
fn rules_are_read_back() {
    let example = "# mine\n    ed = acme  # x\n    type  is text\n    plumb client window $ed\n\
            plumb to edit\n";
    let text = "plumb to edit\n\ntype\tis\ttext\nplumb\tto\tedit\nplumb\tclient\twindow acme\n\n";
    assert_eq!(rules(example).to_text().unwrap(), text.as_bytes());
    assert_eq!(Rules::default().to_text().unwrap(), b"\n");
    let odd = "x='a $data b'\ndata set $data's'\ndata set '#'\ndata set ''\n\
        attr add 'a=''b '$1'c'''\n\
               data set $x$1$2'0'\nplumb to p\nplumb start x '' '#' $0 'it''s'$data'x'";
    let back = "plumb to p\n\ndata\tset\t$data's'\ndata\tset\t'#'\ndata\tset\t''\n\
        attr\tadd\t'a=''b '$1'c'''\n\
                data\tset\t'a $data b'$1$2'0'\nplumb\tto\tp\n\
                plumb\tstart\tx '' '#' $0 'it''s'$data'x'\n\n";
    assert_eq!(text_of(&rules(odd)), back);
    let ports = "plumb to 'a''b'\nplumb to '$x'\nplumb to '#'\n\ntype is 'a\tb'\nplumb to '#'";
    let long = format!("x={}\n", "'".repeat(4080)) + &"type is $x\nplumb to p\n\n".repeat(30);
    for text in [BASIC, example, odd, ports, &long] {
        let once = text_of(&rules(text));
        assert_eq!(text_of(&rules(&once)), once);
    }
}

fn text_of(rules: &Rules) -> String {
    String::from_utf8(rules.to_text().unwrap()).unwrap()
}

/// Whatever a file of rules holds, it is refused or read back as the same, and whatever comes of a
/// message can be packed.
#[test]
fn random_rules() {
    let words = [
        "type",
        "data",
        "attr",
        "arg",
        "plumb",
        "src",
        "wdir",
        "is",
        "matches",
        "set",
        "add",
        "delete",
        "isfile",
        "isdir",
        "to",
        "start",
        "client",
        "text",
        "a",
        "$x",
        "$1",
        "$data",
        "$file",
        "$dir",
        "'a b'",
        "'",
        "''",
        "#",
        "a=1",
        "a=$data",
        "'a='$0' b=2'",
        "(a|b)*",
        "/w/a",
        "x=",
        "x='$data'",
        "include",
        "one",
        "\n",
        "\n\n",
        "=",
        "é",
        "\0",
    ];
    let lines = [
        "type is text\n",
        "data matches '([a-z]*)(.*)'\n",
        "data matches .*\n",
        "arg isfile a\n",
        "arg isdir /w\n",
        "data set $1\n",
        "data set $file\n",
        "attr add 'a='$data' b=2'\n",
        "attr delete a\n",
        "wdir set $data\n",
        "plumb to p\n",
        "plumb start x $0 $attr\n",
        "plumb client y $dir\n",
        "\n",
        "x='a b'\n",
        "src set $x\n",
        "dst set q\n",
        "src matches t(.*)t\n",
    ];
    let (mut good, mut fits) = (0, 0);
    for seed in 0..rounds(30_000, 60) {
        let mut random = Random::new(seed);
        let mut text = String::new();
        for _ in 0..random.below(14) {
            if random.below(12) == 0 {
                text += words[random.below(words.len())];
                text += [" ", "", "\n"][random.below(3)];
            } else {
                text += lines[random.below(lines.len())];
            }
        }
        let mut parsed = Rules::default();
        if parsed.add("rules", 1, text.as_bytes(), &mut no_files).is_err() {
            assert_eq!(parsed.to_text().unwrap(), b"\n", "{seed}");
            continue;
        }
        good += 1;
        let back = parsed.to_text().unwrap();
        let mut again = Rules::default();
        again
            .add("back", 1, &back, &mut no_files)
            .unwrap_or_else(|fault| panic!("{seed}: {fault}\n{text}"));
        assert_eq!(again.to_text().unwrap(), back, "{seed}");
        let message = random.message();
        let mut world = World::new(&["/w/a", "/w/b/c"]);
        let fit = parsed.apply(&message, &mut world);
        assert_eq!(fit.is_ok(), again.apply(&message, &mut world).is_ok(), "{seed}");
        if let Ok(fit) = fit {
            fits += 1;
            assert_eq!(Message::unpack(&fit.message.pack().unwrap()), Ok(fit.message), "{seed}");
        }
    }
    assert!(good > 0 && fits > 0, "{good} {fits}");
}

/// Without memory rules are refused and stay as they were, and a message fails.
#[test]
fn without_memory_for_rules() {
    let text = "x=1\narg isfile a\ndata matches (.*)\nattr add a=$1$x\ndata set $file\n\
        plumb to p\nplumb client w $0";
    let expected = rules(text).to_text().unwrap();
    for memory in 0.. {
        let mut parsed = Rules::default();
        let result =
            with_allocations(memory, || parsed.add("r", 1, text.as_bytes(), &mut no_files));
        match result {
            Ok(()) => {
                assert_eq!(parsed.to_text().unwrap(), expected);
                break;
            }
            Err(fault) => assert_eq!(fault.why, ERR_NOMEM, "{memory}"),
        }
        assert_eq!(parsed.to_text().unwrap(), b"\n");
    }
    struct Always;
    impl Host for Always {
        fn kind(&mut self, _: &str) -> Option<FileKind> {
            Some(FileKind::File)
        }
        fn missed(&mut self, _: Place, _: &'static str) {}
    }
    let (rules, message) = (rules(text), plain("b"));
    for memory in 0.. {
        match with_allocations(memory, || rules.apply(&message, &mut Always)) {
            Ok(fit) => {
                assert_eq!(text_of_args(fit), ["w", "b"]);
                break;
            }
            Err(why) => assert_eq!(why, ERR_NOMEM, "{memory}"),
        }
    }
}

fn text_of_args(fit: Fit) -> Vec<String> {
    let args = fit.start.unwrap().args.unwrap();
    args.into_iter().map(|arg| String::from_utf8(arg).unwrap()).collect()
}
