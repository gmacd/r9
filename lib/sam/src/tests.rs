//! Commands by the words of `sam(1)`, and random ones compared with a slow model.

extern crate std;

use std::collections::BTreeMap;
use std::format;
use std::ops::Range;
use std::string::{String, ToString};
use std::time::Instant;
use std::vec;
use std::vec::Vec;

use edittext::{Batch, Patterns, Text};

use crate::testalloc::with_allocations;
use crate::{Error, Failure, FileCommand, MAX_FILES, Shell, Windows, run};

struct Window {
    name: String,
    text: Text,
    dot: Range<usize>,
    mark: Option<Range<usize>>,
    is_open: bool,
}

/// What a run of commands gives.
type Done = Result<Option<Shell<usize>>, Failure<Error>>;

/// An editor whose windows are numbered from 0.
#[derive(Default)]
struct Editor {
    windows: Vec<Window>,
    files: BTreeMap<String, Vec<u8>>,
    patterns: Patterns,
    shown: Option<usize>,
}

const LIMIT: usize = 1 << 26;

impl Editor {
    fn new(texts: &[(&str, &[u8])]) -> Editor {
        let mut editor = Editor::default();
        texts.iter().for_each(|(name, text)| editor.add(name, text, LIMIT));
        editor
    }

    fn add(&mut self, name: &str, text: &[u8], limit: usize) {
        self.windows.push(Window {
            name: name.into(),
            text: Text::new(text.to_vec(), limit).unwrap(),
            dot: 0..0,
            mark: None,
            is_open: true,
        });
    }

    fn all(&self, id: usize) -> Vec<u8> {
        let text = &self.windows[id].text;
        text.slices(0..text.len()).concat()
    }

    fn run(&mut self, source: &[u8], id: usize) -> (Done, Vec<u8>) {
        let mut patterns = std::mem::take(&mut self.patterns);
        let mut out = vec![];
        let done = run(source, self, Some(id), &mut patterns, &mut out);
        self.patterns = patterns;
        (done, out)
    }

    /// Run commands that have no error, and return what they print.
    fn print(&mut self, source: &str, id: usize) -> String {
        let (done, out) = self.run(source.as_bytes(), id);
        assert_eq!(done, Ok(None), "{source}");
        String::from_utf8(out).unwrap()
    }

    fn holder(&self, name: &str) -> Option<usize> {
        self.windows.iter().position(|window| window.is_open && window.name == name)
    }
}

impl Windows for Editor {
    type Id = usize;
    type Error = Error;

    fn list(&mut self, each: &mut dyn FnMut(usize) -> Result<(), Error>) -> Result<(), Error> {
        let open = self.windows.iter().enumerate().filter(|(_, window)| window.is_open);
        open.map(|(id, _)| id).try_for_each(each)
    }

    fn text(&mut self, id: usize) -> Result<&mut Text, Error> {
        let window = &mut self.windows[id];
        if window.is_open { Ok(&mut window.text) } else { Err(Error::NoWindow) }
    }

    fn dot(&mut self, id: usize) -> Result<Range<usize>, Error> {
        Ok(self.windows[id].dot.clone())
    }

    fn mark(&mut self, id: usize) -> Option<Range<usize>> {
        self.windows[id].mark.clone()
    }

    fn name(&mut self, id: usize, out: &mut Vec<u8>) -> Result<(), Error> {
        let name = self.windows[id].name.as_bytes();
        out.try_reserve(name.len()).map_err(|_| Error::NoMemory)?;
        out.extend_from_slice(name);
        Ok(())
    }

    fn is_unsaved(&mut self, id: usize) -> bool {
        self.windows[id].text.is_changed()
    }

    fn change(&mut self, id: usize, batch: &Batch, is_first: bool) -> Result<(), Error> {
        let text = &mut self.windows[id].text;
        if is_first {
            text.end_group();
        }
        let is_undoable = text.change_all(batch, |_| ())?;
        assert!(is_undoable);
        Ok(())
    }

    fn take_back(&mut self, id: usize) {
        self.windows[id].text.take_back(|_| ()).unwrap();
    }

    fn finish(&mut self, id: usize) {
        self.windows[id].text.end_group();
    }

    fn undo(&mut self, id: usize, n: isize) -> Result<(), Error> {
        let Window { text, dot, .. } = &mut self.windows[id];
        for _ in 0..n.unsigned_abs() {
            let changed = if n < 0 { text.redo(|_| ()) } else { text.undo(|_| ()) };
            *dot = changed.unwrap_or(dot.clone());
        }
        Ok(())
    }

    fn select(&mut self, id: usize, range: Range<usize>, is_shown: bool) -> Result<(), Error> {
        self.windows[id].dot = range;
        self.shown = if is_shown { Some(id) } else { self.shown };
        Ok(())
    }

    fn set_mark(&mut self, id: usize, range: Range<usize>) -> Result<(), Error> {
        self.windows[id].mark = Some(range);
        Ok(())
    }

    fn read(&mut self, id: usize, name: &[u8]) -> Result<Vec<u8>, Error> {
        let name = if name.is_empty() { self.windows[id].name.as_bytes() } else { name };
        let name = std::str::from_utf8(name).map_err(|_| Error::Unknown)?;
        let file = self.files.get(name).ok_or(Error::Unknown)?;
        let mut bytes = vec![];
        bytes.try_reserve(file.len()).map_err(|_| Error::NoMemory)?;
        bytes.extend_from_slice(file);
        Ok(bytes)
    }

    fn write(&mut self, id: usize, name: &[u8], range: Range<usize>) -> Result<(), Error> {
        let window = &mut self.windows[id];
        let name = if name.is_empty() { window.name.as_bytes() } else { name };
        let name = String::from_utf8_lossy(name).into_owned();
        self.files.insert(name, window.text.slices(range).concat());
        let mark = window.text.mark();
        window.text.mark_saved(Some(mark));
        Ok(())
    }

    fn file(
        &mut self,
        id: Option<usize>,
        command: FileCommand,
        names: &[u8],
    ) -> Result<Option<usize>, Error> {
        let names = String::from_utf8_lossy(names).into_owned();
        match command {
            FileCommand::Go => {
                let found = names.split_whitespace().find_map(|name| self.holder(name));
                Ok(Some(found.ok_or(Error::NoWindow)?))
            }
            FileCommand::Open => {
                for name in names.split_whitespace() {
                    if self.holder(name).is_none() {
                        let text = self.files.get(name).cloned().ok_or(Error::Unknown)?;
                        self.add(name, &text, LIMIT);
                    }
                }
                Ok(names.split_whitespace().next().and_then(|name| self.holder(name)))
            }
            FileCommand::Close => {
                let ids: Vec<_> = names.split_whitespace().map(|name| self.holder(name)).collect();
                let ids = if ids.is_empty() { vec![id] } else { ids };
                ids.into_iter().flatten().for_each(|id| self.windows[id].is_open = false);
                Ok(id.filter(|&id| self.windows[id].is_open))
            }
            FileCommand::Load => {
                let bytes = self.read(id.unwrap(), names.as_bytes())?;
                let window = &mut self.windows[id.unwrap()];
                window.text.change(0..window.text.len(), &bytes).unwrap();
                window.text.end_group();
                Ok(id)
            }
            FileCommand::Name => {
                self.windows[id.unwrap()].name = names;
                Ok(id)
            }
        }
    }
}

/// `text` without its brackets, and where they are.
fn marked(text: &str) -> (Vec<u8>, Range<usize>) {
    let start = text.find('[').unwrap();
    let end = text.find(']').unwrap() - 1;
    (text.replace(['[', ']'], "").into_bytes(), start..end)
}

/// Expect each command to make the second text of the first, with dot in brackets, and one undo
/// to take that back.
fn check(rows: &[(&str, &str, &str)]) {
    for (before, source, after) in rows {
        let ((before, dot), (after, new_dot)) = (marked(before), marked(after));
        let mut editor = Editor::new(&[("f", &before)]);
        editor.windows[0].dot = dot;
        let (done, _) = editor.run(source.as_bytes(), 0);
        let got = String::from_utf8_lossy(&editor.all(0)).into_owned();
        assert_eq!((done, got.as_bytes()), (Ok(None), &after[..]), "{source}: {got}");
        assert_eq!(editor.windows[0].dot, new_dot, "{source}");
        if before != after {
            editor.windows[0].text.undo(|_| ()).unwrap();
            assert_eq!(editor.all(0), before, "{source}");
            assert!(!editor.windows[0].text.can_undo());
        }
    }
}

#[test]
fn commands_do_as_the_manual_says() {
    check(&[
        ("a[b]c", "a/xy/", "ab[xy]c"),
        ("a[b]c", "i/xy/", "a[xy]bc"),
        ("a[b]c", "c/xy/", "a[xy]c"),
        ("a[b]c", "d", "a[]c"),
        ("a[b]c", "a/x\\ny\\/\\z\\\\/", "ab[x\ny/\\z\\\\]c"),
        ("a[b]c", "a,x/y,", "ab[x/y]c"),
        ("a[b]c", "a/xy", "ab[xy]c"),
        ("a[b]c", "a/", "ab[]c"),
        ("a[b]c", "a\none\n\\two\n.\n", "ab[one\n\\two\n]c"),
        ("a[b]c", "i\none", "a[one\n]bc"),
        ("[]one two one", ",s/one/1/", "[1 two one]"),
        ("[]one two one", ",s/one/1/g", "[1 two 1]"),
        ("[]one two one", ",s2/one/1/", "[one two 1]"),
        ("[]o o o", ",s2/o/1/g", "[o 1 1]"),
        ("[]one two one", ",s/o(n)(e)/<&\\2\\1\\0\\&\\\\>/", "[<oneenone&\\> two one]"),
        ("[]a/b", ",s/\\//\\n/", "[a\nb]"),
        ("[]abc", ",s/b*/-/g", "[-a-c-]"),
        ("[]ab", ",s/b", "[a]"),
        ("[]ab", ",s/x/y/", "[ab]"),
        ("a[bc]b", "s/b/x/g", "a[xc]b"),
        ("a[ab]b\n", "s/^a|b$/x/g", "a[ab]b\n"),
        ("[]one\ntwo\nthree\n", "1m3", "two\nthree\n[one\n]"),
        ("[]one\ntwo\nthree\n", "3m0", "[three\n]one\ntwo\n"),
        ("[]one\ntwo\n", "1 t $", "one\ntwo\n[one\n]"),
        ("[]one\ntwo\n", "2t0", "[two\n]one\ntwo\n"),
        ("[]one\ntwo\n", "1m1", "[one\n]two\n"),
        ("[]one two", "/two/", "one [two]"),
        ("[]ab ab ab", ",x/ab/ c/x/", "x x [x]"),
        ("[]ab ab ab", ",x/ab/ i/x/", "xab xab [x]ab"),
        ("[]one\ntwo\n", ",x i/> /", "> one\n[> ]two\n"),
        ("[]one\ntwo\n", ",x/^/ a/> /", "> one\n> two\n[> ]"),
        ("[]a b c", ",y/ / c/x/", "x x [x]"),
        ("[]ab", ",y/x*/ c/-/", "---[-]"),
        ("[]one\ntwo\ntoo\n", ",x g/t/ v/w/ d", "one\ntwo\n[]"),
        ("[]one two", ",x/[a-z]+/ g/n/ { \n i/</\n a/>/\n}", "<one> [two]"),
        ("[]ab", ",{\ns/a/b/\ns/b/a/\n}", "[ba]"),
        ("[]ab", ",{\n/a/ d\n/b/ {\ni/x/\nd\n}\n}\n", "x[]"),
        ("[]ab", ",x/a/ {\na/1/\na/2/\n}", "a1[2]b"),
        ("[]ab", ",s/a/b/g\n,s/b/c/g", "[cc]"),
        ("[]one two", "/one/ k\n/two/ d\n' d", "[] "),
        ("[]one two", "/one/k\n$a/ three/\n',.d", "[]"),
        ("[a]b", "g/b/ d", "[a]b"),
        ("[a]b", "x/b/ d", "[a]b"),
        ("[]ab", ",x/a/ s//b/", "[b]b"),
        ("[]ab", "/b/\ns//c/", "a[c]"),
        ("[]one two one", "/two/ s/t/T/\n0/one///", "one Two [one]"),
        ("[]é\u{20ac}x", "#1,#2 d", "é[]x"),
        ("[a]", "\n\n", "[a]"),
        ("[a]", "", "[a]"),
        ("[a]b", " $ a/x/ \n", "ab[x]"),
    ]);
}

/// The words of a poem in a list, as Pike's paper on `sam` has a loop in a loop.
#[test]
fn loops_are_in_loops() {
    let mut editor = Editor::new(&[("f", b"vi is vi\nEmacs, vi\n")]);
    editor.print(",x/Emacs|vi/{\ng/Emacs/ c/vi/\ng/vi/ c/Emacs/\n}", 0);
    assert_eq!(editor.all(0), b"Emacs is Emacs\nvi, Emacs\n");
    assert_eq!(editor.print(",x/.*\\n/ g/is/ x/[A-Z][a-z]+/ =#", 0), "f:#0,#5\nf:#9,#14\n");
}

#[test]
fn what_is_printed() {
    let mut editor = Editor::new(&[("a.c", b"one\ntwo\nthree"), ("b.h", b"x\n")]);
    assert_eq!(editor.print("2p", 0), "two\n");
    assert_eq!(editor.windows[0].dot, 4..8);
    assert_eq!(editor.print(",x/t/", 0), "tt");
    assert_eq!(editor.print("2=", 0), "a.c:2\n");
    assert_eq!(editor.print("2,3=", 0), "a.c:2,3\n");
    assert_eq!(editor.print("1,2=\n2=#\n#5=#\n$=", 0), "a.c:1,2\na.c:#4,#8\na.c:#5\na.c:3\n");
    assert_eq!(editor.windows[0].dot, 8..9);
    editor.print("$a/x/", 1);
    assert_eq!(editor.print("n", 0), " +. a.c\n'+  b.h\n");
    assert_eq!(editor.print("f", 1), "'+. b.h\n");
    assert_eq!(editor.print("f c.h", 1), "'+. c.h\n");
    assert_eq!(editor.print("X", 0), " +. a.c\n'+. c.h\n");
    assert_eq!(editor.print("X/\\.h$/ ,p", 0), "x\nx");
    assert_eq!(editor.print("Y/\\.h$/ 1p", 0), "one\n");
    assert_eq!(editor.print("X/'/ =", 0), "c.h:1,2\n");
    assert_eq!(editor.print("X ,g/three/ f", 0), " +. a.c\n");
}

#[test]
fn commands_for_windows_and_files() {
    let texts: [(&str, &[u8]); 3] = [("a.c", b"foo a"), ("b.c", b"foo b"), ("c", b"foo c")];
    let mut editor = Editor::new(&texts);
    editor.files.insert("new".into(), b"new\n".to_vec());
    editor.print("X/\\.c$/ ,s/foo/bar/\nX/'/ w\n", 2);
    assert_eq!([editor.all(0), editor.all(1), editor.all(2)], [b"bar a", b"bar b", b"foo c"]);
    assert_eq!((editor.files["a.c"].as_slice(), editor.files.len()), (&b"bar a"[..], 3));
    assert!(!editor.windows[0].text.is_changed());
    assert_eq!((editor.shown, editor.windows[1].dot.clone()), (None, 0..5));
    editor.print("X/\\.c$/ u", 2);
    assert_eq!([editor.all(0), editor.all(1)], [b"foo a", b"foo b"]);
    editor.print("u -1", 0);
    assert_eq!(editor.all(0), b"bar a");
    editor.print("/bar/ r new\n,w copy\n2w part", 0);
    assert_eq!(editor.all(0), b"new\n a");
    assert_eq!(
        (&editor.files["copy"][..], &editor.files["part"][..]),
        (&b"new\n a"[..], &b" a"[..])
    );
    editor.print("b none c a.c\n,d", 0);
    assert_eq!((editor.all(2), editor.shown), (vec![], Some(2)));
    editor.print("B new c\n$a/end/", 0);
    assert_eq!((editor.all(3), editor.shown), (b"new\nend".to_vec(), Some(3)));
    editor.print("e copy\na/x/", 3);
    assert_eq!(editor.all(3), b"xnew\n a");
    editor.print("D new c", 0);
    assert_eq!(editor.print("n", 0), " +. a.c\n'+  b.c\n");
    editor.print("X D", 0);
    assert!(editor.windows.iter().all(|window| !window.is_open));
}

#[test]
fn an_error_changes_nothing() {
    use Error::*;
    let expression = Expression;
    for (source, at, why) in [
        (",x/b/ m0", 6, NotInOrder),
        (",{\n/b/ d\n/a/ d\n}", 9, NotInOrder),
        (",{\nd\n/b/ d\n}", 5, NotInOrder),
        ("1m #1", 0, NotInOrder),
        ("d\n,s/a/x/\n/zz/ d", 10, Address(edittext::AddressError::NoMatch)),
        ("k\nd\n9", 4, Address(edittext::AddressError::NoLine)),
        ("//", 0, Address(edittext::AddressError::NoExpression)),
        ("s//x/", 0, Address(edittext::AddressError::NoExpression)),
        ("1d\n/(/", 3, expression(regexp::Error::UnmatchedOpen)),
        ("x/(/", 0, expression(regexp::Error::UnmatchedOpen)),
        ("s/a/\\", 0, expression(regexp::Error::TrailingBackslash)),
        ("1d\n ,z", 4, Unknown),
        ("dd", 0, NotEnded),
        ("{ d }", 2, NotEnded),
        ("wfile", 0, NotEnded),
        ("{\nd\n", 2, Unclosed),
        ("}", 0, Unopened),
        ("a", 0, NoDelimiter),
        ("a foo", 0, NoDelimiter),
        ("a\\x\\", 0, NoDelimiter),
        ("a\u{e9}x\u{e9}", 0, NoDelimiter),
        ("s", 0, NoDelimiter),
        ("s0/a/b/", 0, BadNumber),
        ("u x", 0, BadNumber),
        ("u 99999999999999999999", 0, BadNumber),
        ("y d", 0, NoExpression),
        ("g d", 0, NoExpression),
        ("Y f", 0, NoExpression),
        ("g/a/", 0, NoCommand),
        ("m", 0, NoAddress),
        ("1X d", 0, HasAddress),
        ("1u", 0, HasAddress),
        ("X X d", 2, WindowsInWindows),
        ("x/a/ e f", 5, NotHere),
        ("{\nu\n}", 2, NotHere),
        ("{\nX d\n}", 2, NotHere),
        ("{\nd\nw\n}", 4, AfterChange),
        ("d\n|wc", 2, NotAlone),
        ("x |wc", 2, NotAlone),
        ("!wc", 0, NotAlone),
        ("B <ls", 0, NamesOfProgram),
        ("q", 0, Quit),
        ("cd /", 0, ChangeDirectory),
        ("1cd", 0, HasAddress),
        ("b none", 0, NoWindow),
    ] {
        let mut editor = Editor::new(&[("f", b"ab ab\n")]);
        editor.windows[0].dot = 1..2;
        let (done, _) = editor.run(source.as_bytes(), 0);
        assert_eq!(done, Err(Failure { at, why }), "{source}");
        let Window { text, dot, mark, .. } = &editor.windows[0];
        assert_eq!((dot.clone(), mark, text.is_changed()), (1..2, &None, false), "{source}");
        assert!(!text.can_undo() && !text.can_redo());
        assert_eq!(editor.all(0), b"ab ab\n", "{source}");
    }
}

/// In one window an error takes back what was done in all others, but not what was written.
#[test]
fn an_error_takes_back_all_windows_up_to_a_file() {
    let mut editor = Editor::new(&[("a", b"a"), ("b", b"b"), ("c", b"c")]);
    let (done, _) = editor.run(b"X ,d\nX a/x/\n5", 0);
    assert!(done.is_err());
    assert_eq!([editor.all(0), editor.all(1), editor.all(2)], [b"a", b"b", b"c"]);
    let (done, _) = editor.run(b"X $a/x/\nw\nX ,d\n5", 0);
    assert_eq!(done.unwrap_err().at, 15);
    assert_eq!([editor.all(0), editor.all(1), editor.all(2)], [b"ax", b"bx", b"cx"]);
    assert_eq!(editor.files["a"], b"ax");
}

#[test]
fn a_program_is_for_the_caller() {
    let mut editor = Editor::new(&[("a", b"one\ntwo\n")]);
    let (done, _) = editor.run(b"2 | sort -r \n", 0);
    assert_eq!(done, Ok(Some(Shell { window: 0, range: 4..8, first: b'|', line: 4..11 })));
    assert_eq!(editor.windows[0].dot, 0..0);
}

#[test]
fn what_is_too_much_is_not_done() {
    let deep = |depth| "g/a/ ".repeat(depth) + "p";
    let mut editor = Editor::new(&[("a", b"aaaa")]);
    assert_eq!(editor.print(&(",".to_string() + &deep(crate::MAX_DEPTH - 1)), 0), "aaaa");
    let mut why = |source: String| editor.run(source.as_bytes(), 0).0.unwrap_err().why;
    assert_eq!(why(deep(crate::MAX_DEPTH)), Error::TooDeep);
    assert_eq!(why("{".repeat(60_000)), Error::TooDeep);
    assert_eq!(why("p\n".repeat(crate::MAX_COMMANDS + 1)), Error::TooManyCommands);
    assert_eq!(why("p".repeat(crate::MAX_SOURCE + 1)), Error::TooLong);
    let slow = Error::Expression(regexp::Error::TooSlow);
    let mut editor = Editor::default();
    editor.add("a", &b"a".repeat(3000), 10_000);
    let mut why = |source: &str| editor.run(source.as_bytes(), 0).0.unwrap_err().why;
    assert_eq!(why(",x/a/ ,p"), Error::TooMuchOutput);
    assert_eq!(why(",x/a/ .,$ t $"), Error::TooLarge);
    assert_eq!(why(",s/a/aaaaaaaaaa/g"), Error::TooLarge);
    assert_eq!(why(",s/a/bb/g\n,s/b/c/g"), Error::TooLarge);
    assert_eq!(why(",x/a/ ,x/a/ ,x/a/ g/b/ p"), slow);
    assert_eq!(editor.all(0), b"a".repeat(3000));
}

/// A pattern, and the length of its longest match at the start of the characters after a place.
/// The first place is that of the characters before it.
type Matcher = fn(&[&[u8]], &[&[u8]]) -> Option<usize>;

fn count(text: &[&[u8]], is_in: impl Fn(&[u8]) -> bool) -> usize {
    text.iter().take_while(|c| is_in(c)).count()
}

fn starts_line(before: &[&[u8]]) -> bool {
    before.last().is_none_or(|c| *c == b"\n")
}

/// Patterns that can be matched without `regexp`.  The end of the range is not given to those that
/// ask for the end of a line, which are none here.
const PATTERNS: [(&str, Matcher); 9] = [
    ("a", |_, text| (count(text, |c| c == b"a") > 0).then_some(1)),
    ("[ab]+", |_, text| Some(count(text, |c| c == b"a" || c == b"b")).filter(|&n| n > 0)),
    ("b*", |_, text| Some(count(text, |c| c == b"b"))),
    (".*\\n", |_, text| {
        let n = count(text, |c| c != b"\n");
        (n < text.len()).then_some(n + 1)
    }),
    (".", |_, text| (count(text, |c| c != b"\n") > 0).then_some(1)),
    ("^", |before, _| starts_line(before).then_some(0)),
    ("^.*", |before, text| starts_line(before).then(|| count(text, |c| c != b"\n"))),
    ("a|\\n+", |_, text| match text.first() {
        Some(&b"a") => Some(1),
        _ => Some(count(text, |c| c == b"\n")).filter(|&n| n > 0),
    }),
    ("\u{e9}", |_, text| (count(text, |c| c == "\u{e9}".as_bytes()) > 0).then_some(1)),
];

/// A change in the slow model: characters from one number to another, and what takes their place.
type Edit = (Range<usize>, Vec<u8>);

/// A text in characters, on which one command is run.
struct Model<'a> {
    text: Vec<&'a [u8]>,
    edits: Vec<Edit>,
    /// Dot in the old text, and the changes that made it.
    dot: (Range<usize>, Range<usize>),
}

/// A command, whose address is characters of the text or none.
#[derive(Clone)]
struct Command {
    address: Option<Range<usize>>,
    kind: Kind,
}

#[derive(Clone)]
enum Kind {
    Select,
    Insert(char, &'static str),
    Delete,
    Substitute(usize, usize, bool),
    Copy(bool, usize),
    Each(usize, bool, std::boxed::Box<Command>),
    If(usize, bool, std::boxed::Box<Command>),
    Block(Vec<Command>),
}

impl Command {
    fn random(random: &mut Random, len: usize, depth: usize) -> Command {
        const TEXTS: [&str; 4] = ["x", "", "a\u{e9}", "b\n"];
        let address = (random.below(if depth == 0 { 6 } else { 3 }) == 0).then(|| {
            let (a, b) = (random.below(len + 1), random.below(len + 1));
            a.min(b)..a.max(b)
        });
        let inner = |random: &mut Random| Command::random(random, len, depth + 1);
        let kinds = if depth > 3 { 6 } else { 12 };
        let pattern = random.below(PATTERNS.len());
        let kind = match random.below(kinds) {
            0 => Kind::Select,
            1 | 2 => Kind::Insert(['a', 'i', 'c'][random.below(3)], TEXTS[random.below(4)]),
            3 => Kind::Delete,
            4 => Kind::Substitute(pattern, 1 + random.below(3), random.below(2) == 0),
            5 => Kind::Copy(random.below(2) == 0, random.below(len + 1)),
            6..=8 => Kind::Each(pattern, random.below(3) == 0, inner(random).into()),
            9 | 10 => Kind::If(pattern, random.below(2) == 0, inner(random).into()),
            _ => Kind::Block((0..random.below(4)).map(|_| inner(random)).collect()),
        };
        let address = if matches!(kind, Kind::Select) { address.or(Some(0..len)) } else { address };
        Command { address, kind }
    }

    fn source(&self) -> String {
        let address = self.address.as_ref().map(|range| format!("#{},#{}", range.start, range.end));
        let escaped = |text: &str| text.replace('\n', "\\n");
        address.unwrap_or_default()
            + &match &self.kind {
                Kind::Select => "\n".into(),
                Kind::Insert(name, text) => format!("{name}/{}/\n", escaped(text)),
                Kind::Delete => "d\n".into(),
                Kind::Substitute(pattern, nth, is_all) => {
                    let all = if *is_all { "g" } else { "" };
                    format!("s{nth},{},<&\\0>,{all}\n", PATTERNS[*pattern].0)
                }
                Kind::Copy(is_move, to) => format!("{}#{to}\n", if *is_move { "m" } else { "t" }),
                Kind::Each(pattern, is_between, inner) => {
                    let name = if *is_between { "y" } else { "x" };
                    format!("{name}/{}/ {}", PATTERNS[*pattern].0, inner.source())
                }
                Kind::If(pattern, is_not, inner) => {
                    let name = if *is_not { "v" } else { "g" };
                    format!("{name}/{}/ {}", PATTERNS[*pattern].0, inner.source())
                }
                Kind::Block(inner) => {
                    format!("{{\n{}}}\n", inner.iter().map(Command::source).collect::<String>())
                }
            }
    }
}

impl Model<'_> {
    fn matches(&self, pattern: usize, range: &Range<usize>) -> Vec<Range<usize>> {
        let mut found: Vec<Range<usize>> = vec![];
        let mut at = range.start;
        while at <= range.end {
            let len = PATTERNS[pattern].1(&self.text[..at], &self.text[at..range.end]);
            let last = found.last().map(|last| last.end);
            match len {
                Some(len) if len > 0 || last != Some(at) => {
                    found.push(at..at + len);
                    at += len;
                    if len == 0 {
                        at += 1;
                    }
                }
                _ => at += 1,
            }
        }
        found
    }

    fn change(&mut self, range: Range<usize>, new: &[u8]) -> Option<()> {
        if self.edits.last().is_some_and(|(last, _)| range.start < last.end) {
            return None;
        }
        if !range.is_empty() || !new.is_empty() {
            self.edits.push((range, new.to_vec()));
        }
        Some(())
    }

    /// Do a command for `dot`.  There is `None` for changes that aren't in order.
    fn run(&mut self, command: &Command, dot: Range<usize>) -> Option<()> {
        let range = command.address.clone().unwrap_or(dot);
        let first = self.edits.len();
        let mut result = range.clone();
        let mut own = None;
        match &command.kind {
            Kind::Select => (),
            Kind::Insert(name, text) => {
                result = match name {
                    'a' => range.end..range.end,
                    'i' => range.start..range.start,
                    _ => range,
                };
                self.change(result.clone(), text.as_bytes())?;
            }
            Kind::Delete => self.change(range, b"")?,
            Kind::Substitute(pattern, nth, is_all) => {
                let found = self.matches(*pattern, &range);
                let count = if *is_all { usize::MAX } else { 1 };
                for found in found.into_iter().skip(nth - 1).take(count) {
                    let old = self.text[found.clone()].concat();
                    self.change(found, &[b"<", &old[..], &old[..], b">"].concat())?;
                }
            }
            Kind::Copy(is_move, to) => {
                if *is_move && range.start < *to && *to < range.end {
                    return None;
                }
                let copy = self.text[range.clone()].concat();
                let is_before = *to <= range.start;
                if *is_move && !is_before {
                    self.change(range.clone(), b"")?;
                }
                let first = self.edits.len();
                self.change(*to..*to, &copy)?;
                own = Some(first..self.edits.len());
                result = *to..*to;
                if *is_move && is_before {
                    self.change(range, b"")?;
                }
            }
            Kind::Each(pattern, is_between, inner) => {
                let found = self.matches(*pattern, &range);
                let parts: Vec<_> = if *is_between {
                    let starts = std::iter::once(range.start).chain(found.iter().map(|m| m.end));
                    let ends = found.iter().map(|m| m.start).chain([range.end]);
                    starts.zip(ends).map(|(start, end)| start..end).collect()
                } else {
                    found
                };
                for part in parts {
                    let count = self.edits.len();
                    self.dot = (part.clone(), count..count);
                    self.run(inner, part)?;
                }
                return Some(());
            }
            Kind::If(pattern, is_not, inner) => {
                if self.matches(*pattern, &range).is_empty() == *is_not {
                    self.dot = (range.clone(), first..first);
                    self.run(inner, range)?;
                }
                return Some(());
            }
            Kind::Block(inner) => {
                self.dot = (range.clone(), first..first);
                for command in inner {
                    let count = self.edits.len();
                    self.dot = (range.clone(), count..count);
                    self.run(command, range.clone())?;
                }
                return Some(());
            }
        }
        self.dot = (result, own.unwrap_or(first..self.edits.len()));
        Some(())
    }

    /// The new text, and dot in it: from the first character that is of dot or was put there by
    /// it, to the last.
    fn result(&self) -> (Vec<u8>, Range<usize>) {
        let (dot, own) = &self.dot;
        let mut text = vec![];
        let (mut start, mut end) = (None, 0);
        let mut edits = self.edits.iter().enumerate().peekable();
        let mut at = 0;
        loop {
            while let Some((number, (range, new))) = edits.next_if(|(_, edit)| edit.0.start == at) {
                let is_own = own.contains(&number);
                let is_before =
                    number < own.start && (range.start < dot.start || range.end <= dot.start);
                if is_own || at >= dot.start && !is_before {
                    start.get_or_insert(text.len());
                }
                text.extend_from_slice(new);
                let is_in = range.start < dot.end || dot.is_empty() && range.end <= dot.start;
                if is_own || number < own.start && is_in {
                    end = text.len();
                }
                at = range.end;
            }
            if at >= dot.start {
                start.get_or_insert(text.len());
            }
            if at == self.text.len() {
                break;
            }
            text.extend_from_slice(self.text[at]);
            at += 1;
            if at <= dot.end {
                end = text.len();
            }
        }
        let start = start.unwrap();
        (text, start..end.max(start))
    }
}

/// Numbers that are not quite random, the same for the same seed.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % limit as u64) as usize
    }
}

fn characters(text: &[u8]) -> Vec<&[u8]> {
    let whole = text.utf8_chunks().flat_map(|chunk| {
        let (valid, invalid) = (chunk.valid(), chunk.invalid());
        let runes = valid.char_indices();
        let runes = runes.map(move |(at, c)| &valid.as_bytes()[at..at + c.len_utf8()]);
        runes.chain(invalid.chunks(1))
    });
    whole.collect()
}

/// How many random runs a test does: the number in the variable `SAM_ROUNDS`, or `usual`.
fn rounds(usual: u64) -> u64 {
    let given = std::env::var("SAM_ROUNDS").ok().map(|text| text.parse().unwrap());
    given.unwrap_or(if cfg!(miri) { 50 } else { usual })
}

/// The text, dot and undo, after random commands on random texts.
#[test]
fn commands_do_as_a_slow_model() {
    const PARTS: [&[u8]; 9] =
        [b"a", b"b", b"a", b"b", b" ", b"\n", "\u{e9}".as_bytes(), b"\xff", b"\xe2\x82"];
    let (mut changed, mut refused) = (0, 0);
    for seed in 1..=rounds(60_000) {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let parts = random.below(14);
        let old: Vec<u8> =
            (0..parts).flat_map(|_| PARTS[random.below(PARTS.len())]).copied().collect();
        let mut editor = Editor::new(&[("f", &old)]);
        let mut sources = String::new();
        let mut now = old.clone();
        let mut dot = 0..0;
        let mut is_right = true;
        for _ in 0..1 + random.below(3) {
            let text = characters(&now);
            let place = |at: usize| text[..at].concat().len();
            let number = |at: usize| (0..=text.len()).find(|&n| place(n) >= at).unwrap();
            let command = Command::random(&mut random, text.len(), 0);
            sources += &command.source();
            let chars = number(dot.start)..number(dot.end);
            let mut model = Model { text: text.clone(), edits: vec![], dot: (chars.clone(), 0..0) };
            is_right = model.run(&command, chars).is_some();
            if !is_right {
                break;
            }
            let result = model.result();
            (now, dot) = result;
            let starts = characters(&now);
            let mut at = 0;
            let is_whole = |place: usize| {
                at = 0;
                at == place
                    || starts.iter().any(|c| {
                        at += c.len();
                        at == place
                    })
            };
            if ![dot.start, dot.end].into_iter().all(is_whole) {
                break;
            }
        }
        let (done, _) = editor.run(sources.as_bytes(), 0);
        let show = || format!("seed {seed}: {:?}\n{sources}", String::from_utf8_lossy(&old));
        if !is_right {
            assert_eq!(done.map_err(|error| error.why), Err(Error::NotInOrder), "{}", show());
            assert_eq!(editor.all(0), old, "{}", show());
            assert!(!editor.windows[0].text.can_undo());
            refused += 1;
            continue;
        }
        assert_eq!(done, Ok(None), "{}", show());
        assert_eq!(editor.all(0), now, "{}", show());
        assert_eq!(editor.windows[0].dot, dot, "{}", show());
        let text = &mut editor.windows[0].text;
        if text.undo(|_| ()).is_some() {
            changed += 1;
            assert!(!text.can_undo(), "{}", show());
            assert_eq!(text.slices(0..text.len()).concat(), old, "{}", show());
            text.redo(|_| ()).unwrap();
            assert_eq!(text.slices(0..text.len()).concat(), now, "{}", show());
        }
    }
    assert!(cfg!(miri) || changed > refused / 2 && refused > 0, "{changed} {refused}");
}

/// What a command collects has the limit too, before there is all of it.
#[test]
fn too_large_is_found_while_it_is_collected() {
    let large = "b".repeat(300);
    for change in [&format!("c/{large}/"), &format!("s/a/{large}/"), ",t$", "r f"] {
        let mut editor = Editor::default();
        editor.add("f", &b"a".repeat(300), 250);
        editor.files.insert("f".into(), b"file".repeat(100));
        let source = format!("1{{\n{change}\n/none/d\n}}");
        let (done, _) = editor.run(source.as_bytes(), 0);
        assert_eq!(done, Err(Failure { at: 3, why: Error::TooLarge }), "{change}");
    }
}

/// Files are read once for each command, but again after a write.
#[test]
fn files_have_a_limit() {
    let lines = |n: usize| "a\n".repeat(n).into_bytes();
    let run = |n: usize, source: &str| {
        let mut editor = Editor::new(&[("f", &lines(n)), ("g", b"b\n")]);
        editor.files.insert("z".into(), b"".to_vec());
        let (done, _) = editor.run(source.as_bytes(), 0);
        done.map(drop).map_err(|failure| failure.why)
    };
    assert_eq!(run(MAX_FILES - 10, ",x .w y"), Ok(()));
    assert_eq!(run(MAX_FILES + 1, ",x .w y"), Err(Error::TooManyFiles));
    assert_eq!(run(5000, ",x r z"), Ok(()));
    assert_eq!(run(5000, "X ,x r z"), Ok(()));
    let opened = "B z\nD z\n".repeat(MAX_FILES - 10);
    assert_eq!(run(1, &opened), Ok(()));
    assert_eq!(run(1, &format!("B{}", " z".repeat(MAX_FILES + 1))), Err(Error::TooManyFiles));
    assert_eq!(run(2, ",x {\n0r z\nw z\n}"), Err(Error::AfterChange));
}

/// Whatever is read, nothing breaks, and an error leaves the text.
#[test]
fn random_sources_never_panic() {
    const PARTS: [&str; 42] = [
        "a", "i", "c", "d", "s", "m", "t", "p", "=", "=#", "g", "v", "x", "y", "k", "u", "{\n",
        "}\n", "X", "Y", "n", "f", "w", "r", "e", "/", "/a/", "/b*/", "//", "?a?", "\\", ",", ";",
        "+", "-", "#2", "$", "'", "\n", " ", "1", "é",
    ];
    let mut done = 0;
    for seed in 1..=rounds(200_000) {
        let mut random = Random(seed.wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1);
        let source: Vec<u8> = match seed % 10 {
            0 => (0..random.below(20)).map(|_| random.below(256) as u8).collect(),
            _ => {
                let parts = (0..random.below(14)).map(|_| PARTS[random.below(PARTS.len())]);
                parts.collect::<String>().into_bytes()
            }
        };
        let old = b"ab a\xff\nb\xc3\xa9b\naa";
        let mut editor = Editor::new(&[("f", old), ("g", b"b")]);
        editor.files.insert("f".into(), b"file".to_vec());
        let (result, _) = editor.run(&source, 0);
        let is_named = |line: &[u8]| {
            let name = line.iter().position(|&byte| byte == b'f').map(|at| &line[at + 1..]);
            name.is_some_and(|name| !name.trim_ascii().is_empty())
        };
        let is_kept = !source.iter().any(|byte| b"weu".contains(byte))
            && !source.split(|&byte| byte == b'\n').any(is_named);
        if is_kept && let Err(Failure { at, .. }) = result {
            assert!(at <= source.len());
            assert_eq!(editor.all(0), old, "{:?}", String::from_utf8_lossy(&source));
        }
        done += usize::from(result.is_ok());
        for window in &mut editor.windows {
            assert!(window.dot.end <= window.text.len());
            assert_eq!(window.text.floor(window.dot.start), window.dot.start);
        }
    }
    assert!(cfg!(miri) || done > 5000, "{done}");
}

/// Wherever memory ends, it is an error, and all is as before.
#[test]
fn no_memory_changes_nothing() {
    let sources = [
        ",x/a/ c/long text/\n,s/(l)ong/\\1&/g\n/x/ k\nX ,s/a|b/&&/g\nX/a/ $a/end/",
        "1t$\n$m0\n,p\n,=#\nn\n/a/;//d\nr f",
        ",y/a/ {\ni/1/\ng/b/ a\nmore\n.\n}",
    ];
    for source in sources {
        let mut fails = 0;
        loop {
            let mut editor = Editor::new(&[("f", &b"ab ".repeat(30)), ("a", b"ba")]);
            editor.files.insert("f".into(), b"file".to_vec());
            let mut patterns = Patterns::default();
            let mut out = vec![];
            let done = with_allocations(fails, || {
                run(source.as_bytes(), &mut editor, Some(0), &mut patterns, &mut out)
            });
            match done.map_err(|failure| failure.why) {
                Ok(_) => break,
                Err(why) => assert_eq!(why, Error::NoMemory),
            }
            assert_eq!((editor.all(0), editor.all(1)), (b"ab ".repeat(30), b"ba".to_vec()));
            assert_eq!(editor.windows[0].dot, 0..0);
            fails += 1;
        }
        assert!(fails > 10, "{fails}");
    }
}

#[test]
#[ignore = "measures, in a release build"]
fn speed() {
    let large = "a word and\n".repeat(1_000_000);
    let line = "The quick brown fox jumps over the lazy dog (once), and\n";
    let prose = line.repeat(10_000_000 / line.len());
    for (text, source) in [
        (&large, ",x/a/ c/bb/"),
        (&large, ",x/w/ c/bb/"),
        (&large, ",s/a/bb/g"),
        (&large, ",x d"),
        (&large, ",x/.*\\n/ g/word/ s/(w)(o)/\\2\\1/"),
        (&large, ",x i/> /"),
        (&large, ",x/w/ +-d"),
        (&large, ",x/w/ /d/ d"),
        (&large, ",x/w/ =#"),
        (&prose, ",x/fox/ c/cat/"),
        (&prose, ",x/[A-Za-z]+/ g/^o/ d"),
        (&prose, ",y/ / c/x/"),
        (&prose, ",x/./ d"),
        (&prose, ",x/(a|b|c)?.(d|e|f)?(g| )*/ x/./ g/./ g/z/ d"),
    ] {
        let mut editor = Editor::default();
        editor.add("f", text.as_bytes(), 2 * text.len() + (8 << 20));
        let start = Instant::now();
        let (done, _) = editor.run(source.as_bytes(), 0);
        let took = start.elapsed();
        let start = Instant::now();
        let undone = editor.windows[0].text.undo(|_| ());
        let why = done.map_err(|failure| failure.why).err();
        std::println!("{source:50} {took:9.1?} undo {:9.1?} {undone:?} {why:?}", start.elapsed());
    }
}
