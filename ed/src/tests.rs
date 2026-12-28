extern crate std;

use super::*;
use alloc::format;
use alloc::string::String;
use alloc::vec;
use std::time::{Duration, Instant};

/// A file system in memory.  `bad` cannot be used.
struct Memory {
    files: Vec<(String, Vec<u8>)>,
    output: String,
    /// The number of questions for an interrupt after which there is one.
    interrupt_after: Option<usize>,
    /// The most bytes of `output` that are kept.
    limit: usize,
}

impl Memory {
    fn new() -> Memory {
        let mut memory =
            Memory { files: vec![], output: String::new(), interrupt_after: None, limit: 1 << 20 };
        for (name, data) in [
            ("f", &b"a\nb\nc\nd\ne\n"[..]),
            ("g", b"x\ny\n"),
            ("empty", b""),
            ("part", b"x\ny"),
            ("nul", b"a\0b\n\0\n\0"),
            ("l", b"a\tb\\\x08\x01\n\xc3\xa9\xff\nend \n"),
        ] {
            memory.set(name, data);
        }
        memory
    }

    fn set(&mut self, name: &str, data: &[u8]) {
        self.files.retain(|file| file.0 != name);
        self.files.push((name.into(), data.into()));
    }

    fn get(&self, name: &str) -> Option<&Vec<u8>> {
        self.files.iter().find(|file| file.0 == name).map(|file| &file.1)
    }
}

impl World for Memory {
    fn print(&mut self, bytes: &[u8]) {
        if self.output.len() < self.limit {
            self.output += &String::from_utf8_lossy(bytes);
        }
    }

    fn read(&mut self, name: &str, take: &mut dyn FnMut(&[u8]) -> bool) -> Result<(), Failed> {
        let data = self.get(name).ok_or(Failed)?;
        let _ = data.chunks(3).all(take);
        Ok(())
    }

    fn write(
        &mut self,
        name: &str,
        is_appended: bool,
        pieces: &mut dyn Iterator<Item = &[u8]>,
    ) -> Result<(), Failed> {
        if name == "bad" {
            return Err(Failed);
        }
        let old = self.get(name).filter(|_| is_appended).cloned();
        let mut data = old.unwrap_or_default();
        pieces.for_each(|piece| data.extend_from_slice(piece));
        self.set(name, &data);
        Ok(())
    }

    fn shell(&mut self, command: &str) -> Result<(), Failed> {
        let text = command.strip_prefix("echo ").ok_or(Failed)?;
        self.output += &format!("{text}\n");
        Ok(())
    }

    fn is_interrupted(&mut self) -> bool {
        let Some(left) = &mut self.interrupt_after else { return false };
        *left = left.wrapping_sub(1);
        *left == usize::MAX
    }
}

impl Editor {
    /// Expect what is always true between two lines.
    fn check(&self) {
        self.buffer.check();
        assert!(self.dot <= self.buffer.len());
        for id in self.marks.iter().flatten().chain(self.undo.as_ref().map(|undo| &undo.id)) {
            assert!(self.buffer.find(*id, 0).is_some());
        }
    }
}

/// Type `typed`, and return whether the editor goes on.
fn type_lines(editor: &mut Editor, typed: &[u8], memory: &mut Memory) -> bool {
    typed.split(|&byte| byte == b'\n').all(|line| editor.line(line, memory))
}

/// The lines of the buffer with blanks between them, and dot in brackets.
fn state(editor: &Editor) -> String {
    let mut lines: Vec<String> = (1..=editor.buffer.len())
        .map(|at| String::from_utf8_lossy(editor.buffer.line(at)).into_owned())
        .collect();
    match editor.dot {
        0 => lines.insert(0, "[]".into()),
        dot => lines[dot - 1] = format!("[{}]", lines[dot - 1]),
    }
    lines.join(" ")
}

/// Check rows of what is typed in an editor that has the file `f` and prints no counts,
/// what that prints, and the buffer at the end.
#[track_caller]
fn check(rows: &[(&str, &str, &str)]) {
    let mut wrong = String::new();
    for (typed, output, buffer) in rows {
        let (mut editor, mut memory) = (Editor::new(true), Memory::new());
        editor.edit("f", &mut memory);
        type_lines(&mut editor, typed.as_bytes(), &mut memory);
        editor.check();
        let got = (memory.output.as_str(), state(&editor));
        if got != (*output, String::from(*buffer)) {
            wrong += &format!("{typed:?}: {got:?}, not {:?}\n", (output, buffer));
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

#[test]
fn addresses() {
    check(&[
        ("", "?\n", "a b c d [e]"),
        ("1", "a\n", "[a] b c d e"),
        ("3\n", "c\nd\n", "a b c [d] e"),
        ("2\n\n", "b\nc\nd\n", "a b c [d] e"),
        (".", "e\n", "a b c d [e]"),
        ("$", "e\n", "a b c d [e]"),
        ("1\n$", "a\ne\n", "a b c d [e]"),
        ("03", "c\n", "a b [c] d e"),
        ("0", "?\n", "a b c d [e]"),
        ("6", "?\n", "a b c d [e]"),
        ("99999999999999999999", "?\n", "a b c d [e]"),
        ("$+1", "?\n", "a b c d [e]"),
        ("1-2", "?\n", "a b c d [e]"),
        ("-", "d\n", "a b c [d] e"),
        ("^", "d\n", "a b c [d] e"),
        ("--", "c\n", "a b [c] d e"),
        ("-^-", "b\n", "a [b] c d e"),
        ("-2", "c\n", "a b [c] d e"),
        ("^3", "b\n", "a [b] c d e"),
        ("1\n+", "a\nb\n", "a [b] c d e"),
        ("1\n+2", "a\nc\n", "a b [c] d e"),
        ("1\n++", "a\nc\n", "a b [c] d e"),
        ("2+", "c\n", "a b [c] d e"),
        ("2++", "d\n", "a b c [d] e"),
        ("2+-", "b\n", "a [b] c d e"),
        ("2+2", "d\n", "a b c [d] e"),
        ("2+2-1", "c\n", "a b [c] d e"),
        ("$-2", "c\n", "a b [c] d e"),
        ("$-2+1", "d\n", "a b c [d] e"),
        ("$+1-1", "e\n", "a b c d [e]"),
        ("1\n.2", "a\nc\n", "a b [c] d e"),
        (" 2 + 1 p", "c\n", "a b [c] d e"),
        ("1.", "?\n", "a b c d [e]"),
        ("/b/", "b\n", "a [b] c d e"),
        ("/b", "b\n", "a [b] c d e"),
        ("/e/", "e\n", "a b c d [e]"),
        ("2\n/a/", "b\na\n", "[a] b c d e"),
        ("?b?", "b\n", "a [b] c d e"),
        ("2\n?d?", "b\nd\n", "a b c [d] e"),
        ("3\n?c?", "c\nc\n", "a b [c] d e"),
        ("/[bd]/", "b\n", "a [b] c d e"),
        ("?[bd]?", "d\n", "a b c [d] e"),
        ("/z/", "?\n", "a b c d [e]"),
        ("/(/", "?\n", "a b c d [e]"),
        ("//", "?\n", "a b c d [e]"),
        ("/[bd]/\n//", "b\nd\n", "a b c [d] e"),
        ("/[bd]/\n//\n??", "b\nd\nb\n", "a [b] c d e"),
        ("/b/+1", "c\n", "a b [c] d e"),
        ("/b/+/[ae]/", "e\n", "a b c d [e]"),
        ("2/./", "c\n", "a b [c] d e"),
        ("4?.?", "c\n", "a b [c] d e"),
        ("/b//./", "c\n", "a b [c] d e"),
        ("0/a/", "a\n", "[a] b c d e"),
        ("1i\nx/y\n.\n/x\\/y/", "x/y\n", "[x/y] a b c d e"),
        ("1i\nx?y\n.\n$\n?x\\?y?", "e\nx?y\n", "[x?y] a b c d e"),
        ("2ka\n'a", "b\n", "a [b] c d e"),
        ("2k a\n'a+1", "c\n", "a b [c] d e"),
        ("'a", "?\n", "a b c d [e]"),
        ("'A", "?\n", "a b c d [e]"),
        ("'", "?\n", "a b c d [e]"),
    ]);
}

#[test]
fn pairs_of_addresses() {
    check(&[
        ("2,3p", "b\nc\n", "a b [c] d e"),
        (" 2 , 3 p ", "b\nc\n", "a b [c] d e"),
        (",p", "a\nb\nc\nd\ne\n", "a b c d [e]"),
        (",2p", "a\nb\n", "a [b] c d e"),
        ("4,p", "d\ne\n", "a b c d [e]"),
        ("2\n;p", "b\na\nb\nc\nd\ne\n", "a b c d [e]"),
        ("2;+1p", "b\nc\n", "a b [c] d e"),
        ("$\n2,+1p", "e\n?\n", "a b c d [e]"),
        ("/b/,/d/p", "b\nc\nd\n", "a b c [d] e"),
        ("/b/;/a/p", "?\n", "a [b] c d e"),
        ("3,2p", "?\n", "a b c d [e]"),
        ("0,2p", "?\n", "a b c d [e]"),
        ("2,6p", "?\n", "a b c d [e]"),
        ("1,2,3p", "b\nc\n", "a b [c] d e"),
        ("3,1,2p", "a\nb\n", "a [b] c d e"),
        ("1;2;+1p", "b\nc\n", "a b [c] d e"),
        ("1,4,p", "d\ne\n", "a b c d [e]"),
        ("1,3", "c\n", "a b [c] d e"),
        (",", "e\n", "a b c d [e]"),
        ("1,3=", "3\n", "a b c d [e]"),
        ("1,2ka\n'a", "b\n", "a [b] c d e"),
        ("1,2a\nx\n.", "", "a b [x] c d e"),
        ("5,2=", "?\n", "a b c d [e]"),
        ("2q", "?\n", "a b c d [e]"),
        ("2e g", "?\n", "a b c d [e]"),
        ("2f", "?\n", "a b c d [e]"),
        ("2!echo x", "?\n", "a b c d [e]"),
        ("2;/z/p", "?\n", "a [b] c d e"),
    ]);
}

#[test]
fn printing() {
    check(&[
        ("p", "e\n", "a b c d [e]"),
        ("2P", "b\n", "a [b] c d e"),
        ("2,3P", "b\nc\n", "a b [c] d e"),
        ("2n", "2\tb\n", "a [b] c d e"),
        ("4,5n", "4\td\n5\te\n", "a b c d [e]"),
        ("2l", "b\n", "a [b] c d e"),
        ("2pn", "2\tb\n", "a [b] c d e"),
        ("2ln", "2\tb\n", "a [b] c d e"),
        ("2p x", "?\n", "a b c d [e]"),
        ("2pp", "b\n", "a [b] c d e"),
        ("=", "5\n", "a b c d [e]"),
        (".=", "5\n", "a b c d [e]"),
        ("2\n=\n.=", "b\n5\n2\n", "a [b] c d e"),
        ("0=", "0\n", "a b c d [e]"),
        ("/b/=", "2\n", "a b c d [e]"),
        ("2=p", "2\ne\n", "a b c d [e]"),
        ("z", "?\n", "a b c d [e]"),
        ("é", "?\n", "a b c d [e]"),
        ("2x", "?\n", "a b c d [e]"),
        ("1b2", "a\nb\n", "a [b] c d e"),
        ("1b", "a\nb\nc\nd\ne\n", "a b c d [e]"),
        ("1b+2\nb", "a\nb\nb\nc\n", "a b [c] d e"),
        ("4b-2", "c\nd\n", "a b c [d] e"),
        ("2b-", "a\nb\n", "a [b] c d e"),
        ("1b2n\nb", "1\ta\n2\tb\n2\tb\n3\tc\n", "a b [c] d e"),
        ("1b2n\nbp\nb", "1\ta\n2\tb\nb\nc\nc\nd\n", "a b c [d] e"),
        ("1,3b2", "c\nd\n", "a b c [d] e"),
        ("b0", "?\n", "a b c d [e]"),
        ("bx", "?\n", "a b c d [e]"),
        (
            "e l\n1,$l",
            "a\\tb\\\\\\b\\x0001\né\\x00ff\nend \\n\n",
            "a\tb\\\u{8}\u{1} é\u{fffd} [end ]",
        ),
        ("e l\n1n", "1\ta\tb\\\u{8}\u{1}\n", "[a\tb\\\u{8}\u{1}] é\u{fffd} end "),
    ]);
}

#[test]
fn input_mode() {
    check(&[
        ("a\nx\ny\n.", "", "a b c d e x [y]"),
        ("2a\nx\ny\n.", "", "a b x [y] c d e"),
        ("0a\nx\n.", "", "[x] a b c d e"),
        ("2a\n.", "", "a [b] c d e"),
        ("0a\n.", "", "[] a b c d e"),
        ("2a\nx\n.\np", "x\n", "a b [x] c d e"),
        ("2a\n..\n. \n\\\n.", "", "a b .. .  [\\] c d e"),
        ("2a\n\n.", "", "a b [] c d e"),
        ("2a\nx", "", "a b [x] c d e"),
        ("i\nx\ny\n.", "", "a b c d x [y] e"),
        ("1i\nx\n.", "", "[x] a b c d e"),
        ("0i\nx\n.", "", "[x] a b c d e"),
        ("3i\n.", "", "a [b] c d e"),
        ("1i\n.", "", "[] a b c d e"),
        ("c\nx\n.", "", "a b c d [x]"),
        ("2,3c\nx\ny\nz\n.", "", "a x y [z] d e"),
        ("2,3c\n.", "", "[a] d e"),
        ("1,2c\n.", "", "[] c d e"),
        (",c\n.", "", "[]"),
        ("0c", "?\n", "a b c d [e]"),
        ("2ap\nx\n.", "x\n", "a b [x] c d e"),
        ("2an\nx\ny\n.", "4\ty\n", "a b x [y] c d e"),
        ("2a x\np", "?\ne\n", "a b c d [e]"),
        ("6a", "?\n", "a b c d [e]"),
        (",d\na\nx\n.", "", "[x]"),
        (",d\ni\nx\n.", "", "[x]"),
        (",d\nc", "?\n", "[]"),
    ]);
}

#[test]
fn deleting_moving_and_joining() {
    check(&[
        ("d", "", "a b c [d]"),
        ("2d", "", "a [c] d e"),
        ("2,3d", "", "a [d] e"),
        ("4,5d", "", "a b [c]"),
        (",d", "", "[]"),
        ("2dp", "c\n", "a [c] d e"),
        (",dp", "?\n", "a b c d [e]"),
        ("0d", "?\n", "a b c d [e]"),
        ("2d3", "?\n", "a b c d [e]"),
        ("2m4", "", "a c d [b] e"),
        ("2,3m0", "", "b [c] a d e"),
        ("1,2m$", "", "c d e a [b]"),
        ("4m1", "", "a [d] b c e"),
        ("2m2", "", "a [b] c d e"),
        ("2,3m1", "", "a b [c] d e"),
        ("2,3m3", "", "a b [c] d e"),
        ("2,3m2", "?\n", "a b c d [e]"),
        ("2m", "?\n", "a b c d [e]"),
        ("2m9", "?\n", "a b c d [e]"),
        ("0m2", "?\n", "a b c d [e]"),
        ("m/b/", "", "a b [e] c d"),
        ("2m4n", "4\tb\n", "a c d [b] e"),
        ("2m1,3", "?\n", "a b c d [e]"),
        ("2t4", "", "a b c d [b] e"),
        ("1,2t0", "", "a [b] a b c d e"),
        ("1,3t2", "", "a b a b [c] c d e"),
        ("t.", "", "a b c d e [e]"),
        ("t.p", "e\n", "a b c d e [e]"),
        ("t", "?\n", "a b c d [e]"),
        ("0t2", "?\n", "a b c d [e]"),
        ("2j", "", "a [b] c d e"),
        ("2\nj", "b\n", "a [bc] d e"),
        ("j", "?\n", "a b c d [e]"),
        ("1,3j", "", "[abc] d e"),
        (",jp", "abcde\n", "[abcde]"),
        ("0,1j", "?\n", "a b c d [e]"),
    ]);
}

#[test]
fn marks() {
    check(&[
        ("2ka\n2m4\n'a", "b\n", "a c d [b] e"),
        ("2ka\n2d\n'a", "?\n", "a [c] d e"),
        ("2ka\n2d\n3a\nx\n.\n'a", "?\n", "a c d [x] e"),
        ("2ka\n2,3c\nx\n.\n'a", "?\n", "a [x] d e"),
        ("2ka\n1d\n'a", "b\n", "[b] c d e"),
        ("2ka\n2s/b/z/\n'a", "z\n", "a [z] c d e"),
        ("2ka\n2t$\n'a=", "2\n", "a b c d e [b]"),
        ("2ka\n3ka\n'a", "c\n", "a b [c] d e"),
        ("2ka\n3kb\n'a,'bp", "b\nc\n", "a b [c] d e"),
        ("2kz\n'z", "b\n", "a [b] c d e"),
        ("2ka\n2,3j\n'a", "bc\n", "a [bc] d e"),
        ("3ka\n2,3j\n'a", "?\n", "a [bc] d e"),
        ("2ka\ne f\n'a", "?\n", "a b c d [e]"),
        ("2kap", "e\n", "a b c d [e]"),
        ("k", "?\n", "a b c d [e]"),
        ("kA", "?\n", "a b c d [e]"),
        ("0ka", "?\n", "a b c d [e]"),
    ]);
}

#[test]
fn substitution() {
    check(&[
        ("2s/b/x/", "", "a [x] c d e"),
        ("2s/b/x", "x\n", "a [x] c d e"),
        ("2s/b/", "\n", "a [] c d e"),
        ("2s/b", "?\n", "a b c d [e]"),
        ("2s", "?\n", "a b c d [e]"),
        ("2s/b/x/p", "x\n", "a [x] c d e"),
        ("2s/b/x/n", "2\tx\n", "a [x] c d e"),
        ("2s/b/x/q", "?\n", "a b c d [e]"),
        (",s/[bd]/x/", "", "a x c [x] e"),
        (",s/z/x/", "?\n", "a b c d [e]"),
        ("s/z/x/", "?\n", "a b c d [e]"),
        ("0s/a/x/", "?\n", "a b c d [e]"),
        ("1,3jp\ns/./x/", "abc\n", "[xbc] d e"),
        ("1,3j\ns/./x/g", "", "[xxx] d e"),
        ("1,3j\ns2/./x/", "", "[axc] d e"),
        ("1,3j\ns 2/./x/g", "", "[axx] d e"),
        ("1,3j\ns4/./x/", "?\n", "[abc] d e"),
        ("1,3j\ns0/./x/", "?\n", "[abc] d e"),
        ("1,3j\ns/./x/gp", "xxx\n", "[xxx] d e"),
        ("1,3j\ns/./x/pg", "?\n", "[abc] d e"),
        ("1,3j\ns/b/<&&>/", "", "[a<bb>c] d e"),
        ("1,3j\ns/b/\\&/", "", "[a&c] d e"),
        ("1,3j\ns/(.)(.)/\\2\\1/", "", "[bac] d e"),
        ("1,3j\ns/b/\\//", "", "[a/c] d e"),
        ("1,3j\ns/b/\\\\/", "", "[a\\c] d e"),
        ("1,3j\ns,b,\\,,", "", "[a,c] d e"),
        ("1,3j\nsxbxyx", "", "[ayc] d e"),
        ("1,3j\ns/x*/-/g", "", "[-a-b-c-] d e"),
        ("1,3j\ns/b/x\\\ny/", "", "ax [yc] d e"),
        ("1,3j\ns/b/x\\\ny/p", "yc\n", "ax [yc] d e"),
        ("1,3j\ns/./\\\n/g", "", "   [] d e"),
        (",s/$/\\\n-/", "", "a - b - c - d - e [-]"),
        ("1,3j\ns/b/x\\\ny", "yc\n", "ax [yc] d e"),
        ("/b/s//x/", "", "a [x] c d e"),
        ("s//x/", "?\n", "a b c d [e]"),
        ("2s/b/x/\n3s/c/&&/\n1,2s//y/", "?\n", "a x [cc] d e"),
        ("2s/(/x/", "?\n", "a b c d [e]"),
    ]);
}

#[test]
fn undoing() {
    check(&[
        ("2s/b/x/\nu", "", "a [b] c d e"),
        ("2s/b/x/\nup", "b\n", "a [b] c d e"),
        ("2s/b/x/\nu\nu", "?\n", "a [b] c d e"),
        ("2s/b/x/\n3\nu", "c\n?\n", "a x [c] d e"),
        ("2s/b/x/\n3\n2u", "c\n", "a [b] c d e"),
        ("2s/b/x/\n2,4u", "", "a [b] c d e"),
        ("2s/b/x/\n2m0\n1u", "", "[b] a c d e"),
        (",s/[bd]/x/\nu", "", "a x c [d] e"),
        (",s/[bd]/x/\n2u", "?\n", "a x c [x] e"),
        ("2s/b/x/\ns/x/y/\nu", "", "a [x] c d e"),
        ("2s/b/x/\ns/z/y/\nu", "?\n", "a [b] c d e"),
        ("2s/b/x/\n2d\nu", "?\n", "a [c] d e"),
        ("2s/b/x\\\ny/\nu", "?\n", "a x [y] c d e"),
        ("2s/b/x/\n2,3j\nu", "?\n", "a [xc] d e"),
        ("2s/b/x/\nE f\n2u", "?\n", "a b c d [e]"),
        ("u", "?\n", "a b c d [e]"),
    ]);
}

#[test]
fn global() {
    check(&[
        ("g/[bd]/p", "b\nd\n", "a b c [d] e"),
        ("g/[bd]/", "b\nd\n", "a b c [d] e"),
        ("g/[bd]", "b\nd\n", "a b c [d] e"),
        ("g/[bd]/n", "2\tb\n4\td\n", "a b c [d] e"),
        ("v/[bd]/p", "a\nc\ne\n", "a b c d [e]"),
        ("2,3g/[bd]/p", "b\n", "a [b] c d e"),
        ("2,3v/[bd]/p", "c\n", "a b [c] d e"),
        ("g/z/p", "", "a b c d [e]"),
        ("g/[bd]/d", "", "a c [e]"),
        ("v/[bd]/d", "", "b [d]"),
        ("g/./d", "", "[]"),
        ("g/[bc]/.,+1d", "", "a [d] e"),
        ("g/./m0", "", "[e] d c b a"),
        ("g/[ab]/m$", "", "c d e a [b]"),
        ("g/./t.", "", "a a b b c c d d e [e]"),
        ("g/[ad]/j", "", "ab c [de]"),
        ("g/[bd]/s//x/", "", "a x c [x] e"),
        ("g/./s/[bd]/x/", "", "a x c x [e]"),
        ("g/[bd]/-1p", "a\nc\n", "a b [c] d e"),
        ("g/[bd]/s/$/!/\\\np", "b!\nd!\n", "a b! c [d!] e"),
        ("g/[bd]/a\\\nx\\\ny\\\n.", "", "a b x y c d x [y] e"),
        ("g/[bd]/a\\\nx", "", "a b x c d [x] e"),
        ("g/[bd]/a\\\nx\\\n.\\\np", "x\nx\n", "a b x c d [x] e"),
        ("g/[bd]/i\\\nx", "", "a x b c [x] d e"),
        ("g/[bd]/c\\\nx", "", "a x c [x] e"),
        ("g/[bd]/s/$/1\\\\\\\n2/", "", "a b1 2 c d1 [2] e"),
        ("g/b/a\\\nx\\\\", "", "a b [x\\\\] c d e"),
        ("g/[bd]/g/x/p", "?\n", "a [b] c d e"),
        ("g/[bd]/v/x/p", "?\n", "a [b] c d e"),
        ("g/[bd]/z", "?\n", "a [b] c d e"),
        ("g/[bd]/p\\\n9p", "b\n?\n", "a [b] c d e"),
        ("g/(/p", "?\n", "a b c d [e]"),
        ("g//p", "?\n", "a b c d [e]"),
        ("g", "?\n", "a b c d [e]"),
        ("0,2g/a/p", "?\n", "a b c d [e]"),
        ("g,b,p", "b\n", "a [b] c d e"),
        ("g/[bd]/ka\n'a", "d\n", "a b c [d] e"),
        ("g/[bd]/e f", "", "a b c d [e]"),
        ("g/a/p\np", "a\na\n", "[a] b c d e"),
        ("g/z/g/x/p\np", "e\n", "a b c d [e]"),
        ("g/[bd]/z\ng/[bd]/p", "?\nb\nd\n", "a b c [d] e"),
        ("g/./\\\n", "b\nc\nc\nd\nd\ne\ne\n?\n", "a b c d [e]"),
    ]);
}

#[test]
fn changed_buffer() {
    check(&[
        ("d\nq\np", "?\nd\n", "a b c [d]"),
        ("d\nq\nq\np", "?\n", "a b c [d]"),
        ("d\nq\np\nq", "?\nd\n?\n", "a b c [d]"),
        ("d\nQ\np", "", "a b c [d]"),
        ("d\ne f", "?\n", "a b c [d]"),
        ("d\ne f\ne f", "?\n", "a b c d [e]"),
        ("d\nq\ne f", "?\n?\n", "a b c [d]"),
        ("d\ne f\nq", "?\n?\n", "a b c [d]"),
        ("d\nq\nz\nq", "?\n?\n?\n", "a b c [d]"),
        ("d\nE f", "", "a b c d [e]"),
        ("d\nw o\nq\np", "", "a b c [d]"),
        ("d\n1w o\nq", "?\n", "a b c [d]"),
        ("d\nW o\nq", "?\n", "a b c [d]"),
        ("d\nw bad\nq", "?bad\n?\n", "a b c [d]"),
        ("q\np", "", "a b c d [e]"),
        ("p\n=\n2ka\nf\nq\np", "e\n5\nf\n", "a b c d [e]"),
        ("a\n.\nq\np", "", "a b c d [e]"),
        ("a\nx\n.\nq", "?\n", "a b c d e [x]"),
        ("2s/b/x/\nq", "?\n", "a [x] c d e"),
        ("r g\nq", "?\n", "a b c d e x [y]"),
        ("r empty\nq\np", "", "a b c d [e]"),
        ("2m0\nq", "?\n", "[b] a c d e"),
        ("2t.\nq", "?\n", "a b c d e [b]"),
        ("1,2j\nq", "?\n", "[ab] c d e"),
        ("2d\nE f\nq\np", "", "a b c d [e]"),
        ("q x", "?\n", "a b c d [e]"),
        ("qp", "?\n", "a b c d [e]"),
    ]);
}

/// Check rows of what is typed in a new editor, all of the output, the buffer at the
/// end, and the files that are then different.
#[test]
fn files() {
    type Row<'a> = (&'a str, &'a str, &'a str, &'a [(&'a str, &'a str)]);
    let rows: &[Row] = &[
        ("e f", "10\n", "a b c d [e]", &[]),
        ("e none", "?none\n", "[]", &[]),
        ("e", "?\n", "[]", &[]),
        ("ef", "?\n", "[]", &[]),
        ("e empty\n$=", "0\n0\n", "[]", &[]),
        ("e part\nq", "3\n", "x [y]", &[]),
        ("e part\nw", "3\n4\n", "x [y]", &[("part", "x\ny\n")]),
        ("e f\n1r part", "10\n3\n", "a x [y] b c d e", &[]),
        ("e nul", "4\n", "ab []", &[]),
        ("e f\ne g", "10\n4\n", "x [y]", &[]),
        ("e f\ne none\np\nf", "10\n?none\ne\nnone\n", "a b c d [e]", &[]),
        ("e f\ne", "10\n10\n", "a b c d [e]", &[]),
        ("e f\nf", "10\nf\n", "a b c d [e]", &[]),
        ("e f\nf o\nw", "10\no\n10\n", "a b c d [e]", &[("o", "a\nb\nc\nd\ne\n")]),
        ("f", "\n", "[]", &[]),
        ("f o\nf", "o\no\n", "[]", &[]),
        ("fo", "?\n", "[]", &[]),
        ("r g", "4\n", "x [y]", &[]),
        ("r g\nf", "4\ng\n", "x [y]", &[]),
        ("e f\nr g\nf", "10\n4\nf\n", "a b c d e x [y]", &[]),
        ("e f\n0r g", "10\n4\n", "x [y] a b c d e", &[]),
        ("e f\n2r g", "10\n4\n", "a b x [y] c d e", &[]),
        ("e f\n2\nr g", "10\nb\n4\n", "a b c d e x [y]", &[]),
        ("e f\n2r empty", "10\n0\n", "a b c d [e]", &[]),
        ("e f\nr none", "10\n?none\n", "a b c d [e]", &[]),
        ("r", "?\n", "[]", &[]),
        ("e g\nr", "4\n4\n", "x y x [y]", &[]),
        ("e f\n1,2r g", "10\n4\n", "a b x [y] c d e", &[]),
        ("w o", "0\n", "[]", &[("o", "")]),
        ("w", "?\n", "[]", &[]),
        ("a\nx\n.\nw o\nf", "2\no\n", "[x]", &[("o", "x\n")]),
        ("e f\n2,3w o\nf", "10\n4\nf\n", "a b c d [e]", &[("o", "b\nc\n")]),
        ("e f\n2w  o p", "10\n2\n", "a b c d [e]", &[("o p", "b\n")]),
        ("e f\n1d\nw", "10\n8\n", "[b] c d e", &[("f", "b\nc\nd\ne\n")]),
        ("e f\nw g", "10\n10\n", "a b c d [e]", &[("g", "a\nb\nc\nd\ne\n")]),
        ("e f\n1W g", "10\n2\n", "a b c d [e]", &[("g", "x\ny\na\n")]),
        ("e f\n1W o\n2W o", "10\n2\n2\n", "a b c d [e]", &[("o", "a\nb\n")]),
        ("e f\nw bad", "10\n?bad\n", "a b c d [e]", &[]),
        ("e f\nW bad", "10\n?bad\n", "a b c d [e]", &[]),
        ("e f\n0w o", "10\n?\n", "a b c d [e]", &[]),
        ("e f\nwo", "10\n?\n", "a b c d [e]", &[]),
        ("e f\ng/[bd]/.W o", "10\n2\n2\n", "a b c [d] e", &[("o", "b\nd\n")]),
        ("a\né\n.\nw o", "3\n", "[é]", &[("o", "é\n")]),
        ("!echo x", "x\n!\n", "[]", &[]),
        ("!sleep", "?\n", "[]", &[]),
        ("!", "?\n", "[]", &[]),
        ("e f\n2\n!echo x\\\np", "10\nb\nx\\\n!\nb\n", "a [b] c d e", &[]),
        ("p", "?\n", "[]", &[]),
        ("d", "?\n", "[]", &[]),
        ("", "?\n", "[]", &[]),
        ("g/x/p", "", "[]", &[]),
        ("/x/", "?\n", "[]", &[]),
        ("b", "?\n", "[]", &[]),
        (",p", "?\n", "[]", &[]),
        ("m0", "?\n", "[]", &[]),
        ("k a", "?\n", "[]", &[]),
        ("j", "?\n", "[]", &[]),
    ];
    for (typed, output, buffer, changed) in rows {
        let (mut editor, mut memory) = (Editor::new(false), Memory::new());
        let mut expected = Memory::new();
        for (name, data) in *changed {
            expected.set(name, data.as_bytes());
        }
        type_lines(&mut editor, typed.as_bytes(), &mut memory);
        editor.check();
        assert_eq!(
            (memory.output.as_str(), state(&editor).as_str()),
            (*output, *buffer),
            "{typed:?}"
        );
        memory.files.sort();
        expected.files.sort();
        assert_eq!(memory.files, expected.files, "{typed:?}");
    }
}

#[test]
fn quiet_editor() {
    let (mut editor, mut memory) = (Editor::new(true), Memory::new());
    editor.edit("none", &mut memory);
    type_lines(&mut editor, b"e f\nr g\nw o\nW o\n!echo x\nf", &mut memory);
    assert_eq!(memory.output, "?none\nx\nf\n");
}

#[test]
fn folded_lines() {
    let long = "x".repeat(70);
    for (line, listed) in [
        (long.clone(), format!("{long}\n")),
        (format!("{long}y"), format!("{long}y\n")),
        (format!("{long}yz"), format!("{long}y\\\n\tz\n")),
        (format!("{long}\t"), format!("{long}\\\n\t\\t\n")),
        (
            format!("{long}{long}"),
            format!("{long}x\\\n\t{}\\\n\t{}\n", "x".repeat(63), "x".repeat(6)),
        ),
        (format!("{long}y "), format!("{long}y\\\n\t \\n\n")),
    ] {
        let (mut editor, mut memory) = (Editor::new(true), Memory::new());
        type_lines(&mut editor, format!("a\n{line}\n.\nl").as_bytes(), &mut memory);
        assert_eq!(memory.output, listed);
    }
}

#[test]
fn page_is_twenty_lines() {
    let (mut editor, mut memory) = (Editor::new(true), Memory::new());
    let lines: String = (1..=50).map(|n| format!("{n}\n")).collect();
    memory.set("n", lines.as_bytes());
    type_lines(&mut editor, b"e n\n1b\nb\n.=\n45b-\n.=", &mut memory);
    let lines = |from, to| (from..=to).map(|n| format!("{n}\n")).collect::<String>();
    let expected = lines(1, 20) + &lines(20, 39) + "39\n" + &lines(26, 45) + "45\n";
    assert_eq!(memory.output, expected);
}

#[test]
fn interrupts() {
    for (typed, after, output, buffer) in [
        (",p", 2, "a\nb\n?\n", "a [b] c d e"),
        ("g/./p\\\np", 3, "a\na\n?\n", "[a] b c d e"),
        ("g/./s/$/x/", 2, "?\n", "ax [bx] c d e"),
        ("1b", 0, "?\n", "a b c d [e]"),
    ] {
        let (mut editor, mut memory) = (Editor::new(true), Memory::new());
        editor.edit("f", &mut memory);
        memory.interrupt_after = Some(after);
        editor.line(typed.lines().next().unwrap().as_bytes(), &mut memory);
        for line in typed.lines().skip(1) {
            editor.line(line.as_bytes(), &mut memory);
        }
        assert_eq!(
            (memory.output.as_str(), state(&editor).as_str()),
            (output, buffer),
            "{typed:?}"
        );
        memory.interrupt_after = None;
        memory.output.clear();
        editor.line(b"g/a/=", &mut memory);
        assert_eq!(memory.output, "5\n", "{typed:?}");
        editor.check();
    }
}

#[test]
fn interrupt_returns_to_command_level() {
    let (mut editor, mut memory) = (Editor::new(true), Memory::new());
    editor.edit("f", &mut memory);
    type_lines(&mut editor, b"a\nx", &mut memory);
    editor.interrupt(&mut memory);
    type_lines(&mut editor, b"p\ng/a/s/a/b/\\", &mut memory);
    editor.interrupt(&mut memory);
    type_lines(&mut editor, b".=", &mut memory);
    assert_eq!(memory.output, "?\nx\n?\n6\n");
    assert_eq!(state(&editor), "a b c d e [x]");
    assert!(editor.is_changed());
}

/// The lines that most sessions start from.
const A: &str = "a|b|c|d|e";
/// The lines that sessions of `s` start from.
const S: &str = "aaa|bab|ccc";

/// The lines before, what is typed, the output, the lines after, and dot.  A `|` is a
/// newline.
const LINES: &[(&str, &str, &str, &str, usize)] = &[
    (A, "2", "b", A, 2),
    (A, "2,4p", "b|c|d", A, 4),
    (A, "$", "e", A, 5),
    (A, "2|.", "b|b", A, 2),
    (A, "2|+", "b|c", A, 3),
    (A, "2|-", "b|a", A, 1),
    (A, "5|---", "e|b", A, 2),
    (A, "1|+++", "a|d", A, 4),
    (A, "5|^^", "e|c", A, 3),
    (A, "1|+2", "a|c", A, 3),
    (A, "5|-3", "e|b", A, 2),
    (A, "1+2p", "c", A, 3),
    (A, "1|.2p", "a|c", A, 3),
    (A, "$-1p", "d", A, 4),
    (A, "$--p", "c", A, 3),
    (A, "2+-+p", "c", A, 3),
    (A, "1|/c/", "a|c", A, 3),
    (A, "4|/a/", "d|a", A, 1),
    (A, "2|?a?", "b|a", A, 1),
    (A, "2|?d?", "b|d", A, 4),
    (A, "3|/c/", "c|c", A, 3),
    (A, "/zz/", "?", A, 5),
    (A, "/a/+1p", "b", A, 2),
    (A, "/a/+p", "b", A, 2),
    (A, "/b/;//p", "b", A, 2),
    ("x|a|x|b|x", "1|/x/|//", "x|x|x", "x|a|x|b|x", 5),
    ("x|a|x|b|x", "2/x/p", "x", "x|a|x|b|x", 3),
    ("x|a|x|b|x", "4?x?p", "x", "x|a|x|b|x", 3),
    ("x|a|x|b|x", "/a//x/p", "x", "x|a|x|b|x", 3),
    ("x|a|x|b|x", "1|/x/+", "x|b", "x|a|x|b|x", 4),
    (A, ",p", A, A, 5),
    (A, ",3p", "a|b|c", A, 3),
    (A, "3,p", "c|d|e", A, 5),
    (A, "2|;p", "b|a|b|c|d|e", A, 5),
    (A, "1,2,4p", "b|c|d", A, 4),
    (A, "1,2,3,4p", "c|d", A, 4),
    (A, "4,2p", "?", A, 5),
    (A, "0p", "?", A, 5),
    (A, "0", "?", A, 5),
    (A, "6p", "?", A, 5),
    (A, "1,6p", "?", A, 5),
    (A, "1-1p", "?", A, 5),
    (A, "1-2p", "?", A, 5),
    (A, "2;+1p", "b|c", A, 3),
    (A, "1|2,+1p", "a|b", A, 2),
    (A, "4,+p", "?", A, 5),
    (A, "0,2p", "?", A, 5),
    (A, "'ap", "?", A, 5),
    (A, "2ka|.=|'a", "5|b", A, 2),
    (A, "2ka|4kb|'a,'bp", "b|c|d", A, 4),
    (A, "2,3ka|'a", "c", A, 3),
    (A, "1,2q", "?", A, 5),
    (A, "2f", "?", A, 5),
    (A, "2e x", "?", A, 5),
    (A, "2!x", "?", A, 5),
    (A, "2Q", "?", A, 5),
    (A, "1|", "a|b", A, 2),
    (A, "5|", "e|?", A, 5),
    (A, "1,3", "c", A, 3),
    (A, " 2 , 3 p", "b|c", A, 3),
    (A, "2|/e/-1,/e/p", "b|d|e", A, 5),
    (A, "$-2,$-1p", "c|d", A, 4),
    (A, "3|-,+p", "c|b|c|d", A, 4),
    (A, "2a|x|y|.", "", "a|b|x|y|c|d|e", 4),
    (A, "0a|x|.", "", "x|a|b|c|d|e", 1),
    (A, "a|x|.", "", "a|b|c|d|e|x", 6),
    (A, "2a|.", "", A, 2),
    (A, "0a|.", "", A, 0),
    (A, "2i|x|.", "", "a|x|b|c|d|e", 2),
    (A, "2i|.", "", A, 1),
    (A, "1i|.", "", A, 0),
    (A, "0i|x|.", "", "x|a|b|c|d|e", 1),
    (A, "2,3c|x|.", "", "a|x|d|e", 2),
    (A, "2,3c|.", "", "a|d|e", 1),
    (A, "1,2c|.", "", "c|d|e", 0),
    (A, "4,5c|x|.", "", "a|b|c|x", 4),
    (A, "c|x|.", "", "a|b|c|d|x", 5),
    (A, ",c|.", "", "", 0),
    (A, "0c|x|.", "?|?|e", A, 5),
    (A, "1a|..| .|.", "", "a|..| .|b|c|d|e", 3),
    (A, "ax", "?", A, 5),
    (A, "5ap|x|.", "x", "a|b|c|d|e|x", 6),
    ("", "a|x|.", "", "x", 1),
    ("", "i|x|.", "", "x", 1),
    (A, "2,3a|x|.", "", "a|b|c|x|d|e", 4),
    (A, "1a|x\\|y|.", "", "a|x\\|y|b|c|d|e", 3),
    (A, "9a|x|.", "?|?|e", A, 5),
    (A, "2d", "", "a|c|d|e", 2),
    (A, "5d", "", "a|b|c|d", 4),
    (A, "2,4d", "", "a|e", 2),
    (A, ",d", "", "", 0),
    (A, "d", "", "a|b|c|d", 4),
    (A, "0d", "?", A, 5),
    (A, "2dp", "c", "a|c|d|e", 2),
    (A, "5dp", "d", "a|b|c|d", 4),
    (A, "4,5d", "", "a|b|c", 3),
    ("", "d", "?", "", 0),
    ("", "p", "?", "", 0),
    ("", "", "?", "", 0),
    ("", "=", "0", "", 0),
    ("", ",p", "?", "", 0),
    (A, "2j", "", A, 2),
    (A, "2|j", "b", "a|bc|d|e", 2),
    (A, "2,4j", "", "a|bcd|e", 2),
    (A, "5j", "", A, 5),
    (A, "j", "?", A, 5),
    (A, "2,2j", "", A, 2),
    (A, "1jp", "a", A, 1),
    (A, "1,2jp", "ab", "ab|c|d|e", 1),
    (A, ",jp", "abcde", "abcde", 1),
    (A, "1m3", "", "b|c|a|d|e", 3),
    (A, "4,5m0", "", "d|e|a|b|c", 2),
    (A, "2,4m3", "?", A, 5),
    (A, "2,4m2", "?", A, 5),
    (A, "2,4m4", "", A, 4),
    (A, "2,4m1", "", A, 4),
    (A, "2m$", "", "a|c|d|e|b", 5),
    (A, "1|2m.", "a", A, 2),
    (A, "2m", "?", A, 5),
    (A, "1m9", "?", A, 5),
    (A, "1m3p", "a", "b|c|a|d|e", 3),
    (A, "1,2m/d/", "", "c|d|a|b|e", 4),
    (A, "0m2", "?", A, 5),
    (A, "1t.", "", "a|b|c|d|e|a", 6),
    (A, "2,3t0", "", "b|c|a|b|c|d|e", 2),
    (A, "1,3t2", "", "a|b|a|b|c|c|d|e", 5),
    (A, "1t1", "", "a|a|b|c|d|e", 2),
    (A, "1t0p", "a", "a|a|b|c|d|e", 1),
    (A, "2t", "?", A, 5),
    (A, "2ka|2m$|'a", "b", "a|c|d|e|b", 5),
    (A, "2ka|2d|'a", "?", "a|c|d|e", 2),
    (A, "2ka|2t$|'a=", "2", "a|b|c|d|e|b", 6),
    (A, "2ka|2s/b/x/|'a=", "2", "a|x|c|d|e", 2),
    (A, "4ka|1d|'a=", "3", "b|c|d|e", 1),
    (A, "2ka|1,3m$|'a=", "4", "d|e|a|b|c", 5),
    (A, "0ka", "?", A, 5),
    (A, "k", "?", A, 5),
    (A, "2ka|3ka|'a", "c", A, 3),
    (A, "2ka|2c|x|.|'a", "?", "a|x|c|d|e", 2),
    (S, "1s/a/x/", "", "xaa|bab|ccc", 1),
    (S, "1s/a/x/p", "xaa", "xaa|bab|ccc", 1),
    (S, "1s2/a/x/p", "axa", "axa|bab|ccc", 1),
    (S, "1s/a/x/gp", "xxx", "xxx|bab|ccc", 1),
    (S, "1s2/a/x/gp", "axx", "axx|bab|ccc", 1),
    (S, "1s/a/x", "xaa", "xaa|bab|ccc", 1),
    (S, ",s/a/x/", "", "xaa|bxb|ccc", 2),
    (S, "3s/a/x/", "?", S, 3),
    (S, "1|3s/a/x/", "aaa|?", S, 1),
    (S, ",s/z/x/", "?", S, 3),
    (S, "1s/a/[&]/gp", "[a][a][a]", "[a][a][a]|bab|ccc", 1),
    (S, "1s/a/\\&/p", "&aa", "&aa|bab|ccc", 1),
    (S, "2s/(b)(a)/\\2\\1/p", "abb", "aaa|abb|ccc", 2),
    (S, "1s/a/\\//p", "/aa", "/aa|bab|ccc", 1),
    (S, "1s,a,\\,,p", ",aa", ",aa|bab|ccc", 1),
    ("a/b", "s/\\//x/p", "axb", "axb", 1),
    (S, "1s/a/\\\\/p", "\\aa", "\\aa|bab|ccc", 1),
    (S, "2s/a/x\\|y/", "", "aaa|bx|yb|ccc", 3),
    (S, "2s/a/\\|\\|/", "", "aaa|b||b|ccc", 4),
    (S, "2s/a/x\\|y/p", "yb", "aaa|bx|yb|ccc", 3),
    (S, "1s/a/\\|/g", "", "||||bab|ccc", 4),
    (S, ",s/a/x\\|y/", "", "x|yaa|bx|yb|ccc", 4),
    (S, "1s/a/x/|2s//y/p", "byb", "xaa|byb|ccc", 2),
    (S, "//p", "?", S, 3),
    (S, "s//x/", "?", S, 3),
    (S, "/c/|s//x/gp", "ccc|xxx", "aaa|bab|xxx", 3),
    (S, ",s/a/x/g|=", "3", "xxx|bxb|ccc", 2),
    (S, "1s/a//g", "", "|bab|ccc", 1),
    (S, "1s/a//gp", "~", "|bab|ccc", 1),
    (S, "3s/z*/-/gp", "-c-c-c-", "aaa|bab|-c-c-c-", 3),
    (S, "3s4/c/x/", "?", S, 3),
    (S, "1s/a/x/n", "1\txaa", "xaa|bab|ccc", 1),
    (S, "1sxaxbx", "", "baa|bab|ccc", 1),
    (S, "1s/^/>/p", ">aaa", ">aaa|bab|ccc", 1),
    (S, "1s/$/</p", "aaa<", "aaa<|bab|ccc", 1),
    (S, "1s/^a/x/gp", "xaa", "xaa|bab|ccc", 1),
    (S, "0s/a/x/", "?", S, 3),
    (S, "1s/(a/x/", "?", S, 3),
    (S, "1s/a/x/z", "?", S, 3),
    (S, "2s/b(a)b/<\\1&>/p", "<abab>", "aaa|<abab>|ccc", 2),
    (S, "1s/a/x/|u", "", S, 1),
    (S, ",s/a/x/|u", "", "xaa|bab|ccc", 2),
    (S, ",s/a/x/|1u", "?", "xaa|bxb|ccc", 2),
    (S, "u", "?", S, 3),
    (S, "1s/a/x/|2d|1u", "", "aaa|ccc", 1),
    (S, "1s/a/x/|1d|u", "?", "bab|ccc", 1),
    (S, "1s/a/x/|1m$|3u", "", "bab|ccc|aaa", 3),
    (S, "1s/a/x/|up", "aaa", S, 1),
    (S, "1s/a/x/g|1s/x/y/|1up", "xxx", "xxx|bab|ccc", 1),
    (A, "g/[bd]/p", "b|d", A, 4),
    (A, "g/[bd]/", "b|d", A, 4),
    (A, "g/[bd]", "b|d", A, 4),
    (A, "v/[bd]/p", "a|c|e", A, 5),
    (A, "v/[bd]/", "a|c|e", A, 5),
    (A, "g/[bd]/d", "", "a|c|e", 3),
    (A, "g/[ab]/.,+1d", "", "c|d|e", 1),
    (A, "g/./m0", "", "e|d|c|b|a", 1),
    (A, "g/./t.", "", "a|a|b|b|c|c|d|d|e|e", 10),
    (A, "g/b/a\\|x\\|y", "", "a|b|x|y|c|d|e", 4),
    (A, "g/b/a\\|x\\|.", "", "a|b|x|c|d|e", 3),
    (A, "g/[bd]/a\\|x\\|.\\|.=", "3|6", "a|b|x|c|d|x|e", 6),
    (A, "g/[bd]/s/$/!/\\|p", "b!|d!", "a|b!|c|d!|e", 4),
    (A, "g/b/g/c/p", "?", A, 2),
    (A, "g/b/v/c/p", "?", A, 2),
    (A, "2,3g/./p", "b|c", A, 3),
    (A, "g/z/p", "", A, 5),
    (A, "g/[ae]/s/e/x/p", "x", "a|b|c|d|x", 5),
    (A, "g/[bd]/9p", "?", A, 2),
    (A, "g/[ac]/1d", "", "c|d|e", 1),
    (A, "g/b/c\\|X\\|Y", "", "a|X|Y|c|d|e", 3),
    (A, "g/[abc]/j", "", "ab|cd|e", 2),
    (A, "g/c/i\\|x", "", "a|b|x|c|d|e", 3),
    (A, "g/[bd]/=", "5|5", A, 4),
    (A, "g/[bd]/.=", "2|4", A, 4),
    (A, "g/b/kx|'x", "b", A, 2),
    (A, "g/[bd]/-p", "a|c", A, 3),
    (A, "g/b/+", "c", A, 3),
    (A, "g/a/s//x/p", "x", "x|b|c|d|e", 1),
    (A, "g/c/1,.d", "", "d|e", 1),
    (A, "g/./.,$d", "", "", 0),
    (A, "v/a/d", "", "a", 1),
    (A, "g/[ac]/m$", "", "b|d|e|a|c", 5),
    (A, "g/./s/./&\\\\\\|x/|1", "a", "a|x|b|x|c|x|d|x|e|x", 1),
    (A, "g/[ab]/+m0", "", A, 1),
    (A, "g/a/$d", "", "a|b|c|d", 4),
    ("", "g/a/p", "", "", 0),
    (A, "g/(/p", "?", A, 5),
    (A, "g", "?", A, 5),
    (A, "2n", "2\tb", A, 2),
    (A, "2,3n", "2\tb|3\tc", A, 3),
    (A, "2ln", "2\tb", A, 2),
    (A, "3P", "c", A, 3),
    ("a\tb", "l", "a\\tb", "a\tb", 1),
    ("a\x08b", "l", "a\\bb", "a\x08b", 1),
    ("a\\b", "l", "a\\\\b", "a\\b", 1),
    ("a\x01b", "l", "a\\x0001b", "a\x01b", 1),
    ("a ", "l", "a \\n", "a ", 1),
    (A, "=", "5", A, 5),
    (A, "2=", "2", A, 5),
    (A, ".=", "5", A, 5),
    (A, "2,3=", "3", A, 5),
    (A, "/c/=", "3", A, 5),
    (A, "2pn", "2\tb", A, 2),
    (A, "2dn", "2\tc", "a|c|d|e", 2),
    (A, "1,2pp", "a|b", A, 2),
    (A, "z", "?", A, 5),
    (A, "2px", "?", A, 5),
    (A, "qx", "?", A, 5),
    (A, "1|9p", "a|?", A, 1),
    (A, "2p\\|3p", "?|c", A, 3),
    (A, "2a\\|3p", "?|c", A, 3),
    (A, "f x\\y|f", "x\\y|x\\y", A, 5),
    (A, "f x\\|3p", "x\\|c", A, 3),
    (A, "2ka\\|3p", "?|c", A, 3),
    (A, "2d\\|3p", "?|c", A, 3),
    (A, "\\|3p", "?|c", A, 3),
    (S, "1s/a\\|1p", "?|aaa", S, 1),
    (S, "1s/a/x/\\|1p", "?|aaa", S, 1),
    (S, "/a\\|1p", "?|aaa", S, 1),
    (S, "1s/a/x\\|y/\\|1p", "?|aaa", S, 1),
    (S, "s\\|1p", "?|aaa", S, 1),
    (S, "1s/a/x\\\\|1p", "x\\aa|x\\aa", "x\\aa|bab|ccc", 1),
    (S, "/b/s,b,\\|,p", "ab", "aaa||ab|ccc", 3),
    (S, "/s/|1s2/a/g\\|/p", "?|a", "ag|a|bab|ccc", 2),
    (A, "'as/a/x\\|3p/|3p", "?|c", A, 3),
    (A, "2kg|'gs/b/x\\|y/", "", "a|x|y|c|d|e", 3),
    (A, "g/b/p\\\\\\|p", "?", A, 2),
    (A, "g/b/s/b/x\\\\\\|y/\\|p", "y", "a|x|y|c|d|e", 3),
    (A, "2b", "b|c|d|e", A, 5),
    (A, "2b2", "b|c", A, 3),
    (A, "4b-2", "c|d", A, 4),
    (A, "2b+2n", "2\tb|3\tc", A, 3),
    (A, "1b2|3b", "a|b|c|d", A, 4),
    (A, "1b2n|3b", "1\ta|2\tb|3\tc|4\td", A, 4),
];
type Files = &'static [(&'static str, &'static str)];
const F0: Files = &[("f", "a|b|c|d|e")];
/// The files before, what is typed, the output, the files after, and whether the editor
/// goes on.
const FILES: &[(Files, &str, &str, Files, bool)] = &[
    (F0, "e f", "10", F0, true),
    (F0, "e f|w g", "10|10", &[("f", A), ("g", A)], true),
    (F0, "e f|2,3w g", "10|4", &[("f", A), ("g", "b|c")], true),
    (F0, "r f|,p", "10|a|b|c|d|e", F0, true),
    (
        &[("f", A), ("g", "x")],
        "e f|0r g|.=|w",
        "10|2|1|12",
        &[("f", "x|a|b|c|d|e"), ("g", "x")],
        true,
    ),
    (&[("f", A), ("g", "x")], "e f|2r g|.=", "10|2|3", &[("f", A), ("g", "x")], true),
    (
        &[("f", A), ("g", "x")],
        "e f|1|r g|.=|w",
        "10|a|2|6|12",
        &[("f", "a|b|c|d|e|x"), ("g", "x")],
        true,
    ),
    (F0, "w", "?", F0, true),
    (F0, "e", "?", F0, true),
    (F0, "r", "?", F0, true),
    (F0, "f", "~", F0, true),
    (F0, "e no", "?no", F0, true),
    (F0, "r no", "?no", F0, true),
    (F0, "f x|f", "x|x", F0, true),
    (F0, "e f|f", "10|f", F0, true),
    (&[("f", A), ("g", "x")], "e f|r g|f", "10|2|f", &[("f", A), ("g", "x")], true),
    (F0, "r f|f", "10|f", F0, true),
    (F0, "a|x|.|w h|f", "2|h", &[("f", A), ("h", "x")], true),
    (F0, "e f|w g|f", "10|10|f", &[("f", A), ("g", A)], true),
    (F0, "e f|w g|1d|w", "10|10|8", &[("f", "b|c|d|e"), ("g", A)], true),
    (F0, "e f|1d|e f", "10|?", F0, true),
    (F0, "e f|1d|e f|e f", "10|?|10", F0, true),
    (F0, "e f|1d|e f|p|e f", "10|?|b|?", F0, true),
    (F0, "e f|1d|E f", "10|10", F0, true),
    (F0, "e f|1d|w|q", "10|8", &[("f", "b|c|d|e")], false),
    (F0, "e f|q", "10", F0, false),
    (F0, "e f|1d|q", "10|?", F0, true),
    (F0, "e f|1d|q|q", "10|?", F0, false),
    (F0, "e f|1d|q|=|q", "10|?|4|?", F0, true),
    (F0, "e f|1d|q|=|q|q", "10|?|4|?", F0, false),
    (F0, "e f|1d|Q", "10", F0, false),
    (F0, "e f|1d|q|e f", "10|?|?", F0, true),
    (F0, "e f|1d|q|x|q", "10|?|?|?", F0, true),
    (F0, "e f|1d|q||q", "10|?|c|?", F0, true),
    (F0, "e f|1d|1w g|q", "10|2|?", &[("f", A), ("g", "b")], true),
    (F0, "e f|W g", "10|10", &[("f", A), ("g", A)], true),
    (&[("f", A), ("g", "x")], "e f|1,2W g", "10|4", &[("f", A), ("g", "x|a|b")], true),
    (&[("z", "a\0b")], "e z|w|p", "3|3|ab", &[("z", "ab")], true),
    (F0, "e f|!x", "10|?", F0, true),
    (F0, "e f|r nofile|f", "10|?nofile|f", F0, true),
    (F0, "e f|g/b/.w g", "10|2", &[("f", A), ("g", "b")], true),
    (F0, "e f|w bad|1", "10|?bad|a", F0, true),
    (F0, "e f|1d|w bad|q", "10|?bad|?", F0, true),
    (F0, "r f|q", "10|?", F0, true),
    (F0, "e f|e no|1", "10|?no|a", F0, true),
    (&[("z", "")], "e z|=|a|x|.|w", "0|0|2", &[("z", "x")], true),
    (F0, "e f|1s/a/z/|u|q", "10|?", F0, true),
    (F0, "e f|2ka|q", "10", F0, false),
    (F0, "e f|g/b/d|q", "10|?", F0, true),
    (F0, "e f|0w g", "10|?", F0, true),
    (F0, "e f|E no|1d|w", "10|?no|8", &[("f", A), ("no", "b|c|d|e")], true),
    (F0, "e f|1d|q|2p\\|q", "10|?|?|?", F0, true),
    (F0, "e f|1d|q|s\\|q", "10|?|?|?", F0, true),
];

/// The lines that `text` stands for: none when it is empty, one empty one when it is `~`.
fn with_newlines(text: &str) -> String {
    match text {
        "" => String::new(),
        "~" => "\n".into(),
        _ => text.replace('|', "\n") + "\n",
    }
}

/// Sessions written from the manual by another hand than the tables above.
#[test]
fn sessions_on_lines() {
    let mut wrong = String::new();
    for &(before, typed, output, after, dot) in LINES {
        let (mut editor, mut memory) = (Editor::new(true), Memory::new());
        memory.set("start", with_newlines(before).as_bytes());
        editor.edit("start", &mut memory);
        type_lines(&mut editor, typed.replace('|', "\n").as_bytes(), &mut memory);
        editor.check();
        let printed = core::mem::take(&mut memory.output);
        editor.line(b"w end", &mut memory);
        let left = String::from_utf8_lossy(memory.get("end").unwrap()).into_owned();
        let got = (printed, left, editor.dot);
        let expected = (with_newlines(output), with_newlines(after), dot);
        if got != expected {
            wrong += &format!("{typed:?} on {before:?}: {got:?}, not {expected:?}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

/// As [`sessions_on_lines`], in a new editor that prints counts.
#[test]
fn sessions_on_files() {
    let mut wrong = String::new();
    for &(before, typed, output, after, goes_on) in FILES {
        let (mut editor, mut memory) = (Editor::new(false), Memory::new());
        let contents = |files: Files| -> Vec<(String, Vec<u8>)> {
            files.iter().map(|file| (file.0.into(), with_newlines(file.1).into_bytes())).collect()
        };
        memory.files = contents(before);
        let is_on = type_lines(&mut editor, typed.replace('|', "\n").as_bytes(), &mut memory);
        editor.check();
        memory.files.sort();
        let got = (memory.output, memory.files, is_on);
        let expected = (with_newlines(output), contents(after), goes_on);
        if got != expected {
            wrong += &format!("{typed:?}: {got:?}, not {expected:?}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

/// The time a test of [`scale`] may take, far more than it does unless that grows as
/// the square of the number of lines.
const LONG: Duration = Duration::from_secs(20);

#[test]
fn scale() {
    let count = if cfg!(miri) { 60 } else { 100_000 };
    let (mut editor, mut memory) = (Editor::new(true), Memory::new());
    let start = Instant::now();
    editor.line(b"a", &mut memory);
    for n in 0..count {
        editor.line(if n % 2 == 0 { b"even" } else { b"odd x" }, &mut memory);
    }
    editor.line(b".", &mut memory);
    std::println!("append {count} lines: {:?}", start.elapsed());
    assert_eq!(editor.buffer.len(), count);
    for (command, left) in [
        ("g/x/d", count / 2),
        ("g/./t.", count),
        ("g/./s/$/x/", count),
        ("g/./a\\\ny", 2 * count),
        ("g/y/-1,.j", count),
        ("v/y/d", count),
        (",s/$/\\\nz/", 2 * count),
        (",m0", 2 * count),
        ("g/z/d", count),
        (",d", 0),
    ] {
        let start = Instant::now();
        type_lines(&mut editor, command.as_bytes(), &mut memory);
        std::println!("{command:?}: {:?}", start.elapsed());
        assert!(cfg!(miri) || start.elapsed() < LONG);
        assert_eq!(editor.buffer.len(), left, "{command:?}");
    }
    editor.check();
}

/// A xorshift generator.
struct Random(u64);

impl Random {
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        (self.0 >> 16) as usize % limit
    }

    fn pick<'a>(&mut self, items: &[&'a str]) -> &'a str {
        items[self.below(items.len())]
    }

    /// A command that is likely to be right.
    fn command(&mut self) -> String {
        const ADDRESSES: [&str; 14] =
            ["", "", "", "1", "2", "$", ".", "0", "-", "+", "/a/", "?b?", "'a", "$-2"];
        const COMMANDS: [&str; 38] = [
            "p",
            "n",
            "l",
            "d",
            "d",
            "j",
            "ka",
            "kb",
            "u",
            "=",
            "b2",
            "b-",
            "m0",
            "m$",
            "m.",
            "t0",
            "t.",
            "t$p",
            "s/a/b/",
            "s/b/a&/g",
            "s/./\\\n/",
            "s2/a/x/",
            "s/^/a",
            "a",
            "i",
            "c",
            "r g",
            "w o",
            "1W o",
            "f o",
            "e f",
            "E f",
            "q",
            "!echo a",
            "",
            "x",
            "P",
            "s//ab/",
        ];
        let mut command = String::new();
        if self.below(5) == 0 {
            command += self.pick(&["g/a/", "v/a/", "2,$g/b/", "g/./"]);
        }
        command += self.pick(&ADDRESSES);
        if self.below(3) == 0 {
            command += self.pick(&[",", ";"]);
            command += self.pick(&ADDRESSES);
        }
        command += self.pick(&COMMANDS);
        command += self.pick(&["", "", "", "", "p", "\\"]);
        command
    }
}

/// Random sessions never panic and keep what [`Editor::check`] expects.  A list with a `t`
/// is interrupted after a few lines, as `g/./,t.` doubles the buffer at each.
#[test]
fn fuzz() {
    const LIKELY: &[u8] = b"abcdefgijklmnpqrstuvwPWEQ=!,;.$+-^/?'\\ &()[]*123\x00\xff\xc3\xa9";
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let sessions = if cfg!(miri) { 20 } else { 10_000 };
    let mut refused = 0;
    for _ in 0..sessions {
        let (mut editor, mut memory) = (Editor::new(random.below(2) == 0), Memory::new());
        editor.edit("f", &mut memory);
        for _ in 0..20 {
            let line = match random.below(8) {
                0 => (0..random.below(12)).map(|_| LIKELY[random.below(LIKELY.len())]).collect(),
                1 | 2 => b".".to_vec(),
                3 => random.pick(&["a", "ab", "b a", ""]).into(),
                _ => random.command().into_bytes(),
            };
            memory.output.clear();
            let may_double = line.contains(&b't') && line.iter().any(|byte| b"gv".contains(byte));
            memory.interrupt_after = may_double.then_some(4);
            type_lines(&mut editor, &line, &mut memory);
            memory.interrupt_after = None;
            refused += usize::from(memory.output.ends_with("?\n"));
            editor.check();
            if random.below(50) == 0 {
                editor.interrupt(&mut memory);
            }
            if editor.buffer.len() > 500 {
                break;
            }
        }
    }
    std::println!("{sessions} sessions, {refused} lines refused");
}
