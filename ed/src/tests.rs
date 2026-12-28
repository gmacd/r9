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
        ("e part", "2\n", "[x]", &[]),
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
        ("e f\n2\n!echo x\\\np", "10\nb\nx\\\np\n!\n", "a [b] c d e", &[]),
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
            type_lines(&mut editor, &line, &mut memory);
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
