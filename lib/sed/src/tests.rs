use super::*;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec::Vec;

/// The lines of a text, whether or not the last has its newline.
struct Input<'a> {
    rest: &'a [u8],
}

impl Lines for Input<'_> {
    fn next_line(&mut self) -> Result<Option<&[u8]>, Error> {
        if self.rest.is_empty() {
            return Ok(None);
        }
        let end = self.rest.iter().position(|&byte| byte == b'\n');
        let line = &self.rest[..end.unwrap_or(self.rest.len())];
        self.rest = &self.rest[end.map_or(self.rest.len(), |end| end + 1)..];
        Ok(Some(line))
    }

    fn is_last(&mut self) -> Result<bool, Error> {
        Ok(self.rest.is_empty())
    }
}

/// What is written, of which no more than a limit is kept.
struct Written {
    bytes: Vec<u8>,
    limit: usize,
}

impl Sink for Written {
    fn write(&mut self, bytes: &[u8]) {
        let room = self.limit - self.bytes.len();
        self.bytes.extend_from_slice(&bytes[..bytes.len().min(room)]);
    }
}

/// Files in memory.  `bad` cannot be created and `full` cannot be written.
struct Memory {
    files: Vec<(String, Vec<u8>)>,
    created: Vec<String>,
}

impl Memory {
    fn new() -> Memory {
        let mut memory = Memory { files: Vec::new(), created: Vec::new() };
        for (name, data) in [("two", "1\n2\n"), ("empty", ""), ("bare", "x"), (" two", "space\n")] {
            memory.set(name, data.as_bytes());
        }
        memory
    }

    fn set(&mut self, name: &str, data: &[u8]) {
        self.files.retain(|file| file.0 != name);
        self.files.push((name.into(), data.into()));
    }
}

impl Files for Memory {
    fn create(&mut self, name: &str) -> Result<(), Error> {
        if name == "bad" {
            return Err(Error::new("bad: refused"));
        }
        self.set(name, b"");
        self.created.push(name.into());
        Ok(())
    }

    fn append(&mut self, file: usize, bytes: &[u8]) -> Result<(), Error> {
        let name = &self.created[file];
        if name == "full" {
            return Err(Error::new("full: no room"));
        }
        let file = self.files.iter_mut().find(|file| file.0 == *name).unwrap();
        file.1.extend_from_slice(bytes);
        Ok(())
    }

    fn read(&mut self, name: &str, output: &mut dyn Sink) {
        if let Some(file) = self.files.iter().find(|file| file.0 == name) {
            output.write(&file.1);
        }
    }
}

fn run(flags: &str, script: &[u8], input: &[u8]) -> Result<Vec<u8>, Error> {
    run_with(flags, script, input, &mut Memory::new(), None)
}

fn run_with(
    flags: &str,
    script: &[u8],
    input: &[u8],
    files: &mut Memory,
    work: Option<usize>,
) -> Result<Vec<u8>, Error> {
    let options = Options { quiet: flags.contains('n'), global: flags.contains('g') };
    let mut written = Written { bytes: Vec::new(), limit: 1 << 20 };
    let script = Script::parse(script, options)?;
    script.run_within(work, &mut Input { rest: input }, &mut written, files)?;
    Ok(written.bytes)
}

/// Check rows of flags, script, input and output.
#[track_caller]
fn check<T: AsRef<[u8]> + ?Sized>(rows: &[(&str, &T, &T, &T)]) {
    let mut wrong = String::new();
    for (flags, script, input, expected) in rows {
        let (script, input, expected) = (script.as_ref(), input.as_ref(), expected.as_ref());
        let output = match run(flags, script, input) {
            Ok(output) if output == expected => continue,
            Ok(output) => output.escape_ascii().to_string(),
            Err(err) => err.to_string(),
        };
        let (script, input) = (script.escape_ascii(), input.escape_ascii());
        let expected = expected.escape_ascii();
        wrong += &format!("-{flags} '{script}' on '{input}': '{output}', not '{expected}'\n");
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

/// Check rows of a wrong script and the error it gives.
#[track_caller]
fn check_errors(rows: &[(&str, &str)]) {
    let mut wrong = String::new();
    for (script, expected) in rows {
        let error = match Script::parse(script.as_bytes(), Options::default()) {
            Ok(_) => "none".into(),
            Err(err) => err.to_string(),
        };
        if error != *expected {
            wrong += &format!("{script:?}: {error}, not {expected}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

#[test]
fn cycle() {
    check(&[
        ("", "", "", ""),
        ("", "", "a\nb\n", "a\nb\n"),
        ("n", "", "a\nb\n", ""),
        ("", "", "a\nb", "a\nb\n"),
        ("", "", "\n", "\n"),
        ("", "", "a\n\n", "a\n\n"),
        ("", "# only\n#comments", "a\n", "a\n"),
        ("n", "#n p", "a\n", ""),
        ("", "  \n\t\n;; ;\n", "a\n", "a\n"),
        ("", "p", "", ""),
        ("", "$p", "", ""),
        ("", "i\\\nx", "", ""),
        ("", "p", "a", "a\na\n"),
        ("n", "p", "a\n\nb", "a\n\nb\n"),
        ("n", "p;p", "a\n", "a\na\n"),
        ("n", "p ; p", "a\n", "a\na\n"),
        ("n", "p;", "a\n", "a\n"),
        ("n", ";p", "a\n", "a\n"),
        ("n", "p # comment ; p\np", "a\n", "a\na\n"),
        ("n", "p#p\n", "a\n", "a\n"),
        ("n", " \t p \t \n\tp", "a\n", "a\na\n"),
        ("", "d", "a\nb\n", ""),
        ("", "d;p", "a\n", ""),
        ("", "p;d;p", "a\n", "a\n"),
    ]);
}

#[test]
fn single_addresses() {
    check(&[
        ("n", "2p", "a\nb\nc\n", "b\n"),
        ("n", "0p", "a\nb\n", ""),
        ("n", "9p", "a\nb\n", ""),
        ("n", "002p", "a\nb\n", "b\n"),
        ("n", "99999999999999999999999p", "a\n", ""),
        ("n", "$p", "a\nb\nc\n", "c\n"),
        ("n", "$p", "a\nb\nc", "c\n"),
        ("n", "$p", "a\n\n", "\n"),
        ("n", "$p", "a", "a\n"),
        ("n", "1p;$p", "a", "a\na\n"),
        ("n", "/b/p", "a\nb\nabc\n", "b\nabc\n"),
        ("n", "/^$/p", "a\n\nb\n", "\n"),
        ("n", "/a|c/p", "a\nb\nc\n", "a\nc\n"),
        ("n", "/a;p/p", "a;p\na\n", "a;p\n"),
        ("n", r"/a\/b/p", "a/b\nab\n", "a/b\n"),
        ("n", r"/[\/]/p", "a/b\nab\n", "a/b\n"),
        ("n", r"\,b,p", "a\nb\n", "b\n"),
        ("n", r"\,a\,b,p", "a,b\nab\n", "a,b\n"),
        ("n", r"\xa\xbxp", "axb\nab\n", "axb\n"),
        ("n", r"\nanp", "a\nb\n", "a\n"),
        ("n", r"\nb\nnp", "bn\nb\n", "bn\n"),
        ("n", r"\|a\|b|p", "a|b\na\n", "a|b\n"),
        ("n", r"\|a|,\,c,p", "a\nb\nc\nd\n", "a\nb\nc\n"),
        ("n", " 2 p", "a\nb\n", "b\n"),
        ("n", "/b/ \tp", "a\nb\n", "b\n"),
    ]);
}

#[test]
fn ranges() {
    check(&[
        ("n", "2,3p", "a\nb\nc\nd\n", "b\nc\n"),
        ("n", "2,2p", "a\nb\nc\n", "b\n"),
        ("n", "3,1p", "a\nb\nc\nd\n", "c\n"),
        ("n", "2,0p", "a\nb\nc\n", "b\n"),
        ("n", "0,2p", "a\nb\n", ""),
        ("n", "2,9p", "a\nb\nc\n", "b\nc\n"),
        ("n", "2,$p", "a\nb\nc\n", "b\nc\n"),
        ("n", "$,1p", "a\nb\nc\n", "c\n"),
        ("n", "$,$p", "a\nb\nc\n", "c\n"),
        ("n", "$,/a/p", "a\na\n", "a\n"),
        ("n", "/b/,/d/p", "a\nb\nc\nd\ne\n", "b\nc\nd\n"),
        ("n", "/b/,/z/p", "a\nb\nc\n", "b\nc\n"),
        ("n", "/x/,/x/p", "x\na\nx\nb\nx\nc\n", "x\na\nx\nx\nc\n"),
        ("n", "/a/,/b/p", "ab\nc\nb\nd\n", "ab\nc\nb\n"),
        ("n", "/a/,/b/p", "a\nb\nc\na\nd\nb\ne\n", "a\nb\na\nd\nb\n"),
        ("n", "/a/,/b/p", "a\nab\na\nb\nc\n", "a\nab\na\nb\n"),
        ("n", "/a/,2p", "a\nb\nc\na\nb\n", "a\nb\na\n"),
        ("n", "/a/,3p", "b\na\nc\na\na\n", "a\nc\na\na\n"),
        ("n", "2,/a/p", "a\na\nb\na\nc\n", "a\nb\na\n"),
        ("n", "1,/a/p", "a\nb\na\nb\n", "a\nb\na\n"),
        ("n", "2 , 3 p", "a\nb\nc\nd\n", "b\nc\n"),
        ("n", "2,\t3p", "a\nb\nc\nd\n", "b\nc\n"),
        ("n", "1,2p;2,3p", "a\nb\nc\n", "a\nb\nb\nc\n"),
        ("n", "1,3{n;n;n;p}", "a\nb\nc\nd\ne\nf\ng\nh\n", "d\n"),
        ("n", "1{n;n};2,3p", "a\nb\nc\nd\n", ""),
        ("n", "2,4{p;n;n;n}", "a\nb\nc\nd\ne\nf\ng\n", "b\n"),
        ("n", "/a/,3{p;n;n}", "a\nb\nc\na\nd\n", "a\na\n"),
    ]);
}

#[test]
fn negation() {
    check(&[
        ("n", "2!p", "a\nb\nc\n", "a\nc\n"),
        ("n", "$!p", "a\nb\nc\n", "a\nb\n"),
        ("n", "/b/!p", "a\nb\nc\n", "a\nc\n"),
        ("n", "2,3!p", "a\nb\nc\nd\n", "a\nd\n"),
        ("n", "2,$!p", "a\nb\nc\n", "a\n"),
        ("n", "!p", "a\n", ""),
        ("n", "2 ! p", "a\nb\nc\n", "a\nc\n"),
        ("n", "2!{p;=}", "a\nb\nc\n", "a\n1\nc\n3\n"),
        ("n", "/a/,/b/!{p}", "x\na\nb\ny\n", "x\ny\n"),
        ("", "1!s/a/b/", "a\na\n", "a\nb\n"),
    ]);
}

#[test]
fn blocks() {
    check(&[
        ("n", "{p}", "a\n", "a\n"),
        ("n", "{}", "a\n", ""),
        ("n", "1{};p", "a\n", "a\n"),
        ("n", "{p;p;}", "a\n", "a\na\n"),
        ("n", "2{p;=};1p", "a\nb\n", "a\nb\n2\n"),
        ("n", "2{\n\tp\n\t=\n}\n1p", "a\nb\n", "a\nb\n2\n"),
        ("n", "{ # note\np # }\n}", "a\n", "a\n"),
        ("n", "2,3{/c/!{p}}", "a\nb\nc\nd\n", "b\n"),
        ("n", "1,3{2,4{3{p}}};$p", "a\nb\nc\nd\n", "c\nd\n"),
        ("n", "{{{p}}}", "a\n", "a\n"),
        ("n", "2{{p}};{{=}}", "a\nb\n", "1\nb\n2\n"),
        ("", "2{d};p", "a\nb\nc\n", "a\na\nc\nc\n"),
        ("", "/a/{s/a/b/}", "a\nc\n", "b\nc\n"),
        ("", "/a/{s/a/b/g;s/b/c/}", "aa\n", "cb\n"),
        ("", "1{y/a/b/}", "a\n", "b\n"),
        ("", "{q}", "a\nb\n", "a\n"),
        ("n", "/a/{n;p}", "a\nb\na\nc\n", "b\nc\n"),
        ("", "1{a\\\nx\n}\np", "a\n", "a\na\nx\n"),
        ("n", "2,3{2,2p;3,3p}", "a\nb\nc\nd\n", "b\nc\n"),
    ]);
}

#[test]
fn numbers_next_and_quit() {
    check(&[
        ("", "=", "a\nb\n", "1\na\n2\nb\n"),
        ("n", "$=", "a\nb\nc", "3\n"),
        ("n", "/b/=", "a\nb\nb\n", "2\n3\n"),
        ("n", "n;=", "a\nb\nc\n", "2\n"),
        ("", "n;d", "a\nb\nc\nd\n", "a\nc\n"),
        ("", "n;d", "a\nb\nc\n", "a\nc\n"),
        ("n", "n;p", "a\nb\nc\n", "b\n"),
        ("n", "$!n;p", "a\nb\nc\n", "b\nc\n"),
        ("", "n;n;s/./x/", "a\nb\nc\nd\n", "a\nb\nx\nd\n"),
        ("", "p;n;p", "a\n", "a\na\n"),
        ("n", "n;$p", "a\nb\n", "b\n"),
        ("", "q", "a\nb\n", "a\n"),
        ("n", "q", "a\nb\n", ""),
        ("", "q;p", "a\nb\n", "a\n"),
        ("", "2q", "a\nb\nc\n", "a\nb\n"),
        ("", "$q", "a\nb\n", "a\nb\n"),
        ("n", "/b/{p;q}", "a\nb\nb\n", "b\n"),
        ("", "a\\\nx\nq", "a\nb\n", "a\nx\n"),
        ("n", "a\\\nx\nq", "a\nb\n", "x\n"),
    ]);
}

#[test]
fn text() {
    check(&[
        ("", "a\\\nx", "a\nb\n", "a\nx\nb\nx\n"),
        ("n", "a\\\nx", "a\n", "x\n"),
        ("", "i\\\nx", "a\nb\n", "x\na\nx\nb\n"),
        ("n", "i\\\nx", "a\n", "x\n"),
        ("", "a\\\nx\np", "a\n", "a\na\nx\n"),
        ("", "p\ni\\\nx", "a\n", "a\nx\na\n"),
        ("", "a\\\nx\nd", "a\nb\n", "x\nx\n"),
        ("", "a\\\n1\na\\\n2", "a\n", "a\n1\n2\n"),
        ("", "a\\\nx\nn", "a\nb\n", "a\nx\nb\n"),
        ("", "a\\\nx\nn", "a\n", "a\nx\n"),
        ("n", "a\\\nx\nn\np", "a\nb\n", "x\nb\n"),
        ("", "a\\\n1\nn\na\\\n2", "a\nb\nc\n", "a\n1\nb\n2\nc\n1\n"),
        ("", "a\\\nx\\\ny", "a\n", "a\nx\ny\n"),
        ("", "a\\\nx\\\ny\np", "a\n", "a\na\nx\ny\n"),
        ("", "a\\\n  x\\\n\ty", "a\n", "a\nx\ny\n"),
        ("", "a\\\n\\  x\\\n\\\ty z ", "a\n", "a\n  x\n\ty z \n"),
        ("", "a\\\nx\\\\", "a\n", "a\nx\\\n"),
        ("", "a\\\nx\\\\\np", "a\n", "a\na\nx\\\n"),
        ("", "a\\\nx\\\\\\\ny", "a\n", "a\nx\\\ny\n"),
        ("", "a\\\nx\\ny&\\1", "a\n", "a\nxny&1\n"),
        ("", "a\\\nx;p}#", "a\n", "a\nx;p}#\n"),
        ("", "a\\\n", "a\n", "a\n\n"),
        ("", "a\\\n\np", "a\n", "a\na\n\n"),
        ("", "a\\\nx\\\n\\\ny", "a\n", "a\nx\n\ny\n"),
        ("", "$a\\\nend", "a\nb", "a\nb\nend\n"),
        ("", "2i\\\nx", "a\nb\n", "a\nx\nb\n"),
    ]);
}

#[test]
fn change() {
    check(&[
        ("", "c\\\nx", "a\nb\n", "x\nx\n"),
        ("n", "c\\\nx", "a\n", "x\n"),
        ("", "2c\\\nx\\\ny", "a\nb\nc\n", "a\nx\ny\nc\n"),
        ("", "c\\\nx\np", "a\n", "x\n"),
        ("", "2,3c\\\nx", "a\nb\nc\nd\n", "a\nx\nd\n"),
        ("", "3,2c\\\nx", "a\nb\nc\nd\n", "a\nb\nx\nd\n"),
        ("", "/a/,/b/c\\\nx", "a\nc\nb\nd\na\nb\n", "x\nd\nx\n"),
        ("", "/a/,/b/c\\\nx", "ab\nc\nb\nd\n", "x\nd\n"),
        ("", "2,$c\\\nx", "a\nb\nc\n", "a\nx\n"),
        ("", "$,$c\\\nx", "a\nb\n", "a\nx\n"),
        ("", "2,9c\\\nx", "a\nb\nc\n", "a\nx\n"),
        ("", "2!c\\\nx", "a\nb\nc\n", "x\nb\nx\n"),
        ("", "2,3!c\\\nx", "a\nb\nc\nd\ne\n", "x\nb\nc\nx\nx\n"),
        ("", "$!c\\\nx", "a\nb\n", "x\nb\n"),
        ("", "1,2{c\\\nx\n}", "a\nb\nc\n", "x\nx\nc\n"),
        ("", "a\\\ny\nc\\\nx", "a\n", "x\ny\n"),
    ]);
}

#[test]
fn substitution() {
    check(&[
        ("", "s/a/b/", "aa\nc\n", "ba\nc\n"),
        ("", "s/a/b/g", "aca\n", "bcb\n"),
        ("g", "s/a/b/", "aca\n", "bcb\n"),
        ("g", "s/a/b/g", "aa\n", "bb\n"),
        ("g", "s/a/b/;s/b/c/", "aa\n", "cc\n"),
        ("", "s/a/b/p", "aa\nc\n", "ba\nba\nc\n"),
        ("n", "s/a/b/p", "aa\nc\n", "ba\n"),
        ("n", "s/a/b/gp", "aa\n", "bb\n"),
        ("n", "s/a/b/pg", "aa\n", "bb\n"),
        ("gn", "s/a/b/p", "aa\n", "bb\n"),
        ("n", "s/a/a/p", "a\n", "a\n"),
        ("n", "s/a/b/", "a\n", ""),
        ("", "s/a/b/ ; s/b/c/ # d", "a\n", "c\n"),
        ("", "s/a//", "bab\n", "bb\n"),
        ("", "s/b+/[&&]/", "abbc\n", "a[bbbb]c\n"),
        ("", r"s/b/\&/", "abc\n", "a&c\n"),
        ("", r"s/b/\\/", "abc\n", "a\\c\n"),
        ("", r"s/(a)(b)/\2\1\0/", "ab\n", "baab\n"),
        ("", r"s/(.)(.)(.)(.)(.)(.)(.)(.)(.)/\9\8\7\6\5\4\3\2\1/", "123456789\n", "987654321\n"),
        ("", r"s/(a)|(b)/<\1\2>/g", "ab\n", "<a><b>\n"),
        ("", r"s/a/<\5>/", "a\n", "<>\n"),
        ("", r"s/a/\n/", "a\n", "n\n"),
        ("", "s/b/x\\\ny/", "abc\n", "ax\nyc\n"),
        ("n", "s/b/\\\n/p;s/^c/d/p", "abc\n", "a\nc\na\nd\n"),
        ("n", "s/b/\\\n/;/a\\nc/p", "abc\n", "a\nc\n"),
        ("", "s/b/\\\n/;s/\\n/-/", "abc\n", "a-c\n"),
        ("", "s/,/\\\n/g;s/^/> /g", "a,b,c\n", "> a\n> b\n> c\n"),
        ("", "s/,/\\\n/g;s/$/;/g", "a,b\n", "a;\nb;\n"),
        ("", "s/x*/-/g", "abc\n", "-a-b-c-\n"),
        ("", "s/x*/-/", "abc\n", "-abc\n"),
        ("", "s/x*/-/g", "axxb\n", "-a-b-\n"),
        ("", "s/b*/-/g", "abc\n", "-a-c-\n"),
        ("", "s/x*/-/g", "\n", "-\n"),
        ("", "s/x*/-/g", "éa\n", "-é-a-\n"),
        ("", "s/^/>/g", "aa\n", ">aa\n"),
        ("", "s/$/</", "a\n", "a<\n"),
        ("", "s/^$/empty/", "\na\n", "empty\na\n"),
        ("", "s/a+|b/x/g", "aabab\n", "xxxx\n"),
        ("", "s/./é/g", "aéb\n", "ééé\n"),
        ("", "s/a/;}#/", "a\n", ";}#\n"),
    ]);
}

#[test]
fn delimiters() {
    check(&[
        ("", r"s/a\/b/c\/d/", "a/b\n", "c/d\n"),
        ("", "s|/a|/b|", "/a\n", "/b\n"),
        ("", r"s|a\|b|x|", "a|b\n", "x\n"),
        ("", r"s|a\|b|x|", "a\n", "a\n"),
        ("", r"s.a\.b.x.", "acb a.b\n", "acb x\n"),
        ("", r"s,a,\,,", "a\n", ",\n"),
        ("", "s a b g", "aa\n", "bb\n"),
        ("", "s;a;b;;s;b;c;", "a\n", "c\n"),
        ("", "s#a#b#", "a\n", "b\n"),
        ("", "sxaxbx", "a\n", "b\n"),
        ("", "sgagbgg", "aa\n", "bb\n"),
        ("", r"s1(a)1<\1>1", "a\n", "<1>\n"),
        ("", r"s&a&<\&>&", "a\n", "<&>\n"),
        ("", r"sna\nnbn", "an\n", "b\n"),
        ("", "séaébé", "a\n", "b\n"),
        ("", "séaéèé", "a\n", "è\n"),
        ("", r"séa\ééb\éé", "aé\n", "bé\n"),
        ("", r"s/\\/x/", "a\\b\n", "axb\n"),
        ("", r"s/a\\/b/", "a\\\n", "b\n"),
        ("", r"s/[\/]/x/", "a/\n", "ax\n"),
        ("", r"s/[\]\-]/x/g", "]-\n", "xx\n"),
        ("", "y|/|x|", "/\n", "x\n"),
        ("", r"y,\,a,x\,,", ",a\n", "x,\n"),
        ("", r"yna\nnbxn", "an\n", "bx\n"),
        ("", "yéaébé", "a\n", "b\n"),
    ]);
}

#[test]
fn empty_expression() {
    check(&[
        ("", "/a/s//b/", "ca\nc\n", "cb\nc\n"),
        ("", "s/a/b/;s//c/", "aa\n", "bc\n"),
        ("n", "/a/,//p", "a\nb\na\nc\n", "a\nb\na\n"),
        ("", "/a/s/b/c/;s//d/", "ab\nb\n", "ac\nd\n"),
        ("n", r"/a/{\,,p}", "a\nb\n", "a\n"),
        ("g", "s/a/b/;s//c/", "aa\n", "bb\n"),
    ]);
}

#[test]
fn transliteration() {
    check(&[
        ("", "y/abc/xyz/", "aabbccd\n", "xxyyzzd\n"),
        ("", "y/ab/ba/", "abba\n", "baab\n"),
        ("", "y/aé/éa/", "aé\n", "éa\n"),
        ("", "y/a/€/", "aba\n", "€b€\n"),
        ("", r"y/\/a/a\//", "/a\n", "a/\n"),
        ("", r"y/\\/x/", "a\\n\n", "axn\n"),
        ("", r"y/a/\\/", "a\n", "\\\n"),
        ("", r"y/,/\n/", "a,b\n", "a\nb\n"),
        ("", "s/,/\\\n/;y/\\n/;/", "a,b\n", "a;b\n"),
        ("", "y///", "a\n", "a\n"),
        ("", "y/aa/bc/", "a\n", "b\n"),
        ("", "y/a/b/;y/b/c/", "a\n", "c\n"),
        ("", "1y/a/b/ # c", "a\na\n", "b\na\n"),
    ]);
}

#[test]
fn bytes() {
    check::<[u8]>(&[
        ("", b"", b"\xff\xfe\xc3\n", b"\xff\xfe\xc3\n"),
        ("", b"s/a/b/", b"\xffa\x80\n", b"\xffb\x80\n"),
        ("", b"s/./x/g", b"\xff\xc3\xa9\n", b"xx\n"),
        ("", b"y/a/b/", b"\xffa\xe2\x82\n", b"\xffb\xe2\x82\n"),
        ("", b"y/\xff/a/", b"\xff\xfe\n", b"a\xfe\n"),
        ("", b"s/x*/-/g", b"\xff\xfe\n", b"-\xff-\xfe-\n"),
        ("", b"", b"a\r\nb\r\n", b"a\r\nb\r\n"),
        ("", b"s/\r$//", b"a\r\n", b"a\n"),
        ("n", b"/a$/p", b"a\r\na\n", b"a\n"),
        ("", b"s/\0/x/", b"a\0b\n", b"axb\n"),
        ("", b"a\\\n\xff", b"a\n", b"a\n\xff\n"),
        ("", b"s\xc3a\xc3\xc3\xa9\xc3", b"a\n", b"\xc3\xa9\n"),
    ]);
}

#[test]
fn errors() {
    check_errors(&[
        ("z", "line 1: unknown function: z"),
        ("p\n\nz", "line 3: unknown function: z"),
        ("é", "line 1: unknown function: é"),
        ("p\r", "line 1: extra text after p"),
        ("1,2z", "line 1: unknown function: z"),
        ("1 2p", "line 1: unknown function: 2"),
        ("!!p", "line 1: unknown function: !"),
        ("1", "line 1: missing function"),
        ("1\np", "line 1: missing function"),
        ("1;p", "line 1: missing function"),
        ("1#p", "line 1: missing function"),
        ("1,2", "line 1: missing function"),
        ("!", "line 1: missing function"),
        ("{!}", "line 1: missing function"),
        ("1,p", "line 1: missing address"),
        ("1,", "line 1: missing address"),
        (",2p", "line 1: missing address"),
        ("1,2,3p", "line 1: unknown function: ,"),
        ("1,2q", "line 1: extra address for q"),
        ("1,2=", "line 1: extra address for ="),
        ("p\n1,2a\\\nx", "line 2: extra address for a"),
        ("1,2i\\\nx", "line 1: extra address for i"),
        ("1,2r x", "line 1: extra address for r"),
        ("{p\n1}", "line 2: extra address for }"),
        ("1:x", "line 1: extra address for :"),
        ("p\n{\np", "line 2: unmatched {"),
        ("{\n{p}", "line 1: unmatched {"),
        ("}", "line 1: unmatched }"),
        ("{p}\n}", "line 2: unmatched }"),
        ("pp", "line 1: extra text after p"),
        ("p p", "line 1: extra text after p"),
        ("d;q2", "line 1: extra text after q"),
        ("{p}p", "line 1: extra text after }"),
        ("y/a/b/g", "line 1: extra text after y"),
        ("s/a/b/ g", "line 1: extra text after s"),
        ("s", "line 1: missing delimiter"),
        ("s\n", "line 1: missing delimiter"),
        (r"s\a\b\", "line 1: missing delimiter"),
        ("s/a", "line 1: missing delimiter"),
        ("s/a/b", "line 1: missing delimiter"),
        ("s/a/b\nc/", "line 1: missing delimiter"),
        ("s/a\nb/c/", "line 1: missing delimiter"),
        (r"s/a/b\", "line 1: missing delimiter"),
        (r"s/a/b\/", "line 1: missing delimiter"),
        ("y/a/b", "line 1: missing delimiter"),
        ("/a", "line 1: missing delimiter"),
        (r"\", "line 1: missing delimiter"),
        (r"\,a", "line 1: missing delimiter"),
        ("s/a/b/1", "line 1: unknown flag: 1"),
        ("s/a/b/gx", "line 1: unknown flag: x"),
        ("s/a/b\\\nc/\nz", "line 3: unknown function: z"),
        ("s/a/b\\\nc/x", "line 1: unknown flag: x"),
        ("y/ab/x/", "line 1: lists of unequal length"),
        ("y/é/xy/", "line 1: lists of unequal length"),
        ("s/(/x/", "line 1: unmatched ("),
        ("p\n/a**[/p", "line 2: unmatched ["),
        ("/[b-a]/p", "line 1: descending range"),
        ("//p", "line 1: missing expression"),
        ("s//x/", "line 1: missing expression"),
        ("a", "line 1: missing \\ and newline after a"),
        ("a x", "line 1: missing \\ and newline after a"),
        ("i\nx", "line 1: missing \\ and newline after i"),
        ("c\\x", "line 1: missing \\ and newline after c"),
        ("a\\", "line 1: unterminated text"),
        ("a\\\nx\\", "line 1: unterminated text"),
        ("a\\\nx\\\ny\nz", "line 4: unknown function: z"),
        (":", "line 1: missing label"),
        ("p\n: \t\np", "line 2: missing label"),
        ("!:a", "line 1: missing function"),
        ("1,2:a", "line 1: extra address for :"),
        (&format!(":{}", "l".repeat(65)), "line 1: label too long"),
        (":a\np\n: a ", "line 3: duplicate label: a"),
        ("p\nba\np", "line 2: undefined label: a"),
        ("tb\n:a", "line 1: undefined label: b"),
        ("b a b;p\n:a", "line 1: undefined label: a b"),
        ("b #x", "line 1: undefined label: #x"),
        (":a;:a", "line 1: duplicate label: a"),
        (":a}", "line 1: unmatched }"),
        (":;p", "line 1: missing label"),
        ("{:}", "line 1: missing label"),
        ("{:a", "line 1: unmatched {"),
        (":x # note\nbx", "line 2: undefined label: x"),
        (":x y;bx", "line 1: undefined label: x"),
        ("t # note", "line 1: undefined label: # note"),
        ("N N", "line 1: extra text after N"),
        ("Dp", "line 1: extra text after D"),
        ("P,", "line 1: extra text after P"),
        ("g x", "line 1: extra text after g"),
        ("s/a/b/w ", "line 1: missing blank and file name after w"),
        ("s/a/b/ww", "line 1: missing blank and file name after w"),
        ("b}", "line 1: unmatched }"),
        ("ba;z", "line 1: unknown function: z"),
        ("r", "line 1: missing blank and file name after r"),
        ("rf", "line 1: missing blank and file name after r"),
        ("p;r \np", "line 1: missing blank and file name after r"),
        ("p\nw", "line 2: missing blank and file name after w"),
        ("wf", "line 1: missing blank and file name after w"),
        ("s/a/b/w", "line 1: missing blank and file name after w"),
        ("s/a/b/wf", "line 1: missing blank and file name after w"),
        ("1,2r f", "line 1: extra address for r"),
        ("gg", "line 1: extra text after g"),
        ("xG", "line 1: extra text after x"),
        ("N 2", "line 1: extra text after N"),
        ("D2", "line 1: extra text after D"),
        ("h}", "line 1: unmatched }"),
    ]);
    let error = run("", b"p\nr \xff", b"").unwrap_err().to_string();
    assert_eq!(error, "line 2: file name is not UTF-8");
}

#[test]
fn hold_space() {
    check(&[
        ("", "g", "a\nb\n", "\n\n"),
        ("", "G", "a\nb\n", "a\n\nb\n\n"),
        ("", "G;G", "a\n", "a\n\n\n"),
        ("", "x", "a\nb\nc\n", "\na\nb\n"),
        ("", "x;G", "a\n", "\na\n"),
        ("", "h;G", "a\n", "a\na\n"),
        ("", "H;x", "a\n", "\na\n"),
        ("", "H;$!d;x", "a\nb\n", "\na\nb\n"),
        ("", "h;s/a/b/;x", "a\n", "a\n"),
        ("", "h;s/a/b/;G", "a\n", "b\na\n"),
        ("", "h;s/a/b/;g", "a\n", "a\n"),
        ("", "h;y/a/b/;H;x", "a\n", "a\nb\n"),
        ("", "1h;2G", "a\nb\n", "a\nb\na\n"),
        ("", "1h;2g", "a\nb\n", "a\na\n"),
        ("", "1h;1d;$G", "a\nb\nc\n", "b\nc\na\n"),
        ("", "1,2h;$G", "a\nb\nc\n", "a\nb\nc\nb\n"),
        ("", "2,3H;$!d;x", "a\nb\nc\n", "\nb\nc\n"),
        ("", "1{x;p;x}", "a\nb\n", "\na\nb\n"),
        ("", "x;p;x", "a\nb\n", "\na\n\nb\n"),
        ("", "h;h;x;x;G", "a\n", "a\na\n"),
        ("", "1!G;h;$!d", "a\nb\nc\n", "c\nb\na\n"),
        ("", "1!G;h;$!d", "a", "a\n"),
        ("n", "/b/{x;p;x};h", "a\nb\nc\n", "a\n"),
        ("", "$!{h;d};x", "a\nb\nc\n", "b\n"),
        ("", "$!{h;d};x;G", "a\nb\nc\n", "b\nc\n"),
        ("", "/^$/d;G", "a\n\nb\n", "a\n\nb\n\n"),
        ("", r"H;x;s/\n/,/g;x;$!d;x", "a\nb\nc\n", ",a,b,c\n"),
        ("", "/./{H;$!d};x;/b/!d", "a\nb\n\nc\n", "\na\nb\n"),
    ]);
}

#[test]
fn several_lines() {
    check(&[
        ("", "N", "a\nb\n", "a\nb\n"),
        ("", "N", "a\nb\nc\n", "a\nb\nc\n"),
        ("n", "N", "a\n", ""),
        ("", "N;p", "a\n", "a\n"),
        ("n", "N;p", "a\nb\nc\n", "a\nb\n"),
        ("", r"N;s/\n/-/", "a\nb\nc\nd\n", "a-b\nc-d\n"),
        ("", r"N;s/\n/-/", "a\nb\nc\n", "a-b\nc\n"),
        ("", r"$!N;s/\n/-/;s/$/!/", "a\nb\nc\n", "a-b!\nc!\n"),
        ("", r"N;N;s/\n/,/g", "a\nb\nc\nd\ne\n", "a,b,c\nd\ne\n"),
        ("n", "N;=", "a\nb\nc\n", "2\n"),
        ("n", "N;$p", "a\nb", "a\nb\n"),
        ("", "N;d", "a\nb\nc\n", "c\n"),
        ("", "$!N;d", "a\nb\nc\n", ""),
        ("", r"/a$/N;s/\n/+/", "a\nb\nc\n", "a+b\nc\n"),
        ("n", "N;/^b/p", "a\nb\n", "a\nb\n"),
        ("n", "N;/a.b/p", "a\nb\n", ""),
        ("", r"n;N;s/\n/-/", "a\nb\nc\n", "a\nb-c\n"),
        ("", "a\\\nx\nN", "a\nb\n", "x\na\nb\n"),
        ("", "a\\\nx\nN", "a\n", "a\nx\n"),
        ("", "N;a\\\nx", "a\nb\n", "a\nb\nx\n"),
        ("", "N;c\\\nx", "a\nb\nc\n", "x\nc\n"),
        ("", "1,2{N;N;d};p", "a\nb\nc\nd\n", "d\nd\n"),
        ("", "P", "a\n", "a\na\n"),
        ("", "N;P", "a\nb\n", "a\na\nb\n"),
        ("", "N;P;d", "a\nb\nc\nd\n", "a\nc\n"),
        ("n", "$!N;P", "a\nb\nc\n", "a\nc\n"),
        ("n", "G;P", "a\n", "a\n"),
        ("n", "s/^/\\\n/;P", "a\n", "\n"),
        ("", "D", "a\nb\n", ""),
        ("", "D;p", "a\n", ""),
        ("", "N;D", "a\nb\nc\n", "c\n"),
        ("", "$!N;D", "a\nb\n", ""),
        ("", "N;P;D", "a\nb\nc\n", "a\nb\nc\n"),
        ("", "$!N;P;D", "a\nb\nc\n", "a\nb\nc\n"),
        ("", "$!N;$!D", "a\nb\nc\nd\n", "c\nd\n"),
        ("", "$!N;$!D", "a\n", "a\n"),
        ("n", "$!N;$!D;P", "a\nb\nc\n", "b\n"),
        ("", "i\\\nx\n$!N;D", "a\nb\n", "x\nx\n"),
        ("n", "=;$!N;D", "a\nb\n", "1\n2\n"),
        ("", "a\\\nx\nN;P;D", "a\nb\n", "x\na\nb\nx\n"),
        ("", "$!N;a\\\nx\nP;D", "a\nb\n", "a\nx\nb\nx\n"),
        ("", "1h;$!N;D;p", "a\nb\n", ""),
        ("", r"/^$/{N;/^\n$/D}", "a\n\n\n\nb\n", "a\n\nb\n"),
        ("", r"/^$/{N;/^\n$/D}", "a\n\n\n", "a\n\n"),
        ("", "/./,/^$/!d", "\n\na\n\n\nb\n", "a\n\nb\n"),
        ("", r"$!N;/a\nb/d;P;D", "x\na\nb\ny\n", "x\ny\n"),
    ]);
}

#[test]
fn branches() {
    let longest = "l".repeat(64);
    let long = format!("b{longest}\np\n:{longest}");
    check(&[
        ("n", "b\np", "a\n", ""),
        ("n", "b;p", "a\n", ""),
        ("n", "{b};p", "a\n", ""),
        ("n", "b ; p", "a\n", ""),
        ("", "b\nd", "a\n", "a\n"),
        ("n", "/a/b\np", "a\nb\n", "b\n"),
        ("n", "/a/!b\np", "a\nb\n", "a\n"),
        ("n", "1,2b;p", "a\nb\nc\n", "c\n"),
        ("n", "/a/bx\np\n:x", "a\nb\n", "b\n"),
        ("n", "{bx};p\n:x\n=", "a\n", "1\n"),
        ("n", " b  x \np\n:\t x ", "a\n", ""),
        ("n", "b a b;p\n:a b\n=", "a\n", "1\n"),
        ("n", "bé\np\n:é", "a\n", ""),
        ("n", ":a;p", "a\n", "a\n"),
        ("n", "{:a#};p;b\nba#", "a\n", "a\n"),
        ("n", &long, "a\n", ""),
        ("", "bx\ns/a/b/\n:x\ns/a/c/", "a\n", "c\n"),
        ("n", "bx\n2{p\n:x\n=\n}", "a\n", "1\n"),
        ("n", "1{bx\n};p\n:x", "a\nb\n", "b\n"),
        ("n", "by\n:x\np;b\n:y\n=;bx", "a\n", "1\na\n"),
        ("", "a\\\nx\nb\nd", "a\n", "a\nx\n"),
        ("", "s/a/b/\nt\ns/$/!/", "a\nc\n", "b\nc!\n"),
        ("", "s/a/b/;tx;s/$/!/\n:x\ns/$/?/", "a\nc\n", "b?\nc!?\n"),
        ("", "s/a/b/;tx\n:x\nty\ns/$/!/\n:y", "a\n", "b!\n"),
        ("n", "s/a/b/;s/z/y/;t\np", "a\n", ""),
        ("n", "s/a/a/;t\np", "a\n", ""),
        ("n", "y/a/b/;t\np", "a\n", "b\n"),
        ("", "1s/a/b/\n2t\ns/$/!/", "a\na\n", "b!\na!\n"),
        ("", "s/a/b/;/z/t\ns/$/!/;t\nd", "a\n", "b!\n"),
        ("", "s/a/b/;n;t\ns/$/!/", "a\nc\n", "b\nc\n"),
        ("", "s/a/b/;N;t\ns/$/!/", "a\nc\n", "b\nc\n"),
        ("", "tx\ns/a/b\\\nc/\nD\n:x\ns/$/!/", "a\n", "c!\n"),
        ("", ":a\ns/x//;ta\ns/^$/e/", "xx\n", "e\n"),
        ("", ":a\ns/^(.*)x/\\1y/;ta", "xxx\n", "yyy\n"),
        ("", ":a\n/\\\\$/{N;s/\\\\\\n//;ba\n}", "a\\\nb\\\nc\nd\n", "abc\nd\n"),
        ("", ":a\n/\\\\$/{N;s/\\\\\\n//;ba\n}", "a\\\n", "a\\\n"),
        ("", ":a\n$!{N;ba};s/\\n/,/g", "a\nb\nc\n", "a,b,c\n"),
        ("", ":a;N;$!ba;s/\\n/ /g", "a\nb\nc\n", "a b c\n"),
        ("", "$!{:a;N;$!ba};s/\\n/ /g", "a\nb\nc\n", "a b c\n"),
        ("n", "bx;p;:\t x \t;=", "a\n", "1\n"),
        ("", ":a\ns/([0-9])([0-9][0-9][0-9])($|,)/\\1,\\2\\3/;ta", "1234567\n", "1,234,567\n"),
        ("", "/\\n/!G;s/(.)(.*\\n)/&\\2\\1/;//D;s/\\n//", "abc\nde\n", "cba\ned\n"),
    ]);
}

/// Rows of [`check`] with the files of [`Memory::new`].
#[test]
fn reading_files() {
    check(&[
        ("", "r two", "a\nb\n", "a\n1\n2\nb\n1\n2\n"),
        ("n", "r two", "a\n", "1\n2\n"),
        ("", "$r two", "a\nb", "a\nb\n1\n2\n"),
        ("", "r two\nd", "a\n", "1\n2\n"),
        ("", "r two\nr two", "a\n", "a\n1\n2\n1\n2\n"),
        ("", "r none", "a\n", "a\n"),
        ("", "r empty", "a\n", "a\n"),
        ("", "r bare", "a\nb\n", "a\nxb\nx"),
        ("", "r\ttwo", "a\n", "a\n1\n2\n"),
        ("", "r two;p", "a\n", "a\n"),
        ("", "r two ", "a\n", "a\n"),
        ("", "r  two", "a\n", "a\nspace\n"),
        ("", "1{r two\n}", "a\nb\n", "a\n1\n2\nb\n"),
        ("", "2!r two", "a\nb\n", "a\n1\n2\nb\n"),
        ("", "a\\\nx\nr two\na\\\ny", "a\n", "a\nx\n1\n2\ny\n"),
        ("", "r two\ni\\\nx", "a\n", "x\na\n1\n2\n"),
        ("", "r two\nc\\\nx", "a\n", "x\n1\n2\n"),
        ("", "r two\nn", "a\nb\n", "a\n1\n2\nb\n"),
        ("", "r two\nN", "a\nb\n", "1\n2\na\nb\n"),
        ("", "r two\nN", "a\n", "a\n1\n2\n"),
        ("", "r two\nq", "a\nb\n", "a\n1\n2\n"),
        ("", "$!N;r two\nP;D", "a\nb\n", "a\n1\n2\nb\n1\n2\n"),
        ("", "r two", "", ""),
    ]);
}

/// The flags, the script, the input and the output of a run.
type Row = (&'static str, &'static [u8], &'static [u8], &'static [u8]);

/// What the manual says of these functions, and of them with the others.
#[test]
fn manual() {
    let rows: &[Row] = &[
        ("", b"G", b"a\nb\n", b"a\n\nb\n\n"),
        ("", b"H;x", b"a\nb\n", b"\na\na\nb\n"),
        ("", b"x", b"a\nb\nc\n", b"\na\nb\n"),
        ("", b"g", b"a\nb\n", b"\n\n"),
        ("", b"h;G", b"a\n", b"a\na\n"),
        ("", b"1h;2g;3G", b"1\n2\n3\n", b"1\n1\n3\n1\n"),
        ("", b"x;p;x", b"a\nb\n", b"\na\n\nb\n"),
        ("", b"H;$!d;x", b"1\n2\n3\n", b"\n1\n2\n3\n"),
        ("", b"H;$!d;g;s/\\n/,/g", b"1\n2\n3\n", b",1,2,3\n"),
        ("", b"1!G;h;$!d", b"1\n2\n3\n", b"3\n2\n1\n"),
        ("n", b"1!G;h;$p", b"1\n2\n3", b"3\n2\n1\n"),
        ("", b"G;h", b"a\nb\n", b"a\n\nb\na\n\n"),
        ("", b"$!{h;d};G", b"1\n2\n", b"2\n1\n"),
        ("", b"x;$G", b"1\n2\n3\n", b"\n1\n2\n3\n"),
        ("", b"1{h;d};g", b"1\n2\n3\n", b"1\n1\n"),
        ("n", b"$!{h;d};x;p", b"1\n2\n3\n", b"2\n"),
        ("n", b"$!{h;d};x;p", b"1\n", b"\n"),
        ("n", b"x;$p", b"1\n2\n3\n", b"2\n"),
        ("", b"h;s/a/b/;x;G", b"a\n", b"a\nb\n"),
        ("", b"1h;1H;1H;$!d;x", b"a\nb\n", b"a\na\na\n"),
        ("", b"/a/,/c/{H;d};x", b"a\nb\nc\nd\ne\n", b"\na\nb\nc\nd\n"),
        ("", b"H;$!d;x", b"\xff\n\xfe\xc3\n", b"\n\xff\n\xfe\xc3\n"),
        ("", b"1!G;h;$!d", b"\xff\n\x80b\n", b"\x80b\n\xff\n"),
        ("", b"h;s/a/b/;G", b"\xffa\xfe\n", b"\xffb\xfe\n\xffa\xfe\n"),
        ("", b"$!N;P;D", b"\xff\n\xfe\n\x00\n", b"\xff\n\xfe\n\x00\n"),
        ("", b"G;s/\\n/|/g;x;G", b"\xe2\x82\n", b"\n\xe2\x82|\n"),
        ("", b"N;s/\\n/,/", b"1\n2\n3\n4\n", b"1,2\n3,4\n"),
        ("", b"N;s/\\n/,/", b"1\n2\n3\n", b"1,2\n3\n"),
        ("n", b"N;p", b"1\n2\n3\n", b"1\n2\n"),
        ("n", b"$!N;p", b"1\n2\n3\n", b"1\n2\n3\n"),
        ("", b"N;N;s/\\n/,/g", b"1\n2\n3\n4\n5\n", b"1,2,3\n4\n5\n"),
        ("", b"N;=", b"1\n2\n3\n4\n", b"2\n1\n2\n4\n3\n4\n"),
        ("", b"N;$!d", b"1\n2\n3\n4\n", b"3\n4\n"),
        ("", b"N;$!d", b"1\n2\n3\n", b"3\n"),
        ("", b"N;s/^/x/", b"1\n", b"1\n"),
        ("", b"1{\na\\\nT\nN\n}", b"1\n2\n3\n", b"T\n1\n2\n3\n"),
        ("", b"a\\\nT\nN", b"1\n", b"1\nT\n"),
        ("", b"i\\\nT\nN", b"1\n2\n", b"T\n1\n2\n"),
        ("", b"N;a\\\nT", b"1\n2\n", b"1\n2\nT\n"),
        ("", b"N;i\\\nT", b"1\n2\n", b"T\n1\n2\n"),
        ("", b"N;N;D", b"1\n2\n3\n4\n", b"2\n3\n4\n"),
        ("", b"2q;N", b"1\n2\n3\n4\n", b"1\n2\n3\n4\n"),
        ("", b"N;2q", b"1\n2\n3\n4\n", b"1\n2\n"),
        ("", b"N;q", b"1\n2\n3\n", b"1\n2\n"),
        ("", b"G;q", b"1\n2\n", b"1\n\n"),
        ("n", b"G;q", b"1\n2\n", b""),
        ("", b"N;/1\\n2/d", b"1\n2\n3\n4\n", b"3\n4\n"),
        ("", b"N;n;d", b"1\n2\n3\n4\n", b"1\n2\n4\n"),
        ("", b"N;P;d", b"1\n2\n3\n4\n", b"1\n3\n"),
        ("", b"N", b"\n\n", b"\n\n"),
        ("", b"N;c\\\nT", b"1\n2\n3\n", b"T\n3\n"),
        ("", b"1,2{n;s/^/x/}", b"1\n2\n3\n", b"1\nx2\n3\n"),
        ("", b"2,3{N;s/\\n/,/}", b"1\n2\n3\n4\n5\n", b"1\n2,3\n4\n5\n"),
        ("", b"/b/,/d/{N;s/\\n/,/}", b"a\nb\nc\nd\ne\nf\n", b"a\nb,c\nd,e\nf\n"),
        ("", b"/b/,/c/{N;s/\\n/,/}", b"a\nb\nc\nd\n", b"a\nb,c\nd\n"),
        ("", b"/b/,/c/{$!N;s/\\n/,/;s/$/!/}", b"a\nb\nc\nd\n", b"a\nb,c!\nd!\n"),
        ("", b"2,3{N;c\\\nT\n}", b"1\n2\n3\n4\n", b"1\nT\n4\n"),
        ("", b"N;2,4c\\\nT", b"1\n2\n3\n4\n5\n6\n", b"T\n5\n6\n"),
        ("", b"N;2,3c\\\nT", b"1\n2\n3\n4\n5\n6\n", b"T\n3\n4\n5\n6\n"),
        ("", b"1,3{N;N;N;c\\\nT\n}", b"1\n2\n3\n4\n5\n", b"T\n5\n"),
        ("", b"2,4!{N;s/\\n/,/}", b"1\n2\n3\n4\n5\n6\n", b"1,2\n3,4\n5,6\n"),
        ("", b"$!N;$!d", b"1\n2\n3\n4\n5\n", b"5\n"),
        ("", b"D", b"1\n2\n", b""),
        ("", b"N;D", b"1\n2\n3\n", b"3\n"),
        ("", b"$!N;D", b"1\n2\n3\n", b""),
        ("", b"$!N;$!D", b"1\n2\n3\n4\n", b"3\n4\n"),
        ("", b"$!N;P;D", b"1\n2\n3\n", b"1\n2\n3\n"),
        ("", b"N;P;D", b"1\n2\n3\n", b"1\n2\n3\n"),
        ("", b"/^$/{N;/^\\n$/D}", b"a\n\n\n\nb\n", b"a\n\nb\n"),
        ("", b"/^$/{N;/^\\n$/D}", b"a\n\n\n", b"a\n\n"),
        ("", b"s/^/x/;N;D", b"1\n2\n3\n", b"x3\n"),
        ("", b"=;N;D", b"1\n2\n3\n", b"1\n2\n3\n3\n"),
        ("", b"1{N;D}", b"1\n2\n", b"2\n"),
        ("", b"s/,/\\\n/;P;D", b"a,b,c\n", b"a\nb\nc\n"),
        ("", b"a\\\nT\nN\nD", b"1\n2\n", b"T\n2\nT\n"),
        ("", b"s/,/\\\n/\na\\\nT\nP\nD", b"a,b\n", b"a\nT\nb\nT\n"),
        ("", b"/a/,/c/{s/,/\\\n/;P;D}", b"a,c\nx\n", b"a\nc\nx\n"),
        ("", b"1,1{s/,/\\\n/;P;D}", b"a,b\nx\n", b"a\nb\nx\n"),
        ("", b"1,2{s/,/\\\n/;P;D};s/^/x/", b"a,b\nc,d\ne,f\n", b"a\nb\nc\nxd\nxe,f\n"),
        ("", b"$s/,/\\\n/;$P;D", b"a,b\nc,d\n", b"c\nd\n"),
        ("", b"P", b"1\n", b"1\n1\n"),
        ("n", b"N;P", b"1\n2\n3\n4\n", b"1\n3\n"),
        ("n", b"G;P", b"a\n", b"a\n"),
        ("n", b"g;P", b"a\n", b"\n"),
        ("n", b"$!N;P", b"1\n2\n3\n", b"1\n3\n"),
        ("", b"b\ns/a/b/", b"a\n", b"a\n"),
        ("", b":a\ns/x/y/\nta", b"xxx\n", b"yyy\n"),
        ("", b"s/a/b/;t;s/^/x/", b"a\nc\n", b"b\nxc\n"),
        ("", b"s/a/b/\nt x\ns/^/1/\n: x\ns/$/2/", b"a\nc\n", b"b2\n1c2\n"),
        ("", b"/a/bx;s/^/1/;:x", b"a\nc\n", b"a\n1c\n"),
        ("", b"s/a/b/\nt x\n:x\nt y\ns/$/!/\n:y", b"a\n", b"b!\n"),
        ("", b"1s/a/b/\n2t\ns/$/!/", b"a\nc\n", b"b!\nc!\n"),
        ("", b"s/a/b/\nn\nt\ns/$/!/", b"a\nc\n", b"b\nc\n"),
        ("", b"s/a/b/;N;t;s/$/!/", b"a\nc\n", b"b\nc\n"),
        ("", b"/^b/t\ns/x/\\\n/\nD", b"axb\n", b"b\n"),
        ("", b"s/a/b/;s/z/y/;t;s/$/!/", b"a\nc\n", b"b\nc!\n"),
        ("", b"bx\n/z/{\n:x\ns/^/X/\n}", b"a\n", b"Xa\n"),
        ("", b"/a/{\nby\n}\ns/^/X/\n:y", b"a\nc\n", b"a\nXc\n"),
        ("", b"2b\n1,2s/^/x/", b"1\n2\n3\n", b"x1\n2\n3\n"),
        ("", b"/b/b\n/a/,/b/s/^/x/", b"a\nb\nc\n", b"xa\nb\nxc\n"),
        ("", b":a\n1,3s/^/x/\n/^xx/!ba", b"1\n2\n", b"xx1\nxx2\n"),
        ("", b":a\n/\\\\$/{\nN\ns/\\\\\\n//\nba\n}", b"a\\\nb\\\nc\nd\n", b"abc\nd\n"),
        ("", b":a\n/\\\\$/{\nN\ns/\\\\\\n//\nba\n}", b"a\\\n", b"a\\\n"),
        ("", b":a;N;$!ba;s/\\n/ /g", b"1\n2\n3\n", b"1 2 3\n"),
        ("", b":a\n$!{N\nba\n}\ns/\\n/+/g", b"1\n2\n3\n", b"1+2+3\n"),
        ("", b":a;$!{N;ba};s/\\n/+/g", b"1\n2\n3\n", b"1+2+3\n"),
        ("", b"/a/{s/a/b/;bx};s/$/!/\n:x", b"a\nc\n", b"b\nc!\n"),
        ("", b"$!b;s/^/L/", b"1\n2\n", b"1\nL2\n"),
        ("", b":a;s/^.$/0&/;ta", b"5\n", b"05\n"),
        ("", b"/a/!b;s/$/!/", b"a\nc\n", b"a!\nc\n"),
        ("", b"{:a;s/x/y/;ta}", b"xx\n", b"yy\n"),
        ("", b" : a b ; s/x/y/ ; t a b ; p", b"xx\n", b"yy\nyy\n"),
        ("", b"{:a};ba;:b", b"", b""),
        ("", b"/^$/!{H;$!d};x;s/\\n/ /g", b"a\nb\n\nc\n", b" a b\n c\n"),
        ("", b"r two", b"a\n", b"a\n1\n2\n"),
        ("", b"r none", b"a\n", b"a\n"),
        ("", b"a\\\nT\nr two", b"a\n", b"a\nT\n1\n2\n"),
        ("", b"r two\na\\\nT", b"a\n", b"a\n1\n2\nT\n"),
        ("", b"r two\nN", b"a\nb\n", b"1\n2\na\nb\n"),
        ("", b"r two\nn", b"a\nb\n", b"a\n1\n2\nb\n"),
        ("", b"r two\nd", b"a\nb\n", b"1\n2\n1\n2\n"),
        ("", b"r two\nq", b"a\nb\n", b"a\n1\n2\n"),
        ("n", b"$r two", b"a\nb\n", b"1\n2\n"),
        ("", b"r bare\na\\\nT", b"a\n", b"a\nxT\n"),
        ("", b"r two\nr bare\nr two", b"a\n", b"a\n1\n2\nx1\n2\n"),
        ("", b"r two;p", b"a\n", b"a\n"),
        ("", b"{r two\n}", b"a\n", b"a\n1\n2\n"),
        ("", b"r  two", b"a\n", b"a\nspace\n"),
        ("", b"r two\nc\\\nT", b"a\n", b"T\n1\n2\n"),
        ("", b"r two\nN\nN", b"a\nb\n", b"1\n2\na\nb\n"),
        ("", b"/a/r two\n$!N\nP\nD", b"a\nb\n", b"1\n2\na\nb\n"),
        ("", b"N;2,3c\\\nT", b"1\n2\n", b"T\n"),
        ("", b"N;2,3c\\\nT", b"1\n2\n3\n", b"T\n3\n"),
        ("n", b"N;2,3c\\\nT", b"1\n2\n3\n", b"T\n"),
        ("", b"n;2,3c\\\nT", b"1\n2\n3\n4\n5\n", b"1\n3\nT\n4\n5\n"),
        ("", b"N;/2/,3c\\\nT", b"1\n2\n3\n2\n5\n", b"T\nT\n5\n"),
        ("", b"$b;2,9c\\\nT", b"1\n2\n3\n", b"1\nT\n3\n"),
        ("", b"3q;2,9c\\\nT", b"1\n2\n3\n4\n", b"1\n3\n"),
        ("", b"N;2,3!c\\\nT", b"1\n2\n3\n4\n5\n6\n", b"1\n2\nT\nT\n"),
        ("", b"s/,/\\\n/;/\\n/{P;D};1,9c\\\nT", b"1\na,b\n", b"a\nT\n"),
        ("", b"2,9{c\\\nT\n}", b"1\n2\n3\n", b"1\nT\nT\n"),
        ("", b"a\\\nA\n1,2c\\\nT", b"1\n2\n", b"A\nT\nA\n"),
    ];
    check(rows);
}

/// Rows of flags, script, input, output, and the files that are then different from
/// those of [`Memory::new`].
#[test]
fn writing_files() {
    type Row<'a> = (&'a str, &'a str, &'a str, &'a str, &'a [(&'a str, &'a str)]);
    let rows: &[Row] = &[
        ("", "w o", "a\nb\n", "a\nb\n", &[("o", "a\nb\n")]),
        ("n", "w o", "a\nb", "", &[("o", "a\nb\n")]),
        ("n", "/a/w o\n/b/w p", "a\nb\nab\n", "", &[("o", "a\nab\n"), ("p", "b\nab\n")]),
        ("", "w o\ns/a/x/w o", "a\nb\n", "x\nb\n", &[("o", "a\nx\nb\n")]),
        ("", "9w o", "a\n", "a\n", &[("o", "")]),
        ("", "w o", "", "", &[("o", "")]),
        ("", "w two", "a\n", "a\n", &[("two", "a\n")]),
        ("", "9w two", "", "", &[("two", "")]),
        ("", "q\nw o", "a\n", "a\n", &[("o", "")]),
        ("n", "s/a/b/w o", "aa\nc\n", "", &[("o", "ba\n")]),
        ("n", "s/a/b/gpw o", "aa\nc\n", "bb\n", &[("o", "bb\n")]),
        ("g", "s/a/b/w o", "aa\n", "bb\n", &[("o", "bb\n")]),
        ("", "s/a/b/w o;p", "a\n", "b\n", &[("o;p", "b\n")]),
        ("", "w o p }", "a\n", "a\n", &[("o p }", "a\n")]),
        ("", "w\to", "a\n", "a\n", &[("o", "a\n")]),
        ("", "2{w o\n}", "a\nb\n", "a\nb\n", &[("o", "b\n")]),
        ("n", "N;w o", "a\nb\nc\n", "", &[("o", "a\nb\n")]),
        ("", "w o\nr o", "a\nb\n", "a\na\nb\na\nb\n", &[("o", "a\nb\n")]),
        ("", "w two\nd\nr two", "a\n", "", &[("two", "a\n")]),
        ("", "r two\nw two", "a\n", "a\na\n", &[("two", "a\n")]),
        ("n", "h;G;w o\nx;w o", "a\n", "", &[("o", "a\na\na\n")]),
        ("", "w o", "a\nb", "a\nb\n", &[("o", "a\nb\n")]),
        ("", "/z/w o", "a\n", "a\n", &[("o", "")]),
        ("", "w o", "", "", &[("o", "")]),
        ("", "w o\ns/a/b/w o", "a\nc\n", "b\nc\n", &[("o", "a\nb\nc\n")]),
        ("", "s/a/b/pw o", "a\n", "b\nb\n", &[("o", "b\n")]),
        ("", "s/a/b/gpw o\nw o", "aa\n", "bb\nbb\n", &[("o", "bb\nbb\n")]),
        ("", "N;w o", "1\n2\n", "1\n2\n", &[("o", "1\n2\n")]),
        ("", "N;w o", "1\n", "1\n", &[("o", "")]),
        ("", "w o\nd", "1\n", "", &[("o", "1\n")]),
        ("", "1,2w o", "1\n2\n3\n", "1\n2\n3\n", &[("o", "1\n2\n")]),
        ("", "{w o\n}", "1\n", "1\n", &[("o", "1\n")]),
        ("", "s/a/b/w o;p", "a\n", "b\n", &[("o;p", "b\n")]),
        ("", "w o\nr o", "a\nb\n", "a\na\nb\na\nb\n", &[("o", "a\nb\n")]),
        ("", "/b/w o\n$!N;P;D", "a\nb\nc\n", "a\nb\nc\n", &[("o", "b\n")]),
        ("", "w o\nq", "a\nb\n", "a\n", &[("o", "a\n")]),
        ("n", "1w o\n1w p\n2w o", "a\nb\n", "", &[("o", "a\nb\n"), ("p", "a\n")]),
    ];
    for (flags, script, input, output, files) in rows {
        let mut expected = Memory::new();
        for (name, data) in *files {
            expected.set(name, data.as_bytes());
        }
        let mut memory = Memory::new();
        let written = run_with(flags, script.as_bytes(), input.as_bytes(), &mut memory, None);
        let written = written.unwrap_or_else(|err| panic!("{script:?}: {err}"));
        assert_eq!(String::from_utf8_lossy(&written), *output, "{script:?}");
        memory.files.sort();
        expected.files.sort();
        assert_eq!(memory.files, expected.files, "{script:?}");
    }
}

#[test]
fn files_that_fail() {
    for (script, result, reads) in [
        ("p\nw bad", "bad: refused", 0),
        ("s/a/b/w bad", "bad: refused", 0),
        ("p\nw full", "full: no room", 1),
        ("s/a/b/w full", "full: no room", 1),
    ] {
        let script = Script::parse(script.as_bytes(), Options::default()).unwrap();
        let mut written = Written { bytes: Vec::new(), limit: 100 };
        let mut input = Endless { left: 9 };
        let ended = script.run(&mut input, &mut written, &mut Memory::new());
        assert_eq!(ended.unwrap_err().to_string(), result);
        assert_eq!(9 - input.left, reads);
    }
}

#[test]
fn number_of_files() {
    let script = |count| (0..count).map(|n| format!("w {n}\nw 0\n")).collect::<String>();
    check_errors(&[(&script(120), "none"), (&script(121), "line 241: too many files")]);
}

#[test]
fn run_again() {
    let script = Script::parse(b"2,/x/d", Options::default()).unwrap();
    for _ in 0..2 {
        let mut written = Written { bytes: Vec::new(), limit: 100 };
        script.run(&mut Input { rest: b"a\nb\nc\n" }, &mut written, &mut Memory::new()).unwrap();
        assert_eq!(written.bytes, b"a\n");
    }
}

/// Lines `a` without end, where asking for the last is an error, as is reading more
/// than `left`.
struct Endless {
    left: usize,
}

impl Lines for Endless {
    fn next_line(&mut self) -> Result<Option<&[u8]>, Error> {
        self.left = self.left.checked_sub(1).ok_or_else(|| Error::new("read on"))?;
        Ok(Some(b"a"))
    }

    fn is_last(&mut self) -> Result<bool, Error> {
        Err(Error::new("looked ahead"))
    }
}

#[test]
fn reads_no_further_than_needed() {
    for (script, result) in [
        ("2q", "a\na\n"),
        ("1,2c\\\nx", "looked ahead: "),
        ("p", "read on: a\na\na\na\n"),
        ("$p", "looked ahead: "),
        ("2,$p", "read on: a\na\na\n"),
        ("n", "looked ahead: "),
        ("N", "looked ahead: "),
        ("G;x;2q", "\na\n\n"),
    ] {
        let script = Script::parse(script.as_bytes(), Options::default()).unwrap();
        let mut written = Written { bytes: Vec::new(), limit: 100 };
        let ended = script.run(&mut Endless { left: 2 }, &mut written, &mut Memory::new());
        let error = ended.map_or_else(|err| format!("{err}: "), |()| String::new());
        assert_eq!(error + &String::from_utf8_lossy(&written.bytes), result);
    }
}

#[test]
fn long_lines() {
    let len = if cfg!(miri) { 300 } else { 100_000 };
    let line = "ab".repeat(len / 2);
    let input = format!("{line}\n{line}");
    let twice = |line: &str| format!("{line}\n{line}\n");
    check(&[
        ("", "", &input, &twice(&line)),
        ("", "s/b/c/g", &input, &twice(&"ac".repeat(len / 2))),
        ("", "s/x*/-/g", &input, &twice(&("-a-b".repeat(len / 2) + "-"))),
        ("", "y/ab/ba/", &input, &twice(&"ba".repeat(len / 2))),
        ("", "s/.*/<&>/", &input, &twice(&format!("<{line}>"))),
        ("n", "$s/b$/&/p", &input, &format!("{line}\n")),
    ]);
    let text = format!("a\\\n{line}");
    check(&[("n", &*text, "a", &format!("{line}\n"))]);
    let deep = "{".repeat(len) + "p" + &"}".repeat(len);
    check(&[("n", &*deep, "a", "a\n")]);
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

    /// A script that is right, with branches both ways to three labels.
    fn script(&mut self) -> String {
        let (mut script, mut labels) = (String::new(), 0);
        self.commands(2, &mut labels, &mut script);
        for label in labels..3 {
            script += &format!("\n:{label}");
        }
        script
    }

    /// Some commands, in up to `depth` blocks, and maybe the next of the `labels`.
    fn commands(&mut self, depth: usize, labels: &mut usize, script: &mut String) {
        const SPACES: [&str; 8] = ["g", "G", "h", "H", "x", "N", "D", "P"];
        const BRANCHES: [&str; 8] = ["b0", "b1", "b2", "t0", "t1", "t2", "b", "t"];
        const ADDRESSES: [&str; 8] = ["1", "2", "3", "$", "0", "/a/", "/^$/", r"\,b|c,"];
        const EXPRESSIONS: [&str; 8] = ["a", "x*", "^", "$", "(a)|b", ".", r"\n", "[^a]+"];
        const REPLACEMENTS: [&str; 6] = ["", "&-&", r"\1x", "\\\n", r"\/", "é"];
        for _ in 0..self.below(5) {
            if *labels < 3 && self.below(6) == 0 {
                *script += &format!("\n:{labels}\n");
                *labels += 1;
            }
            script.push_str(self.pick(&["", " ", "\t"]));
            let addresses = self.below(3);
            if addresses > 0 {
                script.push_str(self.pick(&ADDRESSES));
            }
            if addresses > 1 {
                script.push_str(self.pick(&[",", " , "]));
                script.push_str(self.pick(&ADDRESSES));
            }
            script.push_str(self.pick(&["", "", "!", " ! "]));
            let one = ["r o", "r two", "=", "q", "a\\\nx\\\n y", "i\\\n\\ z"];
            match self.below(if depth > 0 { 8 } else { 7 }) {
                0 if addresses < 2 => script.push_str(self.pick(&one)),
                0 | 1 => script.push_str(self.pick(&["p", "d", "n", "c\\\nw", "w o"])),
                2 => script.push_str(self.pick(&["y/ab/ba/", r"y,\n\,,;b,", "y/é/a/"])),
                3 => {
                    let expression = self.pick(&EXPRESSIONS);
                    let replacement = self.pick(&REPLACEMENTS);
                    *script += &format!("s/{expression}/{replacement}/");
                    script.push_str(self.pick(&["", "g", "p", "gp", "w o", "pw two"]));
                }
                4 | 5 => script.push_str(self.pick(&SPACES)),
                6 => script.push_str(self.pick(&BRANCHES)),
                _ => {
                    script.push('{');
                    self.commands(depth - 1, labels, script);
                    script.push('}');
                }
            }
            script.push_str(self.pick(&["\n", "\n", "\n#}\n", "\n;"]));
        }
    }
}

/// What a script of the fuzz may do before it counts as one that loops for ever.
const WORK: usize = 2_000;

const FUZZ_INPUT: &[u8] = b"a\nabc\n\nb,c\xff\na";

#[test]
fn any_bytes_are_safe() {
    const LIKELY: &[u8] = b"123$/\\,!{};#\n pdqnsyaic=/abg/&(*[^.\xffgGhHxNDPbt:rw";
    let mut random = Random(0x9e37_79b9_7f4a_7c15);
    let mut right = 0;
    for round in 0..if cfg!(miri) { 200 } else { 100_000 } {
        let script: Vec<u8> = (0..random.below(24))
            .map(|_| match round % 2 {
                0 => random.below(256) as u8,
                _ => LIKELY[random.below(LIKELY.len())],
            })
            .collect();
        right +=
            usize::from(run_with("", &script, FUZZ_INPUT, &mut Memory::new(), Some(WORK)).is_ok());
    }
    assert!(right > 0);
}

#[test]
fn right_scripts_run() {
    let mut random = Random(0x2545_f491_4f6c_dd1d);
    let rounds = if cfg!(miri) { 100 } else { 100_000 };
    let mut looping = 0;
    for _ in 0..rounds {
        let script = random.script();
        let flags = random.pick(&["", "n", "g", "gn"]);
        match run_with(flags, script.as_bytes(), FUZZ_INPUT, &mut Memory::new(), Some(WORK)) {
            Ok(_) => {}
            Err(err) if err.message() == TOO_MUCH_WORK => looping += 1,
            Err(err) => panic!("{script:?}: {err}"),
        }
    }
    assert!((1..rounds / 2).contains(&looping), "{looping}");
}
