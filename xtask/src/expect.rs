//! Checks console output against a file of expected lines, and answers it with
//! keys.  The files are those `spike/boot-check.sh` reads.

use std::{fs, path::Path};

/// The first line the kernel prints on every boot.
const STARTED: &[u8] = b"main9: started";

/// The longest line kept.  A longer one is checked in pieces, so output
/// without newlines cannot use up memory.
const MAX_LINE: usize = 4096;

/// What the console output amounts to.
#[derive(Debug, PartialEq)]
pub enum Verdict {
    Pass,
    Panic,
    /// This text appeared where it must not.
    Unwanted(String),
    /// The board reset and booted again.
    Restart,
}

/// Decodes the escapes of printf's `%b`.  Any other backslash stands for itself.
fn unescape(text: &str) -> Vec<u8> {
    let mut bytes = Vec::new();
    let mut rest = text.as_bytes();
    while let [first, after @ ..] = rest {
        rest = after;
        if *first != b'\\' {
            bytes.push(*first);
            continue;
        }
        let byte = match rest.first() {
            Some(b'0'..=b'7') => {
                let most = if rest[0] == b'0' { 4 } else { 3 };
                let len = rest.iter().take(most).take_while(|b| matches!(b, b'0'..=b'7')).count();
                let value =
                    rest[..len].iter().fold(0u32, |n, digit| n * 8 + u32::from(digit - b'0'));
                bytes.push(value as u8);
                rest = &rest[len..];
                continue;
            }
            Some(b'\\') => b'\\',
            Some(b'a') => 0x07,
            Some(b'b') => 0x08,
            Some(b't') => b'\t',
            Some(b'n') => b'\n',
            Some(b'v') => 0x0b,
            Some(b'f') => 0x0c,
            Some(b'r') => b'\r',
            Some(b'c') => return bytes,
            _ => {
                bytes.push(b'\\');
                continue;
            }
        };
        bytes.push(byte);
        rest = &rest[1..];
    }
    bytes
}

/// A text to look for inside a line, as the file has it and decoded.
struct Pattern {
    source: String,
    bytes: Vec<u8>,
}

impl Pattern {
    /// Newlines at the end of the text don't count.
    fn new(source: &str) -> Result<Self, String> {
        let mut bytes = unescape(source);
        while bytes.last() == Some(&b'\n') {
            bytes.pop();
        }
        if bytes.is_empty() || bytes.contains(&b'\n') {
            return Err(format!("not text inside one line: {source:?}"));
        }
        Ok(Self { source: source.to_owned(), bytes })
    }

    fn is_in(&self, line: &[u8]) -> bool {
        contains(line, &self.bytes)
    }
}

/// An expected line, and what must not appear after the one before it, up to
/// and including this one.
struct Expected {
    wanted: Pattern,
    unwanted: Vec<Pattern>,
}

/// Matches console output, in pieces of any size, against expected lines.
///
/// It passes when every expected line has appeared, in order, each inside a
/// line of its own.  It fails at a line that contains "panic" in any case, at
/// an unwanted text, and when the kernel starts for a second time.
pub struct Matcher {
    expected: Vec<Expected>,

    /// What must not appear anywhere before the verdict.
    never: Vec<Pattern>,
    matched: usize,
    line: Vec<u8>,
    started: bool,
    verdict: Option<Verdict>,
}

impl Matcher {
    /// Takes the expected lines from `text`, with the escapes of printf's `%b`.
    /// One that starts with `!` is unwanted before the next that doesn't, which
    /// there must be.  One that starts with `!!` is unwanted from the start to the last
    /// expected line, wherever it stands.  Empty lines don't count.
    pub fn new(text: &str) -> Result<Self, String> {
        let mut expected = Vec::new();
        let mut never = Vec::new();
        let mut unwanted = Vec::new();
        for line in text.lines().filter(|line| !line.is_empty()) {
            if let Some(line) = line.strip_prefix("!!") {
                never.push(Pattern::new(line)?);
            } else if let Some(line) = line.strip_prefix('!') {
                unwanted.push(Pattern::new(line)?);
            } else {
                let wanted = Pattern::new(line)?;
                expected.push(Expected { wanted, unwanted: std::mem::take(&mut unwanted) });
            }
        }
        if expected.is_empty() {
            return Err("nothing expected".into());
        }
        if let Some(pattern) = unwanted.first() {
            return Err(format!("no line after !{}", pattern.source));
        }
        Ok(Self { expected, never, matched: 0, line: Vec::new(), started: false, verdict: None })
    }

    /// Adds output from the console.  Nothing after the verdict counts.
    pub fn feed(&mut self, bytes: &[u8]) {
        for &byte in bytes {
            if byte != b'\n' {
                self.line.push(byte);
            }
            if byte == b'\n' || self.line.len() == MAX_LINE {
                self.end_line();
            }
        }
    }

    /// Checks the current line as it stands.
    pub fn end_line(&mut self) {
        if self.verdict.is_none() {
            let expected = &self.expected[self.matched];
            if contains(&self.line.to_ascii_lowercase(), b"panic") {
                self.verdict = Some(Verdict::Panic);
            } else if self.started && contains(&self.line, STARTED) {
                self.verdict = Some(Verdict::Restart);
            } else if let Some(pattern) =
                self.never.iter().chain(&expected.unwanted).find(|p| p.is_in(&self.line))
            {
                self.verdict = Some(Verdict::Unwanted(pattern.source.clone()));
            } else if expected.wanted.is_in(&self.line) {
                self.matched += 1;
                if self.matched == self.expected.len() {
                    self.verdict = Some(Verdict::Pass);
                }
            }
        }
        self.started |= contains(&self.line, STARTED);
        self.line.clear();
    }

    pub fn verdict(&self) -> Option<&Verdict> {
        self.verdict.as_ref()
    }

    /// The first expected line that has not appeared, as the file has it.
    pub fn missing(&self) -> Option<&str> {
        self.expected.get(self.matched).map(|expected| expected.wanted.source.as_str())
    }
}

fn contains(line: &[u8], part: &[u8]) -> bool {
    line.windows(part.len()).any(|window| window == part)
}

/// Finds the end of the line that contains an answer, so that output from
/// before it can be left out.
pub struct Answer {
    text: &'static str,
    line: Vec<u8>,
}

impl Answer {
    pub fn new(text: &'static str) -> Self {
        Self { text, line: Vec::new() }
    }

    /// Adds output from the console.  Returns the output that follows the
    /// answer's line, once it has appeared.
    pub fn feed<'a>(&mut self, bytes: &'a [u8]) -> Option<&'a [u8]> {
        for (i, &byte) in bytes.iter().enumerate() {
            self.line.push(byte);
            if byte == b'\n' || self.line.len() == MAX_LINE {
                let found = contains(&self.line, self.text.as_bytes());
                self.line.clear();
                if found {
                    return Some(&bytes[i + 1..]);
                }
            }
        }
        None
    }
}

/// Keys to type once a line that ends with `text` has been printed.
struct Step {
    text: Vec<u8>,
    keys: Vec<u8>,
    is_due: bool,
}

/// Answers console output, in pieces of any size, with keys.
///
/// The steps are taken in order, each once.  A step whose text was printed
/// before the keys of the one before it were typed is due at once.
struct Typist {
    steps: Vec<Step>,
    typed: usize,
    /// The end of the current line, as much as the longest text needs.
    tail: Vec<u8>,
    tail_len: usize,
}

impl Typist {
    /// Takes the steps from `text`, a line each: the text to wait for, a `|`,
    /// and the keys, with the escapes of printf's `%b`.  Empty lines don't
    /// count.
    fn new(text: &str) -> Result<Self, String> {
        let steps = text
            .lines()
            .filter(|line| !line.is_empty())
            .map(|line| {
                let (text, keys) =
                    line.split_once('|').ok_or_else(|| format!("no | in: {line:?}"))?;
                Ok(Step { text: text.into(), keys: unescape(keys), is_due: false })
            })
            .collect::<Result<Vec<_>, String>>()?;
        let tail_len = steps.iter().map(|step| step.text.len()).max().unwrap_or(0) + 1;
        Ok(Self { steps, typed: 0, tail: Vec::new(), tail_len })
    }

    /// Adds output from the console.  Returns the keys to type now.
    fn feed(&mut self, bytes: &[u8]) -> Vec<u8> {
        for &byte in bytes {
            if byte == b'\n' {
                self.end_line();
                continue;
            }
            if self.tail.len() == self.tail_len {
                self.tail.remove(0);
            }
            self.tail.push(byte);
        }
        let mut keys = Vec::new();
        while let Some(step) = self.steps.get(self.typed).filter(|step| step.is_due) {
            keys.extend_from_slice(&step.keys);
            self.typed += 1;
        }
        keys
    }

    fn end_line(&mut self) {
        let line = self.tail.strip_suffix(b"\r").unwrap_or(&self.tail);
        for step in &mut self.steps[self.typed..] {
            step.is_due |= line.ends_with(&step.text);
        }
        self.tail.clear();
    }
}

/// An expected-output file and the keys that go with it.
pub struct Script {
    pub matcher: Matcher,
    typist: Typist,
}

impl Script {
    /// Reads `path`, and the file beside it with the extension `in` if there
    /// is one.
    pub fn load(path: &Path) -> Result<Self, String> {
        let error = |path: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
        let text = fs::read_to_string(path).map_err(|e| error(path, &e))?;
        let matcher = Matcher::new(&text).map_err(|e| error(path, &e))?;
        let input = path.with_extension("in");
        let text = if input.exists() {
            fs::read_to_string(&input).map_err(|e| error(&input, &e))?
        } else {
            String::new()
        };
        let typist = Typist::new(&text).map_err(|e| error(&input, &e))?;
        Ok(Self { matcher, typist })
    }

    /// Adds output from the console.  Returns the keys to type now, which are
    /// none once there is a verdict.
    pub fn feed(&mut self, bytes: &[u8]) -> Vec<u8> {
        self.matcher.feed(bytes);
        let keys = self.typist.feed(bytes);
        if self.matcher.verdict().is_some() { Vec::new() } else { keys }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::testdir::TestDir;

    fn run(expected: &str, output: &[u8]) -> Matcher {
        let mut matcher = Matcher::new(expected).unwrap();
        matcher.feed(output);
        matcher
    }

    #[test]
    fn passes_when_all_lines_appear_in_order() {
        let matcher = run("one\n\ntwo\r\n", b"boot\r\n[1] one.\r\nother\ntwo\n");
        assert_eq!(matcher.verdict(), Some(&Verdict::Pass));
        assert_eq!(matcher.missing(), None);
    }

    #[test]
    fn output_can_be_split_anywhere() {
        let output = b"x\r\none\r\nother\r\ntwo\r\n";
        for split in 0..output.len() {
            let mut matcher = run("one\ntwo", &output[..split]);
            assert_eq!(matcher.verdict(), None);
            matcher.feed(&output[split..]);
            assert_eq!(matcher.verdict(), Some(&Verdict::Pass));
        }
    }

    #[test]
    fn reports_the_missing_line() {
        assert_eq!(run("one\ntwo", b"two\none\n").missing(), Some("two"));
        assert_eq!(run("one\ntwo", b"one two\n").missing(), Some("two"));
        assert_eq!(run("one\none", b"one\n").missing(), Some("one"));
        assert_eq!(run("one", b"").verdict(), None);
    }

    #[test]
    fn a_panic_fails_in_any_case() {
        for output in [&b"one\nPANIC at\ntwo\n"[..], b"kernel Panic\n", b"one\ntwo panic\n"] {
            assert_eq!(run("one\ntwo", output).verdict(), Some(&Verdict::Panic));
        }
        assert_eq!(run("one", b"one\npanic\n").verdict(), Some(&Verdict::Pass));
    }

    #[test]
    fn a_second_start_fails() {
        let expected = "main9: started\ntwo";
        let matcher = run(expected, b"main9: started\nfirmware\nmain9: started\ntwo\n");
        assert_eq!(matcher.verdict(), Some(&Verdict::Restart));
        assert_eq!(matcher.missing(), Some("two"));
        assert_eq!(run(expected, b"main9: started\ntwo\n").verdict(), Some(&Verdict::Pass));
    }

    #[test]
    fn a_text_can_be_unwanted_for_the_whole_boot() {
        let expected = "one\n!!bad\ntwo\nthree";
        for output in ["bad\none\n", "one\nbad\n", "one\ntwo\nbad\n", "one\ntwo\nthree bad\n"] {
            let matcher = run(expected, output.as_bytes());
            assert_eq!(matcher.verdict(), Some(&Verdict::Unwanted("bad".into())), "{output}");
        }
        assert_eq!(run(expected, b"one\ntwo\nthree\nbad\n").verdict(), Some(&Verdict::Pass));
    }

    #[test]
    fn an_unfinished_line_counts_when_ended() {
        let mut matcher = run("one", b"one");
        assert_eq!(matcher.verdict(), None);
        matcher.end_line();
        assert_eq!(matcher.verdict(), Some(&Verdict::Pass));
    }

    #[test]
    fn endless_lines_are_bounded() {
        let mut matcher = run("one", &[b'x'; 3 * MAX_LINE + 5]);
        assert_eq!(matcher.line.len(), 5);
        matcher.feed(b"\none\n");
        assert_eq!(matcher.verdict(), Some(&Verdict::Pass));
    }

    #[test]
    fn an_answer_splits_the_output() {
        let output = b"old\r\necho: console: resetting\r\nnew\r\n";
        assert_eq!(Answer::new("resetting").feed(output), Some(&b"new\r\n"[..]));
        assert_eq!(Answer::new("other").feed(output), None);
        for split in 0..=output.len() {
            let mut answer = Answer::new("resetting");
            let rest = match answer.feed(&output[..split]) {
                Some(rest) => [rest, &output[split..]].concat(),
                None => answer.feed(&output[split..]).unwrap().to_vec(),
            };
            assert_eq!(rest, b"new\r\n", "{split}");
        }
    }

    #[test]
    fn expecting_nothing_is_an_error() {
        assert!(Matcher::new("").is_err());
        assert!(Matcher::new("\n\r\n\n").is_err());
    }

    #[test]
    fn escapes_are_those_of_printf() {
        for (text, bytes) in [
            (r"a\0010 \0003", &b"a\x08 \x03"[..]),
            (r"\0177\00101\r\n\\n", b"\x7f\x081\r\n\\n"),
            (r"\0\08\101\0377", b"\0\x008A\xff"),
            (r"\a\b\t\v\f", b"\x07\x08\t\x0b\x0c"),
            (r"a\qb\x41\e\", b"a\\qb\\x41\\e\\"),
            (r"a\cb", b"a"),
            ("é|!", "é|!".as_bytes()),
        ] {
            assert_eq!(unescape(text), bytes, "{text}");
        }
    }

    #[test]
    fn control_characters_match_inside_a_line() {
        let expected = "xy\\0010 \\0010\nend\\r\none\\n";
        let output = b"xy\r\nxy\x08 \x08\r\nend.\r\nend\r\none\r\n";
        assert_eq!(run(expected, output).verdict(), Some(&Verdict::Pass));
        assert_eq!(run(expected, &output[4..14]).missing(), Some("end\\r"));
        assert!(Matcher::new("a\\nb").is_err());
        assert!(Matcher::new("\\n").is_err());
    }

    #[test]
    fn an_unwanted_text_fails_up_to_the_next_match() {
        let expected = "one\n!sh\\0010\n!no\ntwo\nthree";
        let unwanted = |text: &str| Some(Verdict::Unwanted(text.into()));
        for (output, verdict) in [
            (&b"one\ntwo\nthree\n"[..], Some(Verdict::Pass)),
            (b"sh\x08 no\none\nsh\ntwo\nsh\x08 no\nthree\n", Some(Verdict::Pass)),
            (b"one no\ntwo\nthree\n", Some(Verdict::Pass)),
            (b"one\n[sh\x08]\ntwo\nthree\n", unwanted("sh\\0010")),
            (b"one\nno\ntwo\nthree\n", unwanted("no")),
            (b"one\ntwo no\nthree\n", unwanted("no")),
        ] {
            for split in 0..=output.len() {
                let mut matcher = run(expected, &output[..split]);
                matcher.feed(&output[split..]);
                assert_eq!(matcher.verdict(), verdict.as_ref(), "{split}");
            }
        }
    }

    #[test]
    fn an_unwanted_text_needs_a_line_after_it_but_none_before() {
        assert_eq!(run("!no\none", b"x\none\n").verdict(), Some(&Verdict::Pass));
        let matcher = run("!no\none", b"no\none\n");
        assert_eq!(matcher.verdict(), Some(&Verdict::Unwanted("no".into())));
        for bad in ["one\n!no", "!no", "!\none"] {
            assert!(Matcher::new(bad).is_err(), "{bad}");
        }
    }

    #[test]
    fn keys_follow_the_newline_of_their_line() {
        let mut typist = Typist::new("type a|a\\r\n\ntype b|b|\\0003").unwrap();
        for (output, keys) in [
            (&b"type a, then\r\n"[..], &b""[..]),
            (b"now type a", b""),
            (b"\r", b""),
            (b"\n", b"a\r"),
            (b"type a\r\n", b""),
            (b"type b\n", b"b|\x03"),
            (b"type a\r\ntype b\r\n", b""),
        ] {
            assert_eq!(typist.feed(output), keys, "{output:?}");
        }
        assert!(Typist::new("no keys").is_err());
    }

    #[test]
    fn keys_are_typed_in_the_order_of_the_steps() {
        let output = b"two\r\nx\r\none\r\nthree\r\n";
        for split in 0..=output.len() {
            let mut typist = Typist::new("one|1\ntwo|2\nthree|3").unwrap();
            assert_eq!(typist.feed(&output[..5]), b"");
            let mut typist = Typist::new("one|1\ntwo|2\nthree|3").unwrap();
            let keys = [typist.feed(&output[..split]), typist.feed(&output[split..])].concat();
            assert_eq!(keys, b"123", "{split}");
        }
    }

    #[test]
    fn a_long_line_keeps_only_its_end() {
        let mut typist = Typist::new("one|1").unwrap();
        assert_eq!(typist.feed(&[b'x'; MAX_LINE]), b"");
        assert_eq!(typist.tail.len(), 4);
        assert_eq!(typist.feed(b"one\r\n"), b"1");
    }

    #[test]
    fn loads_the_keys_beside_the_expected_file() {
        let dir = TestDir::new("expect");
        let path = dir.path().join("a.txt");
        fs::write(&path, "one\ntwo\n").unwrap();
        assert_eq!(Script::load(&path).unwrap().feed(b"one\n"), b"");
        fs::write(dir.path().join("a.in"), "one|ping\\n\n").unwrap();
        assert_eq!(Script::load(&path).unwrap().feed(b"one\n"), b"ping\n");
        assert_eq!(Script::load(&path).unwrap().feed(b"one\ntwo\n"), b"");
        fs::write(dir.path().join("a.in"), "ping\n").unwrap();
        assert!(Script::load(&path).is_err());
        assert!(Script::load(&dir.path().join("missing.txt")).is_err());
    }

    /// Feeds `text` as a line of its own and returns the keys it gets.
    fn print(script: &mut Script, text: &[u8]) -> Vec<u8> {
        assert_eq!(script.feed(text), b"");
        script.feed(b"\r\n")
    }

    #[test]
    fn the_files_of_the_boot_check_pass() {
        let dir = Path::new(env!("CARGO_MANIFEST_DIR")).join("../spike/boot-expect");
        for machine in [
            "raspi4b",
            "raspi4b-sd",
            "virt-core",
            "virt-diskfs",
            "virt-modules",
            "virt-texts",
            "virt-tail",
            "virt-typed",
            "virt-8g",
        ] {
            let path = dir.join(machine).with_extension("txt");
            let mut script = Script::load(&path).unwrap();
            let Script { matcher, typist } = Script::load(&path).unwrap();
            let lines: Vec<_> = matcher.expected.iter().map(|e| &e.wanted.bytes).collect();
            assert!(!typist.steps.is_empty(), "{machine}");

            let mut steps = typist.steps.iter().peekable();
            for (i, line) in lines.iter().enumerate() {
                assert_eq!(script.matcher.verdict(), None, "{machine}");
                let mut keys = print(&mut script, line);
                while let Some(step) = steps.next_if(|_| !keys.is_empty()) {
                    assert_eq!(keys, step.keys, "{machine}");
                    keys.clear();
                    if let Some(next) = steps.peek()
                        && !lines[i + 1..].iter().any(|line| line.ends_with(&next.text))
                    {
                        keys = print(&mut script, &next.text);
                    }
                }
                assert_eq!(keys, b"", "{machine}");
            }
            assert_eq!(script.matcher.verdict(), Some(&Verdict::Pass), "{machine}");
            assert!(steps.next().is_none(), "{machine}");
        }
    }
}
