//! Checks console output against a file of expected lines.

use std::{fs, path::Path};

/// The line after which the kernel reads its console.
const READY: &[u8] = b"console: ready";

/// The longest line kept.  A longer one is checked in pieces, so output
/// without newlines cannot use up memory.
const MAX_LINE: usize = 4096;

/// What the console output amounts to.
#[derive(Debug, PartialEq)]
pub enum Verdict {
    Pass,
    Panic,
}

/// Matches console output, in pieces of any size, against expected lines.
///
/// It passes when every expected line has appeared, in order, each inside a
/// line of its own.  It fails at a line that contains "panic" in any case.
pub struct Matcher {
    expected: Vec<String>,
    matched: usize,
    line: Vec<u8>,
    ready: bool,
    verdict: Option<Verdict>,
}

impl Matcher {
    /// Takes the expected lines from `text`.  Empty lines don't count, and
    /// there must be at least one other.
    pub fn new(text: &str) -> Result<Self, String> {
        let expected: Vec<_> =
            text.lines().filter(|line| !line.is_empty()).map(str::to_owned).collect();
        if expected.is_empty() {
            return Err("nothing expected".into());
        }
        Ok(Self { expected, matched: 0, line: Vec::new(), ready: false, verdict: None })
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
            self.ready |= contains(&self.line, READY);
            if contains(&self.line.to_ascii_lowercase(), b"panic") {
                self.verdict = Some(Verdict::Panic);
            } else if contains(&self.line, self.expected[self.matched].as_bytes()) {
                self.matched += 1;
                if self.matched == self.expected.len() {
                    self.verdict = Some(Verdict::Pass);
                }
            }
        }
        self.line.clear();
    }

    /// Whether the kernel has said it reads its console.
    pub fn ready(&self) -> bool {
        self.ready
    }

    pub fn verdict(&self) -> Option<&Verdict> {
        self.verdict.as_ref()
    }

    /// The first expected line that has not appeared.
    pub fn missing(&self) -> Option<&str> {
        self.expected.get(self.matched).map(String::as_str)
    }
}

fn contains(line: &[u8], part: &[u8]) -> bool {
    line.windows(part.len()).any(|window| window == part)
}

/// An expected-output file and the input that goes with it.
pub struct Script {
    pub matcher: Matcher,
    pub input: Option<Vec<u8>>,
}

impl Script {
    /// Reads `path`, and the file beside it with the extension `in` if there
    /// is one.
    pub fn load(path: &Path) -> Result<Self, String> {
        let error = |path: &Path, e: &dyn std::fmt::Display| format!("{}: {e}", path.display());
        let text = fs::read_to_string(path).map_err(|e| error(path, &e))?;
        let matcher = Matcher::new(&text).map_err(|e| error(path, &e))?;
        let input = path.with_extension("in");
        let input = if input.exists() {
            Some(fs::read(&input).map_err(|e| error(&input, &e))?)
        } else {
            None
        };
        Ok(Self { matcher, input })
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
        let output = b"x\r\none\r\nconsole: ready\r\ntwo\r\n";
        for split in 0..output.len() {
            let mut matcher = run("one\ntwo", &output[..split]);
            assert_eq!(matcher.verdict(), None);
            matcher.feed(&output[split..]);
            assert_eq!(matcher.verdict(), Some(&Verdict::Pass));
            assert!(matcher.ready());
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
    fn expecting_nothing_is_an_error() {
        assert!(Matcher::new("").is_err());
        assert!(Matcher::new("\n\r\n\n").is_err());
    }

    #[test]
    fn loads_the_input_beside_the_expected_file() {
        let dir = TestDir::new("expect");
        let path = dir.path().join("a.txt");
        fs::write(&path, "one\n").unwrap();
        assert_eq!(Script::load(&path).unwrap().input, None);
        fs::write(dir.path().join("a.in"), "ping\n").unwrap();
        assert_eq!(Script::load(&path).unwrap().input.unwrap(), b"ping\n");
        assert!(Script::load(&dir.path().join("missing.txt")).is_err());
    }
}
