//! `fmt`: lines of text, filled.

use alloc::vec::Vec;

use command::Error;

use crate::append;

/// What the flags say.
pub struct Options {
    /// The length of a line, with the text's own indent.
    pub length: usize,
    /// How far all is moved to the right.
    pub indent: usize,
    /// Whether short lines are joined.
    pub joins: bool,
    /// How far apart the tab stops are.
    pub tab: usize,
}

/// Takes lines, and gives filled ones.
pub struct Filler {
    options: Options,
    /// The line that isn't ended yet.
    line: Option<Line>,
}

struct Line {
    indent: usize,
    /// How long it is, without the blanks that may follow.
    length: usize,
    /// How many blanks the next word needs before it.
    gap: usize,
}

impl Filler {
    pub fn new(options: Options) -> Filler {
        Filler { options, line: None }
    }

    /// Add `line`, which has no newline, and write to `out` what is known of the result.
    pub fn add(&mut self, line: &[u8], out: &mut Vec<u8>) -> Result<(), Error> {
        let is_blank = |byte: &u8| matches!(byte, b' ' | b'\t');
        let blanks = line.iter().take_while(|byte| is_blank(byte));
        let indent = blanks.fold(0, |column, byte| match byte {
            b'\t' => (column / self.options.tab + 1) * self.options.tab,
            _ => column + 1,
        });
        let mut words = line.split(is_blank).filter(|word| !word.is_empty()).peekable();
        if words.peek().is_none() {
            self.end(out)?;
            return append(out, b"\n");
        }
        let mut can_join = self.options.joins;
        for word in words {
            self.add_word(word, indent, can_join, out)?;
            can_join = true;
        }
        Ok(())
    }

    fn add_word(
        &mut self,
        word: &[u8],
        indent: usize,
        can_join: bool,
        out: &mut Vec<u8>,
    ) -> Result<(), Error> {
        let width = width(word);
        let line = self.line.as_ref().filter(|line| can_join && line.indent == indent);
        let place = line.map(|line| (line.gap, line.length + line.gap + width));
        let length = match place.filter(|&(_, length)| length <= self.options.length) {
            Some((gap, length)) => {
                append(out, &b"  "[..gap])?;
                length
            }
            None => {
                self.end(out)?;
                let column = self.options.indent + indent;
                for _ in 0..column / self.options.tab {
                    append(out, b"\t")?;
                }
                for _ in 0..column % self.options.tab {
                    append(out, b" ")?;
                }
                indent + width
            }
        };
        self.line = Some(Line { indent, length, gap: gap_after(word) });
        append(out, word)
    }

    /// End the last line, at the end of a file.
    pub fn end(&mut self, out: &mut Vec<u8>) -> Result<(), Error> {
        if self.line.take().is_some() { append(out, b"\n") } else { Ok(()) }
    }
}

/// How many characters `word` has.  A byte that is no part of one counts like one.
fn width(word: &[u8]) -> usize {
    word.utf8_chunks().map(|chunk| chunk.valid().chars().count() + chunk.invalid().len()).sum()
}

/// How many blanks follow `word`: two after the end of a sentence, but not after an abbreviation.
fn gap_after(word: &[u8]) -> usize {
    let is_short = word.len() < 2 || word.len() < 4 && word[0].is_ascii_uppercase();
    let is_end = matches!(word.last(), Some(b'.' | b'!' | b'?'));
    if is_end && !is_short { 2 } else { 1 }
}

#[cfg(test)]
mod tests {
    use alloc::string::String;
    use alloc::vec::Vec;

    use super::{Filler, Options};

    fn fill(length: usize, indent: usize, joins: bool, text: &str) -> String {
        let mut filler = Filler::new(Options { length, indent, joins, tab: 8 });
        let mut out = Vec::new();
        for line in text.lines() {
            filler.add(line.as_bytes(), &mut out).expect("room");
        }
        filler.end(&mut out).expect("room");
        String::from_utf8(out).expect("text")
    }

    #[test]
    fn lines_are_filled() {
        for (length, text, wanted) in [
            (10, "aa bb cc dd ee", "aa bb cc\ndd ee\n"),
            (10, "aaaa bbbbb cc", "aaaa bbbbb\ncc\n"),
            (9, "aaaa bbbbb cc", "aaaa\nbbbbb cc\n"),
            (70, "a\nb  \t c\n", "a b c\n"),
            (3, "abcdef gh i", "abcdef\ngh\ni\n"),
            (70, "", ""),
            (70, "\n \n\na\n\n", "\n\n\na\n\n"),
            (5, "ééé é éé", "ééé é\néé\n"),
        ] {
            assert_eq!(fill(length, 0, true, text), wanted, "{text:?}");
        }
    }

    #[test]
    fn another_indent_begins_a_line() {
        assert_eq!(fill(70, 0, true, "a\n  b\n  c\nd\n"), "a\n  b c\nd\n");
        assert_eq!(fill(70, 0, true, "\ta\n        b\n  \t c"), "\ta b\n\t c\n");
        assert_eq!(fill(10, 0, true, "    aa bb cc"), "    aa bb\n    cc\n");
        assert_eq!(fill(10, 5, true, "    aa bb cc"), "\t aa bb\n\t cc\n");
    }

    #[test]
    fn sentences_are_set_apart() {
        let text = "One. two! three? Mr. X a. I. no... Dr.\nend";
        assert_eq!(fill(70, 0, true, text), "One.  two!  three?  Mr. X a.  I. no...  Dr. end\n");
        assert_eq!(fill(7, 0, true, "one. bb"), "one.\nbb\n");
        assert_eq!(fill(8, 0, true, "one. bb"), "one.  bb\n");
    }

    #[test]
    fn short_lines_can_stay() {
        assert_eq!(fill(5, 0, false, "a\nb\naa bb cc\nd"), "a\nb\naa bb\ncc\nd\n");
    }

    #[test]
    fn what_is_formatted_stays() {
        let text =
            "Some words. And others, that are long enough!\n  indented ones\n\n\tand more of it";
        for length in 1..60 {
            let once = fill(length, 0, true, text);
            assert_eq!(fill(length, 0, true, &once), once, "{length}");
        }
    }
}
