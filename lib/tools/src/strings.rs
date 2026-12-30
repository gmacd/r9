//! `strings`: the text in a file that is none.

use alloc::string::String;

use command::{ERR_NOMEM, Error};

use crate::runes::Decoder;

/// The characters in a string that has no other length given.
pub const LEAST: usize = 6;

/// The most characters on a line.
const LINE_LEN: usize = 70;

/// Finds the strings in a file.
pub struct Strings {
    /// The fewest characters of a string.
    least: usize,
    decoder: Decoder,
    /// How many bytes came.
    at: u64,
    run: Run,
}

/// Characters that follow one another and aren't printed yet.
#[derive(Default)]
struct Run {
    start: u64,
    text: String,
    count: usize,
    /// Whether they are enough for a string.
    is_string: bool,
}

impl Strings {
    pub fn new(least: usize) -> Strings {
        Strings { least, decoder: Decoder::default(), at: 0, run: Run::default() }
    }

    /// Look at the next `block`, and give `write` each line, without its newline: the offset of
    /// the text, the text, and whether it goes on.
    pub fn push(
        &mut self,
        block: &[u8],
        mut write: impl FnMut(u64, &str, bool),
    ) -> Result<(), Error> {
        let (at, run, least) = (&mut self.at, &mut self.run, self.least);
        let mut result = Ok(());
        self.decoder.push(block, |rune, bytes| {
            match rune.filter(|&rune| is_printed(rune)) {
                Some(rune) if result.is_ok() => result = run.add(rune, *at, least, &mut write),
                Some(_) => {}
                None => run.end(&mut write),
            }
            *at += bytes.len() as u64;
        });
        result
    }

    /// Give `write` the string that the input ended in.
    pub fn finish(&mut self, mut write: impl FnMut(u64, &str, bool)) {
        self.run.end(&mut write);
    }
}

impl Run {
    fn add(
        &mut self,
        rune: char,
        at: u64,
        least: usize,
        write: &mut impl FnMut(u64, &str, bool),
    ) -> Result<(), Error> {
        if self.count == 0 {
            self.start = at;
        }
        self.text.try_reserve(rune.len_utf8()).map_err(|_| ERR_NOMEM)?;
        self.text.push(rune);
        self.count += 1;
        self.is_string |= self.count >= least;
        while self.is_string && self.count > LINE_LEN {
            let len = self.text.char_indices().nth(LINE_LEN).map_or(0, |(len, _)| len);
            write(self.start, &self.text[..len], true);
            self.text.drain(..len);
            self.start += len as u64;
            self.count -= LINE_LEN;
        }
        Ok(())
    }

    fn end(&mut self, write: &mut impl FnMut(u64, &str, bool)) {
        if self.is_string {
            write(self.start, &self.text, false);
        }
        self.text.clear();
        self.count = 0;
        self.is_string = false;
    }
}

fn is_printed(rune: char) -> bool {
    matches!(rune, ' '..='~' | '\u{a0}'..)
}
