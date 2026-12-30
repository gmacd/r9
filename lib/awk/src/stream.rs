//! What a program reads and writes, and the records in it.

use alloc::string::String;
use alloc::vec::Vec;

use crate::System;
use crate::value::Text;

/// How much output is kept back.
const KEPT: usize = 8 * 1024;

/// What ends a record.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Ending {
    Text(Vec<u8>),
    EmptyLine,
}

impl Ending {
    /// That which `RS` says.
    pub fn new(separator: &[u8]) -> Ending {
        match crate::text::characters(separator).next() {
            Some(character) => Ending::Text(character.into()),
            None => Ending::EmptyLine,
        }
    }
}

/// Input with what has been read of it and not taken yet.
pub struct Reader<I> {
    input: I,
    bytes: Vec<u8>,
    start: usize,
    is_ended: bool,
}

impl<I> Reader<I> {
    pub fn new(input: I) -> Reader<I> {
        Reader { input, bytes: Vec::new(), start: 0, is_ended: false }
    }

    pub fn into_input(self) -> I {
        self.input
    }

    /// The next record, or `None` at the end.  `read` adds more input to the bytes, and says whether
    /// there was any.
    pub fn record(
        &mut self,
        ending: &Ending,
        mut read: impl FnMut(&mut I, &mut Vec<u8>) -> Result<bool, String>,
    ) -> Result<Option<Text>, String> {
        let mut searched = 0;
        loop {
            if *ending == Ending::EmptyLine && searched == 0 {
                let newlines = self.bytes[self.start..].iter().take_while(|&&byte| byte == b'\n');
                self.start += newlines.count();
            }
            let end: &[u8] = match ending {
                Ending::Text(text) => text,
                Ending::EmptyLine => b"\n\n",
            };
            let left = &self.bytes[self.start..];
            if let Some(at) = find(&left[searched..], end) {
                let record = left[..searched + at].into();
                self.start += searched + at + end.len();
                return Ok(Some(record));
            }
            if self.is_ended {
                let is_paragraph = *ending == Ending::EmptyLine;
                let record = left.strip_suffix(b"\n").filter(|_| is_paragraph).unwrap_or(left);
                let record = (!left.is_empty()).then(|| record.into());
                self.start = self.bytes.len();
                return Ok(record);
            }
            searched = left.len().saturating_sub(end.len() - 1);
            self.bytes.drain(..self.start);
            self.start = 0;
            self.is_ended = !read(&mut self.input, &mut self.bytes)?;
        }
    }
}

/// Where `wanted` is in `text`.
pub fn find(text: &[u8], wanted: &[u8]) -> Option<usize> {
    let Some((&first, rest)) = wanted.split_first() else { return Some(0) };
    let mut from = 0;
    loop {
        let at = from + text[from..].iter().position(|&byte| byte == first)?;
        if text[at + 1..].starts_with(rest) {
            return Some(at);
        }
        from = at + 1;
    }
}

/// Where the bytes of a writer go.
pub enum Sink<O> {
    Stdout,
    Stderr,
    Output(O),
}

/// Output with what has not been written yet.
pub struct Writer<O> {
    pub sink: Sink<O>,
    bytes: Vec<u8>,
}

impl<O> Writer<O> {
    pub fn new(sink: Sink<O>) -> Writer<O> {
        Writer { sink, bytes: Vec::new() }
    }

    pub fn write<S: System<Output = O>>(
        &mut self,
        system: &mut S,
        bytes: &[u8],
    ) -> Result<(), String> {
        self.bytes.extend_from_slice(bytes);
        let is_kept = self.bytes.len() < KEPT && !matches!(self.sink, Sink::Stderr);
        if is_kept { Ok(()) } else { self.flush(system) }
    }

    pub fn flush<S: System<Output = O>>(&mut self, system: &mut S) -> Result<(), String> {
        if self.bytes.is_empty() {
            return Ok(());
        }
        let result = match &mut self.sink {
            Sink::Stdout => system.write_stdout(&self.bytes),
            Sink::Stderr => system.write_stderr(&self.bytes),
            Sink::Output(output) => system.write(output, &self.bytes),
        };
        self.bytes.clear();
        result
    }
}
