//! Plan 9's `sed`: `sed [-gn] [-e script] [-f sfile] [file ...]` runs a script of
//! addressed commands over the lines of each file, or of standard input when none is
//! named, writing what the script tells it to.
//!
//! The script is the operand when there is no `-e` and no `-f`, else all that the `-e`
//! arguments and the `-f` files give, joined with newlines in the order they come.  The
//! files are read in order as one stream: the line numbers run on across them and `$`
//! is the last line of the last.  A file that cannot be opened is reported and the rest
//! are read.  `-n` writes no lines but those a command writes itself; `-g` makes every
//! `s` replace every match.
//!
//! A wrong script ends the program with `sed: <message>` and the message as its status,
//! the message told `line N: ` when the script has more than one line.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{vec, vec::Vec};

use libr9::{Error, Input, Output};
use sed::{Lines, Options, Script};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut options = Options::default();
    let mut sources: Vec<Vec<u8>> = Vec::new();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'g' => options.global = true,
            'n' => options.quiet = true,
            'e' => sources.push(flags.value().unwrap_or_else(|| usage()).as_bytes().to_vec()),
            'f' => {
                let path = flags.value().unwrap_or_else(|| usage());
                sources.push(read_whole(path).unwrap_or_else(|err| libr9::fail(path, err)));
            }
            _ => usage(),
        }
    }
    let mut operands = flags.operands();
    if sources.is_empty() {
        sources.push(operands.next().unwrap_or_else(|| usage()).as_bytes().to_vec());
    }
    let script =
        Script::parse(&join(&sources), options).unwrap_or_else(|err| refuse(err, &sources));
    let mut lines = Files::new(open(&mut operands));
    let mut out = Out(Output::stdout());
    script.run(&mut lines, &mut out).unwrap_or_else(|err| refuse(err, &sources));
    libr9::exits("");
}

fn usage() -> ! {
    libr9::usage("sed [-gn] [-e script] [-f sfile] [file ...]")
}

/// The script text the `sources` give joined with newlines.
fn join(sources: &[Vec<u8>]) -> Vec<u8> {
    let mut text = Vec::new();
    for (at, source) in sources.iter().enumerate() {
        if at > 0 {
            text.push(b'\n');
        }
        text.extend_from_slice(source);
    }
    text
}

/// End the program because of a wrong script.
fn refuse(err: sed::Error, sources: &[Vec<u8>]) -> ! {
    let message = err.message();
    let many = sources.len() > 1 || sources.first().is_some_and(|source| source.contains(&b'\n'));
    if many {
        libr9::eprintln!("sed: line {}: {message}", err.line());
    } else {
        libr9::eprintln!("sed: {message}");
    }
    libr9::exits(message)
}

/// The whole of the file `path`, its lines joined with newlines.
fn read_whole(path: &str) -> Result<Vec<u8>, Error> {
    let mut input = Input::open(path)?;
    let mut text = Vec::new();
    while let Some(line) = input.line()? {
        if !text.is_empty() {
            text.push(b'\n');
        }
        text.extend_from_slice(line);
    }
    Ok(text)
}

/// Open each of the `operands`, reporting the ones that cannot be opened, and collect
/// the inputs with their names.
fn open<'a>(operands: &mut impl Iterator<Item = &'a str>) -> Vec<(&'a str, Input)> {
    let mut files = Vec::new();
    for name in operands.by_ref() {
        match Input::open(name) {
            Ok(input) => files.push((name, input)),
            Err(err) => libr9::report(name, err),
        }
    }
    files
}

/// The lines of the opened files as one stream, and of standard input when there are
/// none.
struct Files<'a> {
    names: Vec<&'a str>,
    inputs: Vec<Input>,
    pos: usize,
    peeked: Option<Vec<u8>>,
    given: Option<Vec<u8>>,
    last: bool,
    failed: bool,
}

impl<'a> Files<'a> {
    fn new(files: Vec<(&'a str, Input)>) -> Files<'a> {
        let (names, inputs) = if files.is_empty() {
            (vec!["stdin"], vec![Input::stdin()])
        } else {
            let mut names = Vec::with_capacity(files.len());
            let mut inputs = Vec::with_capacity(files.len());
            for (name, input) in files {
                names.push(name);
                inputs.push(input);
            }
            (names, inputs)
        };
        Files { names, inputs, pos: 0, peeked: None, given: None, last: false, failed: false }
    }

    /// The next line of the stream, crossing to the next file when one ends, as an owned
    /// copy.  A file that cannot be read stops the stream.
    fn read(&mut self) -> Result<Option<Vec<u8>>, Error> {
        while self.pos < self.inputs.len() {
            match self.inputs[self.pos].line() {
                Ok(Some(line)) => return Ok(Some(line.to_vec())),
                Ok(None) => self.pos += 1,
                Err(err) => {
                    self.failed = true;
                    return Err(err);
                }
            }
        }
        Ok(None)
    }

    /// Report a line that could not be read, naming the file at fault.
    fn report(&self, err: Error) {
        let name = self.names.get(self.pos).copied().unwrap_or("?");
        libr9::report(name, err);
    }
}

impl Lines for Files<'_> {
    fn next_line(&mut self) -> Result<Option<&[u8]>, sed::Error> {
        if self.failed {
            return Ok(None);
        }
        let candidate = match self.peeked.take() {
            Some(line) => Some(line),
            None => match self.read() {
                Ok(line) => line,
                Err(err) => {
                    self.report(err);
                    return Ok(None);
                }
            },
        };
        let Some(candidate) = candidate else { return Ok(None) };
        match self.read() {
            Ok(Some(next)) => {
                self.peeked = Some(next);
                self.last = false;
            }
            Ok(None) => self.last = true,
            Err(err) => {
                self.report(err);
                self.last = true;
            }
        }
        self.given = Some(candidate);
        Ok(self.given.as_deref())
    }

    fn is_last(&self) -> bool {
        self.last
    }
}

/// The lines a script writes to, which go to the standard output.
struct Out(Output);

impl sed::Sink for Out {
    fn write(&mut self, bytes: &[u8]) {
        self.0.write(bytes);
    }
}
