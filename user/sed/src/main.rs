//! Plan 9's `sed`: `sed [-gn] [-e script] [-f sfile] [file ...]` runs a script over the
//! lines of the files, or of standard input when none is named, and prints the result.
//!
//! The script is all that the `-e` and the `-f` give, in their order, each starting on
//! a new line, or the first operand when there are neither.  The `sed` crate says what
//! it can hold.
//!
//! - `-n` prints only what the script's commands print.
//! - `-g` replaces every match in each `s`.
//!
//! The files are one input: line numbers run on from one to the next, and `$` is the
//! last line of all.  A file that cannot be read is reported, the others are read, and
//! the exit status is the error.  A wrong script ends the program with what is wrong as
//! its status, printed as `sed: line 2: unmatched {`, or without the line when the
//! script has only one.
//!
//! The files that the script writes are emptied before the first line is read, so one
//! that is also read has nothing in it.  One that cannot be created, or a write that
//! fails, ends the program with the error.  They stay open, so a script can write no more
//! than a process has descriptors for.  A directory that `r` names has nothing in it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, File, Input, Output};
use sed::{Files, Lines, Options, Script, Sink};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut options = Options::default();
    let mut text = Vec::new();
    let mut has_script = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'g' => options.global = true,
            'n' => options.quiet = true,
            'e' => {
                add_line(&mut text, flags.value().unwrap_or_else(|| usage()).as_bytes());
                has_script = true;
            }
            'f' => {
                let path = flags.value().unwrap_or_else(|| usage());
                add_file(&mut text, path).unwrap_or_else(|err| libr9::fail(path, err));
                has_script = true;
            }
            _ => usage(),
        }
    }
    let mut operands = flags.operands();
    if !has_script {
        add_line(&mut text, operands.next().unwrap_or_else(|| usage()).as_bytes());
    }
    text.pop();
    let is_one_line = !text.contains(&b'\n');
    let script = Script::parse(&text, options).unwrap_or_else(|err| end(&err, is_one_line));
    script
        .run(&mut Operands::new(operands), &mut Stdout(Output::stdout()), &mut Named(Vec::new()))
        .unwrap_or_else(|err| end(&err, is_one_line));
}

fn usage() -> ! {
    libr9::usage("sed [-gn] [-e script] [-f sfile] [file ...]")
}

/// End the program because of `err`, saying which line of the script it is on unless
/// there is only one.
fn end(err: &sed::Error, is_one_line: bool) -> ! {
    if is_one_line {
        libr9::eprintln!("sed: {}", err.message());
    } else {
        libr9::eprintln!("sed: {err}");
    }
    libr9::exits(err.message())
}

fn add_line(text: &mut Vec<u8>, line: &[u8]) {
    text.extend_from_slice(line);
    text.push(b'\n');
}

fn add_file(text: &mut Vec<u8>, path: &str) -> Result<(), Error> {
    let mut input = Input::open(path)?;
    while let Some(line) = input.line()? {
        add_line(text, line);
    }
    Ok(())
}

/// The lines of the files that `paths` names, each opened when it is come to.
struct Operands<P> {
    paths: P,
    /// The file being read and its name.
    file: Option<(&'static str, Input)>,
    /// The last line read.
    line: Vec<u8>,
    /// Whether `line` is yet to be given.
    is_ahead: bool,
}

impl<P: Iterator<Item = &'static str>> Operands<P> {
    /// The files of `paths`, or standard input when there are none.
    fn new(mut paths: P) -> Operands<P> {
        let file = match paths.next() {
            Some(path) => open(path),
            None => Some(("stdin", Input::stdin())),
        };
        Operands { paths, file, line: Vec::new(), is_ahead: false }
    }

    /// Have the next line in `line`, or say that there is none.
    fn read(&mut self) -> Result<bool, sed::Error> {
        loop {
            let Some((name, input)) = &mut self.file else {
                let Some(path) = self.paths.next() else { return Ok(false) };
                self.file = open(path);
                continue;
            };
            match input.line() {
                Ok(Some(line)) => {
                    self.line.clear();
                    let room = self.line.try_reserve(line.len());
                    room.map_err(|_| sed::Error::new("out of memory"))?;
                    self.line.extend_from_slice(line);
                    return Ok(true);
                }
                Ok(None) => {}
                Err(err) => libr9::report(name, err),
            }
            self.file = None;
        }
    }
}

fn open(path: &'static str) -> Option<(&'static str, Input)> {
    match Input::open(path) {
        Ok(input) => Some((path, input)),
        Err(err) => {
            libr9::report(path, err);
            None
        }
    }
}

impl<P: Iterator<Item = &'static str>> Lines for Operands<P> {
    fn next_line(&mut self) -> Result<Option<&[u8]>, sed::Error> {
        let has_line = self.is_ahead || self.read()?;
        self.is_ahead = false;
        Ok(has_line.then_some(&self.line))
    }

    fn is_last(&mut self) -> Result<bool, sed::Error> {
        if !self.is_ahead {
            self.is_ahead = self.read()?;
        }
        Ok(!self.is_ahead)
    }
}

/// The files that the script names: those it writes are kept open, in order.
struct Named(Vec<Output>);

impl Files for Named {
    fn create(&mut self, name: &str) -> Result<(), sed::Error> {
        let file = File::create(name, libr9::OWRITE, 0o666);
        self.0.push(Output::new(file.unwrap_or_else(|err| libr9::fail(name, err))));
        Ok(())
    }

    fn append(&mut self, file: usize, bytes: &[u8]) -> Result<(), sed::Error> {
        self.0[file].write(bytes);
        Ok(())
    }

    fn read(&mut self, name: &str, output: &mut dyn Sink) {
        let Ok(file) = File::open(name, libr9::OREAD) else { return };
        if file.stat().is_ok_and(|stat| stat.is_dir()) {
            return;
        }
        let mut input = Input::new(file);
        while let Ok(Some(block)) = input.block() {
            output.write(block);
        }
    }
}

struct Stdout(Output);

impl Sink for Stdout {
    fn write(&mut self, bytes: &[u8]) {
        self.0.write(bytes);
    }
}
