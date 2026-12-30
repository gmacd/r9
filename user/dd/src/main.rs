//! Plan 9's `dd`: `dd [-option value] ...` copies standard input, or the file `-if`, to standard output, or the file `-of`, by
//! blocks, and prints how many there were.  An option may be:
//!
//! - `ibs`, `obs`, `bs`: the size of the input's blocks, of the output's, or of both.
//! - `skip`: blocks to read and drop; `iseek`, `oseek`: blocks to pass over; `iseekb`, `oseekb`: bytes.
//! - `count`: the most blocks to copy; `files`: how many times the input ends.
//! - `trunc 0`: the output keeps what is behind the copy; `quiet 1`: nothing is printed.
//! - `conv`: `block`, `unblock`, `lcase`, `ucase`, `swab`, `noerror`, `sync`, with commas between; `cbs`: the size of
//!   the blocks that `block` makes of lines, and `unblock` lines of.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{ERR_NOMEM, Error, File};
use tools::dd::{Converter, Fault, Options};

/// The permissions of a file that is made.
const PERMS: u32 = 0o666;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let options = Options::parse(libr9::args().skip(1))
        .unwrap_or_else(|Fault(what, why)| libr9::fail(what, why.into()));
    let input = match options.input {
        Some(name) => File::open(name, libr9::OREAD),
        None => Ok(File::stdin()),
    };
    let input_name = options.input.unwrap_or("stdin");
    let input = input.unwrap_or_else(|err| libr9::fail(input_name, err));
    let output = match options.output {
        Some(name) if options.is_truncating => File::create(name, libr9::OWRITE, PERMS),
        Some(name) => File::open(name, libr9::OWRITE),
        None => Ok(File::stdout()),
    };
    let output_name = options.output.unwrap_or("stdout");
    let output = output.unwrap_or_else(|err| libr9::fail(output_name, err));
    let mut converter =
        Converter::new(&options).unwrap_or_else(|err| libr9::fail("the output's block", err));
    if let Err(Failed(is_input, err)) = copy(&input, &output, &options, &mut converter) {
        libr9::report(if is_input { input_name } else { output_name }, err);
    }
    if !options.is_quiet {
        libr9::eprintln!("{} records in", converter.read);
        libr9::eprintln!("{} records out", converter.written);
        if converter.truncated > 0 {
            libr9::eprintln!("{} truncated records", converter.truncated);
        }
    }
}

/// What ended the copy, and whether the input is at fault.
struct Failed(bool, Error);

fn copy(
    input: &File,
    output: &File,
    options: &Options,
    converter: &mut Converter,
) -> Result<(), Failed> {
    let in_input = |err| Failed(true, err);
    let in_output = |err| Failed(false, err);
    let is_whole = !input.is_pipe() && !input.is_console();
    let source = Source { file: input, is_whole };
    if options.input_start > 0 {
        seek(input, options.input_start, libr9::SEEK_CUR).map_err(in_input)?;
    }
    if options.output_start > 0 {
        seek(output, options.output_start, libr9::SEEK_SET).map_err(in_output)?;
    }
    let mut block = Vec::new();
    let size = options.input_block;
    block.try_reserve_exact(size).map_err(|_| in_input(ERR_NOMEM.into()))?;
    block.resize(size, 0);
    for _ in 0..options.skip {
        match source.read(&mut block) {
            (_, Some(err)) => return Err(in_input(err)),
            (0, None) => break,
            _ => {}
        }
    }
    let mut write = |bytes: &[u8]| output.write(bytes);
    let mut files = options.files;
    let mut left = options.count.unwrap_or(u64::MAX);
    while left > 0 && files > 0 {
        let (len, error) = source.read(&mut block);
        if len == 0 && error.is_none() {
            files -= 1;
            continue;
        }
        if let Some(err) = error {
            libr9::report(options.input.unwrap_or("stdin"), err);
            let rest = i64::try_from(size - len).unwrap_or(i64::MAX);
            if !options.is_tolerant || seek(input, rest, libr9::SEEK_CUR).is_err() {
                left = 1;
            }
        }
        if len > 0 || options.is_tolerant {
            converter.push(&mut block, len, &mut write).map_err(in_output)?;
        }
        left -= 1;
    }
    converter.finish(&mut write).map_err(in_output)
}

/// Move the offset of `file`, which fails on a pipe.
fn seek(file: &File, offset: i64, whence: u64) -> Result<(), Error> {
    if file.is_pipe() {
        return Err("a pipe has no places to seek to".into());
    }
    file.seek(offset, whence).map(drop)
}

/// The input, read by blocks.
struct Source<'a> {
    file: &'a File,
    /// Whether it is a file whose blocks are read whole.  A pipe or the console gives what it has.
    is_whole: bool,
}

impl Source<'_> {
    /// Read a block, and return its length, which is 0 at the end, and the error that cut it off.
    fn read(&self, block: &mut [u8]) -> (usize, Option<Error>) {
        let mut len = 0;
        while len < block.len() {
            match self.file.read(&mut block[len..]) {
                Ok(0) => break,
                Ok(more) => len += more,
                Err(err) => return (len, Some(err)),
            }
            if !self.is_whole {
                break;
            }
        }
        (len, None)
    }
}
