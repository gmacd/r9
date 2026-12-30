//! Plan 9's `tail`: `tail [+-number[lbc][rf]] [file]` or `tail [-fr] [-n lines] [-c bytes] [file]` prints
//! the file, or standard input, from a place on.  `+` counts it from the beginning, and else it is from the
//! end, 10 lines before it when no number is given.  `r` prints the last line first, and `f`
//! goes on printing what is added.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Error, File, Output};
use tools::tail::{Keep, Options, Skip, Unit};

/// The bytes read at once.
const BLOCK: usize = 8192;

/// How much of a file's end is looked at first.
const SPAN: u64 = 64 * 1024;

/// How often a file is looked at that may get longer, in milliseconds.
const PAUSE_MS: u64 = 1000;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let Some((options, name)) = Options::parse(libr9::args().skip(1)) else {
        libr9::usage("tail [+-number[lbc][rf]] [-fr] [-n lines] [-c bytes] [file]")
    };
    let file = match name {
        Some(name) => File::open(name, libr9::OREAD),
        None => Ok(File::stdin()),
    };
    let printed = file.and_then(|file| print(&file, &options));
    printed.unwrap_or_else(|err| libr9::fail(name.unwrap_or("stdin"), err));
}

/// Print what is asked for of `file`.
fn print(file: &File, options: &Options) -> Result<(), Error> {
    let mut out = Output::stdout();
    if options.is_from_start {
        let mut skip = Skip::new(options.count, options.unit);
        each_block(file, |block| {
            out.write(skip.push(block));
            Ok(())
        })?;
    } else {
        let end = read_end(file, options)?;
        if options.is_reverse {
            for line in end.reversed() {
                out.write(line);
                out.write(b"\n");
            }
        } else {
            out.write(end.end());
        }
    }
    if options.is_follow { follow(file, &mut out) } else { Ok(()) }
}

/// Read the end of `file`, from no further before it than is needed when the file is long and its length
/// is known.
fn read_end(file: &File, options: &Options) -> Result<Keep, Error> {
    let first = file.seek(0, libr9::SEEK_CUR).unwrap_or(0);
    let len = if file.is_pipe() { 0 } else { file.stat().map_or(0, |stat| stat.length) };
    let mut span = SPAN;
    if options.unit == Unit::Bytes {
        span = span.max(options.count);
    }
    loop {
        let start = len.saturating_sub(span).max(first);
        if start > first {
            file.seek(start.cast_signed(), libr9::SEEK_SET)?;
        }
        let mut keep = Keep::new(options.count, options.unit);
        each_block(file, |block| keep.push(block))?;
        if start == first || keep.is_full() {
            return Ok(keep);
        }
        file.seek(first.cast_signed(), libr9::SEEK_SET)?;
        span = span.saturating_mul(8);
    }
}

/// Print what is added to `file`, for ever, or all of it when it has become shorter.  A length of 0 says
/// nothing, as many devices give it.  A pipe that has ended gets no more.
fn follow(file: &File, out: &mut Output) -> Result<(), Error> {
    while !file.is_pipe() {
        let at = file.seek(0, libr9::SEEK_CUR)?;
        if (1..at).contains(&file.stat()?.length) {
            file.seek(0, libr9::SEEK_SET)?;
        }
        each_block(file, |block| {
            out.write(block);
            Ok(())
        })?;
        libr9::sleep(PAUSE_MS);
    }
    Ok(())
}

/// Give `work` each block of `file` up to its end.
fn each_block(file: &File, mut work: impl FnMut(&[u8]) -> Result<(), Error>) -> Result<(), Error> {
    let mut block = [0; BLOCK];
    loop {
        match file.read(&mut block)? {
            0 => return Ok(()),
            len => work(&block[..len])?,
        }
    }
}
