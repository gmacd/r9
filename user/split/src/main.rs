//! Plan 9's `split`: `split [-n lines] [-e expression] [-f stem] [-s suffix] [-xi] [file]` writes the file, or standard
//! input, in pieces of 1000 lines, which are called `xaa`, `xab` and so on.
//!
//! - `-n` or `-l` has another number of lines.
//! - `-e` starts a piece at each line that matches, which has the name that is in the first parentheses of
//!   the expression, if there are any, with the suffix.  There may be several.
//! - `-f` is for the `x`, `-x` leaves out the lines that match, and `-i` takes upper and lower case for the
//!   same, and has the names in lower case.
//!
//! What comes after `xzz` is written there too, and `split` says so.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::string::String;

use libr9::{Error, File, Input, Output};
use tools::split::{Cut, Fault, Name, Options};

/// The permissions of a piece.
const PERMS: u32 = 0o666;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let (options, file) =
        Options::parse(libr9::args().skip(1)).unwrap_or_else(|fault| match fault {
            Fault::Usage => {
                libr9::usage("split [-n lines] [-e expression] [-f stem] [-s suffix] [-xi] [file]")
            }
            Fault::Expression(text, error) => libr9::fail(text, error.as_str().into()),
        });
    let input = file.map_or_else(|| Ok(Input::stdin()), Input::open);
    let mut pieces = Pieces { options: &options, count: 0, out: None };
    let done = input.and_then(|mut input| match options.cut {
        Cut::Lines(lines) => by_lines(&mut input, lines, &mut pieces),
        Cut::At(_) => by_match(&mut input, &mut pieces),
    });
    done.unwrap_or_else(|err| libr9::fail(file.unwrap_or("stdin"), err));
}

/// The files that are written.
struct Pieces<'a> {
    options: &'a Options<'a>,
    /// How many had the next name in their order.
    count: u16,
    out: Option<Output>,
}

impl Pieces<'_> {
    /// Start the next piece, and say whether there is one more.
    fn next(&mut self) -> bool {
        if let Some(name) = self.options.name(self.count) {
            self.count += 1;
            self.start(name);
            return true;
        }
        if self.count != u16::MAX {
            self.count = u16::MAX;
            libr9::report("the last piece", "has all the rest".into());
        }
        false
    }

    fn start(&mut self, name: String) {
        self.out = None;
        let made = File::create(&name, libr9::OWRITE, PERMS);
        self.out = Some(Output::new(made.unwrap_or_else(|err| libr9::fail(&name, err))));
    }

    fn write(&mut self, bytes: &[u8]) {
        if let Some(out) = &mut self.out {
            out.write(bytes);
        }
    }
}

fn by_lines(input: &mut Input, lines: u64, pieces: &mut Pieces) -> Result<(), Error> {
    let mut left = 0;
    while let Some(mut block) = input.block()? {
        while !block.is_empty() {
            if left == 0 {
                pieces.next();
                left = lines;
            }
            let newline = block.iter().position(|&byte| byte == b'\n');
            let (line, rest) = block.split_at(newline.map_or(block.len(), |at| at + 1));
            pieces.write(line);
            left -= u64::from(newline.is_some());
            block = rest;
        }
    }
    Ok(())
}

fn by_match(input: &mut Input, pieces: &mut Pieces) -> Result<(), Error> {
    while let Some(line) = input.line()? {
        let is_new = match pieces.options.starts(line) {
            Some(Name::Next) => pieces.next(),
            Some(Name::Is(name)) => {
                pieces.start(String::from_utf8(name).map_err(|_| "a name is not text")?);
                true
            }
            None => {
                if pieces.out.is_none() {
                    pieces.next();
                }
                false
            }
        };
        if !(is_new && pieces.options.is_excluding) {
            pieces.write(line);
            pieces.write(b"\n");
        }
    }
    Ok(())
}
