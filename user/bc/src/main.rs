//! Plan 9's `bc`: `bc [-l] [-s] [file ...]` runs the programs in the files, and then what standard
//! input holds, in a language for numbers of any length.  The `bc` crate says what it can do.
//!
//! - `-l` begins with the mathematical library.
//! - `-s` prints only what the program says with `print` and with texts.
//!
//! What is wrong is printed as `bc: file:line: text`, and `bc` goes on with the next line.  The status is then
//! `error`.  An interrupt ends what is being calculated, and `bc` itself unless a person types.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, Ordering};

use bc::{Calculator, ERR_INTERRUPTED, Error, World};
use libr9::{File, Input, Output};

/// The name of standard input in what is said.
const STDIN: &str = "stdin";

/// Whether an interrupt ends a calculation only.
static IS_TYPED: AtomicBool = AtomicBool::new(false);

/// Whether an interrupt came that the calculator doesn't know of.
static IS_INTERRUPTED: AtomicBool = AtomicBool::new(false);

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut calculator = Calculator::default();
    let mut flags = libr9::flags();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'l' => calculator.load_library().unwrap_or_else(|err| libr9::fail("-l", err.into())),
            's' => calculator.is_silent = true,
            _ => libr9::usage("bc [-l] [-s] [file ...]"),
        }
    }
    let mut has_failed = false;
    let mut run = |name, input| {
        let mut paper = Paper { name, input, output: Output::stdout(), has_failed: false };
        let goes_on = calculator.run(&mut paper);
        has_failed |= paper.has_failed;
        goes_on
    };
    let goes_on = flags
        .operands()
        .all(|name| run(name, Input::open(name).unwrap_or_else(|err| libr9::fail(name, err))));
    if goes_on {
        IS_TYPED.store(File::stdin().is_console() && libr9::on_note(handle), Ordering::Relaxed);
        run(STDIN, Input::stdin());
    }
    if has_failed {
        libr9::exits("error");
    }
}

fn handle(note: &str) -> bool {
    let is_handled = note == "interrupt" && IS_TYPED.load(Ordering::Relaxed);
    IS_INTERRUPTED.fetch_or(is_handled, Ordering::Relaxed);
    is_handled
}

/// A file with a program, and where the results go.
struct Paper<'a> {
    name: &'a str,
    input: Input,
    output: Output,
    has_failed: bool,
}

impl World for Paper<'_> {
    fn read_line(&mut self, line: &mut Vec<u8>) -> Result<bool, Error> {
        match self.input.line_into(line) {
            Ok(is_there) => Ok(is_there),
            Err(_) if self.is_interrupted() => Err(ERR_INTERRUPTED),
            Err(err) => libr9::fail(self.name, err),
        }
    }

    fn write(&mut self, bytes: &[u8]) {
        self.output.write(bytes);
    }

    fn report(&mut self, line: usize, err: Error) {
        self.has_failed |= err != ERR_INTERRUPTED;
        libr9::eprintln!("bc: {}:{line}: {err}", self.name);
    }

    fn is_interrupted(&mut self) -> bool {
        IS_INTERRUPTED.swap(false, Ordering::Relaxed)
    }
}
