//! Plan 9's `awk`: `awk [-F fs] [-safe] [-v var=value] [-f progfile | prog] [file ...]` runs a
//! program of patterns and actions over the records of the files, or of standard input when none is
//! named.  The `awk` crate says what a program can hold.
//!
//! - `-F` sets `FS`, where a lone `t` is a tab.
//! - `-v` sets a variable before the program starts, and an operand `var=value` when its turn comes.
//! - `-f` names a file with the program, or `-` for standard input.  Several are one program.
//! - `-safe` refuses commands and the program's own files, and leaves `ENVIRON` empty.
//! - `-mf n` and `-mr n` do nothing, as there are no such limits.
//!
//! Commands are run by `rc -c`, and none has the files or pipes of another.  What is wrong is printed
//! as `awk: file:line: text`, without the file if the program is an argument, and the status is then
//! `error`.  Otherwise it is the number that the program ended with, or empty for 0.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod system;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use awk::{Error, Program, Runner, assignment};
use libr9::{Dir, Input};

use system::Kernel;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let options = Options::read();
    let program = Program::parse(&options.text, options.is_safe)
        .unwrap_or_else(|err| end(&options.sources, &err));
    let operands: Vec<&[u8]> = options.operands.iter().map(|operand| operand.as_bytes()).collect();
    let mut runner = Runner::new(&program, Kernel::default(), &operands);
    if !options.is_safe && options.text.windows(ENVIRON.len()).any(|name| name == ENVIRON) {
        set_environment(&mut runner);
    }
    for (name, value) in &options.variables {
        runner.assign(name.as_bytes(), value).unwrap_or_else(|err| end(&options.sources, &err));
    }
    let (_, result) = runner.run();
    match result {
        Ok(0) => {}
        Ok(status) => libr9::exits(&format!("{status}")),
        Err(err) => end(&options.sources, &err),
    }
}

/// The variable that is filled only for a program that names it.
const ENVIRON: &[u8] = b"ENVIRON";

/// What the command line says.
#[derive(Default)]
struct Options {
    /// The program, and the files it is from with the lines each has.
    text: Vec<u8>,
    sources: Vec<(&'static str, u32)>,
    variables: Vec<(&'static str, Vec<u8>)>,
    is_safe: bool,
    /// The operands after the name of the command.
    operands: Vec<&'static str>,
}

impl Options {
    fn read() -> Options {
        let mut options = Options::default();
        let mut args = libr9::args().skip(1).peekable();
        while let Some(arg) = args.next_if(|arg| arg.len() > 1 && arg.starts_with('-')) {
            if arg == "--" {
                break;
            }
            if arg == "-safe" {
                options.is_safe = true;
                continue;
            }
            let letters = ["-mf", "-mr", "-F", "-f", "-v"];
            let Some(option) = letters.into_iter().find(|letter| arg.starts_with(letter)) else {
                usage();
            };
            let value = match &arg[option.len()..] {
                "" => args.next().unwrap_or_else(|| usage()),
                value => value,
            };
            match option {
                "-F" if value == "t" => options.variables.push(("FS", b"\t".into())),
                "-F" => options.variables.push(("FS", value.into())),
                "-f" => options.add_file(value),
                "-v" => {
                    let (name, value) = value.split_once('=').unwrap_or_else(|| usage());
                    if assignment(format!("{name}=").as_bytes()).is_none() {
                        usage();
                    }
                    options.variables.push((name, value.into()));
                }
                _ => {}
            }
        }
        if options.sources.is_empty() {
            options.text = args.next().unwrap_or_else(|| usage()).into();
        }
        options.operands.push("awk");
        options.operands.extend(args);
        options
    }

    fn add_file(&mut self, path: &'static str) {
        let mut input = Input::open_or_stdin(path).unwrap_or_else(|err| libr9::fail(path, err));
        let mut lines = 0;
        while let Some(line) = input.line().unwrap_or_else(|err| libr9::fail(path, err)) {
            self.text.extend_from_slice(line);
            self.text.push(b'\n');
            lines += 1;
        }
        self.sources.push((path, lines));
    }
}

fn usage() -> ! {
    libr9::usage("awk [-F fs] [-safe] [-v var=value] [-f progfile | prog] [file ...]")
}

/// End the program because of `err`, in a program that is from `sources`.
fn end(sources: &[(&str, u32)], err: &Error) -> ! {
    libr9::eprintln!("awk: {}", with_file(sources, err));
    libr9::exits("error")
}

/// What `err` says, with the file that its line is in and the number that it has there.
fn with_file(sources: &[(&str, u32)], err: &Error) -> String {
    let Some(mut line) = err.line else { return err.message.clone() };
    for (number, (path, lines)) in sources.iter().enumerate() {
        if line <= *lines || number + 1 == sources.len() {
            return format!("{path}:{line}: {}", err.message);
        }
        line -= lines;
    }
    format!("{err}")
}

/// Give the program the variables of `/env`, but not the functions of `rc` that are there.
fn set_environment(runner: &mut Runner<Kernel>) {
    let entries = Dir::open("/env").and_then(|mut dir| dir.read_all()).unwrap_or_default();
    for entry in entries {
        if entry.name.starts_with("fn#") {
            continue;
        }
        let Ok(mut input) = Input::open(&format!("/env/{}", entry.name)) else { continue };
        let mut value = Vec::new();
        while let Ok(Some(block)) = input.block() {
            value.extend_from_slice(block);
        }
        runner.set_environment(entry.name.as_bytes(), &value);
    }
}
