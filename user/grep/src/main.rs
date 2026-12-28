//! Plan 9's `grep`: `grep [-bchiLlnsv] [-e pattern] [-f file] [pattern] [file ...]`
//! prints the lines of each file, or of standard input when none is named, that a
//! pattern matches.
//!
//! The patterns are the operand `pattern`, or when there is a `-e` or a `-f` all that
//! these give.  Each line of a pattern, and of the file of a `-f`, is an expression in
//! the notation of the `regexp` crate, and a line is selected when any of them matches
//! it.  An expression that starts with `*` is the text after that.  An expression may
//! not be empty, and all of them together may have 16 KiB.
//!
//! - `-v` selects the lines that do not match.
//! - `-i` folds case, as `regexp` does.
//! - `-n` puts `number:` before each line, and with more than one file `name:` comes
//!   before that, unless `-h`.
//! - `-c` prints only the number of lines selected, after `name:` as for a line.
//! - `-l` prints only the names of files with a line selected, and `-L` those of files
//!   with none.  Standard input is called `stdin`.
//! - `-s` prints nothing, not even an error, but for how `grep` is used.
//! - `-b` writes each line out at once.
//!
//! Where several apply `-s` comes before `-l` and `-L`, and those before `-c`.  A file
//! is read no further than the answer needs.  A last line without a newline is printed
//! with one.
//!
//! The exit status is the last error of a file that could not be read, or else empty
//! when a line was selected, and `no matches` when none was.  A wrong expression ends
//! the program with what is wrong as its status; one from a `-f` is reported with the
//! file and the line, as in `grep: file:3: unmatched (`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, vec::Vec};

use libr9::{Error, Input, Output};
use regexp::{Builder, Options, Regexp};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut opt = Opt::default();
    let mut sources = Vec::new();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'b' => opt.b = true,
            'c' => opt.c = true,
            'h' => opt.h = true,
            'i' => opt.i = true,
            'L' => opt.not_l = true,
            'l' => opt.l = true,
            'n' => opt.n = true,
            's' => opt.s = true,
            'v' => opt.v = true,
            'e' => sources.push(Source::Pattern(flags.value().unwrap_or_else(|| usage()))),
            'f' => sources.push(Source::File(flags.value().unwrap_or_else(|| usage()))),
            _ => usage(),
        }
    }
    let mut operands = flags.operands();
    if sources.is_empty() {
        sources.push(Source::Pattern(operands.next().unwrap_or_else(|| usage())));
    }
    if opt.s {
        libr9::quiet();
    }
    let regexp = compile(&sources, &opt);
    let first_two = [operands.next(), operands.next()];
    let is_tagged = first_two[1].is_some() && !opt.h;

    let mut out = Output::stdout();
    let mut is_any_selected = false;
    libr9::each_input(first_two.into_iter().flatten().chain(operands), |name, mut input| {
        let tag = is_tagged.then_some(name);
        let selected = search(&mut input, &regexp, &opt, tag, &mut out)?;
        is_any_selected |= selected > 0;
        if opt.s {
            return Ok(());
        }
        if opt.l || opt.not_l {
            if (opt.l && selected > 0) || (opt.not_l && selected == 0) {
                writeln!(out, "{}", if name.is_empty() { "stdin" } else { name });
            }
        } else if opt.c {
            write_tag(&mut out, tag);
            writeln!(out, "{selected}");
        }
        Ok(())
    });
    if !is_any_selected && libr9::reported().is_none() {
        libr9::exits("no matches");
    }
}

/// What the flags ask for.
#[derive(Default)]
struct Opt {
    b: bool,
    c: bool,
    h: bool,
    i: bool,
    l: bool,
    /// `-L`.
    not_l: bool,
    n: bool,
    s: bool,
    v: bool,
}

/// Where expressions come from, one on each line.
enum Source {
    Pattern(&'static str),
    File(&'static str),
}

fn usage() -> ! {
    libr9::usage("grep [-bchiLlnsv] [-e pattern] [-f file] [pattern] [file ...]")
}

/// Compile the expressions of all the `sources` to one, or end the program.
fn compile(sources: &[Source], opt: &Opt) -> Regexp {
    let mut builder = Builder::new(Options { fold_case: opt.i, ..Options::default() });
    for source in sources {
        match source {
            Source::Pattern(pattern) => {
                for expression in pattern.split('\n') {
                    add(&mut builder, expression.as_bytes()).unwrap_or_else(|err| refuse(err, opt));
                }
            }
            Source::File(path) => {
                add_file(&mut builder, path).unwrap_or_else(|err| libr9::fail(path, err));
            }
        }
    }
    builder.build().unwrap_or_else(|err| refuse(err, opt))
}

/// Add the expression on each line of the file `path`, or end the program at a wrong
/// one, saying which line that is.
fn add_file(builder: &mut Builder, path: &str) -> Result<(), Error> {
    let mut input = Input::open(path)?;
    let mut number = 0;
    while let Some(expression) = input.line()? {
        number += 1;
        add(builder, expression)
            .unwrap_or_else(|err| libr9::fail(&format!("{path}:{number}"), err.as_str().into()));
    }
    Ok(())
}

/// Add `expression`, which after a leading `*` is literal.
fn add(builder: &mut Builder, expression: &[u8]) -> Result<(), regexp::Error> {
    match expression.strip_prefix(b"*") {
        Some(literal) => builder.add_literal(literal),
        None => builder.add(expression),
    }
}

/// End the program because of a wrong expression.
fn refuse(err: regexp::Error, opt: &Opt) -> ! {
    if !opt.s {
        libr9::eprintln!("grep: {err}");
    }
    libr9::exits(err.as_str())
}

/// Count the lines of `input` that are selected, and print them if they are asked for.
/// When all that matters is whether there is one, the first ends the search.
fn search(
    input: &mut Input,
    regexp: &Regexp,
    opt: &Opt,
    tag: Option<&str>,
    out: &mut Output,
) -> Result<usize, Error> {
    let (mut number, mut selected) = (0_usize, 0);
    while let Some(line) = input.line()? {
        number += 1;
        if regexp.find(line).is_some() == opt.v {
            continue;
        }
        selected += 1;
        if opt.s || opt.l || opt.not_l {
            break;
        }
        if opt.c {
            continue;
        }
        write_tag(out, tag);
        if opt.n {
            write!(out, "{number}:");
        }
        out.write(line);
        out.write(b"\n");
        if opt.b {
            out.flush();
        }
    }
    Ok(selected)
}

/// Write the name of the file a line is from, if it is to have one.
fn write_tag(out: &mut Output, tag: Option<&str>) {
    if let Some(name) = tag {
        write!(out, "{name}:");
    }
}
