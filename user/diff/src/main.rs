//! Plan 9's `diff`: `diff [-abcefmnruw] file1 ... file2` prints which lines to change to make the last file of
//! each of the others.
//!
//! A directory stands for the file in it that has the name of the other one.  Of two directories the files with the
//! same names are compared, and with `-r` also the directories in them.  `-` is standard input.
//!
//! `-n` adds the names of the files to each change; `-e` prints a script for `ed`, and `-f` a similar one from the
//! first line on; `-c` prints three lines around the changes, `-a` the whole file, and `-u` prints
//! what other systems' `patch` reads.  `-b` passes over differences in the amount of blanks, and `-w` over all white space.  `-m`
//! prints the names before the changes, as it is with more than two files.
//!
//! The exit status is empty when there is no difference, `some`, or `error` when something could not be compared.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, rc::Rc, string::String, vec::Vec};

use libr9::{Dir, Error, Input, Output, path_stat};
use tools::diff::{self, Form, Options, Printer};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let (mut options, names) = Options::parse(libr9::args().skip(1))
        .unwrap_or_else(|| libr9::usage("diff [-abcefmnruw] file1 ... file2"));
    let Some((last, others)) = names.split_last() else { return };
    options.has_header |= others.len() == 1 && is_dir(others[0]) && is_dir(last);
    let mut comparison =
        Comparison { options, out: Output::stdout(), is_different: false, stdin: None };
    for name in others {
        comparison.operands([name, last]);
    }
    let status = if comparison.is_different { "some" } else { "" };
    drop(comparison);
    libr9::exits(if libr9::reported().is_some() { "error" } else { status })
}

fn is_dir(name: &str) -> bool {
    name != "-" && path_stat(name).is_ok_and(|stat| stat.is_dir())
}

/// The last name in `path`.
fn last_name(path: &str) -> &str {
    let path = path.trim_end_matches('/');
    path.rsplit_once('/').map_or(path, |(_, name)| name)
}

struct Comparison {
    options: Options,
    out: Output,
    is_different: bool,
    /// What standard input gave.
    stdin: Option<Rc<Vec<u8>>>,
}

impl Comparison {
    /// Compare two operands of the command line.
    fn operands(&mut self, [a, b]: [&str; 2]) {
        match (is_dir(a), is_dir(b)) {
            (true, true) => self.directories([a, b]),
            (true, false) => self.files([&format!("{a}/{}", last_name(b)), b]),
            (false, true) => self.files([a, &format!("{b}/{}", last_name(a))]),
            (false, false) => self.files([a, b]),
        }
    }

    /// Compare what is in two directories, by the order of the names.
    fn directories(&mut self, dirs: [&str; 2]) {
        let [Some(a), Some(b)] = dirs.map(entries) else { return };
        let (mut a, mut b) = (a.iter().peekable(), b.iter().peekable());
        while let Some(name) = a.peek().into_iter().chain(b.peek()).map(|entry| &entry.0).min() {
            let found = [&mut a, &mut b].map(|side| side.next_if(|entry| entry.0 == *name));
            let paths = dirs.map(|dir| format!("{dir}/{name}"));
            let paths = [paths[0].as_str(), paths[1].as_str()];
            match found {
                [Some((_, true)), Some((_, true))] if self.options.is_recursive => {
                    self.directories(paths);
                }
                [Some((_, true)), Some((_, true))] => {
                    writeln!(self.out, "Common subdirectories: {} and {}", paths[0], paths[1]);
                }
                [Some((_, false)), Some((_, false))] => self.files(paths),
                [Some((_, is_dir)), Some(_)] => {
                    let [dir, file] = if *is_dir { paths } else { [paths[1], paths[0]] };
                    self.is_different = true;
                    writeln!(self.out, "{dir} is a directory and {file} is not");
                }
                [first, _] => {
                    self.is_different = true;
                    if matches!(self.options.form, Form::Plain | Form::Named) {
                        let dir = dirs[usize::from(first.is_none())];
                        writeln!(self.out, "Only in {dir}: {name}");
                    }
                }
            }
        }
    }

    /// Compare two files.
    fn files(&mut self, names: [&str; 2]) {
        let [Some(a), Some(b)] = names.map(|name| self.contents(name)) else { return };
        if a == b {
            return;
        }
        if !diff::is_text(&a) || !diff::is_text(&b) {
            self.is_different = true;
            writeln!(self.out, "binary files {} {} differ", names[0], names[1]);
        } else if let Err(err) = self.texts(names, [&a, &b]) {
            libr9::report(names[0], err);
        }
    }

    /// All that is in the file `name`.  Standard input is read once and kept.  An error is reported.
    fn contents(&mut self, name: &str) -> Option<Rc<Vec<u8>>> {
        if name == "-"
            && let Some(bytes) = &self.stdin
        {
            return Some(Rc::clone(bytes));
        }
        let read = || {
            let (mut input, mut bytes) = (Input::open_or_stdin(name)?, Vec::new());
            while let Some(block) = input.block()? {
                tools::append(&mut bytes, block)?;
            }
            Ok(Rc::new(bytes))
        };
        let bytes = read().inspect_err(|&err| libr9::report(name, err)).ok()?;
        if name == "-" {
            self.stdin = Some(Rc::clone(&bytes));
        }
        Some(bytes)
    }

    fn texts(&mut self, names: [&str; 2], [a, b]: [&[u8]; 2]) -> Result<(), Error> {
        let (old, new) = (diff::lines(a)?, diff::lines(b)?);
        let changes = diff::changes(&old, &new, self.options.blanks)?;
        if changes.is_empty() {
            return Ok(());
        }
        self.is_different = true;
        if self.options.has_header {
            self.out.write(self.options.header(names).as_bytes());
        }
        let printer = Printer { names, old: &old, new: &new, changes: &changes };
        printer.print(self.options.form, &mut |bytes| self.out.write(bytes));
        Ok(())
    }
}

/// The names in the directory `path`, sorted, and whether each is a directory itself.  An error is reported.
fn entries(path: &str) -> Option<Vec<(String, bool)>> {
    let entries = Dir::open(path).and_then(|mut dir| dir.read_all());
    let entries = entries.inspect_err(|&err| libr9::report(path, err)).ok()?;
    let mut entries: Vec<_> = entries
        .into_iter()
        .map(|entry| (entry.is_dir(), entry.name))
        .map(|(d, n)| (n, d))
        .collect();
    entries.sort_by(|a, b| a.0.cmp(&b.0));
    entries.dedup_by(|a, b| a.0 == b.0);
    Some(entries)
}
