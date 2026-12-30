//! Plan 9's `man`: `man [-Snw] [section ...] title ...` prints pages of the manual, which are in
//! `/lib/man/<section>/<title>`.  The `man` crate says how they are written.
//!
//! - The words before the first title that are the names of sections say which to look in, or else
//!   it is all.
//! - A title is the name of a page's file, or in a section without such a file a name that the NAME
//!   section of a page gives.  With `-S` it is only that of a file.  One with a `/` is a path.
//! - `-w` prints the paths of the pages, and `-n` is how it is without a flag.
//!
//! A title without a page is reported, and the status is then `no man`.  A page that can't be read
//! is reported with its error, which is the status when each title has a page.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use libr9::{Dir, Error, Input, Output, OwnedStat};

/// Where the sections are.
const MANUAL: &str = "/lib/man";

/// The longest line of a page, which fits in a window with its scroll bar.
const WIDTH: usize = 70;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut names_only, mut paths_only) = (false, false);
    while let Some(flag) = flags.next_flag() {
        match flag {
            'S' => names_only = true,
            'w' => paths_only = true,
            'n' => {}
            _ => usage(),
        }
    }
    let mut titles = flags.operands().peekable();
    let mut sections = Vec::new();
    while let Some(section) = titles.next_if(|word| is_section(word)) {
        sections.push(String::from(section));
    }
    let titles: Vec<_> = titles.collect();
    if titles.is_empty() {
        usage();
    }
    if sections.is_empty() && titles.iter().any(|title| !title.contains('/')) {
        sections = entries(MANUAL).unwrap_or_else(|err| libr9::fail(MANUAL, err));
    }

    let mut out = Output::stdout();
    let mut is_first = true;
    let mut is_missing = false;
    let mut shown = Vec::new();
    for title in titles {
        let paths = find(title, &sections, names_only);
        if paths.is_empty() {
            libr9::eprintln!("man: {title}: no manual page");
            is_missing = true;
        }
        for path in paths {
            if shown.contains(&path) {
                continue;
            }
            match read(&path) {
                Ok(_) if paths_only => writeln!(out, "{path}"),
                Ok(page) => {
                    if !core::mem::take(&mut is_first) {
                        out.write(b"\n");
                    }
                    out.write(man::format(&page, WIDTH).as_bytes());
                }
                Err(err) => libr9::report(&path, err),
            }
            shown.push(path);
        }
    }
    if is_missing {
        libr9::exits("no man");
    }
}

fn is_section(word: &str) -> bool {
    !word.is_empty()
        && !word.starts_with('.')
        && !word.contains('/')
        && libr9::path_stat(&format!("{MANUAL}/{word}")).is_ok_and(|stat| stat.is_dir())
}

/// The paths of the pages for `title` in the `sections`.
fn find(title: &str, sections: &[String], names_only: bool) -> Vec<String> {
    if title.contains('/') {
        return Vec::from([title.into()]);
    }
    let title = title.to_lowercase();
    let file = if title == "intro" { "0intro" } else { &title };
    let mut found = Vec::new();
    for section in sections {
        let dir = format!("{MANUAL}/{section}");
        let path = format!("{dir}/{file}");
        if !title.starts_with('.') && is_file(&path) {
            found.push(path);
        } else if !names_only {
            find_name(&title, &dir, &mut found);
        }
    }
    found
}

/// Add the paths of the pages in `dir` that give `name` in their NAME section to `found`.
fn find_name(name: &str, dir: &str, found: &mut Vec<String>) {
    let files = entries(dir).unwrap_or_else(|err| {
        libr9::report(dir, err);
        Vec::new()
    });
    for path in files.iter().map(|file| format!("{dir}/{file}")) {
        match read(&path) {
            Ok(page) => {
                if man::names(&page).0.iter().any(|other| other.to_lowercase() == name) {
                    found.push(path);
                }
            }
            Err(err) => libr9::report(&path, err),
        }
    }
}

fn is_file(path: &str) -> bool {
    libr9::path_stat(path).is_ok_and(|stat| !stat.is_dir())
}

/// The names of what is in `dir`, in order.
fn entries(dir: &str) -> Result<Vec<String>, Error> {
    let mut entries = Dir::open(dir)?.read_all()?;
    entries.sort_by(OwnedStat::by_name);
    Ok(entries.into_iter().map(|entry| entry.name).collect())
}

fn read(path: &str) -> Result<String, Error> {
    if libr9::path_stat(path)?.is_dir() {
        return Err("is a directory".into());
    }
    let mut input = Input::open(path)?;
    let mut bytes = Vec::new();
    while let Some(block) = input.block()? {
        bytes.extend_from_slice(block);
    }
    Ok(String::from_utf8_lossy(&bytes).into_owned())
}

fn usage() -> ! {
    libr9::usage("man [-Snw] [section ...] title ...")
}
