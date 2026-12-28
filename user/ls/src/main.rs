//! Plan 9's `ls`: `ls [-dlmnpqrstuFQT] [name ...]` lists what is in each directory
//! named, and shows any other file, or with `-d` a directory too, by its name alone.
//! With no operand it lists the current directory.  An operand that fails is reported
//! and the next gets its turn.
//!
//! The operands stay in the order given, and only the entries of each directory are
//! sorted: by name in bytes, or with `-t` latest first and then by name, or with `-n`
//! as the server gives them.  `-r` reverses each of these.  An entry is shown as
//! `dir/name`, or as `name` when the directory is `.`; `-p` shows only the last
//! element of any name.
//!
//! Before the name come the columns `-s`, the size in Kbytes rounded up, `-q`, the
//! qid, and `-l`: mode, device type and number, owner, group, size, and time of last
//! change in UTC.  The time never has a year, which waits for a clock.  A type that
//! is no printable ASCII character is shown as `?`.  `-F` marks a directory with `/`
//! and a file that anybody may execute with `*`.  `-m`, `-u`, `-T` and `-Q` are taken
//! and do nothing yet.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::{Date, Dir, Error, Mode, Output, OwnedStat, path, path_stat};

/// The program's main: the runtime's `_start` calls it.  The exit status is the last
/// error reported.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut opt = Opt::default();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'd' => opt.d = true,
            'l' => opt.l = true,
            'n' => opt.n = true,
            'p' => opt.p = true,
            'q' => opt.q = true,
            'r' => opt.r = true,
            's' => opt.s = true,
            't' => opt.t = true,
            'F' => opt.f = true,
            'm' | 'u' | 'T' | 'Q' => {}
            _ => libr9::usage("ls [-dlmnpqrstuFQT] [name ...]"),
        }
    }
    let mut out = Output::stdout();
    let mut names = flags.operands().peekable();
    let current = names.peek().is_none().then_some(".");
    for name in current.into_iter().chain(names) {
        list(name, &mut out, &opt).unwrap_or_else(|err| libr9::report(name, err));
    }
}

/// What the flags ask for.
#[derive(Default)]
struct Opt {
    d: bool,
    l: bool,
    n: bool,
    p: bool,
    q: bool,
    r: bool,
    s: bool,
    t: bool,
    f: bool,
}

/// List `name`: what is in it when it is a directory, unless `-d`, or else itself.
fn list(name: &str, out: &mut Output, opt: &Opt) -> Result<(), Error> {
    if opt.d {
        return show(name, out, opt);
    }
    match Dir::open(name) {
        Ok(mut dir) => {
            let mut entries = dir.read_all()?;
            sort(&mut entries, opt);
            show_entries(name, &entries, out, opt);
            Ok(())
        }
        Err(err) if err.is_not_directory() => show(name, out, opt),
        Err(err) => Err(err),
    }
}

/// Show the file `name` itself.  Its stat is needed also when nothing of it is shown,
/// to know that the file is there.
fn show(name: &str, out: &mut Output, opt: &Opt) -> Result<(), Error> {
    let stat = path_stat(name)?;
    columns(out, &stat, opt);
    finish(out, if opt.p { path::base_name(name) } else { name }, &stat, opt);
    Ok(())
}

/// Show the `entries` of the directory `dir`, with one `/` after it however many it
/// was given with.
fn show_entries(dir: &str, entries: &[OwnedStat], out: &mut Output, opt: &Opt) {
    let dir = dir.trim_end_matches('/');
    for entry in entries {
        columns(out, entry, opt);
        if !opt.p && dir != "." {
            write!(out, "{dir}/");
        }
        finish(out, &entry.name, entry, opt);
    }
}

/// Put the entries in the order the flags ask for.
fn sort(entries: &mut [OwnedStat], opt: &Opt) {
    if !opt.n {
        entries.sort_by(if opt.t { OwnedStat::by_time } else { OwnedStat::by_name });
    }
    if opt.r {
        entries.reverse();
    }
}

/// End a line with `name` and its `-F` mark, which takes the place of any slashes
/// `name` ends with.
fn finish(out: &mut Output, name: &str, stat: &OwnedStat, opt: &Opt) {
    let mark = match stat {
        _ if !opt.f => "",
        _ if stat.is_dir() => "/",
        _ if stat.mode & 0o111 != 0 => "*",
        _ => "",
    };
    let name = if mark.is_empty() { name } else { name.trim_end_matches('/') };
    writeln!(out, "{name}{mark}");
}

/// The columns `-s`, `-q` and `-l` ask for, in that order, each followed by a space.
fn columns(out: &mut Output, stat: &OwnedStat, opt: &Opt) {
    if opt.s {
        write!(out, "{:>4} ", stat.length.div_ceil(1024));
    }
    if opt.q {
        write!(out, "({:016x} {} {:02x}) ", stat.qid.path, stat.qid.version, stat.qid.ty);
    }
    if opt.l {
        let date = Date::from_seconds(i64::from(stat.mtime));
        write!(
            out,
            "{} {} {} {} {} {:>7} {} {:2} {:02}:{:02} ",
            Mode(stat.mode),
            type_char(stat.ty),
            stat.dev,
            stat.uid,
            stat.gid,
            stat.length,
            date.month_name(),
            date.day,
            date.hour,
            date.minute
        );
    }
}

/// The type as one character, or `?` when it is not printable ASCII.
fn type_char(ty: u16) -> char {
    char::from_u32(u32::from(ty)).filter(|c| c.is_ascii_graphic()).unwrap_or('?')
}
