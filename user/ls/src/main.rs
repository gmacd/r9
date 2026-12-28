//! Plan 9's `ls`: `ls [-dlmnpqrstuFQT] [name ...]` lists each named directory, or
//! the names themselves when an operand is no directory or `-d` is given.  With no
//! operand it lists the current directory.  A directory is opened first and, when
//! that says it is no directory, the operand is shown as it stands; an operand that
//! fails is reported and the next gets its turn.
//!
//! Entries of a listed directory come in the order the server gives them, sorted by
//! name in bytes unless `-n`, by modification time latest first with `-t`, and
//! reversed with `-r`.  The columns `-s`, `-q` and `-l` stand before the name, and
//! `-F` marks a directory with `/` and a file that any may execute with `*`.  `-m`,
//! `-u`, `-T` and `-Q` are taken and do nothing yet.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};

use core::cmp::Ordering;

use libr9::{DMDIR, Date, Dir, Error, Output, OwnedStat, path_stat};

/// The mode bit of an append-only file, which the server here never gives.
const DMAPPEND: u32 = 0x4000_0000;

/// The mode bit of a file one fid at a time may open, which the server here never
/// gives.
const DMEXCL: u32 = 0x2000_0000;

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
    let mut names: Vec<&str> = flags.operands().collect();
    if names.is_empty() {
        names.push(".");
    }
    for name in names {
        if let Err(err) = list(name, &mut out, &opt) {
            libr9::report(name, err);
        }
    }
}

/// What the flags ask for.
#[derive(Clone, Copy, Default)]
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

impl Opt {
    /// Whether a column or `-F` needs the stat of a file shown as it stands.
    fn wants_stat(&self) -> bool {
        self.l || self.s || self.q || self.f
    }
}

/// List `name`: the entries of the directory it is, unless `-d`, or the name itself.
/// An operand that is no directory is shown as it stands, and one that fails in
/// another way is an error the caller reports.
fn list(name: &str, out: &mut Output, opt: &Opt) -> Result<(), Error> {
    if opt.d {
        return show(name, out, opt);
    }
    match Dir::open(name) {
        Ok(mut dir) => {
            let mut entries = dir.read_all()?;
            sort(&mut entries, opt);
            for entry in &entries {
                print(out, Some(entry), name, &entry.name, opt);
            }
            Ok(())
        }
        Err(err) if err.is_not_directory() => show(name, out, opt),
        Err(err) => Err(err),
    }
}

/// Show the operand `name` itself, with its stat when a column or `-F` asks for it.
fn show(name: &str, out: &mut Output, opt: &Opt) -> Result<(), Error> {
    let stat = opt.wants_stat().then(|| path_stat(name)).transpose()?;
    print(out, stat.as_ref(), "", name, opt);
    Ok(())
}

/// Put the entries in the order the flags ask: by name, or by time latest first with
/// `-t`, and reversed with `-r`.  `-n` leaves them as the server gave them.
fn sort(entries: &mut [OwnedStat], opt: &Opt) {
    if !opt.n {
        entries.sort_by(|a, b| order(a, b, opt));
    }
    if opt.r {
        entries.reverse();
    }
}

/// The order of two entries: latest first with `-t`, each then by name in bytes.
fn order(a: &OwnedStat, b: &OwnedStat, opt: &Opt) -> Ordering {
    if opt.t {
        b.mtime.cmp(&a.mtime).then_with(|| a.name.cmp(&b.name))
    } else {
        a.name.cmp(&b.name)
    }
}

/// Print one entry: the columns asked for, its name, and the `-F` mark.  `dir` is the
/// directory being listed, empty when `name` is shown as it stands; the name prints
/// as `dir/name`, bare with `-p` or when the directory is `.`.
fn print(out: &mut Output, stat: Option<&OwnedStat>, dir: &str, name: &str, opt: &Opt) {
    if let Some(stat) = stat {
        columns(out, stat, opt);
    }
    if opt.p || dir.is_empty() || dir == "." {
        write!(out, "{name}");
    } else {
        write!(out, "{dir}/{name}");
    }
    if opt.f
        && let Some(stat) = stat
    {
        if stat.is_dir() {
            write!(out, "/");
        } else if stat.mode & 0o111 != 0 {
            write!(out, "*");
        }
    }
    writeln!(out);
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
            mode(stat.mode),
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

/// The mode as 11 characters: `d` or `a` for the kind of the file, `l` for one fid at
/// a time may open, and the three `rwx` triplets of the low nine bits.
fn mode(mode: u32) -> String {
    let kind = if mode & DMDIR != 0 {
        'd'
    } else if mode & DMAPPEND != 0 {
        'a'
    } else {
        '-'
    };
    let exclusive = if mode & DMEXCL != 0 { 'l' } else { '-' };
    format!("{kind}{exclusive}{}{}{}", triplet(mode >> 6), triplet(mode >> 3), triplet(mode))
}

/// One `rwx` triplet: the three permission bits of the file, of its group, or of
/// the others.
fn triplet(perm: u32) -> &'static str {
    match perm & 7 {
        0 => "---",
        1 => "--x",
        2 => "-w-",
        3 => "-wx",
        4 => "r--",
        5 => "r-x",
        6 => "rw-",
        _ => "rwx",
    }
}

/// The type as one character, or `?` when it is not printable ASCII.
fn type_char(ty: u16) -> char {
    char::from_u32(u32::from(ty)).filter(|c| c.is_ascii_graphic()).unwrap_or('?')
}
