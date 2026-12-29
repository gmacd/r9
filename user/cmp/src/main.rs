//! Plan 9's `cmp`: `cmp [-lLs] file1 file2 [offset1 [offset2]]` compares two files, and says
//! where the first byte is that differs.
//!
//! `-l` prints each byte that differs instead: its number, and what it is in each file, in
//! hexadecimal.  `-L` adds the number of the line that the first is in, which `-l` does not print.  `-s` prints nothing.
//! An offset is where a file is compared from, in decimal, in hexadecimal after `0x`, or in octal
//! after `0`.  Bytes and lines are counted from there, from 1 on.
//!
//! The exit status is empty when the files are the same, `differ`, `EOF` when one ends first and
//! is the same up to there, `open` for a file that can't be opened, or the error of one that can't be
//! read.  An error is printed, but not with `-s`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};

use libr9::{Error, File, Output};

/// The bytes compared at once.
const BLOCK: usize = 8192;

/// What to print.
#[derive(Default)]
struct Want {
    each: bool,
    line: bool,
    nothing: bool,
}

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut want = Want::default();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'l' => want.each = true,
            'L' => want.line = true,
            's' => want.nothing = true,
            _ => usage(),
        }
    }
    let operands: Vec<&str> = flags.operands().collect();
    let (names, offsets) = match operands[..] {
        [a, b] => ([a, b], ["0", "0"]),
        [a, b, at] => ([a, b], [at, "0"]),
        [a, b, at, from] => ([a, b], [at, from]),
        _ => usage(),
    };
    let files = [0, 1].map(|n| {
        let offset = offset(offsets[n]).unwrap_or_else(|| usage());
        open(names[n], offset).unwrap_or_else(|err| {
            if !want.nothing {
                libr9::eprintln!("cmp: {}: {err}", names[n]);
            }
            libr9::exits("open")
        })
    });
    libr9::exits(compare(names, &files, &want))
}

fn usage() -> ! {
    libr9::usage("cmp [-lLs] file1 file2 [offset1 [offset2]]")
}

/// The number that `text` is.
fn offset(text: &str) -> Option<i64> {
    let (digits, radix) = match text.strip_prefix("0x") {
        Some(digits) => (digits, 16),
        None if text.starts_with('0') => (text, 8),
        None => (text, 10),
    };
    i64::from_str_radix(digits, radix).ok().filter(|&offset| offset >= 0)
}

fn open(name: &str, offset: i64) -> Result<File, Error> {
    let file = File::open(name, libr9::OREAD)?;
    if offset > 0 {
        file.seek(offset, libr9::SEEK_SET)?;
    }
    Ok(file)
}

/// Compare `files`, print what is in `want`, and return the exit status.
fn compare(names: [&str; 2], files: &[File; 2], want: &Want) -> &'static str {
    let mut out = Output::stdout();
    let mut blocks = [[0; BLOCK]; 2];
    let (mut done, mut line, mut status) = (0, 1, "");
    loop {
        let mut lens = [0; 2];
        for n in 0..2 {
            lens[n] = fill(&files[n], &mut blocks[n]).unwrap_or_else(|err| {
                if want.nothing {
                    libr9::exits(err.as_str())
                }
                libr9::fail(names[n], err)
            });
        }
        let len = lens[0].min(lens[1]);
        for (at, (&a, &b)) in blocks[0][..len].iter().zip(&blocks[1][..len]).enumerate() {
            if a != b {
                let byte = done + at + 1;
                status = "differ";
                if want.nothing {
                    return status;
                }
                if !want.each {
                    let line = line + newlines(&blocks[0][..at]);
                    let note = if want.line { format!(" line {line}") } else { String::new() };
                    writeln!(out, "{} {} differ: byte {byte}{note}", names[0], names[1]);
                    return status;
                }
                writeln!(out, "{byte:6} {a:02x} {b:02x}");
            }
        }
        done += len;
        line += newlines(&blocks[0][..len]);
        if lens[0] != lens[1] {
            if !want.nothing {
                let name = names[usize::from(lens[1] < lens[0])];
                writeln!(out, "EOF on {name} after {done} bytes");
            }
            return if status.is_empty() { "EOF" } else { status };
        }
        if len < BLOCK {
            return status;
        }
    }
}

/// Read into all of `block`, or up to the end of `file`, and return how much that was.
fn fill(file: &File, block: &mut [u8]) -> Result<usize, Error> {
    let mut len = 0;
    while len < block.len() {
        match file.read(&mut block[len..])? {
            0 => break,
            more => len += more,
        }
    }
    Ok(len)
}

fn newlines(bytes: &[u8]) -> usize {
    bytes.iter().filter(|&&byte| byte == b'\n').count()
}
