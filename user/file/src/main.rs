//! Plan 9's `file`: `file [-m] [file ...]` says of each file, or of standard input, what is in it, by its
//! first bytes.  `-m` gives the MIME type instead.  Nothing is read from a device.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, File, Output, OwnedStat, report};
use tools::file::{DEVICE, DIRECTORY, HEAD_LEN, Kind};

/// The letters of what holds files with bytes of their own: servers, the boot archive, variables and
/// pipes.
const WITH_BYTES: &[u8] = b"Mre|";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut is_mime = false;
    let mut flags = libr9::flags();
    while let Some(flag) = flags.next_flag() {
        match flag {
            'm' => is_mime = true,
            _ => libr9::usage("file [-m] [file ...]"),
        }
    }
    let mut out = Output::stdout();
    let names: Vec<&str> = flags.operands().collect();
    if names.is_empty() {
        let kind = stdin().unwrap_or_else(|err| libr9::fail("stdin", err));
        if is_mime {
            writeln!(out, "{}", kind.mime);
        } else {
            writeln!(out, "stdin: {}", kind.words);
        }
        return;
    }
    let width = names.iter().map(|name| name.chars().count()).max().unwrap_or(0) + 2;
    let mut status = None;
    for name in names {
        match kind_at(name) {
            Ok(kind) => {
                let what = if is_mime { kind.mime } else { &kind.words };
                let gap = width - name.chars().count() - 1;
                writeln!(out, "{name}:{:gap$}{what}", "");
            }
            Err(err) => {
                report(name, err);
                status = Some(err);
            }
        }
    }
    if let Some(err) = status {
        libr9::exits(err.as_str());
    }
}

fn stdin() -> Result<Kind, Error> {
    let file = File::stdin();
    known(&file.stat()?).map_or_else(|| read(&file), Ok)
}

/// The kind of the file at `path`, which is opened only if it is to be read, as an open alone can
/// change something, or fail for a device.
fn kind_at(path: &str) -> Result<Kind, Error> {
    known(&libr9::path_stat(path)?).map_or_else(|| read(&File::open(path, libr9::OREAD)?), Ok)
}

/// What a stat alone says.  A server that makes up a file as it is read, as the window system does with
/// `mouse`, gives it neither a length nor a time.  Such a read may wait for ever.
fn known(stat: &OwnedStat) -> Option<Kind> {
    if stat.is_dir() {
        return Some(DIRECTORY);
    }
    let has_bytes = u8::try_from(stat.ty).is_ok_and(|letter| WITH_BYTES.contains(&letter));
    let is_made_up = stat.ty == u16::from(b'M') && stat.length == 0 && stat.mtime == 0;
    (!has_bytes || is_made_up).then_some(DEVICE)
}

fn read(file: &File) -> Result<Kind, Error> {
    let mut head = alloc::vec![0; HEAD_LEN];
    let mut len = 0;
    while len < HEAD_LEN {
        match file.read(&mut head[len..])? {
            0 => break,
            count => len += count,
        }
    }
    Ok(Kind::of(&head[..len]))
}
