//! Plan 9's `file`: `file [-m] [file ...]` says of each file, or of standard input, what is in it, by its
//! first bytes.  `-m` gives the MIME type instead.  Nothing is read from a device.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;

use libr9::{Error, File, Output, report};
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
        let kind = kind(&File::stdin()).unwrap_or_else(|err| libr9::fail("stdin", err));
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
        match File::open(name, libr9::OREAD).and_then(|file| kind(&file)) {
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

fn kind(file: &File) -> Result<Kind, Error> {
    let stat = file.stat()?;
    if stat.is_dir() {
        return Ok(DIRECTORY);
    }
    let has_bytes = u8::try_from(stat.ty).is_ok_and(|letter| WITH_BYTES.contains(&letter));
    if !has_bytes || file.is_console() {
        return Ok(DEVICE);
    }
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
