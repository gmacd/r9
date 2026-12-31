//! Plan 9's `ramfs`: `ramfs [-m megabytes] [old]` serves a tree of files in
//! memory, empty at first, and mounts it on `old`, or `/tmp`, in the name space the
//! command shares with the process that ran it, where files can be created.  With `-s name` it
//! posts the connection as `/srv/name` instead, for `mount`.  The command ends
//! once that is done.  The files may take 64 megabytes, or what `-m` says, with
//! what it takes to keep track of them; past that the tree is full.
//!
//! A file belongs to who makes it, and the directory `old` to who ran the command: others can make
//! no files there until `chmod` lets them.  Who may do what goes by the owner, the group and the mode, as
//! `fileserver` says.
//!
//! The server is a child, which answers one request at a time.  It ends when nothing is
//! mounted from it, it is not posted, and nobody has a file of it open, as a program that was
//! started from it has its own for as long as it runs.  The files end with it.
//!
//! A server that has ended leaves the file it was posted as in `/srv`, where a
//! mount of it fails until somebody removes it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

use libr9::{Clock, Error, File};

/// The bytes of a megabyte.
const MEGABYTE: usize = 1024 * 1024;

/// The megabytes the files may take when nothing is said.
const MEGABYTES: usize = 64;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut name, mut megabytes) = (None, MEGABYTES);
    while let Some(flag) = flags.next_flag() {
        let Some(value) = flags.value() else { usage() };
        match flag {
            's' => name = Some(value),
            'm' => megabytes = value.parse().unwrap_or(0),
            _ => usage(),
        }
    }
    let mut names = flags.operands();
    let (old, None) = (names.next(), names.next()) else { usage() };
    let budget = megabytes.checked_mul(MEGABYTE).filter(|&bytes| bytes > 0);
    let Some(budget) = budget.filter(|_| name.is_none() || old.is_none()) else { usage() };
    let (what, started) = match name {
        Some(name) => {
            let path = format!("/srv/{name}");
            let started = start(budget).and_then(|server| libr9::post_server(&server, name, 0o600));
            (path, started)
        }
        None => {
            let old = old.unwrap_or("/tmp");
            let how = libr9::MREPL | libr9::MCREATE;
            (
                old.into(),
                start(budget).and_then(|server| libr9::path_mount(&server, old, how, None)),
            )
        }
    };
    if let Err(err) = started {
        libr9::fail(&what, err)
    }
}

/// Start the server, with `budget` bytes for the files, and return the connection
/// to it.
fn start(budget: usize) -> Result<File, Error> {
    let owner = libr9::own_user()?;
    libr9::start_server(&[], |connection| {
        let mut clock = Clock::open();
        let read = |buf: &mut [u8]| connection.read(buf).ok();
        memfs::serve(budget, &owner, || clock.now(), read, |buf| connection.write(buf).is_ok())
    })
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("ramfs [-m megabytes] [-s name | old]")
}
