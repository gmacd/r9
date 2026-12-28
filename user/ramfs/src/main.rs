//! Plan 9's `ramfs`: `ramfs [-m megabytes] [old]` serves a tree of files in
//! memory, empty at first, and mounts it on `old`, or `/tmp`, in the name space the
//! command shares with the process that ran it, where files can be created.  With `-s name` it
//! posts the connection as `/srv/name` instead, for `mount`.  The command ends
//! once that is done.  The files may take 64 megabytes, or what `-m` says, with
//! what it takes to keep track of them; past that the tree is full.
//!
//! The server is a child, which answers one request at a time.  The kernel
//! closes its end of the pipe when nothing is mounted from it and it is not
//! posted, and the server ends then, and the files with it.  It must hold nothing
//! that could keep a mount, its own among them, so it has a fresh name space and
//! environment, `/` as its directory, and no descriptor but its end of the pipe.
//!
//! A server that has ended leaves the file it was posted as in `/srv`, where a
//! mount of it fails until somebody removes it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;

/// The number of descriptors a process can have.
const NFD: u64 = 64;

/// The bytes of a megabyte.
const MEGABYTE: usize = 1024 * 1024;

/// The megabytes the files may take when nothing is said.
const MEGABYTES: usize = 64;

/// How the server is forked: with its own copy of the descriptors, to close, a
/// name space with no mounts, an empty environment, and no parent to wait for it.
const SERVER: u64 =
    libr9::RFPROC | libr9::RFFDG | libr9::RFCNAMEG | libr9::RFCENVG | libr9::RFNOWAIT;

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
    let Some((ours, theirs)) = libr9::pipe() else { libr9::fail("ramfs") };
    match libr9::rfork(SERVER) {
        Some(libr9::Forked::Child) => serve(theirs, budget),
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::fail("ramfs"),
    }
    if !libr9::close(theirs) {
        libr9::fail("ramfs")
    }
    let done = match name {
        Some(name) => post(ours, name),
        None => {
            let how = libr9::MREPL | libr9::MCREATE;
            libr9::mount(ours, u64::MAX, old.unwrap_or("/tmp"), how, None)
        }
    };
    if !done {
        libr9::fail("ramfs")
    }
    libr9::close(ours);
}

/// Serve the connection `fd` until it ends, with `budget` bytes for the files, and
/// exit.
fn serve(fd: u64, budget: usize) -> ! {
    for other in (0..NFD).filter(|&other| other != fd) {
        libr9::close(other);
    }
    if !libr9::chdir("/") {
        libr9::exits("chdir failed")
    }
    let served = memfs::serve(budget, |buf| libr9::read(fd, buf), |buf| libr9::write_all(fd, buf));
    libr9::exits(served.err().unwrap_or(""))
}

/// Post the descriptor `fd` as `/srv/name`, and return whether that was done.  A
/// file that could not be given the descriptor does not stay.
fn post(fd: u64, name: &str) -> bool {
    let path = format!("/srv/{name}");
    let Some(file) = libr9::create(&path, libr9::OWRITE, 0o600) else { return false };
    let number = format!("{fd}");
    let is_posted = libr9::write(file, number.as_bytes()) == Some(number.len());
    if !is_posted {
        let _ = libr9::remove(&path);
    }
    libr9::close(file) && is_posted
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::eprintln!("usage: ramfs [-m megabytes] [-s name | old]");
    libr9::exits("usage")
}
