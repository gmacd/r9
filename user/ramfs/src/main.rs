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

use libr9::{Error, File, Forked};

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
    let (what, started) = match name {
        Some(name) => {
            let path = format!("/srv/{name}");
            let started = start(budget).and_then(|server| post(&server, &path));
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
    let (ours, theirs) = File::pipe()?;
    match libr9::fork(SERVER)? {
        Forked::Child => serve(theirs, budget),
        Forked::Parent(_) => Ok(ours),
    }
}

/// Serve `connection` until it ends, with `budget` bytes for the files, and exit.  The
/// end may come before the last reply is written, which must not be fatal.
fn serve(connection: File, budget: usize) -> ! {
    let _ = libr9::on_note(|note| note == libr9::NOTE_CLOSED_PIPE);
    for other in (0..NFD).filter(|&other| other != connection.fd()) {
        let _ = File::from_fd(other).close();
    }
    if let Err(err) = libr9::path_chdir("/") {
        libr9::exits(err.as_str())
    }
    let read = |buf: &mut [u8]| connection.read(buf).ok();
    let served = memfs::serve(budget, read, |buf| connection.write(buf).is_ok());
    libr9::exits(served.err().unwrap_or(""))
}

/// Post `connection` as the file `path` in `/srv`.  A file that could not be given
/// the descriptor does not stay.
fn post(connection: &File, path: &str) -> Result<(), Error> {
    let number = format!("{}", connection.fd());
    let posted = File::create(path, libr9::OWRITE, 0o600)?.write(number.as_bytes());
    if posted.is_err() {
        let _ = libr9::path_remove(path);
    }
    posted
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("ramfs [-m megabytes] [-s name | old]")
}
