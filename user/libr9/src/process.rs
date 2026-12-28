//! The processes in `/proc`.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::{
    Dir, Error, File, Forked, OREAD, Process, RFFDG, RFNOTEG, RFPROC, last_error, syscall,
};

/// The error for a process that is not there any more.
const ERR_GONE: &str = "process does not exist";

/// The most bytes a status line takes, with room to spare.
const STATUS_LEN: usize = 256;

/// The most bytes a wait message takes: a pid, a space, and a status, which is
/// longest when it is a note.
const WAIT_LEN: usize = 20 + 1 + 96;

/// Make a child process, with [`RFPROC`](crate::RFPROC) in `flags`.  A child has no error
/// reported and no output buffered.
pub fn fork(flags: u64) -> Result<Forked, Error> {
    syscall::rfork(flags).ok_or_else(last_error)
}

/// Leave the note group this process is in for a new one, which its later children are
/// in too.
pub fn new_note_group() -> Result<(), Error> {
    syscall::rfork(RFNOTEG).map(|_| ()).ok_or_else(last_error)
}

/// The pid of this process.  The kernel tells a process only its children's pids, so
/// this makes one and asks `/proc` who its parent is.  Another child that ends meanwhile
/// is collected and lost.
pub fn own_pid() -> Result<u64, Error> {
    let (reader, writer) = File::pipe()?;
    match fork(RFPROC | RFFDG)? {
        Forked::Child => {
            drop(writer);
            let _ = reader.read(&mut [0]);
            syscall::exits("")
        }
        Forked::Parent(pid) => {
            let child = process(pid);
            drop(writer);
            while wait()?.pid != pid {}
            Ok(child?.ok_or(ERR_GONE)?.parent)
        }
    }
}

/// A child that has ended, and its status, which is empty for success.
pub struct Ended {
    pub pid: u64,
    pub status: String,
}

/// Wait for a child to end.  Having none is an error.
pub fn wait() -> Result<Ended, Error> {
    let mut message = [0; WAIT_LEN];
    let message = syscall::await_child(&mut message).ok_or_else(last_error)?;
    let (pid, status) = message.split_once(' ').ok_or("bad wait message")?;
    Ok(Ended { pid: pid.parse().map_err(|_| "bad wait message")?, status: status.into() })
}

/// The process `pid`, or `None` when there is none.
pub fn process(pid: u64) -> Result<Option<Process>, Error> {
    let mut line = [0; STATUS_LEN];
    let read = File::open(&format!("/proc/{pid}/status"), OREAD).and_then(|f| f.read(&mut line));
    match read {
        Ok(len) => match Process::from_status(&line[..len]) {
            Some(process) => Ok(Some(process)),
            None => Err("bad status line".into()),
        },
        Err(err) if err == ERR_GONE => Ok(None),
        Err(err) => Err(err),
    }
}

/// The processes there are, by pid.  One that ends while they are read may be
/// left out.
pub fn processes() -> Result<Vec<Process>, Error> {
    let mut dir = Dir::open("/proc")?;
    let mut processes = Vec::new();
    while let Some(entry) = dir.next_entry()? {
        if let Ok(pid) = entry.name.parse() {
            processes.extend(process(pid)?);
        }
    }
    processes.sort_unstable_by_key(|process| process.pid);
    processes.dedup_by_key(|process| process.pid);
    Ok(processes)
}
