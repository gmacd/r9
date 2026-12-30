//! The processes in `/proc`.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use crate::{
    Dir, Error, File, Forked, OREAD, Process, RFNOTEG, RFPROC, Waited, last_error, syscall,
};

/// The error for a process that is not there any more.
const ERR_GONE: &str = "process does not exist";

/// The most bytes a status line takes, with room to spare.
const STATUS_LEN: usize = 256;

/// Make a child process, with [`RFPROC`](crate::RFPROC) in `flags`.  A child has no error
/// reported and no output buffered.
pub fn fork(flags: u64) -> Result<Forked, Error> {
    syscall::rfork(flags).ok_or_else(last_error)
}

/// Change the groups this process is in to the ones `flags` asks for, such as
/// [`RFNAMEG`](crate::RFNAMEG) for a copy of its name space, which its later children
/// share.  The processes it shared the old ones with keep those.  A failure changes
/// nothing, and `flags` with [`RFPROC`](crate::RFPROC), which is for [`fork`], fails.
pub fn change_groups(flags: u64) -> Result<(), Error> {
    if flags & RFPROC != 0 {
        return Err("bad flags".into());
    }
    syscall::rfork(flags).map(|_| ()).ok_or_else(last_error)
}

/// Leave the note group this process is in for a new one, which its later children are
/// in too.
pub fn new_note_group() -> Result<(), Error> {
    change_groups(RFNOTEG)
}

/// The pid of this process.
pub fn own_pid() -> Result<u64, Error> {
    let mut text = [0; 20];
    let len = File::open("#c/pid", OREAD)?.read(&mut text)?;
    let pid = core::str::from_utf8(&text[..len]).ok().and_then(|pid| pid.trim().parse().ok());
    pid.ok_or_else(|| "bad pid".into())
}

/// A child that has ended, its status, which is empty for success, and its times, as
/// [`Waited`](crate::Waited) has them.
pub struct Ended {
    pub pid: u64,
    pub status: String,
    pub user: u64,
    pub system: u64,
    pub real: u64,
}

/// Wait for a child to end.  Having none is an error.
pub fn wait() -> Result<Ended, Error> {
    let mut message = [0; syscall::AWAIT_LEN];
    let len = syscall::await_message(&mut message).ok_or_else(last_error)?;
    let waited = Waited::from_message(&mut message[..len]).ok_or("bad wait message")?;
    let Waited { pid, user, system, real, status } = waited;
    Ok(Ended { pid, status: syscall::text_of(status).collect(), user, system, real })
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

/// Whether the process `pid` runs no more, though its parent may not have waited for it, or it may
/// be [kept](Process::is_broken).
pub fn has_ended(pid: u64) -> bool {
    process(pid).is_ok_and(|process| process.is_none_or(|process| process.is_broken()))
}

/// The processes there are, by pid, with those that are [kept](Process::is_broken).  One that ends while they are read may be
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
