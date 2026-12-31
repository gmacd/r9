//! What the process table tells others about its processes.  Each function
//! copies what it reads out in one hold of the table lock, so the caller
//! formats it with no lock held, and what it holds may be out of date by then.
//! A process that has ended is not there, whether its parent has collected it
//! or not.

use super::text::Edition;
use super::*;
use crate::dev::PATH_MAX;

/// The most bytes of its arguments a process keeps.
pub const ARGS_LEN: usize = 127;

/// The error string for a pid no live process has.
pub const ERR_GONE: &str = "process does not exist";

/// The arguments a process was started with: a space between each and the
/// next, cut to [`ARGS_LEN`] bytes.
#[derive(Clone, Copy)]
pub struct Args {
    bytes: [u8; ARGS_LEN],
    len: usize,
}

impl Args {
    /// No arguments.
    pub(super) const fn new() -> Args {
        Args { bytes: [0; ARGS_LEN], len: 0 }
    }

    /// The text of `args`.  A character the cut goes through is left out, and
    /// text that is not cut is kept whole.
    pub fn join(args: &[&[u8]]) -> Args {
        let mut text = Args::new();
        for (i, arg) in args.iter().enumerate() {
            if (i > 0 && !text.push(b" ")) || !text.push(arg) {
                break;
            }
        }
        text
    }

    /// Add as much of `more` as fits, in whole characters when that is not
    /// all, and return whether it is all.
    pub(super) fn push(&mut self, more: &[u8]) -> bool {
        let room = &mut self.bytes[self.len..];
        let fits = more.len() <= room.len();
        let more = cut(more, room.len());
        room[..more.len()].copy_from_slice(more);
        self.len += more.len();
        fits
    }

    /// The text's bytes, which are what the process was given and may be no
    /// UTF-8.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

/// The file of the program that a process runs: its path, as its exec found it, and what it held
/// then.  There is neither for a process that came from no exec.
#[derive(Clone, Copy)]
pub struct ProgramFile {
    bytes: [u8; PATH_MAX],
    len: usize,
    edition: Option<Edition>,
}

impl ProgramFile {
    /// No file.
    pub const fn new() -> ProgramFile {
        ProgramFile { bytes: [0; PATH_MAX], len: 0, edition: None }
    }

    /// Make this the file at `path`, which is the name of a Chan and so is no longer than
    /// [`PATH_MAX`].  It held `edition` before the exec read it, if its device can tell.
    pub fn set(&mut self, path: &[u8], edition: Option<Edition>) {
        self.edition = edition;
        self.len = path.len().min(PATH_MAX);
        self.bytes[..self.len].copy_from_slice(&path[..self.len]);
    }

    pub fn path(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    pub fn edition(&self) -> Option<Edition> {
        self.edition
    }
}

impl Default for ProgramFile {
    fn default() -> Self {
        Self::new()
    }
}

/// The first `max` of `bytes`, or up to three fewer when a character would be there only
/// in part.  Fewer bytes than that are as they were.
pub(crate) fn cut(bytes: &[u8], max: usize) -> &[u8] {
    if bytes.len() > max { whole_chars(&bytes[..max]) } else { bytes }
}

/// `bytes` without the character at its end that is only there in part.
fn whole_chars(bytes: &[u8]) -> &[u8] {
    match core::str::from_utf8(bytes) {
        Err(err) if err.error_len().is_none() => &bytes[..err.valid_up_to()],
        _ => bytes,
    }
}

/// One process as it was at one moment.
#[derive(Clone, Copy)]
pub struct Info {
    pub pid: Pid,
    pub parent: Pid,
    pub state: State,
    pub times: Times,
    pub user: User,
    name: [u8; NAME_LEN],
}

impl Info {
    /// The first `max` bytes of the process's name, without a character the
    /// cut goes through.
    pub fn name(&self, max: usize) -> &str {
        let end = self.name.iter().position(|&b| b == 0).unwrap_or(NAME_LEN);
        core::str::from_utf8(whole_chars(&self.name[..end.min(max)])).unwrap_or("")
    }
}

/// Run `f` with the live process `pid`, or fail when there is none.  This
/// holds the table lock.
pub(super) fn with_live<R>(
    pid: Pid,
    f: impl FnOnce(&mut Proc) -> crate::Result<R>,
) -> crate::Result<R> {
    with_table(|table| {
        let mut live = table.procs.iter_mut().filter(|proc| proc.is_live());
        f(live.find(|proc| proc.pid == pid).ok_or(ERR_GONE)?)
    })
}

/// The live process `pid`.  Its times are up to now when it is the caller, and else as of its
/// last switch, as [`times`] says.
pub fn info(pid: Pid) -> crate::Result<Info> {
    with_live(pid, |proc| {
        let mach = mach();
        if proc.cpu == Some(mach.cpu) {
            mach.clock.settle(&mut proc.times);
        }
        let mut info = Info {
            pid,
            parent: proc.parent,
            state: proc.state,
            times: proc.times,
            user: proc.user,
            name: proc.name,
        };
        if proc.state != State::Broken {
            info.times.own.real = proc.age();
        }
        Ok(info)
    })
}

/// The arguments the live process `pid` was given by its last exec, or by that
/// of the process it was forked from.  A process that came from no exec has
/// none.
pub fn args(pid: Pid) -> crate::Result<Args> {
    with_live(pid, |proc| Ok(proc.args))
}

/// The pids of all live processes at one moment, by slot.
pub fn pids() -> crate::Result<Vec<Pid>> {
    let mut pids = Vec::new();
    pids.try_reserve_exact(NPROC).map_err(|_| crate::dev::ERR_NOMEM)?;
    with_table(|table| {
        pids.extend(table.procs.iter().filter(|proc| proc.is_live()).map(|proc| proc.pid));
    });
    Ok(pids)
}
