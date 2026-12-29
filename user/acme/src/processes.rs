//! The processes beside the one that has the editor, and the pipe to it.
//!
//! One has all of the state and waits for nothing but its pipe and its files.  The others share
//! nothing with it, and it with them:
//!
//! - One each reads `mouse` and `kbd` of the window, and writes what it gets to the pipe, as
//!   the messages of [`acme::Message`].
//! - One waits for the end of the first, in whatever way that comes, and then ends the others,
//!   which may be waiting for input that keeps the window there.
//!
//! They are a note group of their own, so that a ^C elsewhere is not for them.  When the window
//! is deleted, the reads of the two fail, they say so, and all end.  Only if the first and the
//! one that waits for it are killed, and the others not, do those stay until the next input.
//!
//! # What the pipe promises
//!
//! - One write of up to 8 KiB, which is one system call, goes in with no other's bytes between
//!   its own, also when it waits in the middle for room.  So a message is one write of no more
//!   than that.  How the bytes are divided among reads is open: a message may come in two.
//! - It holds 8 KiB for each direction, and a write waits while it is full.  The readers wait
//!   then, and the window keeps what comes: 2 KiB of keys, 64 changes of the buttons, and moves
//!   of the mouse as one.  No key is lost while the first process is busy with a file, for some
//!   800 keys typed ahead.
//! - The mouse could fill the pipe alone, by moving, and leave the keys no room.  So its reader
//!   waits after each message for a byte in the other direction, which says that the message was
//!   taken.
//! - The first process finds out by a stat how many bytes wait, and takes them all before it
//!   draws.
//!
//! # What repeats
//!
//! A read that is to end at some time has an alarm.  One that goes off just before the read
//! begins would be lost, so its handler sets the next.

use alloc::format;

use acme::TICK;
use libr9::{Error, File, Forked};

/// The number of descriptors a process can have.
const NFD: u64 = 64;

/// How each process is forked: with its own copy of the descriptors, to close, a name space with
/// no mounts, an empty environment, and no parent to wait for it.
const DETACHED: u64 =
    libr9::RFPROC | libr9::RFFDG | libr9::RFCNAMEG | libr9::RFCENVG | libr9::RFNOWAIT;

/// More than a message of any kind has.
const PIPE_LEN: usize = 8192;

/// The messages to the first process, and what keeps the others alive.
pub struct Input {
    pipe: File,
    /// The only descriptor of this end, whose close says that this process has ended.
    _alive: File,
    bytes: [u8; PIPE_LEN],
    len: usize,
}

impl Input {
    /// Start the others, which get `mouse` and `keys`.
    pub fn start(mouse: File, keys: File) -> Result<Input, Error> {
        let _ = libr9::on_note(handle);
        libr9::new_note_group()?;
        let (pipe, to) = File::pipe()?;
        let (alive, end) = File::pipe()?;
        start(&[&end], || {
            let _ = end.read(&mut [0]);
            let pid = libr9::own_pid()?;
            File::open(&format!("#p/{pid}/notepg"), libr9::OWRITE)?.write(b"hangup")
        })?;
        start(&[&mouse, &to], || pass_on(&mouse, &to, true))?;
        start(&[&keys, &to], || pass_on(&keys, &to, false))?;
        Ok(Input { pipe, _alive: alive, bytes: [0; PIPE_LEN], len: 0 })
    }

    /// Wait for more bytes, but no longer than `ms` milliseconds if that is given.
    pub fn wait(&mut self, ms: Option<u64>) -> Result<(), Error> {
        if self.len == PIPE_LEN {
            self.len = 0;
        }
        if let Some(ms) = ms {
            libr9::alarm(ms.max(1));
        }
        let read = self.pipe.read(&mut self.bytes[self.len..]);
        if ms.is_some() {
            libr9::alarm(0);
        }
        match read {
            Err(err) if err.is_interrupted() => Ok(()),
            Ok(0) => Err("no more input".into()),
            read => read.map(|len| self.len += len),
        }
    }

    /// Whether more bytes are there already.
    pub fn is_waiting(&self) -> bool {
        self.pipe.stat().is_ok_and(|stat| stat.length > 0)
    }

    /// The bytes that came and are not taken.
    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// Take the first `len` bytes.
    pub fn take(&mut self, len: usize) {
        self.bytes.copy_within(len..self.len, 0);
        self.len -= len;
    }

    /// Have the reader of the mouse go on.
    pub fn next_mouse(&self) {
        let _ = self.pipe.write(&[0]);
    }
}

/// Do what the alarm of a read is for.
fn handle(note: &str) -> bool {
    if note == "alarm" {
        libr9::alarm(TICK.into());
        return true;
    }
    note == libr9::NOTE_CLOSED_PIPE
}

/// Start a process that does `work` with the descriptors of `files`, and has no others.
fn start(files: &[&File], work: impl FnOnce() -> Result<(), Error>) -> Result<(), Error> {
    if let Forked::Parent(_) = libr9::fork(DETACHED)? {
        return Ok(());
    }
    for other in (0..NFD).filter(|other| files.iter().all(|file| file.fd() != *other)) {
        let _ = File::from_fd(other).close();
    }
    libr9::exits(work().err().as_ref().map_or("", Error::as_str))
}

/// Write what each read of `from` gives to `to`, and in the end why there is no more.  With
/// `in_turn` wait after each for a byte from there.
fn pass_on(from: &File, to: &File, in_turn: bool) -> Result<(), Error> {
    let mut messages = [0; 1024];
    loop {
        let why = match from.read(&mut messages) {
            Ok(0) => "no more input".into(),
            Ok(len) => {
                to.write(&messages[..len])?;
                if in_turn && to.read(&mut [0])? == 0 {
                    return Ok(());
                }
                continue;
            }
            Err(err) => err,
        };
        return to.write(format!("e{why}\0").as_bytes());
    }
}
