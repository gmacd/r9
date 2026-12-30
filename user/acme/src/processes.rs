//! The processes beside the one that has the editor, and the pipe to it.
//!
//! One has all of the state and waits for nothing but its pipe and its files.  The others share
//! nothing with it, and it with them:
//!
//! - One each reads `mouse` and `kbd` of the window, and writes what it gets to the pipe, as
//!   the messages of [`acme::Message`].
//! - One runs the commands, as [`programs`](crate::programs) says.  It gets to know the end of the
//!   first, in whatever way that comes, and then ends the others, which may be waiting for input
//!   that keeps the window there.
//! - One takes the requests for the editor's files, as [`files`](crate::files) says.
//!
//! They are a note group of their own, so that a ^C elsewhere is not for them, nor what ends a
//! command.  When the window is deleted, the reads of the two fail, they say so, and all end.  If
//! the first and the one that runs commands are both killed, and the others not, those stay until
//! the next input.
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
//! - Moves of the mouse could fill the pipe, so [`acme::Relay`] holds most of them back while
//!   they aren't taken.  Changes of the buttons go in at once, before the keys that are typed
//!   after them.  Some 160 messages of the mouse fill the pipe, changes or moves with a rest after
//!   each.  From then on the order of the mouse and the keys isn't kept, but no key or change of
//!   the buttons is lost that the window has room for.
//! - A full pipe can't hang: the readers wait only for the first process to read, and that never
//!   waits for them, as it writes one byte for each move, and the pipe can't hold so many moves
//!   as it has room for bytes in the other direction.
//! - What commands print, and what they ask of the editor's files, has a pipe of its own, so that
//!   keys and the mouse never wait behind it.  Here comes one byte for each piece of it.
//! - The first process finds out by a stat how many bytes wait, and takes them all before it
//!   draws.
//!
//! # The end
//!
//! The first process takes the notes `hangup`, `interrupt` and `kill` as the end of its input, and
//! then [rescues](begin_rescue) what isn't saved, as it does when the window is gone.  What it does
//! with a file is broken off or goes on, and if that takes more than [`LATE_MAX`] alarms, or the
//! rescue more than [`RESCUE`] milliseconds, as with a server that doesn't answer, the program ends
//! all the same.  What ends a process by its `ctl`, as `kill acme | rc` does, can't be noticed.
//!
//! # What repeats
//!
//! A read that is to end at some time has an alarm.  One that goes off just before the read begins
//! would be lost, so its handler sets the next while a read is to end.  No alarm comes in the
//! middle of a write, which could be cut in two by it and have another's bytes in between.

use alloc::format;
use core::sync::atomic::{AtomicBool, AtomicU32, Ordering};

use acme::{Message, Relay, TICK};
use input::Pointer;
use libr9::{Error, File, Forked};

use crate::programs::{self, Programs};

/// The number of descriptors a process can have.
const NFD: u64 = 64;

/// How each process is forked: with its own copy of the descriptors, to close, and no parent to
/// wait for it.
pub const DETACHED: u64 = libr9::RFPROC | libr9::RFFDG | libr9::RFNOWAIT;

/// And one that needs no files, with a name space without mounts and an empty environment.
pub const BARE: u64 = DETACHED | libr9::RFCNAMEG | libr9::RFCENVG;

/// The milliseconds after which a move that is held back is looked at again.
const SOON: u64 = 10;

/// More than a message of any kind has.
const PIPE_LEN: usize = 8192;

/// Whether a read has an alarm.
static IS_TIMED: AtomicBool = AtomicBool::new(false);

/// The notes that end the program, also with the newline that `echo` puts at the end.
const ENDS: [&str; 3] = ["hangup", "interrupt", "kill"];

/// The milliseconds that a rescue may take.
const RESCUE: u64 = 10_000;

/// The alarms, one for each [`TICK`], after which a program that was told to end does.
const LATE_MAX: u32 = 10_000 / TICK;

/// Whether this is the first process, with all others started.
static IS_FIRST: AtomicBool = AtomicBool::new(false);

/// Whether this process was told to end, and how many alarms ago.
static IS_TOLD: AtomicBool = AtomicBool::new(false);
static LATE: AtomicU32 = AtomicU32::new(0);

/// Whether it rescues what isn't saved.
static IS_RESCUING: AtomicBool = AtomicBool::new(false);

/// The messages to the first process.
pub struct Input {
    pipe: File,
    bytes: [u8; PIPE_LEN],
    len: usize,
}

impl Input {
    /// Start the others, which get `mouse` and `keys`, before this process has any texts.
    pub fn start(mouse: File, keys: File) -> Result<(Input, Programs), Error> {
        let _ = libr9::on_note(handle);
        libr9::new_note_group()?;
        let (pipe, to) = File::pipe()?;
        let programs = Programs::start(&to)?;
        start(BARE, &[&mouse, &to], || end_with(pass_mouse(&mouse, &to), &to))?;
        start(BARE, &[&keys, &to], || end_with(pass_keys(&keys, &to), &to))?;
        IS_FIRST.store(true, Ordering::Relaxed);
        Ok((Input { pipe, bytes: [0; PIPE_LEN], len: 0 }, programs))
    }

    /// Wait for more bytes, but no longer than `ms` milliseconds if that is given.
    pub fn wait(&mut self, ms: Option<u64>) -> Result<(), Error> {
        if self.len == PIPE_LEN {
            self.len = 0;
        }
        match read_for(&self.pipe, &mut self.bytes[self.len..], ms) {
            Err(err) if err.is_interrupted() => Ok(()),
            Ok(0) => Err("no more input".into()),
            read => read.map(|len| self.len += len),
        }
    }

    /// Whether more is there already than the bytes that only say that a report waits, which are
    /// taken.  It is an error when the program was told to end.
    pub fn is_waiting(&mut self) -> Result<bool, Error> {
        if IS_TOLD.load(Ordering::Relaxed) {
            return Err("killed".into());
        }
        if self.len < PIPE_LEN && waiting(&self.pipe) > 0 {
            self.wait(None)?;
        }
        while let Ok(Some((Message::Reported, len))) = Message::parse(self.bytes()) {
            self.take(len);
        }
        Ok(self.len > 0)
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

    /// Tell the reader of the mouse that a move was taken.
    pub fn give_turn(&self) {
        let _ = self.pipe.write(&[0]);
    }
}

/// Do what the alarm of a read is for.
fn handle(note: &str) -> bool {
    if note == "alarm" {
        if IS_RESCUING.load(Ordering::Relaxed) {
            libr9::exits("no time to save what isn't saved");
        }
        if IS_TOLD.load(Ordering::Relaxed) && LATE.fetch_add(1, Ordering::Relaxed) >= LATE_MAX {
            libr9::exits("killed");
        }
        end_alarm();
        return true;
    }
    if ENDS.contains(&note.trim_end_matches('\n')) && IS_FIRST.load(Ordering::Relaxed) {
        if !IS_RESCUING.load(Ordering::Relaxed) {
            IS_TOLD.store(true, Ordering::Relaxed);
            end_alarm();
        }
        return true;
    }
    note == libr9::NOTE_CLOSED_PIPE || programs::is_kept(note)
}

/// Have an alarm in `ms` milliseconds, unless that of a rescue is to come.
pub fn begin_alarm(ms: u64) {
    if !IS_RESCUING.load(Ordering::Relaxed) {
        libr9::alarm(ms);
    }
}

/// Have no alarm, or if one is to come again and again, the next.  That of a rescue stays.
pub fn end_alarm() {
    if IS_RESCUING.load(Ordering::Relaxed) {
        return;
    }
    let is_repeated = IS_TIMED.load(Ordering::Relaxed) || IS_TOLD.load(Ordering::Relaxed);
    libr9::alarm(if is_repeated { TICK.into() } else { 0 });
}

/// Take no more notes for the end, and end this process if what it does now takes too long.
pub fn begin_rescue() {
    IS_TOLD.store(false, Ordering::Relaxed);
    libr9::alarm(RESCUE);
    IS_RESCUING.store(true, Ordering::Relaxed);
    libr9::alarm(RESCUE);
}

/// Start a process, made with `flags`, that does `work` with the descriptors of `files` and has no
/// others.  Return its number.
pub fn start(
    flags: u64,
    files: &[&File],
    work: impl FnOnce() -> Result<(), Error>,
) -> Result<u64, Error> {
    if let Forked::Parent(pid) = libr9::fork(flags)? {
        return Ok(pid);
    }
    close_but(files);
    libr9::exits(work().err().as_ref().map_or("", Error::as_str))
}

/// Close all descriptors but those of `files`.
pub fn close_but(files: &[&File]) {
    for other in (0..NFD).filter(|other| files.iter().all(|file| file.fd() != *other)) {
        let _ = File::from_fd(other).close();
    }
}

/// Do `work`, which waits once, but for no longer than `ms` milliseconds: then its error is that of
/// a note.
pub fn within<T>(ms: u64, work: impl FnOnce() -> T) -> T {
    IS_TIMED.store(true, Ordering::Relaxed);
    libr9::alarm(ms.max(1));
    let result = work();
    IS_TIMED.store(false, Ordering::Relaxed);
    end_alarm();
    result
}

/// Read once, but wait no longer than `ms` milliseconds if that is given.
fn read_for(file: &File, buf: &mut [u8], ms: Option<u64>) -> Result<usize, Error> {
    match ms {
        Some(ms) => within(ms, || file.read(buf)),
        None => file.read(buf),
    }
}

/// The bytes that a read of this end of a pipe would give now.
pub fn waiting(pipe: &File) -> usize {
    pipe.stat().map_or(0, |stat| stat.length as usize)
}

/// Write to the pipe why there is no more input.
fn end_with(result: Result<(), Error>, to: &File) -> Result<(), Error> {
    let why = result.err().unwrap_or_else(|| "no more input".into());
    to.write(format!("e{why}\0").as_bytes())
}

fn pass_keys(keys: &File, to: &File) -> Result<(), Error> {
    let mut messages = [0; 1024];
    loop {
        match keys.read(&mut messages)? {
            0 => return Ok(()),
            len => to.write(&messages[..len])?,
        }
    }
}

/// Pass on what the mouse does, as `Relay` says, and before that when the window has another size.
/// What is no message is left out.
fn pass_mouse(mouse: &File, to: &File) -> Result<(), Error> {
    let mut relay = Relay::default();
    let mut message = [0; 128];
    loop {
        match read_for(mouse, &mut message, relay.is_holding().then_some(SOON)) {
            Err(err) if err.is_interrupted() => {}
            Ok(0) => return Ok(()),
            read => {
                let message = &message[..read?];
                if input::says_resized(message) {
                    to.write(b"r")?;
                }
                if let Ok(pointer) = Pointer::parse(message)
                    && let Some(change) = relay.change(pointer)
                {
                    to.write(&change.message())?;
                }
            }
        }
        let count = waiting(to).min(message.len());
        if count > 0 {
            relay.taken(to.read(&mut message[..count])?);
        }
        if let Some(next) = relay.next_move() {
            let mut bytes = [0; input::MOUSE_LEN + 2];
            bytes[..input::MOUSE_LEN].copy_from_slice(&next.message());
            bytes[input::MOUSE_LEN] = b't';
            to.write(&bytes)?;
        }
    }
}
