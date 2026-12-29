//! The keyboard, for a game that never waits for it.
//!
//! A read of `/dev/kbd` waits for a key, and a program has one thread.  So there are three
//! processes: one reads the keys and leaves them in memory that the game shares, the second is the
//! game, and the first of all waits until the game has ended, however it does, and ends the reader.
//! The console has the keyboard again then.  If the first is killed, which is the one that a shell
//! knows, the reader ends the game and itself.

use alloc::format;
use core::sync::atomic::{AtomicU16, AtomicU32, AtomicU64, Ordering};

use doomport::keys::{Change, Keys};
use libr9::{Error, File, Forked};

const KEYBOARD: &str = "/dev/kbd";

/// How often the reader looks for the first process.
const LOOK_MS: u64 = 1000;

/// The changes that can wait for the game.  A power of 2.
const LEN: usize = 256;

/// Changes that one process adds and one takes.  All zero is empty.
#[repr(C)]
pub struct Queue {
    added: AtomicU32,
    taken: AtomicU32,
    /// The process that is the game, or 0.
    game: AtomicU64,
    changes: [AtomicU16; LEN],
}

/// The bit of a change in the queue that says that the key went down.
const DOWN: u16 = 1 << 8;

impl Queue {
    /// Make a queue in memory that the processes forked from this one share.
    fn new() -> Result<&'static Queue, Error> {
        let dir = format!("#g/doom.{}", libr9::own_pid()?);
        let _name = File::create(&dir, libr9::OREAD | libr9::ORCLOSE, libr9::DMDIR | 0o700)?;
        let size = format!("size {}", size_of::<Queue>());
        File::open(&format!("{dir}/ctl"), libr9::OWRITE)?.write(size.as_bytes())?;
        let data = File::open(&format!("{dir}/data"), libr9::ORDWR)?;
        let at = libr9::segattach(data.fd()).ok_or_else(libr9::last_error)?;
        // SAFETY: the memory starts a page, is large enough, zero and never detached, and
        // everything in a queue is atomic.
        Ok(unsafe { &*at.cast::<Queue>() })
    }

    /// Add `change`, once there is room.
    fn add(&self, change: Change) {
        let added = self.added.load(Ordering::Relaxed);
        while added.wrapping_sub(self.taken.load(Ordering::Acquire)) as usize >= LEN {
            libr9::sleep(10);
        }
        let word = u16::from(change.key) | if change.is_down { DOWN } else { 0 };
        self.changes[added as usize % LEN].store(word, Ordering::Relaxed);
        self.added.store(added.wrapping_add(1), Ordering::Release);
    }

    /// Take the oldest change.
    pub fn take(&self) -> Option<Change> {
        let taken = self.taken.load(Ordering::Relaxed);
        if taken == self.added.load(Ordering::Acquire) {
            return None;
        }
        let word = self.changes[taken as usize % LEN].load(Ordering::Relaxed);
        self.taken.store(taken.wrapping_add(1), Ordering::Release);
        Some(Change { is_down: word & DOWN != 0, key: word as u8 })
    }
}

/// Fork into the three processes, and return in the game's.
pub fn start() -> Result<&'static Queue, Error> {
    const CHILD: u64 = libr9::RFPROC | libr9::RFFDG;
    let queue = Queue::new()?;
    let first = libr9::own_pid()?;
    let reader = match libr9::fork(CHILD)? {
        Forked::Child => read(queue, first),
        Forked::Parent(pid) => pid,
    };
    let game = match libr9::fork(CHILD) {
        Ok(Forked::Child) => {
            queue.game.store(libr9::own_pid()?, Ordering::Release);
            return Ok(queue);
        }
        Ok(Forked::Parent(pid)) => pid,
        Err(err) => {
            end(reader);
            return Err(err);
        }
    };
    let status = loop {
        match libr9::wait() {
            Ok(child) if child.pid == game => break child.status,
            Ok(_) => {}
            Err(err) => break format!("{err}"),
        }
    };
    end(reader);
    // Whoever comes next finds the keyboard closed.
    while libr9::wait().is_ok_and(|child| child.pid != reader) {}
    libr9::exits(&status)
}

/// End the process `pid`, if it hasn't ended.
fn end(pid: u64) {
    let _ =
        File::open(&format!("/proc/{pid}/ctl"), libr9::OWRITE).and_then(|ctl| ctl.write(b"kill"));
}

/// Have the next look come, which ends a read that waits.
fn on_note(note: &str) -> bool {
    if note != "alarm" {
        return false;
    }
    libr9::alarm(LOOK_MS);
    true
}

/// Read the keyboard for as long as it can be read and the process `first` is there.
fn read(queue: &Queue, first: u64) -> ! {
    let first = format!("/proc/{first}");
    if libr9::on_note(on_note) {
        libr9::alarm(LOOK_MS);
    }
    let mut messages = [0; 1024];
    let mut keys = Keys::new();
    let read = File::open(KEYBOARD, libr9::OREAD).and_then(|keyboard| {
        loop {
            let len = match keyboard.read(&mut messages) {
                Err(err) if err == "interrupted" => {
                    if libr9::path_stat(&first).is_err() {
                        end(queue.game.load(Ordering::Acquire));
                        libr9::exits("");
                    }
                    continue;
                }
                read => read?,
            };
            keys.read(&messages[..len], &mut |change| queue.add(change));
        }
    });
    let Err::<core::convert::Infallible, _>(err) = read;
    libr9::fail(KEYBOARD, err)
}
