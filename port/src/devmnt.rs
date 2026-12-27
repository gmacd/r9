//! The mount device: the kernel's 9P2000 client, after Plan 9's `devmnt`.  Each
//! operation on a file of a mounted tree becomes a request to the server at the
//! other end of a connection, a byte stream such as a pipe's end, and waits for
//! the reply.  Only [`attach`], which the `mount` call uses, gives a way in: the
//! device has no root to name.
//!
//! A [`Session`] is what the kernel keeps for one connection, shared by all that
//! is mounted from it.  The Chans of the trees hold it, so it goes with the last
//! of them, and the kernel's reference to the connection with it.  A Chan has a
//! [`File`] besides, with the fid the server knows it by.  Fids are not reused.
//!
//! The processes that wait for a reply share the reading of the connection:
//!
//! - One process at a time is the reader, and only the reader reads the
//!   connection.  Any process that waits takes the role when it is free.
//! - A request has a [`Slot`], whose index is its tag, with the buffer for its
//!   reply in it before the first byte is sent.  The reader takes the buffer
//!   out, fills it, puts it back and wakes the waiter.
//! - The reply to a clunk has no waiter, and the reader drops it.  A reply with
//!   the tag of no request ends the session.
//! - The reader gives the role up when its own reply has come, and then wakes
//!   every process that waits.  The first of them to run takes the role, and the
//!   others sleep again.
//! - When the session dies the reader and the waiters are woken, and each fails
//!   with [`ERR_HUNGUP`], unless its reply has come already.
//!
//! A sleeper tests its condition and goes to sleep in one step, and whoever
//! makes the condition true wakes it after, so no wakeup is lost.
//!
//! A clunk must not wait: the process that closes a file may be ending, or may
//! be the server.  It is sent at once when that cannot sleep, which needs a free
//! tag, nobody writing, and room in a pipe for all that is unanswered.  Otherwise
//! it stays on a list in the session, and whoever ends one of those conditions
//! sends it.  When only replies to clunks are outstanding that is the next
//! request, since nobody reads until then.
//!
//! The server is not trusted.  A reply that does not fit its request fails the
//! request, and one that cannot be framed ends the session.  There is no flush:
//! a process waits until the server answers or the connection closes.

use core::sync::atomic::{AtomicU32, Ordering};

use alloc::sync::{Arc, Weak};
use alloc::vec::Vec;

use ninep::msg::{IOHDRSZ, NOFID, NOTAG, Names, R, T, VERSION, max_data, message_len};

use crate::chan::{Chan, Node, Private, Qid};
use crate::dev::{self, Dev, ERR_BADARG, ERR_BADPATH, ERR_BADUSE, ERR_NOMEM, ERR_SERVER};
use crate::mcslock::IrqLock;
use crate::qlock::QLock;
use crate::sleep::Rendez;
use crate::syscall::{IOUNIT, ORCLOSE, OTRUNC, bounce_buffer};

/// The error string for a request on a connection that has closed or failed.
pub const ERR_HUNGUP: &str = "mount connection closed";

/// The error string for a reply that does not fit its request.
pub const ERR_BADREPLY: &str = "bad reply from file server";

/// The error string for a server that does not speak 9P2000 with messages of a
/// size the kernel takes.
pub const ERR_VERSION: &str = "file server does not speak 9P2000";

/// The error string for a request longer than the server takes.
pub const ERR_TOOLONG: &str = "request too long for file server";

/// The error string for a mount when there are [`NSESSION`] connections.
pub const ERR_FULL: &str = "too many mounted connections";

/// The error string for a file that cannot carry 9P: a directory, or a file that
/// is itself in a mounted tree, since each such mount would nest the kernel's
/// calls one deeper.
pub const ERR_BADCONN: &str = "cannot mount that file";

/// The error string for a request when a connection has had every fid.
pub const ERR_NOFIDS: &str = "out of fids";

/// The number of connections that carry a session at once.
pub const NSESSION: usize = 16;

/// The number of requests of one session that are unanswered at once.
pub const NTAG: usize = 32;

/// The largest message the kernel offers to take: it fits a pipe.
pub const MSIZE: u32 = IOUNIT as u32;

/// The smallest limit on messages the kernel accepts from a server.
pub const MSIZE_MIN: u32 = 256;

/// The user every mount attaches as, until there are users.
pub const UNAME: &str = "none";

/// The bytes of a message ahead of its body: size, type and tag.
const HEADER: usize = 7;

/// The bytes of an Rread ahead of its data.
const READ_HEADER: usize = HEADER + 4;

/// The bytes of an Rstat ahead of its record.
const STAT_HEADER: usize = HEADER + 2;

/// The bytes of a Tclunk.
const CLUNK_LEN: usize = HEADER + 4;

/// The least room for a reply, enough for any without data or a record and for
/// the text of an error.
const REPLY_MIN: usize = 512;

/// The bytes of a pipe, which hold what is unanswered without a writer waiting.
const PIPE_ROOM: usize = IOUNIT;

/// The mount device.
pub struct Mount;

/// What the device keeps for a Chan: the session and the file on its server.
#[derive(Clone)]
pub struct Mounted {
    session: Arc<Session>,
    file: Arc<File>,
}

/// One file of a session: its fid, the most bytes the server said one read or
/// write of it takes or 0, what a directory has read ahead, and the next file
/// whose clunk waits when this one's does.
struct File {
    fid: u32,
    iounit: AtomicU32,
    listing: QLock<Listing>,
    next: IrqLock<Option<Arc<File>>>,
}

/// The records of a directory the server has given and no read has taken:
/// `reply[start..end]`, whole records that start at the offset `at` of the
/// directory.  The server's last reply ended where they end.
struct Listing {
    reply: Vec<u8>,
    start: usize,
    end: usize,
    at: u64,
}

impl Listing {
    /// The start of the directory, with nothing read.
    const fn new() -> Listing {
        Listing { reply: Vec::new(), start: 0, end: 0, at: 0 }
    }

    /// The records that are left.
    fn left(&self) -> &[u8] {
        &self.reply[self.start..self.end]
    }

    /// Go past the next `n` bytes.
    fn pass(&mut self, n: usize) {
        self.start += n;
        self.at += n as u64;
    }
}

/// What has become of a tag.
enum Slot {
    /// No request has it.
    Free,
    /// A clunk of `len` bytes has it, and nobody waits for the reply.
    Unwanted { len: usize },
    /// A request of `len` bytes has it, and the reply goes into `reply`.
    Wanted { len: usize, reply: Vec<u8> },
    /// The reader is filling the buffer of a request of `len` bytes.
    Arriving { len: usize },
    /// The reply is here, whole, or empty when the buffer had no room for it.
    Arrived(Vec<u8>),
}

impl Slot {
    /// The bytes of the request when it is unanswered.
    fn unanswered(&self) -> usize {
        match self {
            Slot::Unwanted { len } | Slot::Wanted { len, .. } | Slot::Arriving { len } => *len,
            Slot::Free | Slot::Arrived(_) => 0,
        }
    }
}

/// The parts of a session that change: the requests by tag, whether a process
/// reads the connection, whether the session has died, and the files whose
/// clunks wait to be sent.
struct State {
    slots: [Slot; NTAG],
    reading: bool,
    dead: bool,
    unsent: Option<Arc<File>>,
}

impl State {
    /// A tag no request has, or `None` when the session has died.
    fn usable_tag(&self) -> Option<usize> {
        if self.dead {
            return None;
        }
        self.slots.iter().position(|slot| matches!(slot, Slot::Free))
    }

    /// Whether the reply to the request `tag` is here.
    fn has_arrived(&self, tag: usize) -> bool {
        matches!(self.slots[tag], Slot::Arrived(_))
    }

    /// Whether some reply is here, whose tag is about to be free.
    fn any_arrived(&self) -> bool {
        (0..NTAG).any(|tag| self.has_arrived(tag))
    }

    /// The tag for a clunk when one waits and can be sent without sleeping.
    fn clunk_tag(&self) -> Option<usize> {
        let unanswered: usize = self.slots.iter().map(Slot::unanswered).sum();
        let fits = unanswered + CLUNK_LEN <= PIPE_ROOM;
        if self.unsent.is_none() || !fits { None } else { self.usable_tag() }
    }

    /// Take the first clunk that waits, with a tag, when it can be sent.
    fn take_clunk(&mut self) -> Option<(usize, Arc<File>)> {
        let tag = self.clunk_tag()?;
        let file = self.unsent.take()?;
        self.unsent = file.next.with(Option::take);
        self.slots[tag] = Slot::Unwanted { len: CLUNK_LEN };
        Some((tag, file))
    }
}

/// The kernel's side of one connection.  `starting` is held over the exchange
/// of versions, and `msize` is 0 until it has succeeded.  `writing` is held
/// while a message is written, so that messages do not mix.  `tag_turn` is held
/// by the one process that waits for a tag, on `tag_wait`, and the process whose
/// request has the tag `n` waits on `waits[n]`.  `state` is taken with none but
/// the process table lock held, and nothing is woken, and only a file's own link
/// locked, in a hold of it.
pub(crate) struct Session {
    conn: Arc<Chan>,
    msize: AtomicU32,
    next_fid: AtomicU32,
    starting: QLock<()>,
    writing: QLock<()>,
    tag_turn: QLock<()>,
    tag_wait: Rendez,
    waits: [Rendez; NTAG],
    state: IrqLock<State>,
}

/// A session in the table, known by the address of its connection, which the
/// session keeps from being reused.
struct Entry {
    conn: *const Chan,
    session: Weak<Session>,
}

// SAFETY: the pointer is only compared.
unsafe impl Send for Entry {}

/// The sessions there are.  A session takes itself out as it drops, so an entry
/// may be of one that has no reference left.
static SESSIONS: IrqLock<[Option<Entry>; NSESSION]> =
    IrqLock::new("mnt", [const { None }; NSESSION]);

/// What a waiting process does next.
enum Next {
    Finish(crate::Result<()>),
    Read,
    Sleep,
}

impl Session {
    /// The session of the connection `conn`, started, or a new one when it has
    /// none.
    fn on(conn: &Arc<Chan>) -> crate::Result<Arc<Session>> {
        if conn.qid().is_dir() || conn.dev() == dev::MOUNT {
            return Err(ERR_BADCONN);
        }
        conn.check_readable()?;
        conn.check_writable()?;
        let new = Arc::try_new(Session {
            conn: Arc::clone(conn),
            msize: AtomicU32::new(0),
            next_fid: AtomicU32::new(0),
            starting: QLock::new(()),
            writing: QLock::new(()),
            tag_turn: QLock::new(()),
            tag_wait: Rendez::new(),
            waits: [const { Rendez::new() }; NTAG],
            state: IrqLock::new(
                "session",
                State {
                    slots: [const { Slot::Free }; NTAG],
                    reading: false,
                    dead: false,
                    unsent: None,
                },
            ),
        })
        .map_err(|_| ERR_NOMEM)?;
        let session = SESSIONS.with(|table| {
            let ours = table.iter().flatten().filter(|entry| entry.conn == Arc::as_ptr(conn));
            if let Some(session) = ours.filter_map(|entry| entry.session.upgrade()).next() {
                return Ok(session);
            }
            let slot = table.iter_mut().find(|slot| slot.is_none()).ok_or(ERR_FULL)?;
            *slot = Some(Entry { conn: Arc::as_ptr(conn), session: Arc::downgrade(&new) });
            Ok(Arc::clone(&new))
        })?;
        session.start()?;
        Ok(session)
    }

    /// Exchange versions with the server, unless that is done, and take the
    /// connection for the kernel, for good.  When the exchange fails so does the
    /// session, with any other mount that waits for it.
    fn start(&self) -> crate::Result<()> {
        self.starting.with(|_| {
            if self.is_dead() {
                return Err(ERR_HUNGUP);
            }
            if self.msize.load(Ordering::Relaxed) != 0 {
                return Ok(());
            }
            let mut buf = bounce_buffer(REPLY_MIN)?;
            self.conn.claim()?;
            let msize = self.exchange_versions(&mut buf).inspect_err(|_| self.die())?;
            self.msize.store(msize, Ordering::Relaxed);
            Ok(())
        })
    }

    /// Send the version and give the message size the server answers.  Replies
    /// to requests of an earlier session, no more than it had tags, are dropped.
    fn exchange_versions(&self, buf: &mut [u8]) -> crate::Result<u32> {
        let n = T::Version { msize: MSIZE, version: VERSION }.encode(NOTAG, buf)?;
        self.write(&buf[..n])?;
        for _ in 0..=NTAG {
            let (tag, len) = self.read_header(buf, MSIZE)?;
            if tag != NOTAG {
                self.discard(len - HEADER)?;
                continue;
            }
            self.read_full(buf.get_mut(HEADER..len).ok_or(ERR_BADREPLY)?)?;
            return match decode(&buf[..len])? {
                R::Version { msize, version: VERSION } if (MSIZE_MIN..=MSIZE).contains(&msize) => {
                    Ok(msize)
                }
                R::Version { .. } => Err(ERR_VERSION),
                _ => Err(ERR_BADREPLY),
            };
        }
        Err(ERR_BADREPLY)
    }

    /// Whether the session has died.
    fn is_dead(&self) -> bool {
        self.state.with(|state| state.dead)
    }

    /// End the session: every request fails from now on, and so does every
    /// process that waits for a reply that has not come.
    fn die(&self) {
        let mut unsent = self.state.with(|state| {
            state.dead = true;
            state.unsent.take()
        });
        while let Some(file) = unsent {
            unsent = file.next.with(Option::take);
        }
        self.wake_waiters();
    }

    /// Wake every process that waits for a reply that has not come, or for a tag.
    fn wake_waiters(&self) {
        let waited = self.state.with(|state| {
            state
                .slots
                .each_ref()
                .map(|slot| matches!(slot, Slot::Wanted { .. } | Slot::Arriving { .. }))
        });
        for (wait, _) in self.waits.iter().zip(waited).filter(|(_, waited)| *waited) {
            wait.wakeup();
        }
        self.tag_wait.wakeup();
    }

    /// A new file, not known to the server yet.
    fn new_file(self: &Arc<Self>) -> crate::Result<Mounted> {
        let file = Arc::try_new(File {
            fid: self.new_fid()?,
            iounit: AtomicU32::new(0),
            listing: QLock::new(Listing::new()),
            next: IrqLock::new("fid", None),
        })
        .map_err(|_| ERR_NOMEM)?;
        Ok(Mounted { session: Arc::clone(self), file })
    }

    /// A fid that no file of the session has had.
    fn new_fid(&self) -> crate::Result<u32> {
        let fid = self.next_fid.load(Ordering::Relaxed);
        if fid == NOFID {
            return Err(ERR_NOFIDS);
        }
        let taken =
            self.next_fid.compare_exchange(fid, fid + 1, Ordering::Relaxed, Ordering::Relaxed);
        if taken.is_ok() { Ok(fid) } else { self.new_fid() }
    }

    /// Send `request` and give what `take` makes of the reply, which has at most
    /// `room` bytes, or [`REPLY_MIN`] when that is more.  A reply `take` refuses
    /// is a bad one.
    fn request<X>(
        &self,
        request: &T,
        room: usize,
        take: impl FnOnce(R) -> Option<X>,
    ) -> crate::Result<X> {
        let reply = self.call(request, room)?;
        take(decode(&reply)?).ok_or(ERR_BADREPLY)
    }

    /// Send `request` and wait for the reply, as [`request`](Session::request)
    /// does, and give its bytes.  [`ERR_NOMEM`] means that nothing was sent.
    fn call(&self, request: &T, room: usize) -> crate::Result<Vec<u8>> {
        let tag = self.send(request, room)?;
        self.receive(tag)
    }

    /// Send `request` and give its tag, for a [`receive`](Session::receive) that
    /// must follow.
    fn send(&self, request: &T, room: usize) -> crate::Result<usize> {
        let len = request.encoded_len()?;
        if len > self.msize.load(Ordering::Relaxed) as usize {
            return Err(ERR_TOOLONG);
        }
        let mut message = bounce_buffer(len)?;
        request.encode(0, &mut message)?;
        let tag = self.take_tag(len, bounce_buffer(room.max(REPLY_MIN))?)?;
        message[HEADER - 2..HEADER].copy_from_slice(&(tag as u16).to_le_bytes());
        if self.writing.with(|_| self.write(&message)).is_err() {
            self.die();
        }
        self.send_clunks();
        Ok(tag)
    }

    /// Take a tag for a request of `len` bytes, whose reply goes into `reply`,
    /// waiting for one when there is none.  This reads the connection only while
    /// every tag has a request that is unanswered: one that is answered gives
    /// its tag back without another message.
    fn take_tag(&self, len: usize, reply: Vec<u8>) -> crate::Result<usize> {
        let mut slot = Slot::Wanted { len, reply };
        self.tag_turn.with(|_| {
            loop {
                let taken = self.state.with(|state| {
                    let tag = state.usable_tag()?;
                    core::mem::swap(&mut state.slots[tag], &mut slot);
                    Some(tag)
                });
                if let Some(tag) = taken {
                    return Ok(tag);
                }
                let ready = |state: &State| state.usable_tag().is_some();
                self.wait(&self.tag_wait, ready, |state| !state.any_arrived())?;
            }
        })
    }

    /// Wait for the reply to the request `tag`, give its bytes, and free the tag.
    fn receive(&self, tag: usize) -> crate::Result<Vec<u8>> {
        let waited = self.wait(&self.waits[tag], |state| state.has_arrived(tag), |_| true);
        let slot = self.state.with(|state| core::mem::replace(&mut state.slots[tag], Slot::Free));
        self.tag_wait.wakeup();
        self.send_clunks();
        match (waited, slot) {
            (Ok(()), Slot::Arrived(reply)) => Ok(reply),
            _ => Err(ERR_HUNGUP),
        }
    }

    /// Wait on `point` until `done`, or fail when the session dies first.  While
    /// nobody reads the connection and `may_read`, this process does.
    fn wait(
        &self,
        point: &Rendez,
        done: impl Fn(&State) -> bool,
        may_read: impl Fn(&State) -> bool,
    ) -> crate::Result<()> {
        loop {
            let next = self.state.with(|state| {
                if state.dead || done(state) {
                    Next::Finish(if done(state) { Ok(()) } else { Err(ERR_HUNGUP) })
                } else if !state.reading && may_read(state) {
                    state.reading = true;
                    Next::Read
                } else {
                    Next::Sleep
                }
            });
            match next {
                Next::Finish(result) => return result,
                Next::Read => self.read_until(|state| done(state) || !may_read(state)),
                Next::Sleep => point.sleep(|| {
                    self.state.with(|state| {
                        state.dead || done(state) || !state.reading && may_read(state)
                    })
                }),
            }
        }
    }

    /// Read replies, as the reader, until `leave` or the session has died, and
    /// give the role up.
    fn read_until(&self, leave: impl Fn(&State) -> bool) {
        loop {
            if self.read_reply().is_err() {
                self.die();
            }
            let left = self.state.with(|state| {
                state.reading = !(state.dead || leave(state));
                !state.reading
            });
            if left {
                self.wake_waiters();
                return;
            }
        }
    }

    /// Read one reply and hand it to the request it answers.  An error means
    /// that the connection cannot be read any further.
    fn read_reply(&self) -> crate::Result<()> {
        let mut header = [0u8; HEADER];
        let (tag, len) = self.read_header(&mut header, self.msize.load(Ordering::Relaxed))?;
        let tag = tag as usize;
        let buffer = self.state.with(|state| {
            let slot = state.slots.get_mut(tag).ok_or(ERR_BADREPLY)?;
            match core::mem::replace(slot, Slot::Free) {
                Slot::Wanted { len, reply } => {
                    *slot = Slot::Arriving { len };
                    Ok(Some(reply))
                }
                other => {
                    let is_clunk = matches!(other, Slot::Unwanted { .. });
                    *slot = other;
                    if is_clunk { Ok(None) } else { Err(ERR_BADREPLY) }
                }
            }
        })?;
        let Some(mut reply) = buffer else {
            self.discard(len - HEADER)?;
            self.state.with(|state| state.slots[tag] = Slot::Free);
            self.tag_wait.wakeup();
            return Ok(());
        };
        if let Some(body) = reply.get_mut(HEADER..len) {
            self.read_full(body)?;
            reply[..HEADER].copy_from_slice(&header);
            reply.truncate(len);
        } else {
            self.discard(len - HEADER)?;
            reply.clear();
        }
        self.state.with(|state| {
            if let slot @ Slot::Arriving { .. } = &mut state.slots[tag] {
                *slot = Slot::Arrived(core::mem::take(&mut reply));
            }
        });
        self.waits[tag].wakeup();
        Ok(())
    }

    /// Read the first [`HEADER`] bytes of a message into the front of `buf` and
    /// give its tag and its whole length, which is at most `msize`.
    fn read_header(&self, buf: &mut [u8], msize: u32) -> crate::Result<(u16, usize)> {
        self.read_full(&mut buf[..HEADER])?;
        let len = message_len(buf).map_err(|_| ERR_BADREPLY)?;
        if len > msize as usize {
            return Err(ERR_BADREPLY);
        }
        Ok((u16::from_le_bytes([buf[HEADER - 2], buf[HEADER - 1]]), len))
    }

    /// Fill `buf` from the connection, however many reads that takes.
    fn read_full(&self, mut buf: &mut [u8]) -> crate::Result<()> {
        while !buf.is_empty() {
            match dev::read(&self.conn, 0, buf) {
                Ok(n) if n > 0 => buf = &mut buf[n..],
                _ => return Err(ERR_HUNGUP),
            }
        }
        Ok(())
    }

    /// Read `len` bytes from the connection and drop them.
    fn discard(&self, mut len: usize) -> crate::Result<()> {
        let mut scratch = [0u8; 128];
        while len > 0 {
            let n = len.min(scratch.len());
            self.read_full(&mut scratch[..n])?;
            len -= n;
        }
        Ok(())
    }

    /// Write the whole of `message` to the connection.
    fn write(&self, message: &[u8]) -> crate::Result<()> {
        match dev::write(&self.conn, 0, message) {
            Ok(n) if n == message.len() => Ok(()),
            _ => Err(ERR_HUNGUP),
        }
    }

    /// Let the server forget `file`, without waiting for it: send the clunk now,
    /// or leave it for another process to send, as the module says.
    fn clunk(&self, file: Arc<File>) {
        let mut file = Some(file);
        self.state.with(|state| {
            if !state.dead
                && let Some(file) = file.take()
            {
                file.next.with(|next| *next = state.unsent.take());
                state.unsent = Some(file);
            }
        });
        self.send_clunks();
    }

    /// Send the clunks that wait, as far as that can be done without sleeping.
    /// Everyone who has written to the connection or freed a tag does this
    /// after, so a clunk that finds somebody writing is sent by them.
    fn send_clunks(&self) {
        loop {
            let held = self.writing.try_with(|_| {
                while let Some((tag, file)) = self.state.with(State::take_clunk) {
                    let mut message = [0u8; CLUNK_LEN];
                    let encoded = T::Clunk { fid: file.fid }.encode(tag as u16, &mut message);
                    if encoded.is_err() || self.write(&message).is_err() {
                        self.die();
                    }
                }
            });
            if held.is_none() || self.state.with(|state| state.clunk_tag().is_none()) {
                return;
            }
        }
    }
}

/// The last reference takes the session out of the table before its connection
/// drops, so that no entry has the address of a Chan that is gone.
impl Drop for Session {
    fn drop(&mut self) {
        let own: *const Session = self;
        let entry = SESSIONS.with(|table| {
            let is_own = |entry: &mut Entry| core::ptr::eq(entry.session.as_ptr(), own);
            table.iter_mut().find_map(|slot| slot.take_if(is_own))
        });
        drop(entry);
        self.die();
    }
}

/// The reply in `message`.  The text of an error goes to the running process,
/// and [`ERR_SERVER`] stands for it.
fn decode(message: &[u8]) -> crate::Result<R<'_>> {
    match R::decode(message) {
        Ok((_, R::Error { name })) => {
            let len = name.floor_char_boundary(crate::proc::ERRSTR_LEN);
            crate::proc::set_errstr(&name[..len]);
            Err(ERR_SERVER)
        }
        Ok((_, reply)) => Ok(reply),
        Err(_) => Err(ERR_BADREPLY),
    }
}

/// The mode the server is asked to open a file with for the open mode `mode`.  A
/// directory opens to read only.
fn open_mode(mode: u64, is_dir: bool) -> crate::Result<u8> {
    if is_dir {
        dev::open_directory(mode)?;
    }
    if mode & !(3 | OTRUNC | ORCLOSE) != 0 { Err(ERR_BADARG) } else { Ok(mode as u8) }
}

/// Whether `bytes` are whole records.
fn are_records(mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        match (ninep::Stat::decode(bytes), ninep::record_len(bytes)) {
            (Ok(_), Ok(len)) => bytes = &bytes[len..],
            _ => return false,
        }
    }
    true
}

/// A new Chan, not open, for the root of the tree `aname` that the server at the
/// other end of `conn` serves, with an instance of its own.  Mounts of one
/// connection share its session.  From the first on, the connection is the
/// kernel's: no process reads or writes it.
pub fn attach(conn: &Arc<Chan>, aname: &str) -> crate::Result<Arc<Chan>> {
    let root = Session::on(conn)?.new_file()?;
    let request = T::Attach { fid: root.file.fid, afid: NOFID, uname: UNAME, aname };
    let qid = root.make(&request, |reply| match reply {
        R::Attach { qid } => Some(qid),
        _ => None,
    })?;
    Chan::root(dev::MOUNT, dev::new_instance(), Node { qid, private: Private::Mount(root) }, b"#M")
}

impl Mounted {
    /// What the device keeps for `chan`.
    fn of(chan: &Chan) -> crate::Result<Mounted> {
        match chan.private() {
            Private::Mount(mounted) => Ok(mounted),
            _ => Err(ERR_BADUSE),
        }
    }

    /// Send `request`, which makes this file's fid, and give what `take` makes
    /// of the reply.  After a reply that makes no sense the server may have the
    /// fid or not, so it is clunked.
    fn make<X>(&self, request: &T, take: impl FnOnce(R) -> Option<X>) -> crate::Result<X> {
        self.session.request(request, 0, take).inspect_err(|&err| {
            if err == ERR_BADREPLY {
                self.clunk();
            }
        })
    }

    /// Walk from this file to a new one by `names`, and give it with the qid of
    /// the last name.
    fn walk(&self, names: &[&str]) -> crate::Result<(Mounted, Option<Qid>)> {
        let new = self.session.new_file()?;
        let request =
            T::Walk { fid: self.file.fid, newfid: new.file.fid, names: Names::new(names)? };
        let qid = new.make(&request, |reply| match reply {
            R::Walk { qids } if qids.as_slice().len() == names.len() => {
                Some(qids.as_slice().last().copied())
            }
            _ => None,
        })?;
        Ok((new, qid))
    }

    /// Let go of the file, as [`Session::clunk`] does, and of what it has read
    /// ahead.
    fn clunk(&self) {
        self.file.listing.with(|listing| *listing = Listing::new());
        self.session.clunk(Arc::clone(&self.file));
    }

    /// The most bytes of data in one read or write of the file.
    fn limit(&self) -> usize {
        let most = max_data(self.session.msize.load(Ordering::Relaxed));
        match self.file.iounit.load(Ordering::Relaxed) {
            0 => most as usize,
            iounit => most.min(iounit) as usize,
        }
    }

    /// Ask for `count` bytes at `offset` and give the reply, whose data is what
    /// follows its first [`READ_HEADER`] bytes.
    fn read(&self, offset: u64, count: usize) -> crate::Result<Vec<u8>> {
        let request = T::Read { fid: self.file.fid, offset, count: count as u32 };
        let reply = self.session.call(&request, READ_HEADER + count)?;
        match decode(&reply)? {
            R::Read { data } if data.len() <= count => Ok(reply),
            _ => Err(ERR_BADREPLY),
        }
    }

    /// The length of the next record of the directory, or 0 at its end, asking
    /// the server for more when none is left.  After a reply that is not whole
    /// records the place in the directory is lost, and the next read finds it
    /// again from the start.
    fn next_record(&self, listing: &mut Listing) -> crate::Result<usize> {
        if listing.left().is_empty() {
            let at = listing.at;
            *listing = Listing { at: u64::MAX, ..Listing::new() };
            let reply = self.read(at, self.limit());
            if !matches!(reply, Err(ERR_BADREPLY)) {
                listing.at = at;
            }
            let reply = reply?;
            if !are_records(&reply[READ_HEADER..]) {
                listing.at = u64::MAX;
                return Err(ERR_BADREPLY);
            }
            (listing.start, listing.end) = (READ_HEADER, reply.len());
            listing.reply = reply;
        }
        if listing.left().is_empty() { Ok(0) } else { ninep::record_len(listing.left()) }
    }

    /// Read whole records of the directory at `offset` into `buf`.  A read at 0
    /// starts over.  A server reads a directory only at 0 or where its last reply
    /// ended, so a read anywhere but where the last one ended starts over too,
    /// and passes over the records before `offset`, which must be the start of
    /// one.
    fn read_records(&self, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        self.file.listing.with(|listing| {
            if offset == 0 || offset != listing.at {
                *listing = Listing::new();
            }
            while listing.at < offset {
                match self.next_record(listing)? {
                    0 => return Err(ERR_BADARG),
                    len => listing.pass(len),
                }
            }
            if listing.at != offset {
                return Err(ERR_BADARG);
            }
            let mut given = 0;
            while given == 0 || !listing.left().is_empty() {
                let len = self.next_record(listing)?;
                if len == 0 {
                    break;
                }
                let Some(room) = buf.get_mut(given..given + len) else {
                    if given == 0 {
                        return Err(ninep::ERR_SHORT);
                    }
                    break;
                };
                room.copy_from_slice(&listing.left()[..len]);
                listing.pass(len);
                given += len;
            }
            Ok(given)
        })
    }
}

impl Dev for Mount {
    /// One name to a new fid.
    fn walk(&self, dir: &Chan, elem: &[u8]) -> crate::Result<Node> {
        let name = core::str::from_utf8(elem).map_err(|_| ERR_BADPATH)?;
        let (file, qid) = Mounted::of(dir)?.walk(&[name])?;
        Ok(Node { qid: qid.ok_or(ERR_BADREPLY)?, private: Private::Mount(file) })
    }

    /// A walk of no names to a new fid.
    fn clone(&self, chan: &Chan) -> crate::Result<Private> {
        Ok(Private::Mount(Mounted::of(chan)?.walk(&[])?.0))
    }

    /// The record the server gives.  One with longer names than the kernel's
    /// records have is a bad reply.
    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let mounted = Mounted::of(chan)?;
        let request = T::Stat { fid: mounted.file.fid };
        let reply = mounted.session.call(&request, STAT_HEADER + dev::RECORD_MAX)?;
        match decode(&reply)? {
            R::Stat { stat } => stat.encode(buf),
            _ => Err(ERR_BADREPLY),
        }
    }

    /// The Chan is the same one: the qid of the reply is not looked at.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        let mounted = Mounted::of(&chan)?;
        let mode = open_mode(mode, chan.qid().is_dir())?;
        let request = T::Open { fid: mounted.file.fid, mode };
        let iounit = mounted.session.request(&request, 0, |reply| match reply {
            R::Open { iounit, .. } => Some(iounit),
            _ => None,
        })?;
        mounted.file.iounit.store(iounit, Ordering::Relaxed);
        Ok(chan)
    }

    /// The fid of the new file is a second one of the directory's, which the
    /// server makes the new file's.
    fn create(&self, dir: &Chan, name: &[u8], mode: u64, perm: u32) -> crate::Result<Arc<Chan>> {
        let text = core::str::from_utf8(name).map_err(|_| ERR_BADPATH)?;
        let mode = open_mode(mode, perm & ninep::DMDIR != 0)?;
        let (new, _) = Mounted::of(dir)?.walk(&[])?;
        let request = T::Create { fid: new.file.fid, name: text, perm, mode };
        let created = new.session.request(&request, 0, |reply| match reply {
            R::Create { qid, iounit } => Some((qid, iounit)),
            _ => None,
        });
        let (qid, iounit) = created.inspect_err(|_| new.clunk())?;
        new.file.iounit.store(iounit, Ordering::Relaxed);
        dir.child(Node { qid, private: Private::Mount(new) }, name)
    }

    fn close(&self, chan: &Chan) -> crate::Result<()> {
        self.release(chan);
        Ok(())
    }

    fn release(&self, chan: &Chan) {
        if let Ok(mounted) = Mounted::of(chan) {
            mounted.clunk();
        }
    }

    /// One request, of at most what the server takes.
    fn read(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        let mounted = Mounted::of(chan)?;
        if chan.qid().is_dir() {
            return mounted.read_records(offset, buf);
        }
        let reply = mounted.read(offset, buf.len().min(mounted.limit()))?;
        let data = &reply[READ_HEADER..];
        buf[..data.len()].copy_from_slice(data);
        Ok(data.len())
    }

    /// One request, of at most what the server takes.
    fn write(&self, chan: &Chan, offset: u64, buf: &[u8]) -> crate::Result<usize> {
        let mounted = Mounted::of(chan)?;
        let data = &buf[..buf.len().min(mounted.limit())];
        let request = T::Write { fid: mounted.file.fid, offset, data };
        mounted.session.request(&request, 0, |reply| match reply {
            R::Write { count } if count as usize <= data.len() => Some(count as usize),
            _ => None,
        })
    }

    /// The server lets go of the fid whatever it answers, so there is a clunk
    /// only when there was no memory to ask.
    fn remove(&self, chan: &Chan) -> crate::Result<()> {
        let mounted = Mounted::of(chan)?;
        let request = T::Remove { fid: mounted.file.fid };
        let removed =
            mounted.session.request(&request, 0, |reply| matches!(reply, R::Remove).then_some(()));
        removed.inspect_err(|&err| {
            if err == ERR_NOMEM {
                mounted.clunk();
            }
        })
    }

    /// The record must be the whole of `buf`.
    fn wstat(&self, chan: &Chan, buf: &[u8]) -> crate::Result<()> {
        let mounted = Mounted::of(chan)?;
        let stat = ninep::Stat::decode(buf)?;
        if ninep::record_len(buf)? != buf.len() {
            return Err(ERR_BADARG);
        }
        let request = T::Wstat { fid: mounted.file.fid, stat };
        mounted.session.request(&request, 0, |reply| matches!(reply, R::Wstat).then_some(()))
    }
}

const _: () = assert!(MSIZE_MIN > IOHDRSZ && MSIZE as usize <= PIPE_ROOM);

#[cfg(test)]
pub(crate) mod tests;
