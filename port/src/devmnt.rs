//! The mount device: the kernel's 9P2000 client, after Plan 9's `devmnt`.  Each
//! operation on a file of a mounted tree becomes a request to the server at the
//! other end of a connection, which is a pipe, and waits for the reply.  Only
//! [`attach`], which the `mount` call uses, gives a way in: the device has no root
//! to name.
//!
//! A [`Session`] is what the kernel keeps for one connection, shared by all that
//! is mounted from it.  The Chans of the trees hold it, so it goes with the last
//! of them, and the kernel's reference to the connection with it.  A Chan has a
//! [`File`] besides, with the fid the server knows it by.  Fids are not reused, so
//! a session has 2^32 - 1 of them, one for each walk, attach and create, and
//! after that only a new session does.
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
//!   with [`ERR_HUNGUP`], unless its reply has come already.  The kernel's end of
//!   the connection is hung up, which wakes a process that is writing to it too.
//!
//! There are [`NTAG`] tags for requests.  While that many are unanswered, such as
//! reads of a terminal, every other request of the session waits, those of other
//! mounts of the connection included.  Such a read may wait for what another process
//! does, so what ends a wait needs no such tag: a flush and a clunk have tags of their
//! own, and the connection keeps [`SPARE`](dev::SPARE) bytes of room that hold all of
//! them.  They are sent at once, whoever waits for a tag or for room.  The process that
//! waits for room may be waiting for this very one to read.  A server that answers clunks
//! before it has read them can fill that room, which ends the session.
//!
//! A sleeper tests its condition and goes to sleep in one step, and whoever
//! makes the condition true wakes it after, so no wakeup is lost.
//!
//! A clunk must not wait: the process that closes a file may be ending, or may
//! be the server.  While [`NCLUNK`] of them are unanswered the next stay on a list in
//! the session, and the reader sends one for each reply to a clunk.  When no process
//! waits nobody reads those replies, so the clunks on the list go with the next
//! request.  When the last Chan goes before that they are not sent: a server whose
//! connection stays open keeps their fids until the next version.
//!
//! A process that waits can be interrupted, as [`crate::sleep`] says.  Until its
//! request is sent that is all there is to it: a message goes into the pipe whole or
//! not at all.  After that:
//!
//! - It sends a flush of its request and waits on, for the reply to either.  This
//!   wait is not interrupted, and no second flush is sent.  It ends at the latest
//!   when the session dies.
//! - When the reply to the request comes first, that is the answer: the server has
//!   done what was asked.  The process goes on with it as if nothing had happened,
//!   and does not wait for the reply to the flush, but the tag stays taken until
//!   that has come, in the slot [`Answered`](Slot::Answered).
//! - When the reply to the flush comes first, the server never did what was asked
//!   and never will, and the request fails with [`ERR_INTERRUPTED`].
//! - A request whose reply is being read already is not flushed.
//!
//! The flush of the request with the tag `n` has the tag [`NTAG`]` + n`, so there is
//! one for a tag at most.
//!
//! The reader is interrupted only between two messages.  Once the first byte of one
//! has come it reads the rest, which the server is sending, or the next reader
//! would start in the middle.  The exchange of versions has no tag to flush, so an
//! interruption there ends the session, as its failure does.  Other mounts may wait
//! for it, so only a kill interrupts it, and not a note.
//!
//! The server is not trusted.  A reply that does not fit its request fails the
//! request, and one that cannot be framed ends the session.  What does not
//! fit includes a record longer than [`RECORD_MAX`](dev::RECORD_MAX), and one with
//! a name no path could hold: empty, `.`, `..`, or with a `/` or a control character in it, but
//! that a root may be called `/` in its own stat.  Nor may its owner, its group and who changed it
//! last have a control character, but they may be empty.  In the text of an error each such
//! character becomes a `?`, as the reason is worth more than the refusal.  A name longer than the kernel's
//! own files have, [`NAME_MAX`](dev::NAME_MAX), is allowed.  A server that answers
//! neither a request nor its flush holds the process until the connection closes.

use core::sync::atomic::{AtomicU32, AtomicU64, Ordering};

use alloc::boxed::Box;
use alloc::sync::{Arc, Weak};
use alloc::vec::Vec;

use ninep::msg::{
    IOHDRSZ, NOFID, NOTAG, Names, R, RERROR, RFLUSH, T, VERSION, max_data, message_len,
};

use crate::chan::{Chan, NAME_LEN, Node, Private, Qid};
use crate::dev::{
    self, Connection, Dev, ERR_BADARG, ERR_BADPATH, ERR_BADUSE, ERR_INTERRUPTED, ERR_LONGNAME,
    ERR_NOMEM, ERR_SERVER, Owner,
};
use crate::lock::IrqLock;
use crate::proc::User;
use crate::qlock::QLock;
use crate::sleep::{Rendez, Wait};
use crate::syscall::{IOUNIT, OEXCL, ORCLOSE, OTRUNC, bounce_buffer};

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

/// The error string for a file that cannot carry 9P, which is any but a pipe's
/// end.
pub const ERR_BADCONN: &str = "cannot mount that file";

/// The text of a server's error that has none.
pub const UNSAID: &str = "file server error";

/// The error string for a request when a session has had every fid.
pub const ERR_NOFIDS: &str = "out of fids";

/// The number of connections that carry a session at once.
pub const NSESSION: usize = 16;

/// How many of them only the host's owner can start.
const KEPT: usize = 2;

/// The number of requests of one session that are unanswered at once, clunks and flushes
/// not counted.  A server of windows has several reads waiting for each window, which
/// only a key or the mouse ends, and must still be asked for the rest.  A process waits for one
/// request at a time, so this many leave some for all of the
/// [`NPROC`](crate::proc::NPROC) processes even when a server is slow to answer the
/// flushes of others, whose tags stay taken.
pub const NTAG: usize = 256;

/// The number of clunks of one session that are unanswered at once: enough for a process
/// that ends to close all its descriptors.
const NCLUNK: usize = 64;

/// The first tag of a clunk.  Those of the flushes are between the requests' and these.
const CLUNK_TAG: usize = 2 * NTAG;

/// The number of tags a session uses.
const TAGS: usize = CLUNK_TAG + NCLUNK;

/// The largest message the kernel offers to take: it fits a pipe.
pub const MSIZE: u32 = IOUNIT as u32;

/// The smallest limit on messages the kernel accepts from a server.
pub const MSIZE_MIN: u32 = 256;

/// The bytes of a message ahead of its body: size, type and tag.
const HEADER: usize = 7;

/// The bytes of an Rread ahead of its data.
const READ_HEADER: usize = HEADER + 4;

/// The bytes of an Rstat ahead of its record.
const STAT_HEADER: usize = HEADER + 2;

/// The bytes of an Rerror ahead of its text.
const ERROR_HEADER: usize = HEADER + 2;

/// The bytes of a Tclunk.
const CLUNK_LEN: usize = HEADER + 4;

/// The bytes of a Tflush.
const FLUSH_LEN: usize = HEADER + 2;

/// The least room for a reply, enough for any without data or a record and for
/// the text of an error.
const REPLY_MIN: usize = 512;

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
/// whose clunk waits when this one's does.  `user` is who mounted it, for whom the server does all
/// that is asked by way of the fid.
struct File {
    fid: u32,
    user: User,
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

    /// Go past the next `n` bytes, and give the buffer back when they are the
    /// last.
    fn pass(&mut self, n: usize) {
        self.at += n as u64;
        self.start += n;
        if self.start == self.end {
            *self = Listing { at: self.at, ..Listing::new() };
        }
    }
}

/// What has become of the tag of a request.
enum Slot {
    /// No request has it.
    Free,
    /// A request has it, and the reply goes into the buffer.
    Wanted(Vec<u8>),
    /// The reader is filling the buffer of the request.
    Arriving,
    /// The reply is here, or as much of its front as the buffer had room for.
    Arrived(Vec<u8>),
    /// The process has taken the reply, and the one to the flush has not come.
    Answered,
    /// The reply to the flush came first, and the process has not seen it yet.
    Cancelled,
}

/// The parts of a session that change: the requests by tag, whether the flush of
/// each is unanswered, which of the clunks' tags are in use, whether a process
/// reads the connection, whether the session has died, and the files whose clunks wait
/// to be sent.
struct State {
    slots: Box<[Slot]>,
    flushing: [bool; NTAG],
    clunking: [bool; NCLUNK],
    reading: bool,
    dead: bool,
    unsent: Option<Arc<File>>,
}

impl State {
    /// A tag for a request that no other has, or `None` when the session has died.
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

    /// Whether the request `tag` has its answer, be it that it was flushed.
    fn is_settled(&self, tag: usize) -> bool {
        self.has_arrived(tag) || matches!(self.slots[tag], Slot::Cancelled)
    }

    /// Whether some request has its answer, so that its process is about to do
    /// something about the tag.
    fn any_settled(&self) -> bool {
        (0..self.slots.len()).any(|tag| self.is_settled(tag))
    }

    /// Put `file` first of those whose clunks wait.
    fn put_clunk(&mut self, file: Arc<File>) {
        file.next.with(|next| *next = self.unsent.take());
        self.unsent = Some(file);
    }

    /// Take the first clunk that waits, with the number of its tag among the clunks',
    /// when there are both and the session lives.
    fn take_clunk(&mut self) -> Option<(usize, Arc<File>)> {
        let free = self.clunking.iter().position(|is_used| !is_used).filter(|_| !self.dead)?;
        let file = self.unsent.take()?;
        self.unsent = file.next.with(Option::take);
        self.clunking[free] = true;
        Some((free, file))
    }
}

/// The kernel's side of one connection.  `starting` is held over the exchange
/// of versions, and `msize` is 0 until it has succeeded.  `writing` is held
/// while a request takes its tag and is written.  So the one process that
/// waits for a tag, on `tag_wait`, holds it, and a tag whose message was not sent
/// after all is given back by a process that holds it, when nobody can be waiting for
/// one.  A flush or a clunk must never take `writing`: the process that holds it may wait
/// for the very tag that they are to free.  The process whose request has the tag
/// `n` waits on `waits[n]`.  `state` is taken with none but the process table lock
/// held, and nothing is woken, and only a file's own link locked, in a hold of it.
pub(crate) struct Session {
    /// What tells it from every other session since the start, and nothing else.
    number: u64,
    conn: Arc<Chan>,
    wire: &'static dyn Connection,
    msize: AtomicU32,
    next_fid: AtomicU32,
    starting: QLock<()>,
    writing: QLock<()>,
    tag_wait: Rendez,
    waits: Box<[Rendez]>,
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

/// The number of the next [`Session`].  0 stands for none.
static NEXT_SESSION: AtomicU64 = AtomicU64::new(1);

/// `len` of what `make` gives, made in the heap one by one, since all are large for a stack.
fn boxed<X>(len: usize, make: impl Fn() -> X) -> crate::Result<Box<[X]>> {
    let mut new = Box::try_new_uninit_slice(len).map_err(|_| ERR_NOMEM)?;
    new.iter_mut().for_each(|place| _ = place.write(make()));
    // SAFETY: every one of them has just been written.
    Ok(unsafe { new.assume_init() })
}

/// What a waiting process does next.
enum Next {
    Finish(crate::Result<()>),
    Read,
    Sleep,
}

impl Session {
    /// A session on `conn` that has not started.
    #[inline(never)]
    fn new(conn: &Arc<Chan>, wire: &'static dyn Connection) -> crate::Result<Arc<Session>> {
        Arc::try_new(Session {
            number: NEXT_SESSION.fetch_add(1, Ordering::Relaxed),
            conn: Arc::clone(conn),
            wire,
            msize: AtomicU32::new(0),
            next_fid: AtomicU32::new(0),
            starting: QLock::new(()),
            writing: QLock::new(()),
            tag_wait: Rendez::new(),
            waits: boxed(NTAG, Rendez::new)?,
            state: IrqLock::new(
                "session",
                State {
                    slots: boxed(NTAG, || Slot::Free)?,
                    flushing: [false; NTAG],
                    clunking: [false; NCLUNK],
                    reading: false,
                    dead: false,
                    unsent: None,
                },
            ),
        })
        .map_err(|_| ERR_NOMEM)
    }

    /// The session of the connection `conn`, started, or a new one when it has
    /// none.
    fn on(conn: &Arc<Chan>) -> crate::Result<Arc<Session>> {
        let wire = check_connection(conn)?;
        let new = Session::new(conn, wire)?;
        let places = crate::proc::places(NSESSION, KEPT);
        let session = SESSIONS.with(|table| {
            let ours = table.iter().flatten().filter(|entry| entry.conn == Arc::as_ptr(conn));
            if let Some(session) = ours.filter_map(|entry| entry.session.upgrade()).next() {
                return Ok(session);
            }
            let slot = table[..places].iter_mut().find(|slot| slot.is_none()).ok_or(ERR_FULL)?;
            *slot = Some(Entry { conn: Arc::as_ptr(conn), session: Arc::downgrade(&new) });
            Ok(Arc::clone(&new))
        })?;
        session.start()?;
        Ok(session)
    }

    /// Exchange versions with the server, unless that is done, and take the
    /// connection for the kernel, for good.  When the exchange fails so does the
    /// session, with any other mount that waits for it.  A server that only
    /// refuses is not hung up on, and can be asked again.
    fn start(&self) -> crate::Result<()> {
        self.starting.with_interruptible(|_| {
            if self.is_dead() {
                return Err(ERR_HUNGUP);
            }
            if self.msize.load(Ordering::Relaxed) != 0 {
                return Ok(());
            }
            let mut buf = bounce_buffer(REPLY_MIN)?;
            self.conn.claim()?;
            let msize = self.exchange_versions(&mut buf).inspect_err(|&err| {
                if matches!(err, ERR_VERSION | ERR_SERVER) { self.end() } else { self.die() }
            })?;
            self.msize.store(msize, Ordering::Relaxed);
            Ok(())
        })
    }

    /// Send the version and give the message size the server answers.  Replies
    /// to requests of an earlier session, no more than it had tags, are dropped.
    fn exchange_versions(&self, buf: &mut [u8]) -> crate::Result<u32> {
        let n = T::Version { msize: MSIZE, version: VERSION }.encode(NOTAG, buf)?;
        self.write(&buf[..n], Wait::Killable)?;
        for _ in 0..=TAGS {
            let (tag, len) = self.read_header(buf, MSIZE, Wait::Killable)?;
            if tag != NOTAG {
                self.discard(len - HEADER)?;
                continue;
            }
            let kept = self.read_body(buf, len)?;
            return match decode(&buf[..kept])? {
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

    /// End the session and hang up, since the connection is of no more use.
    fn die(&self) {
        self.end();
        self.wire.hang_up(&self.conn);
    }

    /// End the session: every request fails from now on, and so does every
    /// process that waits for a reply that has not come.
    fn end(&self) {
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
        let mut waited = [false; NTAG];
        self.state.with(|state| {
            for (waited, slot) in waited.iter_mut().zip(&state.slots) {
                *waited = matches!(slot, Slot::Wanted(_) | Slot::Arriving);
            }
        });
        for (wait, _) in self.waits.iter().zip(waited).filter(|(_, waited)| *waited) {
            wait.wakeup();
        }
        self.tag_wait.wakeup();
    }

    /// A new file, not known to the server yet, of a mount of `user`'s.
    fn new_file(self: &Arc<Self>, user: User) -> crate::Result<Mounted> {
        let file = Arc::try_new(File {
            fid: self.new_fid()?,
            user,
            iounit: AtomicU32::new(0),
            listing: QLock::new(Listing::new()),
            next: IrqLock::new("fid", None),
        })
        .map_err(|_| ERR_NOMEM)?;
        Ok(Mounted { session: Arc::clone(self), file })
    }

    /// A fid that no file of the session has had.
    fn new_fid(&self) -> crate::Result<u32> {
        self.next_fid
            .try_update(Ordering::Relaxed, Ordering::Relaxed, |fid| (fid != NOFID).then(|| fid + 1))
            .map_err(|_| ERR_NOFIDS)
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
    /// does, and give its bytes.  [`ERR_NOMEM`] means that nothing was sent, and
    /// [`ERR_INTERRUPTED`] that the server does not do what was asked.
    fn call(&self, request: &T, room: usize) -> crate::Result<Vec<u8>> {
        let tag = self.send(request, room)?;
        self.receive(tag)
    }

    /// Send `request` and give its tag, for a [`receive`](Session::receive) that
    /// must follow.  An error means that nothing was sent.  A process that must not
    /// stay asleep sends nothing, since it could not wait for the reply.
    fn send(&self, request: &T, room: usize) -> crate::Result<usize> {
        crate::proc::check_interrupted()?;
        let len = request.encoded_len()?;
        if len > self.msize.load(Ordering::Relaxed) as usize {
            return Err(ERR_TOOLONG);
        }
        let mut message = bounce_buffer(len)?;
        request.encode(0, &mut message)?;
        let reply = bounce_buffer(room.max(REPLY_MIN))?;
        self.writing.with_interruptible(|_| {
            let tag = self.take_tag(reply)?;
            message[HEADER - 2..HEADER].copy_from_slice(&(tag as u16).to_le_bytes());
            match self.write(&message, Wait::Interruptible) {
                Err(ERR_INTERRUPTED) => {
                    let unused = self.put_slot(tag, Slot::Free);
                    drop(unused);
                    return Err(ERR_INTERRUPTED);
                }
                Err(_) => self.die(),
                Ok(()) => {}
            }
            Ok(tag)
        })
    }

    /// Set what has become of `tag`, and give what it was, for the caller to drop
    /// with no lock held.
    fn put_slot(&self, tag: usize, slot: Slot) -> Slot {
        self.state.with(|state| core::mem::replace(&mut state.slots[tag], slot))
    }

    /// Take a tag for a request whose reply goes into `reply`, for a caller that
    /// holds `writing`, waiting for one when there is none.  This reads the
    /// connection only while every tag has a message that is sent and not answered:
    /// a request that is answered gives its tag back without another message, and
    /// one that is not sent has no tag, since this process holds `writing`.
    fn take_tag(&self, reply: Vec<u8>) -> crate::Result<usize> {
        let mut slot = Slot::Wanted(reply);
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
            let may_read = |state: &State| !state.any_settled();
            self.wait(Wait::Interruptible, &self.tag_wait, ready, may_read)?;
        }
    }

    /// Wait for the reply to the request `tag`, give its bytes, and free the tag,
    /// or fail with [`ERR_INTERRUPTED`] when the wait was interrupted and the server
    /// flushed the request.
    fn receive(&self, tag: usize) -> crate::Result<Vec<u8>> {
        let point = &self.waits[tag];
        let has_arrived = |state: &State| state.has_arrived(tag);
        let mut waited = self.wait(Wait::Interruptible, point, has_arrived, |_| true);
        if waited == Err(ERR_INTERRUPTED) {
            self.flush(tag);
            let is_settled = |state: &State| state.is_settled(tag);
            waited = self.wait(Wait::Uninterrupted, point, is_settled, |_| true);
        }
        let slot = self.state.with(|state| {
            let left = if state.flushing[tag] { Slot::Answered } else { Slot::Free };
            core::mem::replace(&mut state.slots[tag], left)
        });
        self.tag_wait.wakeup();
        match (waited, slot) {
            (Ok(()), Slot::Arrived(reply)) => Ok(reply),
            (Ok(()), Slot::Cancelled) => Err(ERR_INTERRUPTED),
            _ => Err(ERR_HUNGUP),
        }
    }

    /// Ask the server to forget the request `tag`, unless its reply has begun to
    /// come.  This does not wait.
    fn flush(&self, tag: usize) {
        let is_due = self.state.with(|state| {
            let is_due = !state.dead && matches!(state.slots[tag], Slot::Wanted(_));
            state.flushing[tag] |= is_due;
            is_due
        });
        if !is_due {
            return;
        }
        let mut message = [0u8; FLUSH_LEN];
        let sent = T::Flush { oldtag: tag as u16 }
            .encode((NTAG + tag) as u16, &mut message)
            .and_then(|_| self.wire.offer_spare(&self.conn, &message));
        if sent != Ok(true) {
            self.die();
        }
    }

    /// Wait on `point` until `done`, or fail when the session dies first, or when
    /// `how` allows an interruption and there is one.  While
    /// nobody reads the connection and `may_read`, this process does.
    fn wait(
        &self,
        how: Wait,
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
                Next::Read => self.read_until(how, |state| done(state) || !may_read(state))?,
                Next::Sleep => point.sleep_as(how, || {
                    self.state.with(|state| {
                        state.dead || done(state) || !state.reading && may_read(state)
                    })
                })?,
            }
        }
    }

    /// Read replies, as the reader, until `leave` or the session has died, and
    /// give the role up.  Fails only when it was interrupted, which `how` allows or
    /// not, between two replies.
    fn read_until(&self, how: Wait, leave: impl Fn(&State) -> bool) -> crate::Result<()> {
        loop {
            let read = self.read_reply(how);
            let is_interrupted = read == Err(ERR_INTERRUPTED);
            if read.is_err() && !is_interrupted {
                self.die();
            }
            let left = self.state.with(|state| {
                state.reading = !(is_interrupted || state.dead || leave(state));
                !state.reading
            });
            if left {
                self.wake_waiters();
                return if is_interrupted { read } else { Ok(()) };
            }
        }
    }

    /// Read one reply and hand it to the request it answers.
    /// [`ERR_INTERRUPTED`] means that none was read, and any other error
    /// that the connection cannot be read any further.
    fn read_reply(&self, how: Wait) -> crate::Result<()> {
        let mut header = [0u8; HEADER];
        let msize = self.msize.load(Ordering::Relaxed);
        let (tag, len) = self.read_header(&mut header, msize, how)?;
        let tag = tag as usize;
        if let Some(flushed) = tag.checked_sub(NTAG).filter(|&tag| tag < NTAG) {
            if header[4] != RFLUSH || len != HEADER {
                return Err(ERR_BADREPLY);
            }
            return self.end_flush(flushed);
        }
        if let Some(clunk) = tag.checked_sub(CLUNK_TAG).filter(|&clunk| clunk < NCLUNK) {
            return self.end_clunk(clunk, len - HEADER);
        }
        let mut reply = self.state.with(|state| {
            let slot = state.slots.get_mut(tag).ok_or(ERR_BADREPLY)?;
            match slot {
                Slot::Wanted(reply) => {
                    let reply = core::mem::take(reply);
                    *slot = Slot::Arriving;
                    Ok(reply)
                }
                _ => Err(ERR_BADREPLY),
            }
        })?;
        reply[..HEADER].copy_from_slice(&header);
        let kept = self.read_body(&mut reply, len)?;
        reply.truncate(kept);
        self.state.with(|state| {
            if let slot @ Slot::Arriving = &mut state.slots[tag] {
                *slot = Slot::Arrived(core::mem::take(&mut reply));
            }
        });
        self.waits[tag].wakeup();
        Ok(())
    }

    /// Take note that the flush of the request `tag` is answered.
    fn end_flush(&self, tag: usize) -> crate::Result<()> {
        let unused = self.state.with(|state| {
            if !core::mem::take(&mut state.flushing[tag]) {
                return Err(ERR_BADREPLY);
            }
            let next = match &state.slots[tag] {
                Slot::Wanted(_) => Slot::Cancelled,
                Slot::Answered => Slot::Free,
                _ => return Ok(None),
            };
            Ok(Some(core::mem::replace(&mut state.slots[tag], next)))
        })?;
        drop(unused);
        self.waits[tag].wakeup();
        self.tag_wait.wakeup();
        Ok(())
    }

    /// Drop the rest of the reply to the clunk whose tag is number `clunk` of the clunks',
    /// `rest` bytes, whatever it says, and send a clunk that waits for the tag.
    fn end_clunk(&self, clunk: usize, rest: usize) -> crate::Result<()> {
        if !self.state.with(|state| state.clunking[clunk]) {
            return Err(ERR_BADREPLY);
        }
        self.discard(rest)?;
        self.state.with(|state| state.clunking[clunk] = false);
        self.send_clunks();
        Ok(())
    }

    /// Read the first [`HEADER`] bytes of a message into the front of `buf` and
    /// give its tag and its whole length, which is at most `msize`.  The wait for
    /// the first of them is as `how` says.
    fn read_header(&self, buf: &mut [u8], msize: u32, how: Wait) -> crate::Result<(u16, usize)> {
        let begun = self.read_some(&mut buf[..HEADER], how)?;
        self.read_full(&mut buf[begun..HEADER])?;
        let len = message_len(buf).map_err(|_| ERR_BADREPLY)?;
        if len > msize as usize {
            return Err(ERR_BADREPLY);
        }
        Ok((u16::from_le_bytes([buf[HEADER - 2], buf[HEADER - 1]]), len))
    }

    /// Read the rest of a message of `len` bytes, whose header is in `buf`, into
    /// `buf`, drop what it has no room for, and give how much of the message it
    /// holds.
    fn read_body(&self, buf: &mut [u8], len: usize) -> crate::Result<usize> {
        let kept = len.min(buf.len());
        self.read_full(&mut buf[HEADER..kept])?;
        self.discard(len - kept)?;
        Ok(kept)
    }

    /// Read some bytes of the connection into `buf` and give how many, waiting for
    /// the first as `how` says.
    fn read_some(&self, buf: &mut [u8], how: Wait) -> crate::Result<usize> {
        match self.wire.receive(&self.conn, buf, how) {
            Ok(n) if n > 0 => Ok(n),
            Err(ERR_INTERRUPTED) => Err(ERR_INTERRUPTED),
            _ => Err(ERR_HUNGUP),
        }
    }

    /// Fill `buf` with the rest of what the server is sending, however many reads
    /// that takes.
    fn read_full(&self, buf: &mut [u8]) -> crate::Result<()> {
        let mut got = 0;
        while got < buf.len() {
            got += self.read_some(&mut buf[got..], Wait::Uninterrupted)?;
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

    /// Write the whole of `message` to the connection, or nothing when it fails,
    /// waiting for room as `how` says.
    fn write(&self, message: &[u8], how: Wait) -> crate::Result<()> {
        let sent = self.wire.send(&self.conn, message, how);
        sent.map_err(|err| if err == ERR_INTERRUPTED { err } else { ERR_HUNGUP })
    }

    /// Let the server forget `file`, without waiting for it: send the clunk now,
    /// or leave it for the reader to send, as the module says.
    fn clunk(&self, file: Arc<File>) {
        let mut file = Some(file);
        self.state.with(|state| {
            if !state.dead
                && let Some(file) = file.take()
            {
                state.put_clunk(file);
            }
        });
        self.send_clunks();
    }

    /// Send the clunks that wait, as far as there are tags, without sleeping.  Everyone
    /// who has put one on the list or freed a tag does this after.
    fn send_clunks(&self) {
        while let Some((clunk, file)) = self.state.with(State::take_clunk) {
            let mut message = [0u8; CLUNK_LEN];
            let sent = T::Clunk { fid: file.fid }
                .encode((CLUNK_TAG + clunk) as u16, &mut message)
                .and_then(|_| self.wire.offer_spare(&self.conn, &message));
            if sent != Ok(true) {
                self.die();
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
        self.end();
    }
}

/// How `conn` carries 9P, if it can be mounted: a file that does, open to read and write.
pub fn check_connection(conn: &Chan) -> crate::Result<&'static dyn Connection> {
    let wire = dev::connection(conn).ok_or(ERR_BADCONN)?;
    conn.check_readable()?;
    conn.check_writable()?;
    Ok(wire)
}

/// The reply in `message`.  The text of an error goes to the running process,
/// and [`ERR_SERVER`] stands for it.  A terminal may show that text, so a `?` is there in place of
/// each control character.
fn decode(message: &[u8]) -> crate::Result<R<'_>> {
    let name = match R::decode(message) {
        Ok((_, R::Error { name })) => name,
        Ok((_, reply)) => return Ok(reply),
        Err(_) => cut_error(message).ok_or(ERR_BADREPLY)?,
    };
    let mut text = [0; crate::proc::ERRSTR_LEN];
    let len = name.floor_char_boundary(text.len());
    let text = &mut text[..len];
    text.copy_from_slice(&name.as_bytes()[..len]);
    text.iter_mut().filter(|byte| byte.is_ascii_control()).for_each(|byte| *byte = b'?');
    let text = core::str::from_utf8(text).unwrap_or_default();
    crate::proc::set_errstr(if text.is_empty() { UNSAID } else { text });
    Err(ERR_SERVER)
}

/// The front of the text of the error in `message`, which has lost its end for
/// want of room.
fn cut_error(message: &[u8]) -> Option<&str> {
    let (header, text) = message.split_at_checked(ERROR_HEADER)?;
    let size = message_len(message).ok()?;
    let len = u16::from_le_bytes([header[HEADER], header[HEADER + 1]]) as usize;
    if header[4] != RERROR || size <= message.len() || size != ERROR_HEADER + len {
        return None;
    }
    let text = match core::str::from_utf8(text) {
        Ok(text) => text,
        Err(err) if err.error_len().is_none() => {
            core::str::from_utf8(&text[..err.valid_up_to()]).ok()?
        }
        Err(_) => return None,
    };
    (!text.contains('\0')).then_some(text)
}

/// The mode the server is asked to open a file with for the open mode `mode`.  A
/// directory opens to read only.
fn open_mode(mode: u64, is_dir: bool) -> crate::Result<u8> {
    if is_dir {
        dev::open_directory(mode)?;
    }
    if mode & !(3 | OTRUNC | ORCLOSE) != 0 { Err(ERR_BADARG) } else { Ok(mode as u8) }
}

/// Whether a path can reach a file called `name`.
fn is_name(name: &str) -> bool {
    crate::path::check_elem(name.as_bytes()).is_ok()
}

/// Whether the names of the users in `stat` can be shown on a terminal.
fn has_plain_users(stat: &ninep::Stat) -> bool {
    [stat.uid, stat.gid, stat.muid]
        .iter()
        .all(|user| crate::path::check_chars(user.as_bytes()).is_ok())
}

/// The record `stat` of a file in the tree of `chan`, with the letter of this
/// device and the number of the mount, as in Plan 9, in place of the server's type
/// and device: it cannot know of the other mounts, whose files may have the same
/// qids.
fn on_mount<'a>(stat: ninep::Stat<'a>, chan: &Chan) -> ninep::Stat<'a> {
    ninep::Stat { ty: b'M'.into(), dev: dev::number_of(chan.place().instance), ..stat }
}

/// Whether `bytes` are whole records the kernel takes, as the module says.
fn are_records(mut bytes: &[u8]) -> bool {
    while !bytes.is_empty() {
        match (ninep::Stat::decode(bytes), ninep::record_len(bytes)) {
            (Ok(stat), Ok(len))
                if len <= dev::RECORD_MAX && is_name(stat.name) && has_plain_users(&stat) =>
            {
                bytes = &bytes[len..];
            }
            _ => return false,
        }
    }
    true
}

/// What the name of a mounted tree's root begins with, before its `aname`.
const ROOT_NAME: &[u8] = b"#M";

/// A new Chan, not open, for the root of the tree `aname` that the server at the
/// other end of `conn` serves, with an instance of its own.  Mounts of one
/// connection share its session.  From the first on, or from a post that is only for mounts, the
/// connection is the kernel's: no process reads or writes it.  An `aname` that doesn't fit into the Chan's name is
/// refused before the server is asked, and so is one with a control character, which would show in `/proc`.  The server is told the user of the running process, for whom
/// all that is done by way of this mount counts, whichever process does it.
pub fn attach(conn: &Arc<Chan>, aname: &str) -> crate::Result<Arc<Chan>> {
    crate::path::check_chars(aname.as_bytes())?;
    let len = ROOT_NAME.len() + aname.len();
    let mut name = [0; NAME_LEN];
    let (start, end) = name.get_mut(..len).ok_or(ERR_LONGNAME)?.split_at_mut(ROOT_NAME.len());
    start.copy_from_slice(ROOT_NAME);
    end.copy_from_slice(aname.as_bytes());
    let user = crate::proc::user();
    let root = Session::on(conn)?.new_file(user)?;
    let request = T::Attach { fid: root.file.fid, afid: NOFID, uname: user.as_str(), aname };
    let qid = root.make(&request, |reply| match reply {
        R::Attach { qid } => Some(qid),
        _ => None,
    })?;
    let node = Node { qid, private: Private::Mount(root) };
    Chan::root(dev::MOUNT, dev::new_instance(), node, &name[..len])
}

/// Fail if the server would change the file for somebody else than the running process's user.  A
/// descriptor can come from one who only meant the file to be read, and the server doesn't know that.
/// The host's owner may all the same.
pub fn check_change(chan: &Chan) -> crate::Result<()> {
    match Mounted::of(chan) {
        Ok(mounted)
            if mounted.file.user != crate::proc::user() && !crate::proc::is_host_owner() =>
        {
            Err(dev::ERR_PERM)
        }
        _ => Ok(()),
    }
}

/// The connection and the `aname` that [`attach`] made `chan` of, or `None` for any other Chan.
pub fn origin(chan: &Chan) -> Option<(Arc<Chan>, &[u8])> {
    let aname = chan.name().strip_prefix(ROOT_NAME)?;
    let mounted = Mounted::of(chan).ok()?;
    Some((Arc::clone(&mounted.session.conn), aname))
}

/// The number of the session that `chan` is a file of, or 0 for a file that isn't mounted.  All files
/// of one connection have the same, by whatever mount, and no server chooses it.
pub fn session_number(chan: &Chan) -> u64 {
    Mounted::of(chan).map_or(0, |mounted| mounted.session.number)
}

/// The most bytes that one read or write of the mounted file `chan` moves, or `None` for a file
/// of another device.
pub fn limit(chan: &Chan) -> Option<usize> {
    Mounted::of(chan).ok().map(|mounted| mounted.limit())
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
        let new = self.session.new_file(self.file.user)?;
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
    /// ahead, unless somebody reads that: it goes with the file then.
    fn clunk(&self) {
        self.file.listing.try_with(|listing| *listing = Listing::new());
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
            if reply.len() == READ_HEADER {
                return Ok(0);
            }
            (listing.start, listing.end) = (READ_HEADER, reply.len());
            listing.reply = reply;
        }
        ninep::record_len(listing.left())
    }

    /// Read whole records of the directory `chan` at `offset` into `buf`.  A read at 0
    /// starts over.  A server reads a directory only at 0 or where its last reply
    /// ended, so a read anywhere but where the last one ended starts over too,
    /// and passes over the records before `offset`, which must be the start of
    /// one.
    fn read_records(&self, chan: &Chan, offset: u64, buf: &mut [u8]) -> crate::Result<usize> {
        self.file.listing.with_interruptible(|listing| {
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
                on_mount(ninep::Stat::decode(listing.left())?, chan).encode(room)?;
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

    /// The record the server gives, when the kernel takes it, as the module says.
    /// The buffer for the reply has no room for one that is too long.
    fn stat(&self, chan: &Chan, buf: &mut [u8]) -> crate::Result<usize> {
        let mounted = Mounted::of(chan)?;
        let request = T::Stat { fid: mounted.file.fid };
        let reply = mounted.session.call(&request, STAT_HEADER + dev::RECORD_MAX)?;
        match decode(&reply)? {
            R::Stat { stat }
                if (stat.name == "/" || is_name(stat.name)) && has_plain_users(&stat) =>
            {
                on_mount(stat, chan).encode(buf)
            }
            _ => Err(ERR_BADREPLY),
        }
    }

    /// The server is asked.
    fn length(&self, chan: &Chan) -> crate::Result<u64> {
        dev::length_in_stat(self, chan)
    }

    /// The server is asked, since the qid of the Chan is as old as the walk, or as the bind
    /// that it came by.  Version 0 is that of the files whose server counts no changes, so it
    /// says nothing, and a server that gives another one is believed.  It stands for nothing
    /// outside this mount, whose number is in the [`Place`](crate::chan::Place).
    fn version(&self, chan: &Chan) -> Option<u32> {
        let before = crate::proc::current_errstr();
        let mut record = [0u8; dev::RECORD_MAX];
        let read = self.stat(chan, &mut record);
        let qid = read.and_then(|n| Ok(ninep::Stat::decode(&record[..n])?.qid));
        if qid.is_err() {
            crate::proc::set_errstr(core::str::from_utf8(before.as_bytes()).unwrap_or(""));
        }
        qid.ok().map(|qid| qid.version).filter(|&version| version != 0)
    }

    fn owner(&self, _qid: Qid) -> Owner {
        Owner::Server
    }

    /// The server's records have the right ones.
    fn perm(&self, _qid: Qid) -> crate::Result<u32> {
        Ok(0)
    }

    /// The Chan is the same one, unless the server gives another qid for the file it opened than the
    /// walk did, as one that makes something at each open does, and one that raises the version of a
    /// file it empties.  The new Chan has that qid and the fid.
    fn open(&self, chan: Arc<Chan>, mode: u64) -> crate::Result<Arc<Chan>> {
        let mounted = Mounted::of(&chan)?;
        let mode = open_mode(mode, chan.qid().is_dir())?;
        let request = T::Open { fid: mounted.file.fid, mode };
        let is_dir = chan.qid().is_dir();
        let (qid, iounit) = mounted.session.request(&request, 0, |reply| match reply {
            R::Open { qid, iounit } if qid.is_dir() == is_dir => Some((qid, iounit)),
            _ => None,
        })?;
        mounted.file.iounit.store(iounit, Ordering::Relaxed);
        if is_dir || qid == chan.qid() || !chan.set_gone() {
            return Ok(chan);
        }
        chan.sibling(Node { qid, private: Private::Mount(mounted) }, chan.name())
    }

    /// The fid of the new file is a second one of the directory's, which the
    /// server makes the new file's.
    fn create(&self, dir: &Chan, name: &[u8], mode: u64, perm: u32) -> crate::Result<Arc<Chan>> {
        let text = core::str::from_utf8(name).map_err(|_| ERR_BADPATH)?;
        let is_dir = perm & ninep::DMDIR != 0;
        let mode = open_mode(mode & !OEXCL, is_dir)?;
        let (new, _) = Mounted::of(dir)?.walk(&[])?;
        let request = T::Create { fid: new.file.fid, name: text, perm, mode };
        let created = new.session.request(&request, 0, |reply| match reply {
            R::Create { qid, iounit } if qid.is_dir() == is_dir => Some((qid, iounit)),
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
            return mounted.read_records(chan, offset, buf);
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
    /// only when there was no memory to ask, or when it was told to forget that it
    /// was asked.
    fn remove(&self, chan: &Chan) -> crate::Result<()> {
        let mounted = Mounted::of(chan)?;
        let request = T::Remove { fid: mounted.file.fid };
        let removed =
            mounted.session.request(&request, 0, |reply| matches!(reply, R::Remove).then_some(()));
        removed.inspect_err(|&err| {
            if matches!(err, ERR_NOMEM | ERR_INTERRUPTED) {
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

const _: () = assert!(MSIZE_MIN > IOHDRSZ && MSIZE as usize <= IOUNIT);
const _: () = assert!(NTAG * FLUSH_LEN + NCLUNK * CLUNK_LEN <= dev::SPARE);
const _: () = assert!(TAGS <= NOTAG as usize && NTAG >= 2 * crate::proc::NPROC);

#[cfg(test)]
pub(crate) mod tests;
