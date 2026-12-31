//! A server of files that a program makes up as they are read, and whose reads and writes may
//! wait for something to happen.
//!
//! What the files are is a [`Live`].  A [`LiveServer`] has the fids of one connection, and gives a
//! reply to each request that isn't about what the files hold.  A program gives it each message by
//! [`LiveServer::request`], and calls [`LiveServer::answer`] after anything that a request may have
//! waited for.  Both add replies to what is to be sent, and nothing here waits.
//!
//! - The reads that wait are answered in the order they came, for each open file.  One whose file is
//!   closed gets an error, and one that is flushed no reply.
//! - One write to an open file can wait, and another meanwhile is an error.  Its bytes are the
//!   [`Live`]'s to keep.
//! - No file can be made, removed or changed by a wstat, and none is executed.

use alloc::collections::BTreeMap;
use alloc::vec::Vec;

use ninep::msg::{
    MAXWELEM, NOFID, NOTAG, OEXEC, OREAD, OTRUNC, OWRITE, Qids, R, T, VERSION, max_data,
    message_len,
};
use ninep::{Qid, Stat};

use crate::access::ERR_PERM;
use crate::server::{
    ERR_ACCESS, ERR_DIROFFSET, ERR_FIDUSED, ERR_MSIZE, ERR_NOAUTH, ERR_NOFID, ERR_NOVERSION,
    ERR_OPEN, ERR_OPENMODE, ERR_TAG, ERR_TOOMANY, HEADER, MSIZE_MIN, NFID, UNKNOWN,
};
use crate::table::ERR_NOMEM;

/// The most reads and writes that wait.  The kernel can have 256 requests unanswered.
const WAITING_MAX: usize = 128;

const ERR_COUNT: &str = "count too small for a directory entry";
const ERR_WAITING: &str = "too many requests wait";
const ERR_WRITING: &str = "an earlier write still waits";
const ERR_CLOSED: &str = "file was closed";

/// What became of a read or a write.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Outcome {
    Done,
    /// It is asked about again at the next [`LiveServer::answer`].
    Waits,
}

/// The files of a program.
pub trait Live {
    /// A file or directory.
    type Node: Copy;
    /// What the program keeps for a fid.
    type State;
    /// Why something failed, whose text the client gets.
    type Error: From<&'static str> + AsRef<str>;

    /// The root for `user`, in the tree `name`.
    fn attach(&mut self, user: &str, name: &str) -> Result<(Self::Node, Self::State), Self::Error>;

    /// What to keep for a fid that a walk makes from one that has `from`.
    fn walked(&self, from: &Self::State) -> Self::State;

    fn qid(&self, node: Self::Node) -> Qid;

    /// The file `name` of `node`, which may be no directory.
    fn step(&self, node: Self::Node, name: &str) -> Result<Self::Node, Self::Error>;

    /// The file of the directory `dir` with the place `next` there, or the first after it, and the
    /// place after that.
    fn child(&self, dir: Self::Node, next: u64) -> Result<Option<(Self::Node, u64)>, Self::Error>;

    /// Add the record of `node` to `data`, as [`add_stat`] does.
    fn stat(&self, node: Self::Node, data: &mut Vec<u8>) -> Result<(), Self::Error>;

    /// Whether `node` can be opened to read, and to write.
    fn access(&self, node: Self::Node) -> (bool, bool);

    /// Open `node`, and return the file that the fid then is of.
    fn open(
        &mut self,
        node: Self::Node,
        state: &mut Self::State,
        mode: u8,
    ) -> Result<Self::Node, Self::Error>;

    /// Add up to `count` bytes of a file, no directory, from `offset` on to `data`.  One that waits
    /// is asked for again with the same arguments, and has added nothing.
    fn read(
        &mut self,
        node: Self::Node,
        state: &mut Self::State,
        offset: u64,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<Outcome, Self::Error>;

    fn write(
        &mut self,
        node: Self::Node,
        state: &mut Self::State,
        bytes: &[u8],
    ) -> Result<Outcome, Self::Error>;

    /// What became of the write to the file that waits.
    fn written(
        &mut self,
        _node: Self::Node,
        _state: &mut Self::State,
    ) -> Result<Outcome, Self::Error> {
        Ok(Outcome::Done)
    }

    /// The client no longer waits for the write to the file.
    fn forget(&mut self, _node: Self::Node, _state: &mut Self::State) {}

    /// A fid is gone that was open with `mode`.  A write to it that waited was forgotten before.
    fn close(&mut self, node: Self::Node, state: Self::State, mode: u8);
}

struct Fid<N, S> {
    node: N,
    state: S,
    mode: Option<u8>,
    /// Where the last read of a directory ended, in bytes, and what comes next there.
    offset: u64,
    next: u64,
}

impl<N, S> Fid<N, S> {
    fn new(node: N, state: S) -> Fid<N, S> {
        Fid { node, state, mode: None, offset: 0, next: 0 }
    }
}

#[derive(Clone, Copy)]
enum Kind {
    Read { offset: u64, count: usize },
    Write { count: u32 },
}

/// A request whose reply waits.
#[derive(Clone, Copy)]
struct Waiting {
    tag: u16,
    fid: u32,
    kind: Kind,
}

/// The server of one connection, for a [`Live`] with these nodes and states.
pub struct LiveServer<N, S> {
    fids: BTreeMap<u32, Fid<N, S>>,
    waiting: Vec<Waiting>,
    /// The largest message that is ever agreed on.
    most: usize,
    msize: usize,
    has_version: bool,
}

impl<N: Copy, S> LiveServer<N, S> {
    /// A server that takes and sends messages of up to `msize` bytes.
    pub fn new(msize: usize) -> LiveServer<N, S> {
        let (fids, waiting) = (BTreeMap::new(), Vec::new());
        LiveServer { fids, waiting, most: msize, msize, has_version: false }
    }

    /// The tags of the requests that wait.
    pub fn waiting(&self) -> impl Iterator<Item = u16> {
        self.waiting.iter().map(|waiting| waiting.tag)
    }

    /// Let go of all fids and answer nothing, as nothing comes from the client any more.
    pub fn end<L: Live<Node = N, State = S>>(&mut self, live: &mut L) {
        while let Some((&fid, _)) = self.fids.first_key_value() {
            let _ = self.close(fid, live, &mut Vec::new());
        }
        self.has_version = false;
    }

    /// Take the request `message` and add the replies that there are now to `out`, one after the
    /// other.  Fails only when `message` is not the length that it says.
    pub fn request<L: Live<Node = N, State = S>>(
        &mut self,
        message: &[u8],
        live: &mut L,
        out: &mut Vec<u8>,
    ) -> Result<(), &'static str> {
        if message_len(message)? != message.len() {
            return Err(ninep::ERR_BADLEN);
        }
        let tag = u16::from_le_bytes([message[HEADER - 2], message[HEADER - 1]]);
        let mut data = Vec::new();
        let reply = match T::decode(message) {
            Ok((tag, request)) => self.reply(tag, &request, live, &mut data, out),
            Err(why) => Err(why.into()),
        };
        match reply {
            Ok(Some(reply)) => put(tag, &reply, out),
            Ok(None) => {}
            Err(why) => put(tag, &R::Error { name: why.as_ref() }, out),
        }
        Ok(())
    }

    /// Add the replies to `out` for which something waited that has happened.
    pub fn answer<L: Live<Node = N, State = S>>(&mut self, live: &mut L, out: &mut Vec<u8>) {
        let fids = &mut self.fids;
        let mut stopped = Vec::new();
        self.waiting.retain(|waiting| {
            let Some(fid) = fids.get_mut(&waiting.fid) else { return false };
            let is_read = matches!(waiting.kind, Kind::Read { .. });
            if is_read && stopped.contains(&waiting.fid) {
                return true;
            }
            let mut data = Vec::new();
            let outcome = match waiting.kind {
                Kind::Read { offset, count } => {
                    live.read(fid.node, &mut fid.state, offset, count, &mut data)
                }
                Kind::Write { .. } => live.written(fid.node, &mut fid.state),
            };
            match (outcome, waiting.kind) {
                (Ok(Outcome::Waits), Kind::Read { .. }) => {
                    stopped.push(waiting.fid);
                    return true;
                }
                (Ok(Outcome::Waits), Kind::Write { .. }) => return true,
                (Ok(Outcome::Done), Kind::Read { .. }) => {
                    put(waiting.tag, &R::Read { data: &data }, out);
                }
                (Ok(Outcome::Done), Kind::Write { count }) => {
                    put(waiting.tag, &R::Write { count }, out);
                }
                (Err(why), _) => put(waiting.tag, &R::Error { name: why.as_ref() }, out),
            }
            false
        });
    }

    /// The reply to `request`, or none when it waits.  What a read gives is put in `data`, and
    /// replies to others that waited go to `out`.
    fn reply<'a, L: Live<Node = N, State = S>>(
        &mut self,
        tag: u16,
        request: &T<'_>,
        live: &mut L,
        data: &'a mut Vec<u8>,
        out: &mut Vec<u8>,
    ) -> Result<Option<R<'a>>, L::Error> {
        if tag == NOTAG && !matches!(request, T::Version { .. }) {
            return Err(ERR_TAG.into());
        }
        let reply = match *request {
            T::Version { msize, version } => self.version(msize, version, live)?,
            T::Auth { .. } => return Err(ERR_NOAUTH.into()),
            T::Attach { fid, afid, uname, aname } => {
                self.check_attach(fid, afid)?;
                let (node, state) = live.attach(uname, aname)?;
                self.fids.insert(fid, Fid::new(node, state));
                R::Attach { qid: live.qid(node) }
            }
            T::Flush { oldtag } => {
                self.flush(oldtag, live);
                R::Flush
            }
            T::Walk { fid, newfid, ref names } => self.walk(fid, newfid, names.as_slice(), live)?,
            T::Open { fid, mode } => self.open(fid, mode, live)?,
            T::Wstat { fid, stat } if stat == Stat::unchanged() => {
                self.fid(fid)?;
                R::Wstat
            }
            T::Create { .. } | T::Wstat { .. } => return Err(ERR_PERM.into()),
            T::Read { fid, offset, count } => {
                let count = count.min(max_data(self.msize as u32)) as usize;
                if self.read(tag, fid, offset, count, live, data)? == Outcome::Waits {
                    return Ok(None);
                }
                R::Read { data }
            }
            T::Write { fid, data, .. } => {
                if self.write(tag, fid, data, live)? == Outcome::Waits {
                    return Ok(None);
                }
                R::Write { count: data.len() as u32 }
            }
            T::Clunk { fid } => {
                self.close(fid, live, out)?;
                R::Clunk
            }
            T::Remove { fid } => {
                self.close(fid, live, out)?;
                return Err(ERR_PERM.into());
            }
            T::Stat { fid } => {
                live.stat(self.fid(fid)?.node, data)?;
                R::Stat { stat: Stat::decode(data)? }
            }
        };
        Ok(Some(reply))
    }

    fn fid(&self, fid: u32) -> Result<&Fid<N, S>, &'static str> {
        self.fids.get(&fid).ok_or(ERR_NOFID)
    }

    fn closed_fid(&self, fid: u32) -> Result<&Fid<N, S>, &'static str> {
        let fid = self.fid(fid)?;
        if fid.mode.is_some() { Err(ERR_OPEN) } else { Ok(fid) }
    }

    /// The open `fid`, which must not be open in the mode `not`.
    fn open_fid(&mut self, fid: u32, not: u8) -> Result<&mut Fid<N, S>, &'static str> {
        let fid = self.fids.get_mut(&fid).ok_or(ERR_NOFID)?;
        match fid.mode {
            Some(mode) if mode & 3 != not => Ok(fid),
            _ => Err(ERR_ACCESS),
        }
    }

    fn check_new_fid(&self, fid: u32) -> Result<(), &'static str> {
        if fid == NOFID || self.fids.contains_key(&fid) {
            return Err(ERR_FIDUSED);
        }
        if self.fids.len() >= NFID { Err(ERR_TOOMANY) } else { Ok(()) }
    }

    fn check_attach(&self, fid: u32, afid: u32) -> Result<(), &'static str> {
        if !self.has_version {
            return Err(ERR_NOVERSION);
        }
        if afid != NOFID { Err(ERR_NOAUTH) } else { self.check_new_fid(fid) }
    }

    /// Start again with no fids and no requests, none of which is answered.
    fn version<L: Live<Node = N, State = S>>(
        &mut self,
        msize: u32,
        version: &str,
        live: &mut L,
    ) -> Result<R<'static>, &'static str> {
        self.end(live);
        self.msize = self.most;
        let msize = self.most.min(msize as usize);
        if version != VERSION {
            return Ok(R::Version { msize: msize as u32, version: UNKNOWN });
        }
        if msize < MSIZE_MIN {
            return Err(ERR_MSIZE);
        }
        (self.has_version, self.msize) = (true, msize);
        Ok(R::Version { msize: msize as u32, version: VERSION })
    }

    fn flush<L: Live<Node = N, State = S>>(&mut self, tag: u16, live: &mut L) {
        let Some(at) = self.waiting.iter().position(|waiting| waiting.tag == tag) else { return };
        let waiting = self.waiting.remove(at);
        if let Kind::Write { .. } = waiting.kind
            && let Some(fid) = self.fids.get_mut(&waiting.fid)
        {
            live.forget(fid.node, &mut fid.state);
        }
    }

    fn walk<L: Live<Node = N, State = S>>(
        &mut self,
        fid: u32,
        newfid: u32,
        names: &[&str],
        live: &L,
    ) -> Result<R<'static>, L::Error> {
        let from = self.closed_fid(fid)?;
        let (mut node, state) = (from.node, live.walked(&from.state));
        if newfid != fid {
            self.check_new_fid(newfid)?;
        }
        let mut qids = [Qid::default(); MAXWELEM];
        let mut walked = 0;
        for name in names {
            match live.step(node, name) {
                Ok(next) => node = next,
                Err(why) if walked == 0 => return Err(why),
                Err(_) => break,
            }
            qids[walked] = live.qid(node);
            walked += 1;
        }
        if walked == names.len() {
            self.fids.insert(newfid, Fid::new(node, state));
        }
        Ok(R::Walk { qids: Qids::new(&qids[..walked])? })
    }

    fn open<L: Live<Node = N, State = S>>(
        &mut self,
        fid: u32,
        mode: u8,
        live: &mut L,
    ) -> Result<R<'static>, L::Error> {
        self.closed_fid(fid)?;
        let fid = self.fids.get_mut(&fid).ok_or(ERR_NOFID)?;
        let access = mode & 3;
        if mode & !(3 | OTRUNC) != 0 || access == OEXEC {
            return Err(ERR_OPENMODE.into());
        }
        let (reads, writes) = live.access(fid.node);
        if access != OWRITE && !reads || (access != OREAD || mode & OTRUNC != 0) && !writes {
            return Err(ERR_PERM.into());
        }
        fid.node = live.open(fid.node, &mut fid.state, mode)?;
        fid.mode = Some(mode);
        Ok(R::Open { qid: live.qid(fid.node), iounit: max_data(self.msize as u32) })
    }

    fn close<L: Live<Node = N, State = S>>(
        &mut self,
        fid: u32,
        live: &mut L,
        out: &mut Vec<u8>,
    ) -> Result<(), &'static str> {
        let mut closed = self.fids.remove(&fid).ok_or(ERR_NOFID)?;
        self.waiting.retain(|waiting| {
            let is_other = waiting.fid != fid;
            if !is_other {
                if let Kind::Write { .. } = waiting.kind {
                    live.forget(closed.node, &mut closed.state);
                }
                put(waiting.tag, &R::Error { name: ERR_CLOSED }, out);
            }
            is_other
        });
        if let Some(mode) = closed.mode {
            live.close(closed.node, closed.state, mode);
        }
        Ok(())
    }

    /// Put up to `count` bytes of `fid` from `offset` on in `data`, or have the read wait.
    fn read<L: Live<Node = N, State = S>>(
        &mut self,
        tag: u16,
        fid: u32,
        offset: u64,
        count: usize,
        live: &mut L,
        data: &mut Vec<u8>,
    ) -> Result<Outcome, L::Error> {
        let number = fid;
        let has_earlier = self.has_waiting(fid, |kind| matches!(kind, Kind::Read { .. }));
        let fid = self.open_fid(fid, OWRITE)?;
        if live.qid(fid.node).is_dir() {
            return read_dir(fid, offset, count, live, data).map(|()| Outcome::Done);
        }
        if (count == 0 || !has_earlier)
            && live.read(fid.node, &mut fid.state, offset, count, data)? == Outcome::Done
        {
            return Ok(Outcome::Done);
        }
        self.wait(Waiting { tag, fid: number, kind: Kind::Read { offset, count } })?;
        Ok(Outcome::Waits)
    }

    fn write<L: Live<Node = N, State = S>>(
        &mut self,
        tag: u16,
        fid: u32,
        bytes: &[u8],
        live: &mut L,
    ) -> Result<Outcome, L::Error> {
        let number = fid;
        let has_earlier = self.has_waiting(fid, |kind| matches!(kind, Kind::Write { .. }));
        let fid = self.open_fid(fid, OREAD)?;
        if has_earlier {
            return Err(ERR_WRITING.into());
        }
        let outcome = live.write(fid.node, &mut fid.state, bytes)?;
        if outcome == Outcome::Waits {
            let kind = Kind::Write { count: bytes.len() as u32 };
            if let Err(why) = self.wait(Waiting { tag, fid: number, kind }) {
                let fid = self.open_fid(number, OREAD)?;
                live.forget(fid.node, &mut fid.state);
                return Err(why.into());
            }
        }
        Ok(outcome)
    }

    fn has_waiting(&self, fid: u32, is_it: impl Fn(Kind) -> bool) -> bool {
        self.waiting.iter().any(|waiting| waiting.fid == fid && is_it(waiting.kind))
    }

    fn wait(&mut self, waiting: Waiting) -> Result<(), &'static str> {
        if self.waiting.len() >= WAITING_MAX {
            return Err(ERR_WAITING);
        }
        self.waiting.try_reserve(1).map_err(|_| ERR_NOMEM)?;
        self.waiting.push(waiting);
        Ok(())
    }
}

/// Add records of the directory `fid` to `data`.
fn read_dir<L: Live>(
    fid: &mut Fid<L::Node, L::State>,
    offset: u64,
    count: usize,
    live: &L,
    data: &mut Vec<u8>,
) -> Result<(), L::Error> {
    if offset == 0 {
        (fid.offset, fid.next) = (0, 0);
    }
    if offset != fid.offset {
        return Err(ERR_DIROFFSET.into());
    }
    data.try_reserve(count).map_err(|_| ERR_NOMEM)?;
    let mut record = Vec::new();
    while let Some((node, next)) = live.child(fid.node, fid.next)? {
        record.clear();
        live.stat(node, &mut record)?;
        if data.len() + record.len() > count {
            if data.is_empty() {
                return Err(ERR_COUNT.into());
            }
            break;
        }
        data.extend_from_slice(&record);
        fid.next = next;
    }
    fid.offset += data.len() as u64;
    Ok(())
}

/// Add the record `stat` to `data`.
pub fn add_stat(stat: &Stat<'_>, data: &mut Vec<u8>) -> Result<(), &'static str> {
    let (start, len) = (data.len(), stat.encoded_len()?);
    data.try_reserve(len).map_err(|_| ERR_NOMEM)?;
    data.resize(start + len, 0);
    stat.encode(&mut data[start..]).map(drop)
}

/// Add the message `reply` to `out`, or an error if it can't be sent or there is no memory for it.
fn put(tag: u16, reply: &R<'_>, out: &mut Vec<u8>) {
    if let Err(name) = try_put(tag, reply, out) {
        let _ = try_put(tag, &R::Error { name }, out);
    }
}

fn try_put(tag: u16, reply: &R<'_>, out: &mut Vec<u8>) -> Result<(), &'static str> {
    let start = out.len();
    let data = if let R::Read { data } = reply { data.len() } else { 0 };
    let room = MSIZE_MIN + data;
    out.try_reserve(room).map_err(|_| ERR_NOMEM)?;
    out.resize(start + room, 0);
    let len = reply.encode(tag, &mut out[start..]);
    out.truncate(start + len.unwrap_or(0));
    len.map(drop)
}
