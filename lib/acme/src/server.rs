//! The files of the editor for other programs, as Plan 9's `acme(4)` has them, and the reply to
//! each request.
//!
//! A program gives a [`Server`] each 9P message with the [`Session`] that it is about, by
//! [`Server::request`], and after anything else that happened calls [`Server::answer`].  Both add
//! replies to what is to be sent, and nothing here waits.
//!
//! # The files
//!
//! | File | What |
//! |---|---|
//! | `acme` | an empty directory, for a program that has files of its own to mount there |
//! | `cons` | what is written goes to `+Errors` of the command's directory; a read gives nothing |
//! | `consctl` | an empty file that can't be written |
//! | `index` | a line for each window: its five numbers and its tag |
//! | `label` | an empty file, and what is written has no effect |
//! | `new` | a directory with the files of a window that isn't there yet |
//! | `N` | the directory of the window with that number |
//!
//! | File of a window | What |
//! |---|---|
//! | `addr`, `data`, `xdata` | an address, and the text there |
//! | `body`, `tag` | the text, and what is written goes to its end |
//! | `ctl` | the five numbers and three more, and messages |
//! | `errors` | what is written goes to `+Errors` of the window's directory |
//! | `event` | what happens in the window, and what is to be done after all |
//!
//! # What acme(4) leaves open
//!
//! - An attach has the directory of the command as its name, for `cons`, or nothing for the one
//!   that the editor was started in.  Its root has the files in `acme` and, the same, in `wsys`.
//!   So a mount of it on `/mnt` before what is there makes both names, whether there are such
//!   directories or not.
//! - A window is made when a file in `new` is opened, not when it is only looked for, and each open
//!   makes another.  The open file then is that of the window.  There can be [`WINDOWS_MAX`].
//! - The number of a window that is gone is never used again.  A file that is still open is an
//!   error then, but `event` just ends.
//! - `event` can be open for reading only once, and buttons 2 and 3 are the program's just as
//!   long.  Opened only for writing it changes nothing, so that a script can write with
//!   `>` while something else reads.
//! - A read of `event` gives what waits, as much as there is room for, and waits when there is
//!   nothing.  A message may come in two reads.
//! - A character that is cut between two writes to one open file is put together.  The start of one
//!   is held back until then, or until the file is closed.
//! - `index`, `ctl` and `addr` are read as they were at the first read from their start.
//! - To open a file with truncation changes nothing, as `>` in a shell does it.
//!
//! The manual page has no `draw`, `mouse` and the like, and they aren't here.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use command::{ERR_NOMEM, Error as Reason};
use ninep::msg::{
    MAXWELEM, NOFID, NOTAG, OEXEC, OREAD, OTRUNC, OWRITE, Qids, R, T, VERSION, max_data,
    message_len,
};
use ninep::{DMDIR, QTDIR, Qid, Stat};

use crate::commands::Tail;
use crate::control::{Control, LONG_MAX};
use crate::editor::{Editor, Error, Side, TextId, WindowId};
use crate::events::Origin;
use crate::names;
use crate::report::OUTPUT_MAX;
use crate::session::{Files, Session};

/// The largest message that the server takes or sends, which is what goes in a
/// [`Report`](crate::Report).
pub const MSIZE: usize = OUTPUT_MAX;

/// The smallest limit on messages that a client may ask for.
/// Every reply but that of a read goes in it.
const MSIZE_MIN: usize = 512;

/// The most fids at once.
const NFID: usize = 4096;

/// The most reads of events that wait.  The kernel can have 256 requests unanswered.
const WAITING_MAX: usize = 128;

/// The most windows that programs can make, as many as a dump can have.
pub(crate) const WINDOWS_MAX: usize = 1000;

/// The most bytes that are kept for all files that were read from their start.
const SAID_MAX: usize = 32 << 20;

const HEADER: usize = 7;

const ERR_TAG: &str = "bad tag";
const ERR_MSIZE: &str = "message size too small";
const ERR_NOVERSION: &str = "no version agreed";
const ERR_NOAUTH: &str = "authentication not required";
const ERR_SPEC: &str = "bad attach specifier";
const ERR_NOFID: &str = "unknown fid";
const ERR_FIDUSED: &str = "fid in use";
const ERR_TOOMANY: &str = "too many fids";
const ERR_OPEN: &str = "fid already open";
const ERR_ACCESS: &str = "fid not open for that";
const ERR_OPENMODE: &str = "bad open mode";
const ERR_NOENT: &str = "file does not exist";
const ERR_NOTDIR: &str = "not a directory";
const ERR_PERM: &str = "permission denied";
const ERR_DIROFFSET: &str = "bad offset in directory";
const ERR_COUNT: &str = "count too small for a directory entry";
const ERR_WAITING: &str = "too many reads wait";
pub(crate) const ERR_WINDOWS: &str = "too many windows";
const ERR_LONG: &str = "too many messages in one write";
const ERR_SAID: &str = "too much is being read";
const ERR_CLOSED: &str = "file was closed";

/// The files of a window, in the order its directory lists them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Addr,
    Body,
    Ctl,
    Data,
    Errors,
    Event,
    Tag,
    Xdata,
}

const KINDS: [(Kind, &str, u32); 8] = [
    (Kind::Addr, "addr", 0o666),
    (Kind::Body, "body", 0o666),
    (Kind::Ctl, "ctl", 0o666),
    (Kind::Data, "data", 0o666),
    (Kind::Errors, "errors", 0o222),
    (Kind::Event, "event", 0o666),
    (Kind::Tag, "tag", 0o666),
    (Kind::Xdata, "xdata", 0o666),
];

/// The names that the directory of all files has in the root.
const TREES: [&str; 2] = ["acme", "wsys"];

/// A file or directory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Node {
    Root,
    /// The directory of all files, by one of its names.
    Tree(usize),
    /// The directory that programs mount theirs on.
    Point,
    Cons,
    Consctl,
    Index,
    Label,
    New,
    NewFile(Kind),
    Window(WindowId),
    File(WindowId, Kind),
}

/// What the directory of all files has before the windows, in the order that it lists them.
const SHARED: [(Node, &str, u32); 6] = [
    (Node::Point, "acme", 0o555),
    (Node::Cons, "cons", 0o666),
    (Node::Consctl, "consctl", 0o444),
    (Node::Index, "index", 0o444),
    (Node::Label, "label", 0o666),
    (Node::New, "new", 0o555),
];

/// What the numbers of the files that are no window's have.
const NOT_WINDOW: u64 = 1 << 63;

impl Node {
    fn qid(self) -> Qid {
        let (path, ty) = match self {
            Node::Root => (NOT_WINDOW, QTDIR),
            Node::Tree(_) => (NOT_WINDOW | 1, QTDIR),
            Node::Point => (NOT_WINDOW | 2, QTDIR),
            Node::Cons => (NOT_WINDOW | 3, 0),
            Node::Consctl => (NOT_WINDOW | 4, 0),
            Node::Index => (NOT_WINDOW | 5, 0),
            Node::Label => (NOT_WINDOW | 6, 0),
            Node::New => (NOT_WINDOW | 7, QTDIR),
            Node::NewFile(kind) => (NOT_WINDOW | 8 | kind as u64, 0),
            Node::Window(id) => (id.0 << 4, QTDIR),
            Node::File(id, kind) => (id.0 << 4 | (kind as u64 + 1), 0),
        };
        Qid { path, version: 0, ty }
    }

    fn is_dir(self) -> bool {
        self.qid().is_dir()
    }

    /// Whether the file can be opened to read, and to write.
    fn access(self) -> (bool, bool) {
        match self {
            Node::Consctl | Node::Index => (true, false),
            Node::File(_, Kind::Errors) | Node::NewFile(Kind::Errors) => (false, true),
            node => (true, !node.is_dir()),
        }
    }

    /// The files in a window's directory, or in that for a new one.
    fn file(self, kind: Kind) -> Node {
        if let Node::Window(id) = self { Node::File(id, kind) } else { Node::NewFile(kind) }
    }
}

struct Fid {
    node: Node,
    /// The directory of the command, or nothing.
    dir: Rc<str>,
    mode: Option<u8>,
    /// Where the last read of a directory ended, in bytes, and what comes next there.
    offset: u64,
    next: u64,
    /// What the file said when it was read from its start.
    said: Option<Vec<u8>>,
    /// The start of a character of which more is to come.
    tail: Tail,
    /// Whether something was written, for which the window with it was brought in sight.
    is_heard: bool,
}

impl Fid {
    fn new(node: Node, dir: Rc<str>) -> Fid {
        Fid {
            node,
            dir,
            mode: None,
            offset: 0,
            next: 0,
            said: None,
            tail: Tail::default(),
            is_heard: false,
        }
    }
}

/// A read of `event` whose reply waits.
struct Waiting {
    tag: u16,
    fid: u32,
    window: WindowId,
    count: usize,
}

#[cfg(test)]
impl Server {
    /// The tags of the reads that wait.
    pub(crate) fn waiting(&self) -> impl Iterator<Item = u16> {
        self.waiting.iter().map(|waiting| waiting.tag)
    }
}

/// The server of one connection.
pub struct Server {
    owner: Rc<str>,
    fids: BTreeMap<u32, Fid>,
    controls: Vec<Control>,
    waiting: Vec<Waiting>,
    msize: usize,
    has_version: bool,
    /// Whether the request has the editor end.
    is_end: bool,
}

impl Server {
    /// A server of `owner`'s, who alone can attach.
    pub fn new(owner: &str) -> Server {
        Server {
            owner: owner.into(),
            fids: BTreeMap::new(),
            controls: Vec::new(),
            waiting: Vec::new(),
            msize: MSIZE,
            has_version: false,
            is_end: false,
        }
    }
}

impl Server {
    /// Let go of all that programs have, as nothing comes from them any more: buttons 2 and 3 do
    /// again what they do in each window.
    pub fn end(&mut self, session: &mut Session) {
        self.close_all(session);
        self.controls.drain(..).for_each(|mut control| control.end(&mut session.editor));
        self.has_version = false;
    }

    /// Close every fid, and answer nothing.
    fn close_all(&mut self, session: &mut Session) {
        self.waiting.clear();
        while let Some((&fid, _)) = self.fids.first_key_value() {
            let _ = self.close(fid, session, &mut Vec::new());
        }
    }

    /// Take the request `message`, add the replies that there are now to `out`, one after the
    /// other, and return whether the program is to end.  Fails only when `message` is not the
    /// length that it says.
    pub fn request(
        &mut self,
        message: &[u8],
        session: &mut Session,
        files: &mut impl Files,
        out: &mut Vec<u8>,
    ) -> Result<bool, &'static str> {
        if message_len(message)? != message.len() {
            return Err(ninep::ERR_BADLEN);
        }
        let tag = u16::from_le_bytes([message[HEADER - 2], message[HEADER - 1]]);
        let mut data = Vec::new();
        self.is_end = false;
        let answer = match T::decode(message) {
            Ok((tag, request)) => self.reply(tag, &request, session, files, &mut data, out),
            Err(why) => Err(why.into()),
        };
        match answer {
            Ok(Some(reply)) => put(tag, &reply, out),
            Ok(None) => {}
            Err(why) => put(tag, &R::Error { name: why.as_str() }, out),
        }
        self.answer(session, out);
        Ok(self.is_end)
    }

    /// Add the replies to reads that waited for what has happened to `out`.
    pub fn answer(&mut self, session: &mut Session, out: &mut Vec<u8>) {
        let editor = &mut session.editor;
        self.controls.retain_mut(|control| {
            let is_there = editor.desk.window(control.window).is_ok();
            if !is_there {
                control.end(editor);
            }
            is_there
        });
        self.waiting.retain(|waiting| {
            let is_due = has_events(editor, waiting.window);
            if is_due {
                let mut data = Vec::new();
                match read_events(editor, waiting.window, waiting.count, &mut data) {
                    Ok(()) => put(waiting.tag, &R::Read { data: &data }, out),
                    Err(why) => put(waiting.tag, &R::Error { name: why.as_str() }, out),
                }
            }
            !is_due
        });
    }

    /// The reply to `request`, or none when it waits.  What a read gives is put in `data`, and
    /// replies to others that waited go to `out`.
    fn reply<'a>(
        &mut self,
        tag: u16,
        request: &T<'_>,
        session: &mut Session,
        files: &mut impl Files,
        data: &'a mut Vec<u8>,
        out: &mut Vec<u8>,
    ) -> Result<Option<R<'a>>, Reason> {
        if tag == NOTAG && !matches!(request, T::Version { .. }) {
            return Err(ERR_TAG.into());
        }
        let reply = match *request {
            T::Version { msize, version } => self.version(msize, version, session)?,
            T::Auth { .. } => return Err(ERR_NOAUTH.into()),
            T::Attach { fid, afid, uname, aname } => self.attach(fid, afid, uname, aname)?,
            T::Flush { oldtag } => {
                self.waiting.retain(|waiting| waiting.tag != oldtag);
                R::Flush
            }
            T::Walk { fid, newfid, ref names } => {
                self.walk(fid, newfid, names.as_slice(), session)?
            }
            T::Open { fid, mode } => self.open(fid, mode, session)?,
            T::Wstat { fid, stat } if stat == Stat::unchanged() => {
                self.fid(fid)?;
                R::Wstat
            }
            T::Create { .. } | T::Wstat { .. } => return Err(ERR_PERM.into()),
            T::Read { fid, offset, count } => {
                let count = count.min(max_data(self.msize as u32)) as usize;
                if !self.read(tag, fid, offset, count, session, data)? {
                    return Ok(None);
                }
                R::Read { data }
            }
            T::Write { fid, data, .. } => {
                self.write(fid, data, session, files)?;
                R::Write { count: data.len() as u32 }
            }
            T::Clunk { fid } => {
                self.close(fid, session, out)?;
                R::Clunk
            }
            T::Remove { fid } => {
                self.close(fid, session, out)?;
                return Err(ERR_PERM.into());
            }
            T::Stat { fid } => {
                let node = self.fid(fid)?.node;
                add_stat(node, &session.editor, &self.owner, data)?;
                R::Stat { stat: Stat::decode(data)? }
            }
        };
        Ok(Some(reply))
    }

    fn fid(&self, fid: u32) -> Result<&Fid, Reason> {
        self.fids.get(&fid).ok_or_else(|| ERR_NOFID.into())
    }

    fn closed_fid(&self, fid: u32) -> Result<&Fid, Reason> {
        let fid = self.fid(fid)?;
        if fid.mode.is_some() { Err(ERR_OPEN.into()) } else { Ok(fid) }
    }

    /// The open `fid`, which must not be open in the mode `not`.
    fn open_fid(&mut self, fid: u32, not: u8) -> Result<&mut Fid, Reason> {
        let fid = self.fids.get_mut(&fid).ok_or(ERR_NOFID)?;
        match fid.mode {
            Some(mode) if mode & 3 != not => Ok(fid),
            _ => Err(ERR_ACCESS.into()),
        }
    }

    fn check_new_fid(&self, fid: u32) -> Result<(), Reason> {
        if fid == NOFID || self.fids.contains_key(&fid) {
            return Err(ERR_FIDUSED.into());
        }
        if self.fids.len() >= NFID { Err(ERR_TOOMANY.into()) } else { Ok(()) }
    }

    /// Start again with no fids and no requests, none of which is answered.
    fn version(
        &mut self,
        msize: u32,
        version: &str,
        session: &mut Session,
    ) -> Result<R<'static>, Reason> {
        self.close_all(session);
        (self.has_version, self.msize) = (false, MSIZE);
        let msize = MSIZE.min(msize as usize);
        if version != VERSION {
            return Ok(R::Version { msize: msize as u32, version: "unknown" });
        }
        if msize < MSIZE_MIN {
            return Err(ERR_MSIZE.into());
        }
        (self.has_version, self.msize) = (true, msize);
        Ok(R::Version { msize: msize as u32, version: VERSION })
    }

    fn attach(&mut self, fid: u32, afid: u32, user: &str, dir: &str) -> Result<R<'static>, Reason> {
        if !self.has_version {
            return Err(ERR_NOVERSION.into());
        }
        if afid != NOFID {
            return Err(ERR_NOAUTH.into());
        }
        if *user != *self.owner {
            return Err(ERR_PERM.into());
        }
        self.check_new_fid(fid)?;
        let is_path = dir.starts_with(['/', '#']) && names::resolve("/", dir.as_bytes()).is_ok();
        if !dir.is_empty() && !is_path {
            return Err(ERR_SPEC.into());
        }
        self.fids.insert(fid, Fid::new(Node::Root, dir.into()));
        Ok(R::Attach { qid: Node::Root.qid() })
    }

    fn walk(
        &mut self,
        fid: u32,
        newfid: u32,
        names: &[&str],
        session: &Session,
    ) -> Result<R<'static>, Reason> {
        let from = self.closed_fid(fid)?;
        let (mut node, dir) = (from.node, Rc::clone(&from.dir));
        if newfid != fid {
            self.check_new_fid(newfid)?;
        }
        let mut qids = [Qid::default(); MAXWELEM];
        let mut walked = 0;
        for name in names {
            match step(node, name, &session.editor) {
                Ok(next) => node = next,
                Err(why) if walked == 0 => return Err(why.into()),
                Err(_) => break,
            }
            qids[walked] = node.qid();
            walked += 1;
        }
        if walked == names.len() {
            self.fids.insert(newfid, Fid::new(node, dir));
        }
        Ok(R::Walk { qids: Qids::new(&qids[..walked])? })
    }

    fn open(&mut self, fid: u32, mode: u8, session: &mut Session) -> Result<R<'static>, Reason> {
        let mut node = self.closed_fid(fid)?.node;
        let access = mode & 3;
        if mode & !(3 | OTRUNC) != 0 || access == OEXEC {
            return Err(ERR_OPENMODE.into());
        }
        let (reads, writes) = node.access();
        if access != OWRITE && !reads || (access != OREAD || mode & OTRUNC != 0) && !writes {
            return Err(ERR_PERM.into());
        }
        let editor = &mut session.editor;
        let is_new = matches!(node, Node::NewFile(_));
        if let Node::NewFile(kind) = node {
            if editor.windows().count() >= WINDOWS_MAX {
                return Err(ERR_WINDOWS.into());
            }
            node = Node::File(editor.open(b"", Vec::new(), Side::Right)?, kind);
        }
        if let Node::Window(id) | Node::File(id, _) = node {
            editor.desk.window(id)?;
        }
        if let Node::File(id, kind) = node {
            let opened = match kind {
                Kind::Event if access != OWRITE => editor.watch(id),
                Kind::Ctl => control(&mut self.controls, id).map(|control| {
                    if control.opens == 0 {
                        control.end_limit(editor);
                    }
                    control.opens += 1;
                }),
                _ => Ok(()),
            };
            if let Err(why) = opened {
                if is_new {
                    editor.close(id)?;
                }
                return Err(why);
            }
        }
        if is_new {
            session.tell_changes(Origin::File);
        }
        let fid = self.fids.get_mut(&fid).ok_or(ERR_NOFID)?;
        (fid.node, fid.mode) = (node, Some(mode));
        Ok(R::Open { qid: node.qid(), iounit: max_data(self.msize as u32) })
    }

    /// Let go of `fid`, and write what it held back.
    fn close(&mut self, fid: u32, session: &mut Session, out: &mut Vec<u8>) -> Result<(), Reason> {
        let mut closed = self.fids.remove(&fid).ok_or(ERR_NOFID)?;
        self.waiting.retain(|waiting| {
            let is_other = waiting.fid != fid;
            if !is_other {
                put(waiting.tag, &R::Error { name: ERR_CLOSED }, out);
            }
            is_other
        });
        let Some(mode) = closed.mode else { return Ok(()) };
        if !closed.tail.is_empty() {
            let tail = core::mem::take(&mut closed.tail);
            if let Node::File(id, Kind::Data | Kind::Xdata) = closed.node
                && let Ok(control) = control(&mut self.controls, id)
            {
                let _ = control.leave_addr(&mut session.editor);
            }
            let _ = self.write_text(&mut closed, tail.bytes(), session);
            session.tell_changes(origin(closed.node));
        }
        match closed.node {
            Node::File(id, Kind::Event) if mode & 3 != OWRITE => session.editor.unwatch(id),
            Node::File(id, Kind::Ctl) => {
                if let Some(control) = self.controls.iter_mut().find(|held| held.window == id) {
                    control.opens = control.opens.saturating_sub(1);
                }
            }
            _ => {}
        }
        Ok(())
    }

    /// Put up to `count` bytes of `fid` from `offset` on in `data`, and return true, or have the
    /// read, whose tag is `tag`, wait.
    fn read(
        &mut self,
        tag: u16,
        fid: u32,
        offset: u64,
        count: usize,
        session: &mut Session,
        data: &mut Vec<u8>,
    ) -> Result<bool, Reason> {
        let number = fid;
        let owner = Rc::clone(&self.owner);
        let fid = self.open_fid(fid, OWRITE)?;
        let node = fid.node;
        if node.is_dir() {
            return read_dir(fid, offset, count, &session.editor, &owner, data).map(|()| true);
        }
        match node {
            Node::File(id, Kind::Event) => {
                if count == 0 {
                    return Ok(true);
                }
                let is_first = self.waiting.iter().all(|waiting| waiting.window != id);
                if is_first && has_events(&session.editor, id) {
                    read_events(&mut session.editor, id, count, data)?;
                    return Ok(true);
                }
                if self.waiting.len() >= WAITING_MAX {
                    return Err(ERR_WAITING.into());
                }
                self.waiting.push(Waiting { tag, fid: number, window: id, count });
                return Ok(false);
            }
            Node::File(id, kind @ (Kind::Data | Kind::Xdata)) => {
                let control = control(&mut self.controls, id)?;
                session.editor.desk.window(id)?;
                control.read_data(&mut session.editor, count, kind == Kind::Xdata, data)?;
            }
            Node::File(id, Kind::Body) => {
                read_text(&session.editor, TextId::Body(id), offset, count, data)?;
            }
            Node::File(id, Kind::Tag) => {
                read_text(&session.editor, TextId::Tag(id), offset, count, data)?;
            }
            Node::Index | Node::File(_, Kind::Ctl | Kind::Addr) => {
                if offset == 0 || fid.said.is_none() {
                    fid.said = None;
                    let mut said = Vec::new();
                    match node {
                        Node::File(id, Kind::Ctl) => {
                            said.extend_from_slice(session.said_ctl(id)?.as_bytes());
                        }
                        Node::File(id, _) => {
                            session.editor.desk.window(id)?;
                            let control = control(&mut self.controls, id)?;
                            said.extend_from_slice(control.said_addr(&session.editor)?.as_bytes());
                        }
                        _ => session.list_windows(&mut said)?,
                    }
                    let kept = self.fids.values().filter_map(|fid| fid.said.as_ref());
                    if kept.map(Vec::capacity).sum::<usize>() + said.len() > SAID_MAX {
                        return Err(ERR_SAID.into());
                    }
                    self.open_fid(number, OWRITE)?.said = Some(said);
                }
                let said = self.fid(number)?.said.as_deref().unwrap_or_default();
                let start = usize::try_from(offset).unwrap_or(usize::MAX).min(said.len());
                let end = start.saturating_add(count).min(said.len());
                data.extend_from_slice(&said[start..end]);
            }
            _ => {}
        }
        Ok(true)
    }

    fn write(
        &mut self,
        fid: u32,
        bytes: &[u8],
        session: &mut Session,
        files: &mut impl Files,
    ) -> Result<(), Reason> {
        let node = self.open_fid(fid, OREAD)?.node;
        let result = match node {
            Node::File(id, kind @ (Kind::Addr | Kind::Ctl | Kind::Event)) => {
                self.write_lines(id, kind, bytes, session, files)
            }
            Node::Label => Ok(()),
            _ => {
                let mut held = self.fids.remove(&fid).ok_or(ERR_NOFID)?;
                let before = held.tail;
                let whole = held.tail.join(bytes).map_err(|_| Reason::from(ERR_NOMEM));
                let is_cut = !held.tail.is_empty();
                let result = whole.and_then(|whole| match node {
                    _ if !whole.is_empty() => self.write_text(&mut held, &whole, session),
                    Node::File(_, Kind::Data | Kind::Xdata) if !is_cut => {
                        self.write_text(&mut held, b"", session)
                    }
                    _ => Ok(()),
                });
                if result.is_err() {
                    held.tail = before;
                }
                self.fids.insert(fid, held);
                result
            }
        };
        session.tell_changes(origin(node));
        result
    }

    /// Do what is written to a file that takes messages.
    fn write_lines(
        &mut self,
        id: WindowId,
        kind: Kind,
        bytes: &[u8],
        session: &mut Session,
        files: &mut impl Files,
    ) -> Result<(), Reason> {
        session.editor.desk.window(id)?;
        let control = control(&mut self.controls, id)?;
        if kind == Kind::Addr {
            return control.write_addr(session, bytes);
        }
        let mut long = 0;
        for line in bytes.split(|&byte| byte == b'\n').filter(|line| !line.is_empty()) {
            long += usize::from(kind == Kind::Event || Control::is_long(line));
            if long > LONG_MAX {
                return Err(ERR_LONG.into());
            }
            session.editor.desk.window(id)?;
            if kind == Kind::Ctl {
                control.command(session, line, files)?;
            } else {
                self.is_end |= control.act(session, line, files)?;
            }
        }
        Ok(())
    }

    /// Put text where writes to a file go.
    fn write_text(
        &mut self,
        fid: &mut Fid,
        bytes: &[u8],
        session: &mut Session,
    ) -> Result<(), Reason> {
        let dir = match fid.node {
            Node::Cons if fid.dir.is_empty() => session.dir().clone(),
            Node::Cons => String::from(&*fid.dir),
            Node::File(id, Kind::Errors) => {
                session.editor.desk.window(id)?;
                session.directory(TextId::Tag(id))
            }
            Node::File(id, kind) => {
                session.editor.desk.window(id)?;
                let control = control(&mut self.controls, id)?;
                let editor = &mut session.editor;
                return match kind {
                    Kind::Body => control.append(editor, TextId::Body(id), bytes),
                    Kind::Tag => control.append(editor, TextId::Tag(id), bytes),
                    _ => control.write_data(editor, bytes),
                };
            }
            _ => return Err(ERR_PERM.into()),
        };
        if session.editor.windows().count() >= WINDOWS_MAX && !session.has_errors_window(&dir) {
            return Err(ERR_WINDOWS.into());
        }
        let is_news = !core::mem::replace(&mut fid.is_heard, true);
        Ok(session.add_errors(&dir, bytes, is_news)?)
    }
}

/// What programs have set for a window.
fn control(controls: &mut Vec<Control>, id: WindowId) -> Result<&mut Control, Reason> {
    let at = match controls.iter().position(|control| control.window == id) {
        Some(at) => at,
        None => {
            controls.try_reserve(1).map_err(|_| ERR_NOMEM)?;
            controls.push(Control::new(id));
            controls.len() - 1
        }
    };
    Ok(&mut controls[at])
}

/// Whose doing it is what a write to `node` changes.
fn origin(node: Node) -> Origin {
    match node {
        Node::File(_, Kind::Body | Kind::Tag) => Origin::Text,
        _ => Origin::File,
    }
}

/// Whether a read of the events of a window doesn't wait, as also when that is gone.
fn has_events(editor: &Editor, id: WindowId) -> bool {
    editor.desk.window(id).is_err() || editor.has_events(id)
}

/// Take up to `count` bytes of the events of a window.
fn read_events(
    editor: &mut Editor,
    id: WindowId,
    count: usize,
    data: &mut Vec<u8>,
) -> Result<(), Reason> {
    if editor.desk.window(id).is_err() {
        return Ok(());
    }
    let events = editor.events(id)?;
    let events = &events[..events.len().min(count)];
    data.try_reserve(events.len()).map_err(|_| ERR_NOMEM)?;
    data.extend_from_slice(events);
    editor.take_events(id, data.len());
    Ok(())
}

/// Add up to `count` bytes of a text from the byte `offset` on to `data`.
fn read_text(
    editor: &Editor,
    id: TextId,
    offset: u64,
    count: usize,
    data: &mut Vec<u8>,
) -> Result<(), Reason> {
    let text = editor.text(id)?;
    let start = usize::try_from(offset).unwrap_or(usize::MAX).min(text.len());
    let end = start.saturating_add(count).min(text.len());
    let from = text.floor(start);
    let to = if text.floor(end) == end { end } else { text.next(end) };
    data.try_reserve(end - start).map_err(|_| ERR_NOMEM)?;
    let mut at = from;
    for piece in text.slices(from..to) {
        let part = start.max(at) - at..end.min(at + piece.len()).saturating_sub(at);
        data.extend_from_slice(piece.get(part).unwrap_or_default());
        at += piece.len();
    }
    Ok(())
}

/// The file `name` of the directory `node`.
fn step(node: Node, name: &str, editor: &Editor) -> Result<Node, &'static str> {
    match (node, name) {
        (Node::New | Node::Window(_) | Node::Point, "..") => Ok(Node::Tree(0)),
        (Node::Root | Node::Tree(_), "..") => Ok(Node::Root),
        (Node::Root, _) => {
            let at = TREES.iter().position(|known| *known == name).ok_or(ERR_NOENT)?;
            Ok(Node::Tree(at))
        }
        (Node::Tree(_), _) => {
            if let Some((shared, ..)) = SHARED.iter().find(|(_, known, _)| *known == name) {
                return Ok(*shared);
            }
            let is_number = !name.starts_with('0') && name.bytes().all(|b| b.is_ascii_digit());
            let id = name.parse().ok().filter(|_| is_number).map(WindowId).ok_or(ERR_NOENT)?;
            editor.desk.window(id).map_err(|_| ERR_NOENT)?;
            Ok(Node::Window(id))
        }
        (Node::New | Node::Window(_), _) => {
            if let Node::Window(id) = node {
                editor.desk.window(id).map_err(Error::text)?;
            }
            let kind = KINDS.iter().find(|(_, known, _)| *known == name).ok_or(ERR_NOENT)?;
            Ok(node.file(kind.0))
        }
        (dir, _) => Err(if dir.is_dir() { ERR_NOENT } else { ERR_NOTDIR }),
    }
}

/// Add records of the directory `fid`, whose files are `owner`'s, to `data`.
fn read_dir(
    fid: &mut Fid,
    offset: u64,
    count: usize,
    editor: &Editor,
    owner: &str,
    data: &mut Vec<u8>,
) -> Result<(), Reason> {
    if offset == 0 {
        (fid.offset, fid.next) = (0, 0);
    }
    if offset != fid.offset {
        return Err(ERR_DIROFFSET.into());
    }
    data.try_reserve(count).map_err(|_| ERR_NOMEM)?;
    let mut record = Vec::new();
    while let Some((node, next)) = child(fid.node, fid.next, editor)? {
        record.clear();
        add_stat(node, editor, owner, &mut record)?;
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

/// The file of a directory with the place `next` there, or the first after it, and the place after
/// that.  Windows have places by their numbers, so that no other moves when one goes.
fn child(dir: Node, next: u64, editor: &Editor) -> Result<Option<(Node, u64)>, Reason> {
    let at = next as usize;
    let found = match dir {
        Node::Root => (at < TREES.len()).then_some(Node::Tree(at)),
        Node::Tree(_) if at < SHARED.len() => Some(SHARED[at].0),
        Node::Tree(_) => {
            let least = next - SHARED.len() as u64;
            let id = editor.windows().map(|id| id.0).filter(|&id| id >= least).min();
            return Ok(id.map(|id| (Node::Window(WindowId(id)), id + 1 + SHARED.len() as u64)));
        }
        Node::New | Node::Window(_) => {
            if let Node::Window(id) = dir {
                editor.desk.window(id)?;
            }
            KINDS.get(at).map(|(kind, ..)| dir.file(*kind))
        }
        _ => None,
    };
    Ok(found.map(|node| (node, next + 1)))
}

/// Add the record of `node`, which is `owner`'s, to `data`.
fn add_stat(node: Node, editor: &Editor, owner: &str, data: &mut Vec<u8>) -> Result<(), Reason> {
    let number;
    let (name, mode) = match node {
        Node::Root => ("/", 0o555),
        Node::Tree(at) => (TREES[at], 0o555),
        Node::Window(id) => {
            editor.desk.window(id)?;
            number = format!("{}", id.0);
            (&number[..], 0o555)
        }
        Node::File(_, kind) | Node::NewFile(kind) => {
            let (_, name, mode) = KINDS[kind as usize];
            (name, mode)
        }
        _ => {
            let shared = SHARED.iter().find(|(known, ..)| *known == node).ok_or(ERR_NOENT)?;
            (shared.1, shared.2)
        }
    };
    let length = match node {
        Node::File(id, Kind::Body) => editor.text(TextId::Body(id))?.len(),
        Node::File(id, Kind::Tag) => editor.text(TextId::Tag(id))?.len(),
        Node::File(id, _) => editor.desk.window(id).map(|_| 0)?,
        _ => 0,
    };
    let stat = Stat {
        ty: 0,
        dev: 0,
        qid: node.qid(),
        mode: mode | if node.is_dir() { DMDIR } else { 0 },
        atime: 0,
        mtime: 0,
        length: length as u64,
        name,
        uid: owner,
        gid: owner,
        muid: owner,
    };
    let start = data.len();
    data.resize(start + stat.encoded_len()?, 0);
    stat.encode(&mut data[start..])?;
    Ok(())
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
