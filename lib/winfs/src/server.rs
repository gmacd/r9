//! The files of the windows, and the reply to each request.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use ninep::msg::{
    MAXWELEM, NOFID, NOTAG, OEXEC, OREAD, OTRUNC, OWRITE, Qids, R, T, VERSION, max_data,
    message_len,
};
use ninep::{DMDIR, QTDIR, Qid, Stat};
use wintext::{Note, Terminal};

use input::Pointer;

use crate::area::Rect;
use crate::consoles::{Consoles, WAITING_MAX};
use crate::copies::Copies;
use crate::desk::{Desk, ERR_AREA, SIDE_MIN, Surface, WINDOWS_MAX, Window};
use crate::hand::{Hand, LEFT, Question, Rest, part};
use crate::inputs::{Inputs, Reply, Source};
use crate::select::Selector;
use crate::{Memory, Pictures};

/// The largest message the server takes or sends.
pub const MSIZE: usize = 8192;

/// The smallest limit on messages a client may ask for.
const MSIZE_MIN: usize = 512;

/// The most fids at once.
const NFID: usize = 4096;

/// The most flips that wait: one for each window, a popup among them.  The kernel can have 256
/// requests unanswered at once, so they leave room for the reads and writes that wait and for
/// the one that says that their pictures are shown.
const NWAITING: usize = WINDOWS_MAX + 1;

/// All that can wait at once: for each window a flip and a read of `mouse` and of `kbd`, what the
/// consoles have, and a read each of `frame`, `notes`, `start`, `sweep`, `pick` and `drag`.
const ALL_WAITING: usize = 3 * NWAITING + WAITING_MAX + 6;
const _: () = assert!(ALL_WAITING < 256 - 8);

/// The most bytes of a label.
const LABEL_MAX: usize = 64;

/// The rows of text that a turn of the wheel moves by.
const TURN: i32 = 3;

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
const ERR_INUSE: &str = "file in use";
const ERR_BADARG: &str = "bad argument";
const ERR_RESIZED: &str = "window resized";
const ERR_NOTTHERE: &str = "window does not have the mouse there";
const ERR_MOVES: &str = "programs moved the mouse too often";
const ERR_NOWRITER: &str = "fb is not open for writing";
const ERR_BUSY: &str = "too many flips wait";
const ERR_DIROFFSET: &str = "bad offset in directory";
const ERR_COUNT: &str = "count too small for a directory entry";

/// The files of a window, in the order its directory lists them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Kind {
    Fb,
    Fbctl,
    Fbmem,
    Label,
    Wctl,
    Mouse,
    Kbd,
    Cons,
    Consctl,
    Text,
    Snarf,
}

impl Kind {
    /// What a read of the file waits for, if it does.
    fn source(self) -> Option<Source> {
        match self {
            Kind::Mouse => Some(Source::Mouse),
            Kind::Kbd => Some(Source::Keyboard),
            _ => None,
        }
    }
}

const KINDS: [(Kind, &str, u32); 11] = [
    (Kind::Fb, "fb", 0o666),
    (Kind::Fbctl, "fbctl", 0o666),
    (Kind::Fbmem, "fbmem", 0o444),
    (Kind::Label, "label", 0o666),
    (Kind::Wctl, "wctl", 0o666),
    (Kind::Mouse, "mouse", 0o666),
    (Kind::Kbd, "kbd", 0o444),
    (Kind::Cons, "cons", 0o666),
    (Kind::Consctl, "consctl", 0o222),
    (Kind::Text, "text", 0o444),
    (Kind::Snarf, "snarf", 0o666),
];

/// The files for the other processes of the window system, in the order their directory
/// lists them.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Link {
    /// A read waits for a frame, and `shown` is written when the screen has it.
    Frame,
    /// What was read of the machine's mouse is written here.
    Mouse,
    /// The same for the keyboard.
    Kbd,
    /// A read waits for a press that a script is for, and `none` is written when there is none.
    Start,
    /// A read waits for a note that a key sends, and gives it, a process of the group that it is
    /// for, and the window.
    Notes,
}

const LINKS: [(Link, &str, u32); 5] = [
    (Link::Frame, "frame", 0o600),
    (Link::Mouse, "mouse", 0o200),
    (Link::Kbd, "kbd", 0o200),
    (Link::Start, "start", 0o600),
    (Link::Notes, "notes", 0o400),
];

/// The files beside the directories of the windows, in the order that they are listed, which
/// is before those.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Shared {
    Ask(Question),
    /// The number and the label of each hidden window, on a line.
    Hidden,
    /// The number of each window, on a line, and the process whose note group it has.
    Groups,
}

const SHARED: [(Shared, &str); 5] = [
    (Shared::Ask(Question::Sweep), "sweep"),
    (Shared::Ask(Question::Pick), "pick"),
    (Shared::Ask(Question::Drag), "drag"),
    (Shared::Hidden, "hidden"),
    (Shared::Groups, "groups"),
];

/// A file or directory.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum Node {
    /// The directory of all windows.
    Root,
    Shared(Shared),
    /// The directory for the other processes of the window system.
    Links,
    Link(Link),
    /// The directory of a window.
    Window(u32),
    File(u32, Kind),
}

impl Node {
    fn qid(self) -> Qid {
        let (path, ty) = match self {
            Node::Root => (0, QTDIR),
            Node::Shared(Shared::Ask(question)) => (8 + question as u64, 0),
            Node::Shared(Shared::Hidden) => (11, 0),
            Node::Shared(Shared::Groups) => (12, 0),
            Node::Links => (1, QTDIR),
            Node::Link(link) => (2 + link as u64, 0),
            Node::Window(id) => (u64::from(id) << KIND_BITS, QTDIR),
            Node::File(id, kind) => (u64::from(id) << KIND_BITS | (kind as u64 + 1), 0),
        };
        Qid { path, version: 0, ty }
    }

    fn is_dir(self) -> bool {
        self.qid().is_dir()
    }

    fn window(self) -> Option<u32> {
        match self {
            Node::Window(id) | Node::File(id, _) => Some(id),
            _ => None,
        }
    }
}

/// How many low bits of a file's number say which of its window's files it is.
const KIND_BITS: u32 = 4;

/// The connection and the number of the file of each descriptor in `files`, which is what the `fd` of a
/// process in `/proc` says.  The connection is 0 for a file that isn't mounted.
fn mounted(files: &str) -> impl Iterator<Item = (u64, u64, u64)> {
    files.lines().skip(1).filter_map(|line| {
        let mut words = line.split_ascii_whitespace();
        let fd = words.next()?.parse().ok()?;
        let path = u64::from_str_radix(words.nth(3)?.strip_prefix('(')?, 16).ok()?;
        Some((fd, words.nth(4)?.parse().ok()?, path))
    })
}

/// The number of the connection by which a process has its descriptor `fd`, by its `files` as
/// [`has_open`] takes them.
pub fn connection(files: &str, fd: u64) -> Option<u64> {
    let found = mounted(files).find(|&(other, ..)| other == fd);
    found.map(|(_, connection, _)| connection).filter(|&connection| connection != 0)
}

/// Whether a process has a file of `window` open, of the server at the other end of `connection`.
/// `files` is what its `fd` in `/proc` says.  Whoever writes to a `consctl` can name any process, and
/// this tells one that uses the window.  A server can give its files any numbers, but the kernel
/// numbers the connections.
pub fn has_open(files: &str, window: u32, connection: u64) -> bool {
    let dir = u64::from(window) << KIND_BITS;
    mounted(files).any(|(_, by, path)| {
        by == connection && path != dir && path >> KIND_BITS == u64::from(window)
    })
}

#[derive(Clone, Copy)]
struct Fid {
    node: Node,
    /// The window that this came from the attach of, and that lives as long as such a
    /// fid does.
    owned: Option<u32>,
    /// The number of the attach that this came from.
    attach: u32,
    mode: Option<u8>,
    /// How often the size of the window of the file had changed when it was opened.
    sizes: u32,
    /// Where the last read of a directory ended, in bytes and in files.
    offset: u64,
    index: usize,
}

/// A flip whose reply waits.
struct Flip {
    tag: u16,
    window: u32,
    /// The bytes of the message.
    count: u32,
    /// Whether its picture is in the frame that is on its way to the screen.
    is_drawn: bool,
}

/// The server of one connection and the windows.
pub struct Server<M: Memory> {
    /// The user whose files they are, and who alone can attach.
    owner: String,
    pub(crate) desk: Desk<M>,
    fids: BTreeMap<u32, Fid>,
    msize: usize,
    has_version: bool,
    /// The number of attaches so far.  It wraps around.
    attaches: u32,
    /// The fid that has each window's `fb` open for writing.
    writers: BTreeMap<u32, u32>,
    /// The windows whose memory a program may have, or that have the picture of one that is
    /// done, as there was no memory for another.
    given: Vec<u32>,
    flips: Vec<Flip>,
    inputs: Inputs,
    hand: Hand,
    consoles: Consoles,
    selector: Selector,
    mouse_place: Option<(i32, i32)>,
    copies: Copies,
    /// The tag of the read of `frame`, when it waits.
    pace: Option<u16>,
    /// The directory for the other processes was attached, which it can be once.
    has_links: bool,
    is_over: bool,
}

impl<M: Memory> Server<M> {
    /// A server of `owner`'s without windows, for a screen of `width` by `height` pixels.
    pub fn new(memory: M, width: usize, height: usize, owner: &str) -> Server<M> {
        Server {
            owner: owner.into(),
            desk: Desk::new(memory, width, height),
            fids: BTreeMap::new(),
            msize: MSIZE,
            has_version: false,
            attaches: 0,
            writers: BTreeMap::new(),
            given: Vec::new(),
            flips: Vec::new(),
            inputs: Inputs::default(),
            hand: Hand::new(),
            consoles: Consoles::default(),
            selector: Selector::default(),
            mouse_place: None,
            copies: Copies::default(),
            pace: None,
            has_links: false,
            is_over: false,
        }
    }

    /// The most bytes of the next message, either way.
    pub fn msize(&self) -> usize {
        self.msize
    }

    /// Whether the process that flips the screen has gone, and with it all use of this.
    pub fn is_over(&self) -> bool {
        self.is_over
    }

    /// Have it be `time`, in milliseconds from any start, for the requests that follow.
    pub fn set_time(&mut self, time: u32) {
        self.hand.set_time(time);
        self.consoles.set_time(time);
        self.selector.set_time(time);
    }

    /// Take the request `message`, and add the replies there are now to `out`, one after
    /// the other.  Fails only when `message` is not the length it says.
    pub fn request(&mut self, message: &[u8], out: &mut Vec<u8>) -> Result<(), &'static str> {
        if message_len(message)? != message.len() {
            return Err(ninep::ERR_BADLEN);
        }
        let tag = u16::from_le_bytes([message[HEADER - 2], message[HEADER - 1]]);
        let mut data = Vec::new();
        let answer = match T::decode(message) {
            Ok((tag, request)) => self.answer(tag, &request, &mut data, out),
            Err(name) => Err(name),
        };
        match answer {
            Ok(Some(reply)) => put(tag, &reply, out),
            Ok(None) => {}
            Err(name) => put(tag, &R::Error { name }, out),
        }
        self.inputs.follow(self.desk.current());
        self.inputs.answer(put_read(out));
        self.hand.settle(&mut self.desk, put_read(out));
        self.consoles.answer(&mut self.desk, out);
        Ok(())
    }

    /// Whether [`compose`](Server::compose) has something to do.  While it does not, and
    /// no request comes, nothing changes.
    pub fn is_due(&self) -> bool {
        let has_waiting = || {
            self.flips.iter().any(|f| !f.is_drawn)
                || self.consoles.is_due()
                || self.selector.is_due(&self.desk, &self.inputs)
        };
        self.pace.is_some() && (self.desk.is_damaged() || has_waiting())
    }

    /// Draw the next frame on `surface`, the screen's hidden buffer, and add the reply
    /// that has it shown to `out`.  The buffer must not be drawn in again before the
    /// next time.
    pub fn compose(&mut self, surface: &mut impl Surface, out: &mut Vec<u8>) {
        if let Some(tag) = self.pace.take() {
            self.selector.go_on(&mut self.desk, &self.inputs);
            self.desk.compose(surface);
            self.flips.iter_mut().for_each(|flip| flip.is_drawn = true);
            put(tag, &R::Read { data: b"frame\n" }, out);
            self.consoles.go_on(out);
        }
    }

    /// The frame on its way is on the screen: answer the flips in it.
    fn shown(&mut self, out: &mut Vec<u8>) {
        self.flips.retain(|flip| {
            if flip.is_drawn {
                put(flip.tag, &R::Write { count: flip.count }, out);
            }
            !flip.is_drawn
        });
    }

    /// The reply to `request`, or none when it waits.  A read of nothing never does, and changes
    /// nothing.  What a read gives is put in `data`, and replies to others that waited go to `out`.
    fn answer<'a>(
        &mut self,
        tag: u16,
        request: &T<'_>,
        data: &'a mut Vec<u8>,
        out: &mut Vec<u8>,
    ) -> Result<Option<R<'a>>, &'static str> {
        if tag == NOTAG && !matches!(request, T::Version { .. }) {
            return Err(ERR_TAG);
        }
        let reply = match *request {
            T::Version { msize, version } => self.version(msize, version, out)?,
            T::Auth { .. } => return Err(ERR_NOAUTH),
            T::Attach { fid, afid, uname, aname } => self.attach(fid, afid, uname, aname)?,
            T::Flush { oldtag } => self.flush(oldtag, out),
            T::Walk { fid, newfid, ref names } => self.walk(fid, newfid, names.as_slice())?,
            T::Open { fid, mode } => self.open(fid, mode)?,
            T::Wstat { fid, stat } if stat == Stat::unchanged() => {
                self.fid(fid)?;
                R::Wstat
            }
            T::Create { .. } | T::Wstat { .. } => return Err(ERR_PERM),
            T::Read { fid, offset, count } => {
                let count = count.min(max_data(self.msize as u32)) as usize;
                match self.open_fid(fid, OWRITE)?.node {
                    _ if count == 0 => return Ok(Some(R::Read { data })),
                    Node::Link(Link::Frame) if self.pace.is_some() => return Err(ERR_INUSE),
                    Node::Link(Link::Frame) => {
                        self.pace = Some(tag);
                        return Ok(None);
                    }
                    Node::Link(Link::Notes) => {
                        self.consoles.read_note(tag, count)?;
                        return Ok(None);
                    }
                    _ => {}
                }
                if !self.read(tag, fid, offset, count, data)? {
                    return Ok(None);
                }
                R::Read { data }
            }
            T::Write { fid, offset, data } => return self.write(tag, fid, offset, data, out),
            T::Clunk { fid } => {
                self.close(fid, out)?;
                R::Clunk
            }
            T::Remove { fid } => {
                self.close(fid, out)?;
                return Err(ERR_PERM);
            }
            T::Stat { fid } => {
                let Fid { node, owned, .. } = self.fid(fid)?;
                let is_root = node.is_dir() && owned.is_some();
                self.stat(node, |stat| {
                    let name = if is_root { "/" } else { &stat.name };
                    stat.encode_to(name, &self.owner, data)
                })??;
                R::Stat { stat: Stat::decode(data)? }
            }
        };
        Ok(Some(reply))
    }

    fn fid(&self, fid: u32) -> Result<Fid, &'static str> {
        self.fids.get(&fid).copied().ok_or(ERR_NOFID)
    }

    fn closed_fid(&self, fid: u32) -> Result<Fid, &'static str> {
        let fid = self.fid(fid)?;
        if fid.mode.is_some() { Err(ERR_OPEN) } else { Ok(fid) }
    }

    /// The open `fid`, which must not be open in the mode `not`.
    fn open_fid(&self, fid: u32, not: u8) -> Result<Fid, &'static str> {
        let fid = self.fid(fid)?;
        match fid.mode {
            Some(mode) if mode & 3 != not => Ok(fid),
            _ => Err(ERR_ACCESS),
        }
    }

    /// It is an error if the window `id` has another size than when `fid`, a file of it, was
    /// opened.
    fn check_size(&self, id: u32, fid: u32) -> Result<(), &'static str> {
        let is_same = self.fid(fid)?.sizes == self.desk.window(id)?.sizes;
        if is_same { Ok(()) } else { Err(ERR_RESIZED) }
    }

    fn check_new_fid(&self, fid: u32) -> Result<(), &'static str> {
        if fid == NOFID || self.fids.contains_key(&fid) {
            return Err(ERR_FIDUSED);
        }
        if self.fids.len() >= NFID { Err(ERR_TOOMANY) } else { Ok(()) }
    }

    /// Start again with no fids and no requests, none of which is answered.
    fn version(
        &mut self,
        msize: u32,
        version: &str,
        out: &mut Vec<u8>,
    ) -> Result<R<'static>, &'static str> {
        self.flips.clear();
        self.inputs.forget_reads();
        self.hand.forget_reads();
        self.consoles.forget_requests();
        while let Some((&fid, _)) = self.fids.first_key_value() {
            self.close(fid, out)?;
        }
        (self.has_version, self.msize, self.pace) = (false, MSIZE, None);
        let msize = MSIZE.min(msize as usize);
        if version != VERSION {
            return Ok(R::Version { msize: msize as u32, version: "unknown" });
        }
        if msize < MSIZE_MIN {
            return Err(ERR_MSIZE);
        }
        (self.has_version, self.msize) = (true, msize);
        Ok(R::Version { msize: msize as u32, version: VERSION })
    }

    /// Attach the tree that `spec` asks for, which may be a new window.
    fn attach(
        &mut self,
        fid: u32,
        afid: u32,
        user: &str,
        spec: &str,
    ) -> Result<R<'static>, &'static str> {
        if !self.has_version {
            return Err(ERR_NOVERSION);
        }
        if afid != NOFID {
            return Err(ERR_NOAUTH);
        }
        if user != self.owner {
            return Err(ERR_PERM);
        }
        self.check_new_fid(fid)?;
        let (node, owned) = match spec.trim().split_once(' ').unwrap_or((spec.trim(), "")) {
            ("", _) => (Node::Root, None),
            ("private", "") if self.has_links => return Err(ERR_INUSE),
            ("private", "") => {
                self.has_links = true;
                (Node::Links, None)
            }
            ("new", options) => {
                let Options { area, label, is_popup, press } = parse_options(options)?;
                let id = if is_popup {
                    self.make_popup(area, label, press)?
                } else {
                    self.desk.make(area, label)?
                };
                self.inputs.add(id);
                self.consoles.add(id);
                (Node::Window(id), Some(id))
            }
            _ => return Err(ERR_SPEC),
        };
        self.attaches = self.attaches.wrapping_add(1);
        let attach = self.attaches;
        self.fids
            .insert(fid, Fid { node, owned, attach, mode: None, sizes: 0, offset: 0, index: 0 });
        Ok(R::Attach { qid: node.qid() })
    }

    /// Forget the request `tag`.  A read has taken nothing, so what it would have got is for
    /// the next.  A flip has been done already, so it is answered as if
    /// its picture were on the screen: the program must not do it again.  So is a write.
    fn flush(&mut self, tag: u16, out: &mut Vec<u8>) -> R<'static> {
        if self.pace == Some(tag) {
            self.pace = None;
        }
        self.inputs.flush(tag);
        self.hand.flush(tag);
        self.consoles.flush(tag, out);
        if let Some(at) = self.flips.iter().position(|flip| flip.tag == tag) {
            let flip = self.flips.remove(at);
            put(tag, &R::Write { count: flip.count }, out);
        }
        R::Flush
    }

    fn walk(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Result<R<'static>, &'static str> {
        let from = self.closed_fid(fid)?;
        if newfid != fid {
            self.check_new_fid(newfid)?;
        }
        let mut node = from.node;
        let mut qids = [Qid::default(); MAXWELEM];
        let mut walked = 0;
        for name in names {
            match self.step(&from, node, name) {
                Ok(next) => node = next,
                Err(err) if walked == 0 => return Err(err),
                Err(_) => break,
            }
            qids[walked] = node.qid();
            walked += 1;
        }
        if walked == names.len() {
            self.fids.insert(newfid, Fid { node, ..from });
        }
        Ok(R::Walk { qids: Qids::new(&qids[..walked])? })
    }

    /// The file `name` of the directory `node`, in the tree that `from` is in.
    fn step(&self, from: &Fid, node: Node, name: &str) -> Result<Node, &'static str> {
        match (node, name) {
            (Node::Window(_), "..") if from.owned.is_none() => Ok(Node::Root),
            (dir, "..") if dir.is_dir() => Ok(dir),
            (Node::Root, _) => {
                if let Some(&(shared, _)) = SHARED.iter().find(|(_, known)| *known == name) {
                    return Ok(Node::Shared(shared));
                }
                let id = name.parse().map_err(|_| ERR_NOENT)?;
                self.desk.window(id).map_err(|_| ERR_NOENT)?;
                Ok(Node::Window(id))
            }
            (Node::Links, _) => {
                let link = LINKS.iter().find(|(_, known, _)| *known == name).ok_or(ERR_NOENT)?;
                Ok(Node::Link(link.0))
            }
            (Node::Window(id), _) => {
                self.desk.window(id)?;
                let kind = KINDS.iter().find(|(_, known, _)| *known == name).ok_or(ERR_NOENT)?;
                Ok(Node::File(id, kind.0))
            }
            (dir, _) => Err(if dir.is_dir() { ERR_NOENT } else { ERR_NOTDIR }),
        }
    }

    fn open(&mut self, fid: u32, mode: u8) -> Result<R<'static>, &'static str> {
        let Fid { node, attach, .. } = self.closed_fid(fid)?;
        let mut sizes = 0;
        if let Some(id) = node.window() {
            sizes = self.desk.window(id)?.sizes;
        }
        let access = mode & 3;
        if mode & !(3 | OTRUNC) != 0 || access == OEXEC {
            return Err(ERR_OPENMODE);
        }
        let is_right = match node {
            Node::File(_, Kind::Fbmem | Kind::Kbd | Kind::Text) => mode == OREAD,
            Node::Shared(_) | Node::Link(Link::Notes) => mode == OREAD,
            Node::Link(Link::Mouse | Link::Kbd) | Node::File(_, Kind::Consctl) => access == OWRITE,
            _ => mode == OREAD || !node.is_dir(),
        };
        if !is_right {
            return Err(ERR_PERM);
        }
        if let Node::File(id, Kind::Fb) = node
            && access != OREAD
        {
            if let Some(&writer) = self.writers.get(&id)
                && (self.check_size(id, writer).is_ok() || self.fid(writer)?.attach != attach)
            {
                return Err(ERR_INUSE);
            }
            if self.given.contains(&id) || self.desk.window(id)?.pictures.path().is_empty() {
                self.desk.renew(id, self.writers.contains_key(&id))?;
                self.given.retain(|&given| given != id);
            }
            self.writers.insert(id, fid);
        }
        if let Node::File(id, kind @ (Kind::Text | Kind::Snarf)) = node {
            self.copies.check_room()?;
            let text = match kind {
                Kind::Text => self.desk.window(id)?.terminal().copy().into(),
                _ => self.copies.snarf(),
            };
            self.copies.open(fid, text, mode & OTRUNC != 0);
        }
        if let Node::File(id, kind) = node
            && let Some(source) = kind.source()
            && access != OWRITE
        {
            self.inputs.open(id, source)?;
            if source == Source::Mouse {
                self.hand.open_mouse(id, self.desk.window(id)?.area, &mut self.inputs);
            }
        }
        match node {
            Node::Shared(Shared::Ask(question)) => self.hand.open(question)?,
            Node::Link(Link::Start) => self.hand.open_start()?,
            Node::Link(Link::Notes) => self.consoles.open_notes()?,
            Node::Link(Link::Mouse) => self.hand.start_mouse(),
            _ => {}
        }
        let opened = self.fids.get_mut(&fid).ok_or(ERR_NOFID)?;
        (opened.mode, opened.sizes) = (Some(mode), sizes);
        Ok(R::Open { qid: node.qid(), iounit: max_data(self.msize as u32) })
    }

    /// Have the window `id` get other memory when a program is to draw there.
    fn give(&mut self, id: u32) {
        if !self.given.contains(&id) {
            self.given.push(id);
        }
    }

    /// Let go of `fid`, and of its window when it was the last that owned it.
    fn close(&mut self, fid: u32, out: &mut Vec<u8>) -> Result<(), &'static str> {
        let closed = self.fids.remove(&fid).ok_or(ERR_NOFID)?;
        if let Some(id) = closed.node.window()
            && self.writers.get(&id) == Some(&fid)
        {
            self.writers.remove(&id);
            let _ = self.desk.set_double(id, false).and_then(|()| self.desk.show_text(id));
            match self.desk.renew(id, false) {
                Ok(()) => self.given.retain(|&given| given != id),
                Err(_) => self.give(id),
            }
        }
        match closed.node {
            _ if closed.mode.is_none() => {}
            Node::File(_, Kind::Text | Kind::Snarf) => self.copies.close(fid),
            Node::File(id, kind) => {
                if let Some(source) = kind.source()
                    && closed.mode.is_some_and(|mode| mode & 3 != OWRITE)
                {
                    self.inputs.close(id, source, put_read(out));
                }
                if matches!(kind, Kind::Cons | Kind::Consctl) {
                    self.consoles.close(id, fid, &mut self.desk, out);
                }
            }
            Node::Shared(Shared::Ask(question)) => self.hand.close(question, put_read(out)),
            Node::Link(Link::Start) => self.hand.close_start(put_read(out)),
            Node::Link(Link::Notes) => self.consoles.close_notes(out),
            Node::Link(Link::Mouse) => {
                self.hand.end_mouse(put_read(out));
                self.point(Pointer { buttons: 0, ..self.inputs.pointer() }, out);
                self.desk.set_cursor(None);
            }
            Node::Link(Link::Kbd) => self.inputs.release_keys(),
            _ => {}
        }
        if let Some(id) = closed.owned
            && !self.fids.values().any(|other| other.owned == Some(id))
        {
            self.remove(id, out);
        }
        let has_frames = |node| matches!(node, Node::Links | Node::Link(Link::Frame));
        if has_frames(closed.node) && !self.fids.values().any(|other| has_frames(other.node)) {
            self.is_over = true;
        }
        Ok(())
    }

    /// Remove the window `id`, if it is still there, and answer its flip, if one waits.
    fn remove(&mut self, id: u32, out: &mut Vec<u8>) {
        if let Some(at) = self.flips.iter().position(|flip| flip.window == id) {
            let flip = self.flips.remove(at);
            put(flip.tag, &R::Write { count: flip.count }, out);
        }
        self.inputs.remove(id, put_read(out));
        self.hand.forget(id);
        self.consoles.remove(id, out);
        let _ = self.desk.remove(id);
        self.writers.remove(&id);
        self.given.retain(|&given| given != id);
    }

    /// Put up to `count` bytes of `fid` from `offset` on in `data`, and return true, or have
    /// the read, whose tag is `tag`, wait.
    fn read(
        &mut self,
        tag: u16,
        fid: u32,
        offset: u64,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<bool, &'static str> {
        let Fid { node, .. } = self.open_fid(fid, OWRITE)?;
        let (id, kind) = match node {
            Node::File(id, kind) => (id, kind),
            Node::Shared(Shared::Ask(question)) => {
                return self.hand.read(question, tag, offset, count, data);
            }
            Node::Shared(Shared::Hidden) => {
                data.extend_from_slice(part(&self.desk.hidden_list(), offset, count));
                return Ok(true);
            }
            Node::Shared(Shared::Groups) => {
                data.extend_from_slice(part(&self.consoles.group_list(), offset, count));
                return Ok(true);
            }
            Node::Link(Link::Start) => return self.hand.read_start(tag).map(|()| false),
            _ => return self.read_dir(fid, offset, count, data).map(|()| true),
        };
        if let Some(source) = kind.source() {
            if self.inputs.read(id, source, count, data)? {
                return Ok(true);
            }
            self.inputs.wait(tag, id, source, count);
            return Ok(false);
        }
        if kind == Kind::Cons && count > 0 {
            self.consoles.read(id, tag, fid, count)?;
            return Ok(false);
        }
        let window = self.desk.window(id)?;
        if kind == Kind::Fb {
            self.check_size(id, fid)?;
            let offset = usize::try_from(offset).unwrap_or(usize::MAX).min(window.picture_len());
            data.resize(count.min(window.picture_len() - offset), 0);
            window.pictures.read(window.start() + offset, data);
            return Ok(true);
        }
        if let Kind::Text | Kind::Snarf = kind {
            data.extend_from_slice(self.copies.read(fid, offset, count));
            return Ok(true);
        }
        let text = self.text(id, kind)?;
        if kind == Kind::Fbmem && !text.is_empty() {
            self.give(id);
        }
        data.extend_from_slice(part(&text, offset, count));
        Ok(true)
    }

    /// What the file `kind` of the window `id` says, for those that hold a text.
    fn text(&self, id: u32, kind: Kind) -> Result<String, &'static str> {
        let window = self.desk.window(id)?;
        let (width, height) = (window.area.width(), window.area.height());
        Ok(match kind {
            Kind::Fb | Kind::Mouse | Kind::Kbd | Kind::Cons | Kind::Consctl => String::new(),
            Kind::Text | Kind::Snarf => String::new(),
            Kind::Fbctl => {
                format!("{width} {height} {} x8r8g8b8 {}\n", window.pitch(), window.start())
            }
            Kind::Fbmem => match window.pictures.path() {
                "" => String::new(),
                path => format!("{path}\n"),
            },
            Kind::Label => format!("{}\n", window.label),
            Kind::Wctl => {
                let state = if window.is_hidden { "hidden" } else { "visible" };
                let current = if self.desk.current() == Some(id) { " current" } else { "" };
                let Rect { left, top, .. } = window.area;
                format!("{left} {top} {width} {height} {state}{current}\n")
            }
        })
    }

    /// Give `with` the record of `node`.
    fn stat<X>(&self, node: Node, with: impl FnOnce(&Record) -> X) -> Result<X, &'static str> {
        let (name, mode, length) = match node {
            Node::Root | Node::Links => ("/".into(), 0o555, 0),
            Node::Link(link) => {
                let (_, name, mode) = LINKS[link as usize];
                (name.into(), mode, 0)
            }
            Node::Shared(Shared::Hidden) => {
                ("hidden".into(), 0o444, self.desk.hidden_list().len() as u64)
            }
            Node::Shared(Shared::Groups) => {
                ("groups".into(), 0o444, self.consoles.group_list().len() as u64)
            }
            Node::Shared(shared) => {
                let (_, name) =
                    SHARED.iter().find(|(known, _)| *known == shared).ok_or(ERR_NOENT)?;
                ((*name).into(), 0o444, 0)
            }
            Node::Window(id) => {
                self.desk.window(id)?;
                (format!("{id}"), 0o555, 0)
            }
            Node::File(id, kind) => {
                let (_, name, mode) = KINDS[kind as usize];
                let length = match kind {
                    Kind::Fb => self.desk.window(id)?.picture_len(),
                    Kind::Text => self.desk.window(id)?.terminal().copy_len(),
                    Kind::Snarf => self.copies.snarf().len(),
                    _ => self.text(id, kind)?.len(),
                };
                (name.into(), mode, length as u64)
            }
        };
        Ok(with(&Record { qid: node.qid(), name, mode, length }))
    }

    /// Put whole records of the directory `fid` in `data`.
    fn read_dir(
        &mut self,
        fid: u32,
        offset: u64,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<(), &'static str> {
        let mut dir = self.fid(fid)?;
        if offset == 0 {
            (dir.offset, dir.index) = (0, 0);
        }
        if offset != dir.offset {
            return Err(ERR_DIROFFSET);
        }
        let mut record = Vec::new();
        while let Some(node) = self.child(dir.node, dir.index)? {
            record.clear();
            self.stat(node, |stat| stat.encode_to(&stat.name, &self.owner, &mut record))??;
            if data.len() + record.len() > count {
                if data.is_empty() {
                    return Err(ERR_COUNT);
                }
                break;
            }
            data.extend_from_slice(&record);
            dir.index += 1;
        }
        dir.offset += data.len() as u64;
        self.fids.insert(fid, dir);
        Ok(())
    }

    /// The file number `index` of the directory `dir`.
    fn child(&self, dir: Node, index: usize) -> Result<Option<Node>, &'static str> {
        Ok(match dir {
            Node::Root if index < SHARED.len() => Some(Node::Shared(SHARED[index].0)),
            Node::Root => {
                let mut ids: Vec<_> = self.desk.windows().iter().map(|window| window.id).collect();
                ids.sort_unstable();
                ids.get(index - SHARED.len()).map(|&id| Node::Window(id))
            }
            Node::Links => LINKS.get(index).map(|&(link, ..)| Node::Link(link)),
            Node::Window(id) => {
                self.desk.window(id)?;
                KINDS.get(index).map(|&(kind, ..)| Node::File(id, kind))
            }
            _ => None,
        })
    }

    fn write(
        &mut self,
        tag: u16,
        fid: u32,
        offset: u64,
        data: &[u8],
        out: &mut Vec<u8>,
    ) -> Result<Option<R<'static>>, &'static str> {
        let Fid { node, .. } = self.open_fid(fid, OREAD)?;
        let count = data.len() as u32;
        let done = Ok(Some(R::Write { count }));
        let (id, kind) = match node {
            Node::File(id, kind) => (id, kind),
            Node::Link(Link::Frame) if data.trim_ascii_end() == b"shown" => {
                self.shown(out);
                return done;
            }
            Node::Link(Link::Mouse) => {
                self.point(Pointer::parse(data)?, out);
                return done;
            }
            Node::Link(Link::Kbd) => {
                let type_key = |id, key| self.consoles.type_key(id, key, &mut self.desk);
                self.inputs.press(data, type_key)?;
                return done;
            }
            Node::Link(Link::Start) => {
                self.hand.write_start(data)?;
                return done;
            }
            _ => return Err(ERR_BADARG),
        };
        if kind == Kind::Fb {
            self.check_size(id, fid)?;
            let offset = usize::try_from(offset).map_err(|_| ERR_BADARG)?;
            let count = self.desk.write(id, offset, data)?;
            if count == 0 && !data.is_empty() {
                return Err(ERR_BADARG);
            }
            return Ok(Some(R::Write { count: count as u32 }));
        }
        if kind == Kind::Cons {
            let is_done = self.consoles.write(id, tag, data, &mut self.desk)?;
            return Ok(is_done.then_some(R::Write { count }));
        }
        if kind == Kind::Snarf {
            self.desk.window(id)?;
            self.copies.write(fid, offset, data)?;
            return done;
        }
        let text = core::str::from_utf8(data).map_err(|_| ERR_BADARG)?;
        let text = text.strip_suffix('\n').unwrap_or(text);
        match kind {
            Kind::Fbctl => {
                if self.draw_control(id, fid, text)? {
                    self.flips.push(Flip { tag, window: id, count, is_drawn: false });
                    return Ok(None);
                }
            }
            Kind::Label => self.desk.set_label(id, check_label(text)?)?,
            Kind::Wctl => self.window_control(id, text, out)?,
            Kind::Mouse => self.move_mouse(id, text)?,
            Kind::Consctl => self.consoles.control(id, fid, text, &mut self.desk)?,
            _ => return Err(ERR_PERM),
        }
        done
    }

    /// Have the mouse go where `message`, `m x y`, says in the window `id`.  It has to be the current
    /// one, and seen there.
    fn move_mouse(&mut self, id: u32, message: &str) -> Result<(), &'static str> {
        let mut words = message.strip_prefix('m').ok_or(ERR_BADARG)?.split_ascii_whitespace();
        let mut next = || words.next().and_then(|word| word.parse::<i32>().ok());
        let (Some(x), Some(y), None) = (next(), next(), words.next()) else {
            return Err(ERR_BADARG);
        };
        let area = self.desk.window(id)?.area;
        if !Rect::new(0, 0, area.width(), area.height()).has(x, y) {
            return Err(ERR_BADARG);
        }
        let (x, y) = (area.left + x, area.top + y);
        let is_there = self.desk.screen().has(x, y)
            && self.desk.window_at(x, y).is_some_and(|hit| hit.id == id);
        if self.desk.current() != Some(id) || !is_there || !self.hand.is_free() {
            return Err(ERR_NOTTHERE);
        }
        if !self.inputs.may_move(id) {
            return Err(ERR_MOVES);
        }
        self.mouse_place = Some((x, y));
        Ok(())
    }

    /// Where a program has asked for the mouse to be, once.  The machine's mouse is to be put there,
    /// and tells the server as if the user had moved it.
    pub fn take_mouse_place(&mut self) -> Option<(i32, i32)> {
        self.mouse_place.take()
    }

    /// Do what `message` to `fbctl`, open as `fid`, asks, and return whether it was a flip.
    fn draw_control(&mut self, id: u32, fid: u32, message: &str) -> Result<bool, &'static str> {
        let area = self.desk.window(id)?.area;
        let writer = *self.writers.get(&id).ok_or(ERR_NOWRITER)?;
        self.check_size(id, writer)?;
        self.check_size(id, fid)?;
        if message == "double" {
            self.desk.set_double(id, true)?;
            return Ok(false);
        }
        let part = match message.strip_prefix("flip") {
            Some("") => None,
            Some(numbers) => {
                let part = parse_area(numbers.strip_prefix(' ').ok_or(ERR_BADARG)?)?;
                let whole = Rect::new(0, 0, area.width(), area.height());
                if part.is_empty() || !whole.holds(&part) {
                    return Err(ERR_BADARG);
                }
                Some(part)
            }
            None => return Err(ERR_BADARG),
        };
        let is_waiting = self.flips.iter().any(|flip| flip.window == id);
        if is_waiting || self.flips.len() >= NWAITING {
            return Err(ERR_BUSY);
        }
        self.desk.flip(id, part)?;
        Ok(true)
    }

    /// Make a popup of the size of `area` for the press `press`, which has the mouse from now on.
    fn make_popup(
        &mut self,
        area: Option<Rect>,
        label: &str,
        press: Option<u32>,
    ) -> Result<u32, &'static str> {
        let screen = self.desk.screen();
        let place = self.hand.press_place(press)?.or(self.desk.cursor());
        let place = place.unwrap_or((screen.right / 2, screen.bottom / 2));
        let size = area.map(|area| (area.width(), area.height()));
        let id = self.desk.make_popup(size, place, label)?;
        self.hand.start_popup(id, &mut self.inputs);
        Ok(id)
    }

    /// The machine's mouse is as `now` says.  A press of the left button makes the window
    /// under it the current one and the highest.  If it was another before, no window is
    /// told of the press.  The wheel moves the text of the window that has the mouse, unless a
    /// program there reads it.  While the mouse is a popup's, or is used for a script, a
    /// question, a title or a border, no text moves.
    fn point(&mut self, now: Pointer, out: &mut Vec<u8>) {
        let screen = self.desk.screen();
        let (x, y) = (now.x.clamp(0, screen.right - 1), now.y.clamp(0, screen.bottom - 1));
        let now = Pointer { x, y, ..now };
        self.desk.set_cursor(Some((x, y)));
        let rest = self.hand.point(now, &mut self.desk, &mut self.inputs, put_read(out));
        if !matches!(rest, Rest::Windows) {
            self.selector.forget();
        }
        match rest {
            Rest::Windows => {}
            Rest::Nothing => return,
            Rest::Remove(id) => {
                let _ = self.window_control(id, "delete", out);
                return;
            }
            Rest::Raise(id) => return self.raise(id),
            Rest::Place(id, area) => {
                let _ = self.place(id, area, None);
                return;
            }
            Rest::Toggle(id) => return self.toggle(id),
        }
        let hit = self.desk.window_at(x, y);
        let is_its =
            |window: &&Window<_>| self.desk.current() == Some(window.id) && window.area.has(x, y);
        let holder = hit.filter(is_its).map(|window| window.id);
        let is_press = self.inputs.pointer().held() == 0 && now.held() != 0;
        let raised = hit.filter(|_| is_press && now.held() & LEFT != 0).map(|window| window.id);
        let area = |id| self.desk.window(id).ok().map(|window| window.area);
        self.inputs.point(now, holder, area);
        if let Some(id) = self.inputs.unread_mouse() {
            let _ = self.desk.scroll(id, (now.turn() * TURN) as isize);
        }
        self.selector.point(now, is_press, &mut self.desk, &self.inputs);
        if let Some(id) = raised {
            self.raise(id);
        }
    }

    /// Make the window `id` the highest and the current one.
    fn raise(&mut self, id: u32) {
        let _ = self.desk.restack(id, true).and_then(|()| self.desk.set_current(id));
    }

    /// Give the window `id` the place `area`, as [`Desk::place`] does.  Who reads its mouse is told
    /// of another size, and who draws there has to open the files for that again.
    fn place(&mut self, id: u32, area: Rect, old_area: Option<Rect>) -> Result<(), &'static str> {
        if self.desk.place(id, area, old_area)? {
            if self.writers.contains_key(&id) {
                self.given.retain(|&given| given != id);
            }
            self.inputs.resize(id);
            self.hand.forget_edges(id);
        }
        Ok(())
    }

    /// Have the window `id` fill the screen, or go back to where it was before it did.  Without the
    /// memory for that it stays as it is.
    fn toggle(&mut self, id: u32) {
        let Ok(window) = self.desk.window(id) else { return };
        let _ = match window.old_area {
            Some(old_area) => self.place(id, old_area, None),
            None => self.place(id, self.desk.whole(), Some(window.area)),
        };
    }

    /// Do what `message` to `wctl` asks.
    fn window_control(
        &mut self,
        id: u32,
        message: &str,
        out: &mut Vec<u8>,
    ) -> Result<(), &'static str> {
        if self.desk.window(id)?.is_popup && message.trim() != "delete" {
            return Err(ERR_PERM);
        }
        let mut words = message.split_ascii_whitespace();
        let command = words.next().unwrap_or("");
        let numbers: Result<Vec<i32>, _> = words.map(str::parse).collect();
        match (command, &numbers.map_err(|_| ERR_BADARG)?[..]) {
            ("move", &[x, y]) => self.desk.move_to(id, x, y),
            ("resize", &[x, y, width, height]) => {
                let area = Rect::checked(x, y, width, height).ok_or(ERR_BADARG)?;
                if width.min(height) < SIDE_MIN {
                    return Err(ERR_AREA);
                }
                let was = self.desk.window(id)?.area;
                if (was.width(), was.height()) == (width, height) {
                    return self.desk.move_to(id, x, y);
                }
                self.place(id, area, None)
            }
            ("top", []) => self.desk.restack(id, true),
            ("bottom", []) => self.desk.restack(id, false),
            ("current", []) => self.desk.set_current(id),
            ("hide", []) => {
                self.inputs.take_mouse(id);
                self.hand.forget(id);
                self.desk.set_hidden(id, true)
            }
            ("unhide", []) => self.desk.set_hidden(id, false),
            ("snarf", []) => {
                self.copies.set_snarf(self.desk.window(id)?.terminal().selected());
                Ok(())
            }
            ("cut", []) => {
                self.copies.set_snarf(self.desk.change_terminal(id, Terminal::cut)?);
                Ok(())
            }
            ("paste", []) => {
                let text = self.copies.snarf();
                self.desk.change_terminal(id, |terminal| terminal.paste(text))?
            }
            ("send", []) => {
                let text = self.copies.snarf();
                self.desk.change_terminal(id, |terminal| terminal.send(text))?
            }
            ("scroll", []) => self.desk.change_terminal(id, Terminal::toggle_following),
            ("delete", []) => {
                self.desk.window(id)?;
                self.consoles.send(id, Note::Hangup);
                self.remove(id, out);
                Ok(())
            }
            _ => Err(ERR_BADARG),
        }
    }
}

/// What a stat says, with its own name.
struct Record {
    qid: Qid,
    name: String,
    mode: u32,
    length: u64,
}

impl Record {
    /// Add the record as it is on the wire, of a file of `owner`'s called `name`, to `data`.
    fn encode_to(&self, name: &str, owner: &str, data: &mut Vec<u8>) -> Result<(), &'static str> {
        let stat = Stat {
            ty: 0,
            dev: 0,
            qid: self.qid,
            mode: self.mode | if self.qid.is_dir() { DMDIR } else { 0 },
            atime: 0,
            mtime: 0,
            length: self.length,
            name,
            uid: owner,
            gid: owner,
            muid: owner,
        };
        let start = data.len();
        data.resize(start + stat.encoded_len()?, 0);
        stat.encode(&mut data[start..]).map(drop)
    }
}

/// Add the message `reply` to `out`.
pub(crate) fn put(tag: u16, reply: &R<'_>, out: &mut Vec<u8>) {
    let start = out.len();
    out.extend_from_slice(&[0; MSIZE]);
    let len = reply
        .encode(tag, &mut out[start..])
        .or_else(|name| R::Error { name }.encode(tag, &mut out[start..]));
    out.truncate(start + len.unwrap_or(0));
}

/// What adds the reply to a read that waited to `out`.
fn put_read(out: &mut Vec<u8>) -> impl FnMut(Reply) {
    |(tag, result)| match result {
        Ok(data) => put(tag, &R::Read { data }, out),
        Err(name) => put(tag, &R::Error { name }, out),
    }
}

/// What is asked of a new window.  A popup has only its size from `area`, and may be for the
/// press with the number `press`.
struct Options<'a> {
    area: Option<Rect>,
    label: &'a str,
    is_popup: bool,
    press: Option<u32>,
}

fn parse_options(mut options: &str) -> Result<Options<'_>, &'static str> {
    let (mut area, mut label, mut is_popup, mut press) = (None, "window", false, None);
    loop {
        options = options.trim();
        match options.split_once(' ') {
            Some(("-r", rest)) => {
                let end = rest.match_indices(' ').nth(3).map_or(rest.len(), |(at, _)| at);
                area = Some(parse_area(&rest[..end])?);
                options = &rest[end..];
            }
            Some(("-l", rest)) => {
                label = check_label(rest.trim())?;
                options = "";
            }
            Some(("-p", rest)) => {
                let (number, after) = rest.split_once(' ').unwrap_or((rest, ""));
                press = Some(number.parse().map_err(|_| ERR_BADARG)?);
                options = after;
            }
            Some(("-m", rest)) => (is_popup, options) = (true, rest),
            None if options == "-m" => (is_popup, options) = (true, ""),
            None if options == "-l" => return Ok(Options { area, label: "", is_popup, press }),
            _ if options.is_empty() => return Ok(Options { area, label, is_popup, press }),
            _ => return Err(ERR_SPEC),
        }
    }
}

/// The rectangle `x y width height`, whose sides are not negative.
fn parse_area(text: &str) -> Result<Rect, &'static str> {
    let mut words = text.split(' ').map(|word| word.parse::<i32>().map_err(|_| ERR_BADARG));
    let mut next = || words.next().unwrap_or(Err(ERR_BADARG));
    let (x, y, width, height) = (next()?, next()?, next()?, next()?);
    let is_end = words.next().is_none();
    Rect::checked(x, y, width, height).filter(|_| is_end).ok_or(ERR_BADARG)
}

/// `label`, if it can be one.
fn check_label(label: &str) -> Result<&str, &'static str> {
    let is_right = label.len() <= LABEL_MAX && !label.chars().any(char::is_control);
    if is_right { Ok(label) } else { Err(ERR_BADARG) }
}
