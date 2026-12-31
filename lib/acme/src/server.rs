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

use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use command::{ERR_NOMEM, Error as Reason};
use fileserver::{ERR_PERM, Live, LiveServer, Outcome, add_stat};
use ninep::msg::OWRITE;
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

/// The most windows that programs can make, as many as a dump can have.
pub(crate) const WINDOWS_MAX: usize = 1000;

/// The most bytes that are kept for all files that were read from their start.
const SAID_MAX: usize = 32 << 20;

const ERR_SPEC: &str = "bad attach specifier";
const ERR_NOENT: &str = "file does not exist";
const ERR_NOTDIR: &str = "not a directory";
pub(crate) const ERR_WINDOWS: &str = "too many windows";
const ERR_LONG: &str = "too many messages in one write";
const ERR_SAID: &str = "too much is being read";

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

/// What the editor keeps for a fid.
struct State {
    /// The directory of the command, or nothing.
    dir: Rc<str>,
    /// What the file said when it was read from its start.
    said: Option<Vec<u8>>,
    /// The start of a character of which more is to come.
    tail: Tail,
    /// Whether something was written, for which the window with it was brought in sight.
    is_heard: bool,
}

impl State {
    fn new(dir: Rc<str>) -> State {
        State { dir, said: None, tail: Tail::default(), is_heard: false }
    }
}

/// What programs have, but for their fids.
struct Held {
    /// The user whose files these are.
    owner: Rc<str>,
    controls: Vec<Control>,
    /// The bytes that are kept for all files that were read from their start.
    said: usize,
    /// Whether the request has the editor end.
    is_end: bool,
}

/// The server of one connection.
pub struct Server {
    fids: LiveServer<Node, State>,
    held: Held,
}

impl Server {
    /// A server of `owner`'s, who alone can attach.
    pub fn new(owner: &str) -> Server {
        let held = Held { owner: owner.into(), controls: Vec::new(), said: 0, is_end: false };
        Server { fids: LiveServer::new(MSIZE), held }
    }
}

#[cfg(test)]
impl Server {
    /// The tags of the reads that wait.
    pub(crate) fn waiting(&self) -> impl Iterator<Item = u16> {
        self.fids.waiting()
    }

    /// The bytes that are kept of what files said.
    pub(crate) fn held(&self) -> usize {
        self.held.said
    }
}

impl Server {
    /// Let go of all that programs have, as nothing comes from them any more: buttons 2 and 3 do
    /// again what they do in each window.
    pub fn end(&mut self, session: &mut Session, files: &mut impl Files) {
        self.fids.end(&mut Served { held: &mut self.held, session, files });
        self.held.controls.drain(..).for_each(|mut control| control.end(&mut session.editor));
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
        self.held.is_end = false;
        let served = &mut Served { held: &mut self.held, session, files };
        self.fids.request(message, served, out)?;
        self.answer(session, files, out);
        Ok(self.held.is_end)
    }

    /// Add the replies to reads that waited for what has happened to `out`.
    pub fn answer(&mut self, session: &mut Session, files: &mut impl Files, out: &mut Vec<u8>) {
        let editor = &mut session.editor;
        self.held.controls.retain_mut(|control| {
            let is_there = editor.desk.window(control.window).is_ok();
            if !is_there {
                control.end(editor);
            }
            is_there
        });
        let served = &mut Served { held: &mut self.held, session, files };
        self.fids.answer(served, out);
    }
}

/// The files of the editor, for one request.
struct Served<'a, F> {
    held: &'a mut Held,
    session: &'a mut Session,
    files: &'a mut F,
}

impl<F: Files> Live for Served<'_, F> {
    type Node = Node;
    type State = State;
    type Error = Reason;

    fn attach(&mut self, user: &str, dir: &str) -> Result<(Node, State), Reason> {
        if *user != *self.held.owner {
            return Err(ERR_PERM.into());
        }
        let is_path = dir.starts_with(['/', '#']) && names::resolve("/", dir.as_bytes()).is_ok();
        if !dir.is_empty() && !is_path {
            return Err(ERR_SPEC.into());
        }
        Ok((Node::Root, State::new(dir.into())))
    }

    fn walked(&self, from: &State) -> State {
        State::new(Rc::clone(&from.dir))
    }

    fn qid(&self, node: Node) -> Qid {
        node.qid()
    }

    fn step(&self, node: Node, name: &str) -> Result<Node, Reason> {
        Ok(step(node, name, &self.session.editor)?)
    }

    fn child(&self, dir: Node, next: u64) -> Result<Option<(Node, u64)>, Reason> {
        child(dir, next, &self.session.editor)
    }

    fn stat(&self, node: Node, data: &mut Vec<u8>) -> Result<(), Reason> {
        stat(node, &self.session.editor, &self.held.owner, data)
    }

    fn access(&self, node: Node) -> (bool, bool) {
        node.access()
    }

    fn open(&mut self, mut node: Node, _state: &mut State, mode: u8) -> Result<Node, Reason> {
        let editor = &mut self.session.editor;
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
                Kind::Event if mode & 3 != OWRITE => editor.watch(id),
                Kind::Ctl => control(&mut self.held.controls, id).map(|control| {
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
            self.session.tell_changes(Origin::File);
        }
        Ok(node)
    }

    fn read(
        &mut self,
        node: Node,
        state: &mut State,
        offset: u64,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<Outcome, Reason> {
        let editor = &mut self.session.editor;
        match node {
            Node::File(id, Kind::Event) if count > 0 => {
                if editor.desk.window(id).is_ok() && !editor.has_events(id) {
                    return Ok(Outcome::Waits);
                }
                read_events(editor, id, count, data)?;
            }
            Node::File(id, kind @ (Kind::Data | Kind::Xdata)) => {
                let control = control(&mut self.held.controls, id)?;
                editor.desk.window(id)?;
                control.read_data(editor, count, kind == Kind::Xdata, data)?;
            }
            Node::File(id, Kind::Body) => {
                read_text(editor, TextId::Body(id), offset, count, data)?;
            }
            Node::File(id, Kind::Tag) => read_text(editor, TextId::Tag(id), offset, count, data)?,
            Node::Index | Node::File(_, Kind::Ctl | Kind::Addr) => {
                if offset == 0 || state.said.is_none() {
                    self.held.forget_said(state);
                    let said = self.said(node)?;
                    if self.held.said + said.capacity() > SAID_MAX {
                        return Err(ERR_SAID.into());
                    }
                    self.held.said += said.capacity();
                    state.said = Some(said);
                }
                let said = state.said.as_deref().unwrap_or_default();
                let start = usize::try_from(offset).unwrap_or(usize::MAX).min(said.len());
                let end = start.saturating_add(count).min(said.len());
                data.extend_from_slice(&said[start..end]);
            }
            _ => {}
        }
        Ok(Outcome::Done)
    }

    fn write(&mut self, node: Node, state: &mut State, bytes: &[u8]) -> Result<Outcome, Reason> {
        let result = match node {
            Node::File(id, kind @ (Kind::Addr | Kind::Ctl | Kind::Event)) => {
                self.write_lines(id, kind, bytes)
            }
            Node::Label => Ok(()),
            _ => {
                let before = state.tail;
                let whole = state.tail.join(bytes).map_err(|_| Reason::from(ERR_NOMEM));
                let is_cut = !state.tail.is_empty();
                let result = whole.and_then(|whole| match node {
                    _ if !whole.is_empty() => self.write_text(node, state, &whole),
                    Node::File(_, Kind::Data | Kind::Xdata) if !is_cut => {
                        self.write_text(node, state, b"")
                    }
                    _ => Ok(()),
                });
                if result.is_err() {
                    state.tail = before;
                }
                result
            }
        };
        self.session.tell_changes(origin(node));
        result.map(|()| Outcome::Done)
    }

    /// Write what the fid held back, and let go of what it had.
    fn close(&mut self, node: Node, mut state: State, mode: u8) {
        self.held.forget_said(&mut state);
        if !state.tail.is_empty() {
            let tail = core::mem::take(&mut state.tail);
            if let Node::File(id, Kind::Data | Kind::Xdata) = node
                && let Ok(control) = control(&mut self.held.controls, id)
            {
                let _ = control.leave_addr(&mut self.session.editor);
            }
            let _ = self.write_text(node, &mut state, tail.bytes());
            self.session.tell_changes(origin(node));
        }
        match node {
            Node::File(id, Kind::Event) if mode & 3 != OWRITE => self.session.editor.unwatch(id),
            Node::File(id, Kind::Ctl) => {
                let mut controls = self.held.controls.iter_mut();
                if let Some(control) = controls.find(|held| held.window == id) {
                    control.opens = control.opens.saturating_sub(1);
                }
            }
            _ => {}
        }
    }
}

impl Held {
    /// Let go of what the file of `state` said.
    fn forget_said(&mut self, state: &mut State) {
        self.said -= state.said.take().map_or(0, |said| said.capacity());
    }
}

impl<F: Files> Served<'_, F> {
    /// What `node` says when it is read from its start.
    fn said(&mut self, node: Node) -> Result<Vec<u8>, Reason> {
        let session = &mut *self.session;
        let mut said = Vec::new();
        match node {
            Node::File(id, Kind::Ctl) => said.extend_from_slice(session.said_ctl(id)?.as_bytes()),
            Node::File(id, _) => {
                session.editor.desk.window(id)?;
                let control = control(&mut self.held.controls, id)?;
                said.extend_from_slice(control.said_addr(&session.editor)?.as_bytes());
            }
            _ => session.list_windows(&mut said)?,
        }
        Ok(said)
    }

    /// Do what is written to a file that takes messages.
    fn write_lines(&mut self, id: WindowId, kind: Kind, bytes: &[u8]) -> Result<(), Reason> {
        let session = &mut *self.session;
        session.editor.desk.window(id)?;
        let control = control(&mut self.held.controls, id)?;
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
                control.command(session, line, self.files)?;
            } else {
                self.held.is_end |= control.act(session, line, self.files)?;
            }
        }
        Ok(())
    }

    /// Put text where writes to a file go.
    fn write_text(&mut self, node: Node, state: &mut State, bytes: &[u8]) -> Result<(), Reason> {
        let session = &mut *self.session;
        let dir = match node {
            Node::Cons if state.dir.is_empty() => session.dir().clone(),
            Node::Cons => String::from(&*state.dir),
            Node::File(id, Kind::Errors) => {
                session.editor.desk.window(id)?;
                session.directory(TextId::Tag(id))
            }
            Node::File(id, kind) => {
                session.editor.desk.window(id)?;
                let control = control(&mut self.held.controls, id)?;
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
        let is_news = !core::mem::replace(&mut state.is_heard, true);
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

/// Add the record of `node` to `data`.
fn stat(node: Node, editor: &Editor, owner: &str, data: &mut Vec<u8>) -> Result<(), Reason> {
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
    Ok(add_stat(&stat, data)?)
}
