//! The files of the plumber.

use alloc::collections::VecDeque;
use alloc::string::String;
use alloc::vec::Vec;

use fileserver::{Live, Outcome, add_stat};
use ninep::msg::{OREAD, OTRUNC, OWRITE};
use ninep::{DMDIR, DMEXCL, QTDIR, QTEXCL, Qid, Stat};
use plumb::{ERR_LONG, ERR_RELATIVE, Reader};

use crate::{
    ERR_BUSY, ERR_EMPTY, ERR_IN_USE, ERR_USER, Open, Plumber, READERS_MAX, SENDERS_MAX, TEXTS_MAX,
    Task, Writer,
};

/// The name of the root in the directory around it.
const ROOT: &str = "plumb";

const ERR_NAME: &str = "file does not exist";
const ERR_TREE: &str = "there is no such tree";

/// The files that are always there, in their order.
const FILES: [(&str, Node, u32); 5] = [
    ("send", Node::Send, 0o200),
    ("rules", Node::Rules, 0o600),
    ("trial", Node::Trial, 0o600),
    ("log", Node::Log, 0o400),
    ("one", Node::One, DMDIR | 0o500),
];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Node {
    /// A directory that has the root as `plumb`, to mount before others.
    Outer,
    Root,
    Send,
    Rules,
    Trial,
    Log,
    /// The directory of ports that only one can have open.
    One,
    /// A port by its number, in the root or in that directory.
    Port {
        at: usize,
        is_only: bool,
    },
}

/// The number of an open file, or 0.
#[derive(Default)]
pub struct State(u32);

impl Plumber {
    fn port_named(&self, name: &str, is_only: bool) -> Option<Node> {
        let at = self.rules.ports().position(|port| port == name)?;
        Some(Node::Port { at, is_only })
    }

    /// What a file open to send, or to try, does with `bytes`.
    fn write_message(&mut self, number: u32, bytes: &[u8]) -> Result<Outcome, String> {
        let Some(Open::Sender { reader, is_trial, answer, .. }) = self.opened.get_mut(&number)
        else {
            return Err(ERR_NAME.into());
        };
        if bytes.is_empty() {
            return Err(ERR_EMPTY.into());
        }
        let is_trial = *is_trial;
        answer.clear();
        let Some(message) = reader.read(bytes)? else { return Ok(Outcome::Done) };
        if !message.wdir.is_empty() && !message.wdir.starts_with(b"/") {
            return Err(ERR_RELATIVE.into());
        }
        let id = self.begin(if is_trial { Task::Trial(message) } else { Task::Send(message) });
        if let Some(Open::Sender { job, .. }) = self.opened.get_mut(&number) {
            *job = Some(id);
        }
        Ok(Outcome::Waits)
    }

    /// Take more text of rules, and have what is whole of it looked at.
    fn write_rules(&mut self, number: u32, bytes: &[u8]) -> Result<Outcome, String> {
        let Some(writer) = self.writer(number) else { return Err(ERR_NAME.into()) };
        if writer.text.len() + bytes.len() > plumb::FILES_MAX {
            writer.text.clear();
            return Err(ERR_LONG.into());
        }
        writer.text.extend_from_slice(bytes);
        let whole = whole_len(&writer.text);
        if bytes.is_empty() || whole == 0 {
            return Ok(Outcome::Done);
        }
        let task = writer.take(whole);
        let id = self.begin(task);
        if let Some(writer) = self.writer(number) {
            writer.job = Some(id);
        }
        Ok(Outcome::Waits)
    }

    fn writer(&mut self, number: u32) -> Option<&mut Writer> {
        match self.opened.get_mut(&number)? {
            Open::Rules { writer, .. } => writer.as_mut(),
            _ => None,
        }
    }

    /// The place where an open file has the number of the job that its write waits for.
    fn job_of(&mut self, number: u32) -> Option<&mut Option<u32>> {
        match self.opened.get_mut(&number)? {
            Open::Sender { job, .. } => Some(job),
            Open::Rules { writer, .. } => writer.as_mut().map(|writer| &mut writer.job),
            _ => None,
        }
    }

    fn is_writing_rules(&self) -> bool {
        let is_open = |open: &Open| matches!(open, Open::Rules { writer: Some(_), .. });
        self.opened.values().any(is_open)
            || self.jobs.values().any(|job| matches!(job.task, Task::Rules { .. }))
    }

    /// Open the port `at`, and take what was kept for it.
    fn open_port(&mut self, at: usize, is_only: bool) -> Result<Open, &'static str> {
        let mut readers = 0;
        for open in self.opened.values() {
            if let Open::Port { port, is_only: other, .. } = open {
                readers += 1;
                if is_only && *other && *port == at {
                    return Err(ERR_IN_USE);
                }
            }
        }
        if readers >= READERS_MAX {
            return Err(ERR_BUSY);
        }
        let port = &mut self.ports[at];
        let queue = core::mem::take(&mut port.kept);
        if let Some(run) = port.run.take() {
            self.runs.remove(&run);
        }
        Ok(Open::Port { port: at, is_only, queue, at: 0 })
    }

    /// Keep what the last reader of the port `at` hasn't read, for the next.
    fn close_port(&mut self, at: usize, queue: VecDeque<crate::Packed>) {
        let is_open = |open: &Open| matches!(open, Open::Port { port, .. } if *port == at);
        if !queue.is_empty() && !self.opened.values().any(is_open) {
            self.ports[at].kept = queue;
            self.ports[at].until = self.now + crate::KEPT_MAX;
        }
    }
}

impl Writer {
    /// The task for the first `len` bytes of the text.
    fn take(&mut self, len: usize) -> Task {
        let rest = self.text.split_off(len);
        let text = core::mem::replace(&mut self.text, rest);
        let line = self.line;
        self.line += text.iter().filter(|&&byte| byte == b'\n').count();
        Task::Rules { text, line, is_new: self.is_new }
    }
}

/// How much of `text` can be read as rules: all up to the last empty line, or all if it is one line
/// that includes a file.
fn whole_len(text: &[u8]) -> usize {
    if text.starts_with(b"include")
        && text.iter().position(|&byte| byte == b'\n') == Some(text.len() - 1)
    {
        return text.len();
    }
    text.windows(2).rposition(|two| two == b"\n\n").map_or(0, |at| at + 2)
}

impl Live for Plumber {
    type Node = Node;
    type State = State;
    type Error = String;

    fn attach(&mut self, user: &str, name: &str) -> Result<(Node, State), String> {
        if user != self.user {
            return Err(ERR_USER.into());
        }
        match name {
            "" => Ok((Node::Root, State(0))),
            "mnt" => Ok((Node::Outer, State(0))),
            _ => Err(ERR_TREE.into()),
        }
    }

    fn walked(&self, _from: &State) -> State {
        State(0)
    }

    fn qid(&self, node: Node) -> Qid {
        let (path, ty) = match node {
            Node::Root => (0, QTDIR),
            Node::Send => (1, 0),
            Node::Rules => (2, 0),
            Node::Trial => (3, 0),
            Node::Log => (4, 0),
            Node::One => (5, QTDIR),
            Node::Outer => (6, QTDIR),
            Node::Port { at, is_only: false } => (8 + 2 * at as u64, 0),
            Node::Port { at, is_only: true } => (9 + 2 * at as u64, QTEXCL),
        };
        Qid { path, version: 0, ty }
    }

    fn step(&self, node: Node, name: &str) -> Result<Node, String> {
        let next = match (node, name) {
            (Node::Outer, "..") => Some(Node::Outer),
            (Node::Outer, _) => (name == ROOT).then_some(Node::Root),
            (Node::Root | Node::One, "..") => Some(Node::Root),
            (Node::Root, _) => {
                let mut files = FILES.iter();
                let file = files.find(|(known, ..)| *known == name).map(|(_, node, _)| *node);
                file.or_else(|| self.port_named(name, false))
            }
            (Node::One, _) => self.port_named(name, true),
            _ => return Err("not a directory".into()),
        };
        next.ok_or_else(|| ERR_NAME.into())
    }

    fn child(&self, dir: Node, next: u64) -> Result<Option<(Node, u64)>, String> {
        if dir == Node::Outer {
            return Ok((next == 0).then_some((Node::Root, 1)));
        }
        let first = if dir == Node::Root { FILES.len() } else { 0 };
        let next = next as usize;
        let node = match next.checked_sub(first) {
            None => FILES[next].1,
            Some(at) if at < self.ports.len() => Node::Port { at, is_only: dir == Node::One },
            Some(_) => return Ok(None),
        };
        Ok(Some((node, next as u64 + 1)))
    }

    fn stat(&self, node: Node, data: &mut Vec<u8>) -> Result<(), String> {
        let (name, mode) = match node {
            Node::Outer => ("/", DMDIR | 0o500),
            Node::Root => (ROOT, DMDIR | 0o500),
            Node::Port { at, is_only } => {
                let excl = if is_only { DMEXCL } else { 0 };
                (self.rules.ports().nth(at).ok_or(ERR_NAME)?, excl | 0o400)
            }
            _ => {
                let mut files = FILES.iter();
                let (name, _, mode) = files.find(|(_, known, _)| *known == node).ok_or(ERR_NAME)?;
                (*name, *mode)
            }
        };
        let user = &self.user[..];
        let stat = Stat {
            ty: 0,
            dev: 0,
            qid: self.qid(node),
            mode,
            atime: self.time,
            mtime: self.time,
            length: 0,
            name,
            uid: user,
            gid: user,
            muid: user,
        };
        Ok(add_stat(&stat, data)?)
    }

    fn access(&self, node: Node) -> (bool, bool) {
        match node {
            Node::Send => (false, true),
            Node::Rules | Node::Trial => (true, true),
            Node::Outer | Node::Root | Node::Log | Node::One | Node::Port { .. } => (true, false),
        }
    }

    fn open(&mut self, node: Node, state: &mut State, mode: u8) -> Result<Node, String> {
        let is_text = |open: &&Open| matches!(open, Open::Rules { .. } | Open::Text(_));
        if matches!(node, Node::Rules | Node::Log)
            && self.opened.values().filter(is_text).count() >= TEXTS_MAX
        {
            return Err(ERR_BUSY.into());
        }
        let open = match node {
            Node::Outer | Node::Root | Node::One => return Ok(node),
            Node::Send | Node::Trial => {
                let is_sender = |open: &&Open| matches!(open, Open::Sender { .. });
                if self.opened.values().filter(is_sender).count() >= SENDERS_MAX {
                    return Err(ERR_BUSY.into());
                }
                let is_trial = node == Node::Trial;
                Open::Sender { reader: Reader::default(), is_trial, job: None, answer: Vec::new() }
            }
            Node::Rules => {
                let is_new = mode & OTRUNC != 0;
                let writes = is_new || mode & 3 != OREAD;
                if writes && self.is_writing_rules() {
                    return Err(ERR_IN_USE.into());
                }
                let reads = if mode & 3 == OWRITE { Vec::new() } else { self.rules.to_text()? };
                let writer =
                    writes.then(|| Writer { text: Vec::new(), line: 1, is_new, job: None });
                Open::Rules { reads, writer }
            }
            Node::Log => {
                let lines = self.log.iter().flat_map(|line| line.bytes().chain(*b"\n"));
                Open::Text(lines.collect())
            }
            Node::Port { at, is_only } => self.open_port(at, is_only)?,
        };
        state.0 = self.number();
        self.opened.insert(state.0, open);
        Ok(node)
    }

    fn read(
        &mut self,
        _node: Node,
        state: &mut State,
        offset: u64,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<Outcome, String> {
        let text = match self.opened.get_mut(&state.0).ok_or(ERR_NAME)? {
            Open::Port { queue, at, .. } => {
                if count == 0 {
                    return Ok(Outcome::Done);
                }
                let Some(message) = queue.front() else { return Ok(Outcome::Waits) };
                let end = message.len().min(*at + count);
                data.extend_from_slice(&message[*at..end]);
                *at = end;
                if end == message.len() {
                    queue.pop_front();
                    *at = 0;
                }
                return Ok(Outcome::Done);
            }
            Open::Sender { answer, .. } => answer,
            Open::Rules { reads, .. } => reads,
            Open::Text(text) => text,
        };
        let start = text.len().min(usize::try_from(offset).unwrap_or(usize::MAX));
        data.extend_from_slice(&text[start..text.len().min(start.saturating_add(count))]);
        Ok(Outcome::Done)
    }

    fn write(&mut self, node: Node, state: &mut State, bytes: &[u8]) -> Result<Outcome, String> {
        match node {
            Node::Rules => self.write_rules(state.0, bytes),
            _ => self.write_message(state.0, bytes),
        }
    }

    fn written(&mut self, _node: Node, state: &mut State) -> Result<Outcome, String> {
        let Some(id) = self.job_of(state.0).and_then(|job| *job) else { return Ok(Outcome::Done) };
        if self.jobs.get(&id).is_some_and(|job| job.result.is_none()) {
            return Ok(Outcome::Waits);
        }
        if let Some(job) = self.job_of(state.0) {
            *job = None;
        }
        let result = self.jobs.remove(&id).and_then(|job| job.result).unwrap_or(Ok(()));
        if let (Ok(()), Some(writer)) = (&result, self.writer(state.0)) {
            writer.is_new = false;
        }
        result.map(|()| Outcome::Done)
    }

    fn forget(&mut self, _node: Node, state: &mut State) {
        if let Some(id) = self.job_of(state.0).and_then(Option::take) {
            self.drop_job(id);
        }
    }

    /// What is left of rules that were written is read at the end.
    fn close(&mut self, _node: Node, state: State, _mode: u8) {
        match self.opened.remove(&state.0) {
            Some(Open::Port { port, queue, .. }) => self.close_port(port, queue),
            Some(Open::Rules { writer: Some(mut writer), .. }) if !writer.text.is_empty() => {
                let id = self.begin(writer.take(writer.text.len()));
                if let Some(job) = self.jobs.get_mut(&id) {
                    job.is_alone = true;
                }
            }
            _ => {}
        }
    }
}
