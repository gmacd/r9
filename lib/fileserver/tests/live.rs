//! Reads and writes that wait, on a server of three files: `port`, whose reads take what was given to
//! it, `send`, whose writes wait until they are judged, and `text`.

use std::collections::{BTreeMap, VecDeque};

use fileserver::{Live, LiveServer, Outcome, add_stat};
use ninep::msg::{NOFID, NOTAG, ORDWR, OREAD, OTRUNC, OWRITE, R, T, VERSION};
use ninep::{DMDIR, QTDIR, Qid, Stat};

const NAMES: [&str; 4] = ["/", "port", "send", "text"];
const TEXT: &[u8] = b"what it says";

/// What a write that waits is about, and then what became of it.
#[derive(Default)]
struct State {
    number: usize,
    written: Option<Vec<u8>>,
}

#[derive(Default)]
struct Toy {
    opened: usize,
    /// What each reader of `port` hasn't read, by the number of its open file.
    left: BTreeMap<usize, VecDeque<u8>>,
    verdict: Option<Result<(), &'static str>>,
    forgotten: Vec<Vec<u8>>,
    closed: Vec<(usize, u8)>,
}

impl Toy {
    fn give(&mut self, bytes: &[u8]) {
        self.left.values_mut().for_each(|left| left.extend(bytes));
    }
}

impl Live for Toy {
    type Node = usize;
    type State = State;
    type Error = &'static str;

    fn attach(&mut self, user: &str, name: &str) -> Result<(usize, State), &'static str> {
        if (user, name) == ("ann", "") { Ok((0, State::default())) } else { Err("not for you") }
    }

    fn walked(&self, _from: &State) -> State {
        State::default()
    }

    fn qid(&self, node: usize) -> Qid {
        Qid { path: node as u64, version: 0, ty: if node == 0 { QTDIR } else { 0 } }
    }

    fn step(&self, node: usize, name: &str) -> Result<usize, &'static str> {
        let at = NAMES.iter().skip(1).position(|known| *known == name && node == 0);
        at.map(|at| at + 1).ok_or("no such file")
    }

    fn child(&self, _dir: usize, next: u64) -> Result<Option<(usize, u64)>, &'static str> {
        let at = next as usize + 1;
        Ok((at < NAMES.len()).then_some((at, next + 1)))
    }

    fn stat(&self, node: usize, data: &mut Vec<u8>) -> Result<(), &'static str> {
        let mode = if node == 0 { DMDIR | 0o500 } else { 0o600 };
        let (name, qid) = (NAMES[node], self.qid(node));
        let owner = "ann";
        let stat = Stat { name, qid, mode, uid: owner, gid: owner, muid: owner, ..EMPTY };
        add_stat(&stat, data)
    }

    fn access(&self, node: usize) -> (bool, bool) {
        (node != 2, node != 0 && node != 3)
    }

    fn open(&mut self, node: usize, state: &mut State, _mode: u8) -> Result<usize, &'static str> {
        self.opened += 1;
        state.number = self.opened;
        if node == 1 {
            self.left.insert(state.number, VecDeque::new());
        }
        Ok(node)
    }

    fn read(
        &mut self,
        node: usize,
        state: &mut State,
        offset: u64,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<Outcome, &'static str> {
        if node == 3 {
            data.extend(TEXT.iter().skip(offset as usize).take(count));
            return Ok(Outcome::Done);
        }
        let left = self.left.get_mut(&state.number).ok_or("it is not open")?;
        if left.is_empty() && count > 0 {
            return Ok(Outcome::Waits);
        }
        data.extend(left.drain(..count.min(left.len())));
        Ok(Outcome::Done)
    }

    fn write(
        &mut self,
        _node: usize,
        state: &mut State,
        bytes: &[u8],
    ) -> Result<Outcome, &'static str> {
        assert!(state.written.is_none(), "a second write came to it");
        if bytes.is_empty() {
            return Err("nothing was written");
        }
        state.written = Some(bytes.to_vec());
        Ok(Outcome::Waits)
    }

    fn written(&mut self, _node: usize, state: &mut State) -> Result<Outcome, &'static str> {
        let Some(verdict) = self.verdict else { return Ok(Outcome::Waits) };
        assert!(state.written.take().is_some());
        verdict.map(|()| Outcome::Done)
    }

    fn forget(&mut self, _node: usize, state: &mut State) {
        self.forgotten.push(state.written.take().expect("no write waits"));
    }

    fn close(&mut self, node: usize, state: State, mode: u8) {
        assert!(state.written.is_none(), "closed with a write that waits");
        self.left.remove(&state.number);
        self.closed.push((node, mode));
    }
}

const EMPTY: Stat<'static> = Stat {
    ty: 0,
    dev: 0,
    qid: Qid { path: 0, version: 0, ty: 0 },
    mode: 0,
    atime: 0,
    mtime: 0,
    length: 0,
    name: "",
    uid: "",
    gid: "",
    muid: "",
};

/// A reply that was sent, with what a test wants to know of it.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Reply {
    Data(Vec<u8>),
    Wrote(u32),
    Error(String),
    Other,
}

fn data(bytes: &[u8]) -> Reply {
    Reply::Data(bytes.to_vec())
}

fn error(text: &str) -> Reply {
    Reply::Error(text.into())
}

fn replies(mut out: &[u8]) -> Vec<(u16, Reply)> {
    let mut replies = Vec::new();
    while !out.is_empty() {
        let (message, rest) = out.split_at(ninep::msg::message_len(out).unwrap());
        out = rest;
        let (tag, reply) = R::decode(message).unwrap();
        let reply = match reply {
            R::Read { data } => Reply::Data(data.to_vec()),
            R::Write { count } => Reply::Wrote(count),
            R::Error { name } => Reply::Error(name.into()),
            _ => Reply::Other,
        };
        replies.push((tag, reply));
    }
    replies
}

struct Client {
    server: LiveServer<usize, State>,
    toy: Toy,
}

impl Client {
    /// A client that has the root as the fid 0.
    fn new() -> Client {
        let mut client = Client { server: LiveServer::new(4096), toy: Toy::default() };
        client.version();
        assert_eq!(client.ask(1, &attach(0, "ann", "")), [(1, Reply::Other)]);
        client
    }

    fn version(&mut self) {
        let version = T::Version { msize: 9000, version: VERSION };
        assert_eq!(self.ask(NOTAG, &version), [(NOTAG, Reply::Other)]);
    }

    fn ask(&mut self, tag: u16, request: &T<'_>) -> Vec<(u16, Reply)> {
        let mut message = [0; 4096];
        let len = request.encode(tag, &mut message).unwrap();
        let mut out = Vec::new();
        self.server.request(&message[..len], &mut self.toy, &mut out).unwrap();
        replies(&out)
    }

    fn open(&mut self, fid: u32, name: &str, mode: u8) {
        let names = ninep::msg::Names::new(&[name]).unwrap();
        assert_eq!(self.ask(1, &T::Walk { fid: 0, newfid: fid, names }), [(1, Reply::Other)]);
        assert_eq!(self.ask(1, &T::Open { fid, mode }), [(1, Reply::Other)]);
    }

    fn read(&mut self, tag: u16, fid: u32, count: u32) -> Vec<(u16, Reply)> {
        self.ask(tag, &T::Read { fid, offset: 0, count })
    }

    fn write(&mut self, tag: u16, fid: u32, data: &[u8]) -> Vec<(u16, Reply)> {
        self.ask(tag, &T::Write { fid, offset: 0, data })
    }

    fn answer(&mut self) -> Vec<(u16, Reply)> {
        let mut out = Vec::new();
        self.server.answer(&mut self.toy, &mut out);
        replies(&out)
    }

    fn waiting(&self) -> Vec<u16> {
        self.server.waiting().collect()
    }
}

fn attach<'a>(fid: u32, uname: &'a str, aname: &'a str) -> T<'a> {
    T::Attach { fid, afid: NOFID, uname, aname }
}

/// Each open file has its own turn: what one hasn't been given yet keeps no other waiting.
#[test]
fn reads_wait_for_each_open_file() {
    let mut client = Client::new();
    client.open(1, "port", OREAD);
    assert_eq!(client.read(10, 1, 3), []);
    assert_eq!(client.read(11, 1, 9), []);
    assert_eq!(client.answer(), []);
    client.toy.give(b"abcde");
    client.open(2, "port", ORDWR);
    assert_eq!(client.read(20, 2, 9), []);
    assert_eq!(client.read(12, 1, 0), [(12, data(b""))], "a read of nothing waits");
    assert_eq!(client.answer(), [(10, data(b"abc")), (11, data(b"de"))]);
    assert_eq!(client.waiting(), [20]);
    client.toy.give(b"f");
    assert_eq!(client.read(13, 1, 9), [(13, data(b"f"))]);
    assert_eq!(client.answer(), [(20, data(b"f"))]);
}

/// A read that comes when there is something, while earlier ones still wait for their answer, takes
/// nothing of theirs.
#[test]
fn a_read_takes_nothing_of_an_earlier_one() {
    let mut client = Client::new();
    client.open(1, "port", OREAD);
    assert_eq!(client.read(10, 1, 2), []);
    client.toy.give(b"abc");
    assert_eq!(client.read(11, 1, 2), []);
    assert_eq!(client.answer(), [(10, data(b"ab")), (11, data(b"c"))]);
}

#[test]
fn a_write_waits_for_its_verdict() {
    let mut client = Client::new();
    client.open(1, "send", OWRITE);
    client.open(2, "send", OWRITE);
    assert_eq!(client.write(10, 1, b"one"), []);
    assert_eq!(client.write(20, 2, b"other"), []);
    assert_eq!(client.write(11, 1, b"two"), [(11, error("an earlier write still waits"))]);
    assert_eq!(client.write(12, 1, b""), [(12, error("an earlier write still waits"))]);
    assert_eq!(client.answer(), []);
    client.toy.verdict = Some(Ok(()));
    assert_eq!(client.answer(), [(10, Reply::Wrote(3)), (20, Reply::Wrote(5))]);
    assert_eq!(client.write(13, 1, b"three"), []);
    client.toy.verdict = Some(Err("no rule fits"));
    assert_eq!(client.answer(), [(13, error("no rule fits"))]);
    assert_eq!(client.write(14, 1, b""), [(14, error("nothing was written"))]);
    assert_eq!((client.waiting(), client.toy.forgotten.len()), (vec![], 0));
}

/// A read and a write to one open file don't wait for each other.
#[test]
fn a_read_that_waits_holds_up_no_write() {
    let mut client = Client::new();
    client.open(1, "port", ORDWR);
    assert_eq!((client.read(10, 1, 9), client.write(11, 1, b"one")), (vec![], vec![]));
    client.toy.verdict = Some(Ok(()));
    assert_eq!(client.answer(), [(11, Reply::Wrote(3))]);
    assert_eq!(client.write(12, 1, b"two"), []);
    client.toy.verdict = None;
    client.toy.give(b"ab");
    assert_eq!(client.answer(), [(10, data(b"ab"))]);
    assert_eq!(client.waiting(), [12]);
}

/// A read gives no more than goes in a message of the size agreed on, which each new session
/// agrees on anew.
#[test]
fn a_read_fits_the_message() {
    let mut client = Client::new();
    for (msize, fits) in [(512, 512 - 24), (9000, 4096 - 24)] {
        let version = T::Version { msize, version: VERSION };
        assert_eq!(client.ask(NOTAG, &version), [(NOTAG, Reply::Other)]);
        assert_eq!(client.ask(1, &attach(0, "ann", "")), [(1, Reply::Other)]);
        client.open(1, "port", OREAD);
        client.toy.give(&[b'x'; 9000]);
        let replies = client.read(2, 1, 9000);
        let [(2, Reply::Data(bytes))] = &replies[..] else { panic!("{replies:?}") };
        assert_eq!(bytes.len(), fits);
    }
}

/// A flushed request has no reply but that of the flush, and what is flushed takes nothing.
#[test]
fn flushes() {
    let mut client = Client::new();
    client.open(1, "port", OREAD);
    client.open(2, "send", OWRITE);
    assert_eq!(client.read(10, 1, 9), []);
    assert_eq!(client.read(11, 1, 9), []);
    assert_eq!(client.write(20, 2, b"one"), []);
    for oldtag in [10, 20, 20, 99] {
        assert_eq!(client.ask(30, &T::Flush { oldtag }), [(30, Reply::Other)]);
    }
    assert_eq!((client.waiting(), &client.toy.forgotten[..]), (vec![11], &[b"one".to_vec()][..]));
    assert_eq!(client.write(21, 2, b"two"), []);
    client.toy.give(b"abc");
    client.toy.verdict = Some(Ok(()));
    assert_eq!(client.answer(), [(11, data(b"abc")), (21, Reply::Wrote(3))]);
}

/// What waits for a file that is closed gets an error, before the reply to the clunk or the remove.
#[test]
fn a_close_ends_what_waits() {
    let mut client = Client::new();
    client.open(1, "port", OREAD);
    client.open(2, "send", OWRITE | OTRUNC);
    client.open(3, "port", OREAD);
    assert_eq!(client.read(10, 1, 9), []);
    assert_eq!(client.read(30, 3, 9), []);
    assert_eq!(client.write(20, 2, b"one"), []);
    let closed = error("file was closed");
    assert_eq!(client.ask(40, &T::Clunk { fid: 1 }), [(10, closed.clone()), (40, Reply::Other)]);
    let refused = error("permission denied");
    assert_eq!(client.ask(41, &T::Remove { fid: 2 }), [(20, closed), (41, refused)]);
    assert_eq!(client.toy.forgotten, [b"one"]);
    assert_eq!(client.toy.closed, [(1, OREAD), (2, OWRITE | OTRUNC)]);
    assert_eq!(client.waiting(), [30]);
    assert_eq!(client.read(11, 1, 9), [(11, error("unknown fid"))]);
}

/// A new session, and the end of the connection, close all files and answer nothing.
#[test]
fn an_end_answers_nothing() {
    for is_version in [true, false] {
        let mut client = Client::new();
        client.open(1, "port", OREAD);
        client.open(2, "send", OWRITE);
        assert_eq!((client.read(10, 1, 9), client.write(20, 2, b"one")), (vec![], vec![]));
        if is_version {
            client.version();
        } else {
            client.server.end(&mut client.toy);
        }
        assert_eq!((client.waiting(), client.toy.closed.len()), (vec![], 2));
        assert_eq!(client.toy.forgotten, [b"one"]);
        assert_eq!(client.answer(), []);
        let ann = if is_version { Reply::Other } else { error("no version agreed") };
        assert_eq!(client.ask(1, &attach(0, "ann", "")), [(1, ann)]);
    }
}

/// So many can wait and no more, and what is refused then keeps nothing.
#[test]
fn a_limit_on_what_waits() {
    let mut client = Client::new();
    client.open(1, "port", OREAD);
    client.open(2, "send", OWRITE);
    for tag in 0..128 {
        assert_eq!(client.read(tag, 1, 1), []);
    }
    let refused = error("too many requests wait");
    assert_eq!(client.read(500, 1, 1), [(500, refused.clone())]);
    assert_eq!(client.write(501, 2, b"one"), [(501, refused)]);
    assert_eq!((client.waiting().len(), &client.toy.forgotten[..]), (128, &[b"one".to_vec()][..]));
    assert_eq!(client.ask(502, &T::Flush { oldtag: 7 }), [(502, Reply::Other)]);
    assert_eq!(client.write(501, 2, b"two"), []);
}

#[test]
fn what_is_refused() {
    let mut client = Client::new();
    client.open(1, "port", OREAD);
    client.open(2, "send", OWRITE);
    client.open(3, "text", OREAD);
    let not_open = error("fid not open for that");
    assert_eq!(client.write(1, 1, b"x"), [(1, not_open.clone())]);
    assert_eq!(client.read(1, 2, 9), [(1, not_open.clone())]);
    assert_eq!(client.read(1, 0, 9), [(1, not_open)]);
    assert_eq!(client.ask(1, &attach(9, "bob", "")), [(1, error("not for you"))]);
    assert_eq!(client.ask(1, &T::Open { fid: 0, mode: OWRITE }), [(1, error("permission denied"))]);
    assert_eq!(client.ask(1, &T::Open { fid: 1, mode: OREAD }), [(1, error("fid already open"))]);
    let names = ninep::msg::Names::new(&["text"]).unwrap();
    client.ask(1, &T::Walk { fid: 0, newfid: 4, names });
    let truncate = T::Open { fid: 4, mode: OREAD | OTRUNC };
    assert_eq!(client.ask(1, &truncate), [(1, error("permission denied"))]);
    assert_eq!(client.ask(NOTAG, &T::Clunk { fid: 4 }), [(NOTAG, error("bad tag"))]);
    let unchanged = T::Wstat { fid: 3, stat: Stat::unchanged() };
    assert_eq!(client.ask(1, &unchanged), [(1, Reply::Other)]);
    let named = T::Wstat { fid: 3, stat: Stat { name: "new", ..Stat::unchanged() } };
    assert_eq!(client.ask(1, &named), [(1, error("permission denied"))]);
}

#[test]
fn a_limit_on_fids() {
    let mut client = Client::new();
    let names = ninep::msg::Names::new(&[]).unwrap();
    for newfid in 1..4096 {
        client.ask(1, &T::Walk { fid: 0, newfid, names });
    }
    let refused = error("too many fids");
    assert_eq!(client.ask(1, &T::Walk { fid: 0, newfid: 9999, names }), [(1, refused.clone())]);
    assert_eq!(client.ask(1, &attach(9999, "ann", "")), [(1, refused)]);
}

/// A directory reads in pieces of whole records, and a file from any offset.
#[test]
fn directories_and_offsets() {
    let mut client = Client::new();
    client.open(3, "text", OREAD);
    let read = |offset, count| T::Read { fid: 3, offset, count };
    assert_eq!(client.ask(1, &read(5, 2)), [(1, data(b"it"))]);
    assert_eq!(client.ask(1, &read(99, 2)), [(1, data(b""))]);
    assert_eq!(client.ask(1, &T::Open { fid: 0, mode: OREAD }), [(1, Reply::Other)]);
    let mut names = Vec::new();
    let mut offset = 0;
    loop {
        let read = T::Read { fid: 0, offset, count: 70 };
        let [(1, Reply::Data(bytes))] = &client.ask(1, &read)[..] else { panic!() };
        if bytes.is_empty() {
            break;
        }
        offset += bytes.len() as u64;
        names.push(Stat::decode(bytes).unwrap().name.to_string());
    }
    assert_eq!(names, NAMES[1..]);
    let astray = T::Read { fid: 0, offset: 5, count: 70 };
    assert_eq!(client.ask(1, &astray), [(1, error("bad offset in directory"))]);
    assert_eq!(client.read(1, 0, 9), [(1, error("count too small for a directory entry"))]);
}
