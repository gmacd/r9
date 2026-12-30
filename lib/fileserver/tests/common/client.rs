//! The client's side of a connection to a server, which asks one message at a time.  The
//! tests of the trees use it too.

extern crate std;

use std::boxed::Box;
use std::cell::Cell;
use std::rc::Rc;
use std::string::{String, ToString};
use std::vec;
use std::vec::Vec;

use fileserver::{MSIZE, Server, Tree};
use ninep::msg::{NOFID, NOTAG, Names, OWRITE, R, T, VERSION};
use ninep::{Qid, Stat, record_len};

/// The tag of every request but a version.
pub const TAG: u16 = 7;

/// The fid of the root in every test.
pub const ROOT_FID: u32 = 0;

/// The user of the client.
pub const USER: &str = "none";

/// Gives the time a test has set.
pub type Clock = Box<dyn FnMut() -> u32>;

/// Runs what it is given once.
pub type Around = Box<dyn Fn(&mut dyn FnMut())>;

/// A server and the client's side of its connection, the time it is, and what is done
/// around each request.
pub struct Client<F> {
    pub server: Server<F, Clock>,
    pub time: Rc<Cell<u32>>,
    pub around: Around,
}

impl<F: Tree> Client<F> {
    /// A client that has agreed on a version and attached to the root of `tree`.
    pub fn new(tree: F) -> Client<F> {
        let mut client = Client::not_started(tree);
        client.start(MSIZE as u32);
        client
    }

    /// A client that has sent nothing, of a server that asks for no permission.
    pub fn not_started(tree: F) -> Client<F> {
        let time = Rc::new(Cell::new(0));
        let clock = time.clone();
        let mut server = Server::new(tree, Box::new(move || clock.get()) as Clock);
        server.set_checks(false);
        Client { server, time, around: Box::new(|f| f()) }
    }

    /// Agree on a version with messages of up to `msize` bytes, and attach.
    pub fn start(&mut self, msize: u32) {
        self.ok(T::Version { msize, version: VERSION });
        self.ok(T::Attach { fid: ROOT_FID, afid: NOFID, uname: USER, aname: "" });
    }

    /// Send `request` and give the bytes of the reply.
    pub fn ask(&mut self, request: T) -> Vec<u8> {
        let tag = if matches!(request, T::Version { .. }) { NOTAG } else { TAG };
        self.ask_as(tag, request)
    }

    /// Send `request` with the tag `tag` and give the bytes of the reply.
    pub fn ask_as(&mut self, tag: u16, request: T) -> Vec<u8> {
        let mut message = [0; MSIZE];
        let len = request.encode(tag, &mut message).expect("the request fits");
        self.send(&message[..len])
    }

    /// Send the bytes `message` and give those of the reply, which must fit the
    /// connection and have the same tag.
    pub fn send(&mut self, message: &[u8]) -> Vec<u8> {
        let mut out = vec![0; MSIZE];
        let mut result = Ok(0);
        (self.around)(&mut || result = self.server.reply(message, &mut out));
        let len = result.expect("the server goes on");
        assert!(len <= self.server.msize());
        out.truncate(len);
        R::decode(&out).expect("the reply decodes");
        assert_eq!(out[5..7], message[5..7]);
        out
    }

    /// Send `request`, which the server must grant.
    pub fn ok(&mut self, request: T) {
        let reply = self.ask(request);
        let reply = R::decode(&reply).unwrap().1;
        assert!(!matches!(reply, R::Error { .. }), "{request:?}: {reply:?}");
    }

    /// Send `request`, which the server must refuse with `want`.
    pub fn refused(&mut self, request: T, want: &str) {
        let reply = self.ask(request);
        assert_eq!(R::decode(&reply).unwrap().1, R::Error { name: want }, "{request:?}");
    }

    /// Walk from the fid `fid` to the new one `newfid`, and give the qids.
    pub fn walk(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Vec<Qid> {
        let reply = self.ask(walk(fid, newfid, names));
        match R::decode(&reply).unwrap().1 {
            R::Walk { qids } => qids.as_slice().to_vec(),
            reply => panic!("{names:?}: {reply:?}"),
        }
    }

    /// Make `name` in the root, open as the new fid `fid`.
    pub fn create(&mut self, fid: u32, name: &str, perm: u32, mode: u8) {
        self.walk(ROOT_FID, fid, &[]);
        self.ok(T::Create { fid, name, perm, mode });
    }

    /// Make the file `name` in the root with `data` in it, and no fid left.
    pub fn file(&mut self, name: &str, data: &[u8]) {
        self.create(900, name, 0o644, OWRITE);
        self.write(900, 0, data);
        self.ok(T::Clunk { fid: 900 });
    }

    pub fn write(&mut self, fid: u32, offset: u64, data: &[u8]) {
        let reply = self.ask(T::Write { fid, offset, data });
        assert_eq!(R::decode(&reply).unwrap().1, R::Write { count: data.len() as u32 });
    }

    pub fn read(&mut self, fid: u32, offset: u64, count: u32) -> Vec<u8> {
        let reply = self.ask(T::Read { fid, offset, count });
        match R::decode(&reply).unwrap().1 {
            R::Read { data } => data.to_vec(),
            reply => panic!("{reply:?}"),
        }
    }

    /// The qid, mode, length and name of the file `fid`.
    pub fn stat(&mut self, fid: u32) -> (Qid, u32, u64, String) {
        let reply = self.ask(T::Stat { fid });
        match R::decode(&reply).unwrap().1 {
            R::Stat { stat } => (stat.qid, stat.mode, stat.length, stat.name.to_string()),
            reply => panic!("{reply:?}"),
        }
    }

    /// The mtime of the file `fid`.
    pub fn mtime(&mut self, fid: u32) -> u32 {
        self.times(fid).1
    }

    /// The atime and mtime of the file `fid`.
    pub fn times(&mut self, fid: u32) -> (u32, u32) {
        match R::decode(&self.ask(T::Stat { fid })).unwrap().1 {
            R::Stat { stat } => (stat.atime, stat.mtime),
            reply => panic!("{reply:?}"),
        }
    }

    /// The names in the directory `fid`, open, read `count` bytes at a time from
    /// the start.
    pub fn list(&mut self, fid: u32, count: u32) -> Vec<String> {
        let (mut names, mut offset) = (Vec::new(), 0);
        loop {
            let records = self.read(fid, offset, count);
            if records.is_empty() {
                return names;
            }
            offset += records.len() as u64;
            names.extend(names_of(&records));
        }
    }
}

/// The names in whole records.
pub fn names_of(mut records: &[u8]) -> Vec<String> {
    let mut names = Vec::new();
    while !records.is_empty() {
        names.push(Stat::decode(records).expect("a whole record").name.to_string());
        records = &records[record_len(records).unwrap()..];
    }
    names
}

pub fn walk<'a>(fid: u32, newfid: u32, names: &[&'a str]) -> T<'a> {
    T::Walk { fid, newfid, names: Names::new(names).unwrap() }
}
