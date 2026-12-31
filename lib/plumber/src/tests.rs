extern crate std;

use std::collections::BTreeMap;
use std::string::{String, ToString};
use std::vec::Vec;
use std::{format, vec};

use fileserver::Live;
use fileserver::LiveServer;
use ninep::msg::{NOFID, Names, ORDWR, OREAD, OTRUNC, OWRITE, R, T, VERSION, message_len};
use ninep::{DMDIR, DMEXCL, Stat};
use plumb::{FileKind, Message, Reader};

use crate::*;

const RULES: &str = "\
type is text
data matches '(.*\\.rs)'
arg isfile $1
data set $file
plumb to edit
plumb client window acme

type is text
data matches '([a-z]+)\\(1\\)'
plumb to man
plumb start plumbman $1

type is text
data is quiet
plumb to log2

";

#[derive(Clone, Debug, PartialEq, Eq)]
enum Reply {
    Done,
    Wrote,
    Data(Vec<u8>),
    Error(String),
}

fn error(why: &str) -> Reply {
    Reply::Error(why.into())
}

/// The files that a look finds.
#[derive(Default)]
struct Files(BTreeMap<String, String>);

impl World for Files {
    fn kind(&mut self, path: &str) -> Option<FileKind> {
        self.0.contains_key(path).then_some(FileKind::File)
    }

    fn read(&mut self, path: &str, _most: usize) -> Result<Vec<u8>, &'static str> {
        self.0.get(path).map(|text| text.clone().into_bytes()).ok_or("file does not exist")
    }
}

/// A client of the plumber, and the processes that this asks for.
struct Client {
    plumber: Plumber,
    server: LiveServer<Node, State>,
    files: Files,
    /// The looks that weren't answered, when they aren't at once.
    looks: Option<Vec<u32>>,
    killed: Vec<u32>,
    runs: Vec<(u32, String)>,
    shown: Vec<String>,
    /// All rules that were looked at, with their lines and whether they were new.
    written: Vec<(Vec<u8>, usize, bool)>,
}

impl Client {
    fn new(rules: &str) -> Client {
        let mut client = Client {
            plumber: Plumber::new("ann", 7),
            server: LiveServer::new(9000),
            files: Files::default(),
            looks: None,
            killed: vec![],
            runs: vec![],
            shown: vec![],
            written: vec![],
        };
        client.files.0.insert("/w/x.rs".into(), String::new());
        client.files.0.insert("/rules".into(), rules.into());
        client.ask(ninep::msg::NOTAG, &T::Version { msize: 9000, version: VERSION });
        let attach = T::Attach { fid: 0, afid: NOFID, uname: "ann", aname: "" };
        assert_eq!(client.ask(1, &attach), [(1, Reply::Done)]);
        client.plumber.load("/rules");
        assert_eq!(client.settle(), []);
        assert!(client.shown.is_empty(), "{:?}", client.shown);
        client
    }

    fn ask(&mut self, tag: u16, request: &T) -> Vec<(u16, Reply)> {
        let mut message = vec![0; request.encoded_len().unwrap()];
        request.encode(tag, &mut message).unwrap();
        let mut out = vec![];
        self.server.request(&message, &mut self.plumber, &mut out).unwrap();
        let mut replies = replies(&out);
        replies.extend(self.settle());
        replies
    }

    /// Do the actions, and return the replies that come of it.
    fn settle(&mut self) -> Vec<(u16, Reply)> {
        loop {
            let actions = self.plumber.actions();
            if actions.is_empty() {
                break;
            }
            for action in actions {
                match action {
                    Action::Look(id) => match &mut self.looks {
                        Some(looks) => looks.push(id),
                        None => self.look(id),
                    },
                    Action::Kill(id) => self.killed.push(id),
                    Action::Run(id, args) => {
                        let args: Vec<_> =
                            args.into_iter().map(|arg| String::from_utf8(arg).unwrap()).collect();
                        self.runs.push((id, args.join(" ")));
                    }
                    Action::Show(text) => self.shown.push(text),
                }
            }
        }
        let mut out = vec![];
        self.server.answer(&mut self.plumber, &mut out);
        replies(&out)
    }

    /// Look as another process would, whose changes are its own.
    fn look(&mut self, id: u32) {
        let answer = self.answer_to(id);
        self.plumber.looked(id, &answer);
    }

    /// What a look at rules changes is made in a plumber of its own, from all rules so far.
    fn answer_to(&mut self, id: u32) -> Vec<u8> {
        let Task::Rules { text, line, is_new } = &self.plumber.jobs[&id].task else {
            return self.plumber.look(id, &mut self.files);
        };
        self.written.push((text.clone(), *line, *is_new));
        let mut copy = Plumber::new("ann", 7);
        let mut answer = vec![];
        for (text, line, is_new) in &self.written {
            let task = Task::Rules { text: text.clone(), line: *line, is_new: *is_new };
            let id = copy.begin(task);
            answer = copy.look(id, &mut self.files);
        }
        answer
    }

    fn tick(&mut self, now: u64) -> Vec<(u16, Reply)> {
        self.plumber.tick(now);
        self.settle()
    }

    fn walk(&mut self, fid: u32, path: &str) -> Reply {
        let names: Vec<_> = path.split('/').filter(|name| !name.is_empty()).collect();
        let names = Names::new(&names).unwrap();
        self.only(&T::Walk { fid: 0, newfid: fid, names })
    }

    fn open(&mut self, fid: u32, path: &str, mode: u8) -> Reply {
        match self.walk(fid, path) {
            Reply::Done => {}
            reply => return reply,
        }
        let reply = self.only(&T::Open { fid, mode });
        if reply != Reply::Done {
            self.only(&T::Clunk { fid });
        }
        reply
    }

    fn only(&mut self, request: &T) -> Reply {
        let mut replies = self.ask(1, request);
        assert_eq!(replies.len(), 1, "{replies:?}");
        replies.remove(0).1
    }

    fn close(&mut self, fid: u32) {
        assert_eq!(self.only(&T::Clunk { fid }), Reply::Done);
    }

    fn write(&mut self, tag: u16, fid: u32, data: &[u8]) -> Vec<(u16, Reply)> {
        self.ask(tag, &T::Write { fid, offset: 0, data })
    }

    fn read(&mut self, tag: u16, fid: u32, offset: u64, count: u32) -> Vec<(u16, Reply)> {
        self.ask(tag, &T::Read { fid, offset, count })
    }

    /// The data of the next message of the port that `fid` has open.
    fn next(&mut self, fid: u32) -> String {
        let Reply::Data(data) = self.only(&T::Read { fid, offset: 0, count: 8000 }) else {
            panic!("no data")
        };
        String::from_utf8(Message::unpack(&data).unwrap().data).unwrap()
    }

    /// What `cat path` prints.
    fn cat(&mut self, path: &str) -> String {
        assert_eq!(self.open(99, path, OREAD), Reply::Done);
        let mut text = vec![];
        loop {
            let offset = text.len() as u64;
            match self.only(&T::Read { fid: 99, offset, count: 100 }) {
                Reply::Data(data) if data.is_empty() => break,
                Reply::Data(data) => text.extend(data),
                reply => panic!("{reply:?}"),
            }
        }
        self.close(99);
        String::from_utf8(text).unwrap()
    }

    /// Send `data` as `plumb` does, and return what the write says.
    fn send(&mut self, data: &str) -> Reply {
        self.send_to("", data)
    }

    fn send_to(&mut self, dst: &str, data: &str) -> Reply {
        assert_eq!(self.open(98, "send", OWRITE), Reply::Done);
        let mut replies = self.write(1, 98, &packed(dst, data));
        assert_eq!(replies.len(), 1);
        self.close(98);
        replies.remove(0).1
    }
}

fn packed(dst: &str, data: &str) -> Vec<u8> {
    let message = Message {
        src: b"test".to_vec(),
        dst: dst.into(),
        wdir: b"/w".to_vec(),
        kind: b"text".to_vec(),
        data: data.into(),
        ..Message::default()
    };
    message.pack().unwrap()
}

fn replies(mut out: &[u8]) -> Vec<(u16, Reply)> {
    let mut replies = vec![];
    while !out.is_empty() {
        let (message, rest) = out.split_at(message_len(out).unwrap());
        out = rest;
        let (tag, reply) = R::decode(message).unwrap();
        let reply = match reply {
            R::Error { name } => Reply::Error(name.into()),
            R::Read { data } => Reply::Data(data.into()),
            R::Write { .. } => Reply::Wrote,
            _ => Reply::Done,
        };
        replies.push((tag, reply));
    }
    replies
}

#[test]
fn the_files_and_who_may_have_them() {
    let mut client = Client::new(RULES);
    let list = |client: &mut Client, path: &str| {
        assert_eq!(client.open(5, path, OREAD), Reply::Done);
        let Reply::Data(data) = client.only(&T::Read { fid: 5, offset: 0, count: 8000 }) else {
            panic!("no directory")
        };
        client.close(5);
        let (mut left, mut names) = (&data[..], vec![]);
        while !left.is_empty() {
            let (record, rest) = left.split_at(ninep::record_len(left).unwrap());
            let stat = Stat::decode(record).unwrap();
            assert_eq!((stat.uid, stat.mtime, stat.length), ("ann", 7, 0));
            names.push((stat.name.to_string(), stat.mode));
            left = rest;
        }
        names
    };
    let named = |names: &[(&str, u32)]| -> Vec<(String, u32)> {
        names.iter().map(|(name, mode)| (name.to_string(), *mode)).collect()
    };
    let root = [
        ("send", 0o200),
        ("rules", 0o600),
        ("trial", 0o600),
        ("log", 0o400),
        ("one", DMDIR | 0o500),
        ("edit", 0o400),
        ("man", 0o400),
        ("log2", 0o400),
    ];
    assert_eq!(list(&mut client, "/"), named(&root));
    let one = DMEXCL | 0o400;
    assert_eq!(list(&mut client, "one"), named(&[("edit", one), ("man", one), ("log2", one)]));
    assert_eq!(list(&mut client, "one/.."), named(&root));
    for (path, mode) in
        [("send", OREAD), ("log", OWRITE), ("edit", OWRITE), ("edit", OREAD | OTRUNC)]
    {
        assert_eq!(client.open(5, path, mode), error("permission denied"), "{path}");
    }
    for path in ["nothing", "one/send", "edit/x"] {
        assert_ne!(client.open(5, path, OREAD), Reply::Done, "{path}");
    }
    for (uname, aname, why) in
        [("bob", "", ERR_USER), ("none", "", ERR_USER), ("ann", "x", "there is no such tree")]
    {
        let attach = T::Attach { fid: 9, afid: NOFID, uname, aname };
        assert_eq!(client.only(&attach), error(why));
    }
}

/// Each open file of a port gets its own copy, in pieces if it wants, and nothing is started.
#[test]
fn messages_go_to_all_readers() {
    let mut client = Client::new(RULES);
    client.open(2, "edit", OREAD);
    client.open(3, "one/edit", OREAD);
    assert_eq!(client.open(4, "one/edit", OREAD), error(ERR_IN_USE));
    assert_eq!(client.open(4, "one/man", OREAD), Reply::Done);
    assert_eq!(client.read(20, 2, 0, 10), []);
    client.open(6, "send", OWRITE | OTRUNC);
    let message = packed("", "x.rs");
    assert_eq!(client.write(21, 6, &message[..9]), [(21, Reply::Wrote)]);
    let sent = packed("edit", "/w/x.rs");
    let replies = client.write(22, 6, &message[9..]);
    assert_eq!(replies, [(20, Reply::Data(sent[..10].to_vec())), (22, Reply::Wrote)]);
    let mut reader = Reader::default();
    assert_eq!(reader.read(&sent[..10]), Ok(None));
    assert_eq!(client.read(23, 2, 77, 0), [(23, Reply::Data(vec![]))]);
    assert_eq!(client.read(23, 2, 77, 8000), [(23, Reply::Data(sent[10..].to_vec()))]);
    assert_eq!(client.next(3), "/w/x.rs");
    assert_eq!(client.read(24, 3, 0, 10), []);
    assert_eq!(client.ask(25, &T::Clunk { fid: 3 }).len(), 2);
    assert_eq!(client.open(3, "one/edit", OREAD), Reply::Done);
    assert!(client.runs.is_empty());
}

#[test]
fn what_a_writer_is_told() {
    let mut client = Client::new(RULES);
    assert_eq!(client.send("nothing"), error(plumb::ERR_NO_RULE));
    assert_eq!(client.send_to("nowhere", "a"), error(ERR_NO_PORT));
    assert_eq!(client.send_to("edit", "a"), error(ERR_NO_READER));
    assert_eq!(client.send("quiet"), error(ERR_NO_READER));
    assert_eq!(client.send("ls(1)"), Reply::Wrote);
    client.open(2, "send", OWRITE);
    assert_eq!(client.write(5, 2, b""), [(5, error(ERR_EMPTY))]);
    let relative = b"a\n\nw\ntext\n\n1\nx";
    assert_eq!(client.write(5, 2, relative), [(5, error(plumb::ERR_RELATIVE))]);
    let mut more = packed("", "x.rs");
    more.push(b'a');
    assert_eq!(client.write(5, 2, &more), [(5, error(plumb::ERR_MORE))]);
    assert_eq!(client.write(5, 2, &packed("", "x.rs")), [(5, Reply::Wrote)]);
    let programs: Vec<_> = client.runs.iter().map(|(_, args)| &args[..]).collect();
    assert_eq!(programs, ["plumbman ls", "window acme"]);
    let log = client.cat("log");
    for line in ["rules: good", "nothing from test: no rule", "ls(1) from test: good"] {
        assert!(log.contains(line), "{log}");
    }
}

/// One program is started for a port, and gets all that came meanwhile.
#[test]
fn a_program_is_started_once() {
    let mut client = Client::new(RULES);
    assert_eq!([client.send("x.rs"), client.send("x.rs")], [Reply::Wrote, Reply::Wrote]);
    assert_eq!(client.send_to("edit", "a"), Reply::Wrote);
    assert_eq!(client.runs.len(), 1);
    client.plumber.ended(client.runs[0].0, "");
    assert_eq!(client.send("x.rs"), Reply::Wrote);
    assert_eq!(client.runs.len(), 1);
    client.open(2, "one/edit", OREAD);
    let got: Vec<_> = (0..4).map(|_| client.next(2)).collect();
    assert_eq!(got, ["/w/x.rs", "/w/x.rs", "a", "/w/x.rs"]);
    assert_eq!(client.read(9, 2, 0, 9), []);
    client.tick(KEPT_MAX + 1);
    client.plumber.ended(client.runs[0].0, "it broke");
    assert!(client.cat("log").contains("a program that was started: it broke"));
    assert!(client.shown.is_empty());
    assert_eq!(client.plumber.until(), None);
}

/// What is kept is lost after a time, or when the program fails, and then said.
#[test]
fn a_program_that_never_opens_its_port() {
    let mut client = Client::new(RULES);
    client.send("x.rs");
    assert_eq!(client.plumber.until(), Some(KEPT_MAX));
    client.tick(KEPT_MAX - 1);
    assert!(client.shown.is_empty());
    client.tick(KEPT_MAX);
    assert_eq!(client.shown, ["edit: 1 lost: nobody opened the port in time"]);
    client.send("x.rs");
    client.send("x.rs");
    assert_eq!(client.runs.len(), 2);
    client.plumber.ended(client.runs[0].0, "late");
    assert_eq!(client.settle(), []);
    client.plumber.ended(client.runs[1].0, "no window");
    client.settle();
    assert_eq!(client.shown[1..], ["edit: 2 lost: window: no window"]);
    client.send("ls(1)");
    client.plumber.ended(client.runs[2].0, "no page\n\u{1b}[2J");
    client.settle();
    assert_eq!(client.shown[2..], ["plumbman: no page\u{fffd}\u{fffd}[2J"]);
    client.open(2, "edit", OREAD);
    assert_eq!(client.read(9, 2, 0, 9), []);
}

/// What the last reader leaves is for the next, one that was begun from its start.
#[test]
fn what_is_left_unread() {
    let mut client = Client::new(RULES);
    client.open(2, "edit", OREAD);
    client.open(3, "edit", OREAD);
    client.send_to("edit", "one");
    client.send_to("edit", "two");
    client.close(3);
    client.read(9, 2, 0, 5);
    client.close(2);
    assert_eq!(client.plumber.until(), Some(KEPT_MAX));
    client.open(2, "edit", OREAD);
    assert_eq!([client.next(2), client.next(2)], ["one", "two"]);
    client.send_to("edit", "three");
    client.close(2);
    assert_eq!(client.send("x.rs"), Reply::Wrote);
    assert_eq!(client.runs.len(), 1);
    client.open(2, "edit", OREAD);
    assert_eq!([client.next(2), client.next(2)], ["three", "/w/x.rs"]);
    client.send_to("edit", "four");
    client.close(2);
    client.tick(KEPT_MAX);
    assert_eq!(client.shown.len(), 1);
}

/// A reader that doesn't read misses messages and holds up nobody.
#[test]
fn a_reader_that_reads_nothing() {
    let mut client = Client::new(RULES);
    client.open(2, "edit", OREAD);
    client.open(3, "edit", OREAD);
    for n in 0..40 {
        assert_eq!(client.send_to("edit", &format!("{n}")), Reply::Wrote);
        assert_eq!(client.next(3), format!("{n}"));
    }
    assert!(client.cat("log").contains("1 of 2 readers of the port missed a message"));
    client.close(3);
    assert_eq!(client.send_to("edit", "x"), error(ERR_FULL));
    let got: Vec<_> = (0..32).map(|_| client.next(2)).collect();
    assert_eq!((&got[0][..], &got[31][..]), ("0", "31"));
    client.close(2);
    client.send("x.rs");
    for _ in 1..32 {
        assert_eq!(client.send_to("edit", "x"), Reply::Wrote);
    }
    assert_eq!(client.send_to("edit", "x"), error(ERR_FULL));
}

/// The bytes that wait for readers have a limit over all of them.
#[test]
fn too_much_that_nobody_reads() {
    let mut client = Client::new(RULES);
    for fid in 10..14 {
        client.open(fid, "edit", OREAD);
    }
    client.open(2, "send", OWRITE);
    let message = packed("edit", &"x".repeat(60_000));
    let send = |client: &mut Client| {
        let mut replies = vec![];
        for piece in message.chunks(8000) {
            replies = client.write(5, 2, piece);
        }
        replies.remove(0).1
    };
    let sent = (0..32).filter(|_| send(&mut client) == Reply::Wrote).count();
    assert_eq!(sent, QUEUES_LEN_MAX.div_ceil(4 * message.len()));
    assert!(client.plumber.queues_len() <= QUEUES_LEN_MAX);
    assert_eq!(send(&mut client), error(ERR_FULL));
}

/// A look that hangs is ended, and the writer told, also when it never began.
#[test]
fn looks_that_hang() {
    let mut client = Client::new(RULES);
    client.looks = Some(vec![]);
    for fid in 10..16 {
        client.open(fid, "send", OWRITE);
        assert_eq!(client.write(fid as u16, fid, &packed("", "x.rs")), []);
    }
    let looks = client.looks.replace(vec![]).unwrap();
    assert_eq!(looks.len(), 4);
    assert_eq!(client.tick(LOOK_MAX - 1), []);
    let answer = client.answer_to(looks[0]);
    client.plumber.looked(looks[0], &answer);
    assert_eq!(client.settle(), [(10, Reply::Wrote)]);
    assert_eq!(client.looks.as_ref().unwrap().len(), 1);
    assert_eq!(client.plumber.until(), Some(LOOK_MAX));
    let late = |tag| (tag, error(ERR_LATE));
    assert_eq!(client.tick(LOOK_MAX), [late(11), late(12), late(13), late(14), late(15)]);
    assert_eq!(client.killed.len(), 4);
    for &id in &looks[1..] {
        client.plumber.looked(id, &answer);
    }
    assert_eq!(client.settle(), []);
    assert_eq!(client.runs.len(), 1);
    client.looks = Some(vec![]);
    assert_eq!(client.write(29, 10, &packed("", "x.rs")), []);
    assert_eq!(client.looks, Some(vec![]));
    assert_eq!(client.tick(2 * LOOK_MAX), [late(29)]);
    for id in core::mem::take(&mut client.killed) {
        client.plumber.gone(id);
    }
    assert_eq!(client.write(30, 11, &packed("", "x.rs")), []);
    let id = client.looks.replace(vec![]).unwrap()[0];
    client.plumber.looked(id, b"");
    assert_eq!(client.settle(), [(30, error(ERR_CHILD))]);
}

/// A write that nobody waits for any more has no effect.
#[test]
fn a_write_that_is_flushed() {
    let mut client = Client::new(RULES);
    client.looks = Some(vec![]);
    client.open(2, "send", OWRITE);
    for end in [T::Flush { oldtag: 7 }, T::Clunk { fid: 2 }] {
        assert_eq!(client.write(7, 2, &packed("", "x.rs")), []);
        let id = client.looks.replace(vec![]).unwrap()[0];
        let answer = client.answer_to(id);
        client.ask(8, &end);
        assert_eq!(client.killed.pop(), Some(id));
        client.plumber.looked(id, &answer);
        assert_eq!(client.settle(), []);
    }
    assert!(client.runs.is_empty());
    assert_eq!(client.plumber.until(), None);
}

#[test]
fn a_trial_starts_nothing() {
    let mut client = Client::new(RULES);
    client.open(2, "trial", ORDWR | OTRUNC);
    let cases = [
        ("x.rs", "/rules:1: fits\nto edit\nattr \ndata /w/x.rs\nclient window acme\n"),
        (
            "ls(1)",
            "/rules:2: doesn't fit\n/rules:8: fits\nto man\nattr \ndata ls(1)\nstart plumbman ls\n",
        ),
        (
            "y.rs",
            "/rules:3: no such file\n/rules:9: doesn't fit\n/rules:14: doesn't fit\n\
             no rule for this message\n",
        ),
    ];
    for (data, report) in cases {
        assert_eq!(client.write(5, 2, &packed("", data)), [(5, Reply::Wrote)]);
        let Reply::Data(read) = client.only(&T::Read { fid: 2, offset: 0, count: 8000 }) else {
            panic!("no report")
        };
        assert_eq!(String::from_utf8(read).unwrap(), report);
        let rest = T::Read { fid: 2, offset: report.len() as u64, count: 10 };
        assert_eq!(client.only(&rest), Reply::Data(vec![]));
    }
    assert!(client.runs.is_empty());
}

#[test]
fn rules_are_written() {
    let mut client = Client::new(RULES);
    let before = client.cat("rules");
    let wrote = |tag| [(tag, Reply::Wrote)];
    client.files.0.insert("/good".into(), "type is text\nplumb to new".into());
    client.files.0.insert("/bad".into(), "\ntype is text\nplumb too new\n".into());
    client.open(2, "rules", ORDWR | OTRUNC);
    assert_eq!(client.open(3, "rules", OWRITE), error(ERR_IN_USE));
    assert_eq!(client.open(3, "rules", OREAD), Reply::Done);
    assert_eq!(client.cat("rules"), before);
    assert_eq!(client.write(5, 2, b""), wrote(5));
    let why = format!("/bad:3: {}", plumb::ERR_VERB);
    assert_eq!(client.write(5, 2, b"include /bad\n"), [(5, error(&why))]);
    assert_eq!(
        client.write(5, 2, b"include /none\n"),
        [(5, error("rules:2: file does not exist"))]
    );
    assert_eq!(client.cat("rules"), before);
    assert_eq!(client.write(5, 2, b"include /good\n"), wrote(5));
    let ports = "plumb to edit\nplumb to man\nplumb to log2\nplumb to new\n";
    let new = format!("{ports}\ntype\tis\ttext\nplumb\tto\tnew\n\n");
    assert_eq!(client.cat("rules"), new);
    assert_eq!(client.write(5, 2, b"x=1\ndata is $x\nplumb "), wrote(5));
    assert_eq!(client.write(5, 2, b"to edit\n"), wrote(5));
    assert_eq!(client.cat("rules"), new);
    assert_eq!(client.write(5, 2, b"\ndata is $x\n"), wrote(5));
    let more = format!("{new}data\tis\t1\nplumb\tto\tedit\n\n");
    assert_eq!(client.cat("rules"), more);
    assert_eq!(
        client.write(5, 2, b"\n"),
        [(5, error(&format!("rules:8: {}", plumb::ERR_NO_ACTION)))]
    );
    assert_eq!(client.write(5, 2, b"data is $x\nplumb to more"), wrote(5));
    client.close(2);
    assert_eq!(client.open(2, "rules", OWRITE), Reply::Done);
    assert_eq!(client.write(5, 2, b"data is\n"), wrote(5));
    client.close(2);
    assert_eq!(client.shown, [format!("rules:1: {}", plumb::ERR_ARGUMENT)]);
    let rules = client.cat("rules");
    assert!(rules.ends_with("data\tis\t1\nplumb\tto\tmore\n\n"), "{rules}");
    assert!(rules.len() > more.len());
    assert_eq!(client.open(4, "new", OREAD), Reply::Done);
}

/// While the rest of a file of rules is read after its close, nobody else can write.
#[test]
fn rules_that_are_read_at_the_close() {
    let mut client = Client::new(RULES);
    client.looks = Some(vec![]);
    client.open(2, "rules", OWRITE | OTRUNC);
    client.write(5, 2, b"type is a\nplumb to p\n");
    client.close(2);
    assert_eq!(client.open(2, "rules", OWRITE), error(ERR_IN_USE));
    let id = client.looks.take().unwrap()[0];
    client.look(id);
    assert_eq!(client.open(2, "rules", OWRITE), Reply::Done);
    assert!(client.cat("rules").ends_with("type\tis\ta\nplumb\tto\tp\n\n"));
}

#[test]
fn limits_on_what_is_open_and_started() {
    let mut client = Client::new(RULES);
    for fid in 10..26 {
        assert_eq!(client.open(fid, "send", OWRITE), Reply::Done);
    }
    assert_eq!(client.open(26, "trial", ORDWR), error(ERR_BUSY));
    for fid in 30..62 {
        assert_eq!(client.open(fid, "man", OREAD), Reply::Done);
    }
    assert_eq!(client.open(62, "edit", OREAD), error(ERR_BUSY));
    let mut client = Client::new(RULES);
    for _ in 0..4 {
        assert_eq!(client.send("ls(1)"), Reply::Wrote);
    }
    assert_eq!(client.send("ls(1)"), error(ERR_STARTING));
    assert_eq!(client.send("x.rs"), error(ERR_STARTING));
    client.plumber.ended(client.runs[0].0, "");
    assert_eq!(client.send("ls(1)"), Reply::Wrote);
    client.tick(KEPT_MAX);
    assert_eq!(client.send("ls(1)"), Reply::Wrote);
    for _ in 0..200 {
        client.send("nothing");
    }
    assert_eq!(client.cat("log").lines().count(), 100);
}

/// An answer that is cut or damaged is none, and never one of another kind.
#[test]
fn answers() {
    let args = || Ok(vec![b"a".to_vec(), vec![], b"b\n1\n".to_vec()]);
    let message = b"\n\n".to_vec();
    for answer in [
        Answer::No("a\nb".into()),
        Answer::Report(b"\xff".to_vec()),
        Answer::Files(vec![]),
        Answer::Files(vec![("/a".into(), b"x".to_vec()), ("/b".into(), vec![])]),
        Answer::Fit { message: message.clone(), program: Program::None },
        Answer::Fit { message: message.clone(), program: Program::Start(args()) },
        Answer::Fit { message: message.clone(), program: Program::Client(args()) },
        Answer::Fit { message, program: Program::Client(Err(())) },
    ] {
        let packed = answer.pack();
        for len in 0..packed.len() {
            assert_ne!(Answer::parse(&packed[..len]).as_ref(), Some(&answer));
        }
        assert_eq!(Answer::parse(&packed), Some(answer));
    }
    for bad in ["", "1\n", "x\na", "-1\n", "3\nfoo", "18446744073709551615\na", "2\nno1\na1\nb"] {
        assert_eq!(Answer::parse(bad.as_bytes()), None, "{bad:?}");
    }
}

/// A look begins as soon as there is room, after a close, after a time, and after the end of one
/// that was killed.
#[test]
fn looks_that_wait_for_others() {
    let mut client = Client::new(RULES);
    client.looks = Some(vec![]);
    for fid in 10..16 {
        client.open(fid, "send", OWRITE);
        assert_eq!(client.write(fid as u16, fid, &packed("", "x.rs")), []);
    }
    client.looks = Some(vec![]);
    assert_eq!(client.ask(1, &T::Clunk { fid: 10 }).len(), 2);
    assert_eq!((client.looks.as_ref().unwrap().len(), client.killed.len()), (0, 1));
    client.plumber.gone(client.killed[0]);
    client.settle();
    assert_eq!(client.looks.as_ref().unwrap().len(), 1);
}

/// A look whose answer is taken just as its time runs out has ended by itself, and its place is free.
#[test]
fn looks_that_answer_at_the_last_moment() {
    let mut client = Client::new(RULES);
    let mut processes = Looks::default();
    for round in 1..=2 * LOOKS_MAX as u64 {
        client.looks = Some(vec![]);
        client.open(10, "send", OWRITE);
        assert_eq!(client.write(5, 10, &packed("", "x.rs")), []);
        let looks = client.looks.take().unwrap();
        assert_eq!(looks.len(), 1, "round {round}");
        let answer = client.answer_to(looks[0]);
        let token = processes.token();
        processes.add(looks[0], token, ());
        assert_eq!(processes.answered(token), Some((looks[0], ())));
        assert_eq!(client.tick(round * LOOK_MAX), [(5, error(ERR_LATE))]);
        assert_eq!(client.killed.pop(), Some(looks[0]));
        assert_eq!(processes.killed(looks[0], &mut client.plumber), None);
        client.plumber.looked(looks[0], &answer);
        assert_eq!(client.settle(), []);
        client.close(10);
    }
    assert!(client.runs.is_empty());
}

/// A token is of one process alone, however many others have begun and ended since.
#[test]
fn tokens_of_looks() {
    let mut plumber = Plumber::new("ann", 7);
    let mut looks = Looks::default();
    for id in 1..4 {
        let token = looks.token();
        looks.add(id, token, id);
    }
    let first = looks.token();
    looks.add(4, first, 4);
    for id in 5..700 {
        let token = looks.token();
        assert!(token >= 128);
        looks.add(id, token, id);
        assert_eq!(looks.answered(token), Some((id, id)));
        assert_eq!(looks.answered(token), None);
    }
    assert_eq!(looks.answered(first), Some((4, 4)));
    assert_eq!([1, 1, 4].map(|id| looks.killed(id, &mut plumber)), [Some(1), None, None]);
}

/// Each port has its own readers, and what one leaves is kept whoever has another open.
#[test]
fn ports_have_nothing_in_common() {
    let mut client = Client::new(RULES);
    client.open(2, "edit", OREAD);
    client.open(3, "man", OREAD);
    client.send_to("edit", "one");
    assert_eq!(client.read(9, 3, 0, 9), []);
    assert_eq!(client.next(2), "one");
    client.ask(8, &T::Flush { oldtag: 9 });
    client.send_to("man", "two");
    client.close(3);
    client.open(3, "man", OREAD);
    assert_eq!(client.next(3), "two");
}

/// Messages that are kept, and whom they are for, stay when there are new rules.
#[test]
fn new_rules_while_messages_wait() {
    let mut client = Client::new(RULES);
    client.send("x.rs");
    client.open(5, "rules", OWRITE | OTRUNC);
    assert_eq!(client.write(5, 5, b"type is text\nplumb to edit\n\n"), [(5, Reply::Wrote)]);
    client.open(2, "edit", OREAD);
    assert_eq!(client.next(2), "/w/x.rs");
    assert_eq!(client.plumber.until(), None);
}

/// Each trial reads what became of its own message, and nothing after one that is refused.
#[test]
fn trials_are_apart() {
    let mut client = Client::new(RULES);
    client.open(2, "trial", ORDWR);
    client.open(3, "trial", ORDWR);
    client.write(5, 2, &packed("", "x.rs"));
    client.write(5, 3, &packed("", "a\u{1b}[2J\nto \u{202e}x"));
    let read = |client: &mut Client, fid| {
        let Reply::Data(data) = client.only(&T::Read { fid, offset: 0, count: 8000 }) else {
            panic!("no report")
        };
        String::from_utf8(data).unwrap()
    };
    assert!(read(&mut client, 2).contains("to edit"));
    assert!(!read(&mut client, 3).contains("to edit"));
    client.write(5, 3, &packed("edit", "a\u{1b}[2J\nto \u{202e}x"));
    assert!(read(&mut client, 3).ends_with("data a\u{fffd}[2J\u{fffd}to \u{fffd}x\n"));
    assert_eq!(client.write(5, 2, b""), [(5, error(ERR_EMPTY))]);
    assert_ne!(client.write(5, 2, b"a\n\nw\ntext\n\n1\nx"), [(5, Reply::Wrote)]);
    assert_eq!(read(&mut client, 2), "");
}

/// A program that has opened its port counts no more, though it runs on.
#[test]
fn programs_that_have_opened_their_ports() {
    let mut client = Client::new(RULES);
    for _ in 0..6 {
        assert_eq!(client.send("x.rs"), Reply::Wrote);
        client.open(2, "edit", OREAD);
        client.next(2);
        client.close(2);
    }
    assert_eq!(client.runs.len(), 6);
}

/// What is kept for ports counts for the limit too.
#[test]
fn too_much_that_is_kept() {
    let rules = ["a", "b", "c"]
        .map(|port| format!("data is {port}\nplumb to {port}\nplumb client {port}\n\n"));
    let mut client = Client::new(&rules.concat());
    client.open(2, "send", OWRITE);
    let mut sent = 0;
    for port in ["a", "b", "c"] {
        client.send(port);
        let message = packed(port, &"y".repeat(60_000));
        for _ in 0..31 {
            let replies = message.chunks(8000).map(|piece| client.write(5, 2, piece)).last();
            sent += usize::from(replies.unwrap() == [(5, Reply::Wrote)]);
        }
    }
    assert!(client.plumber.queues_len() <= QUEUES_LEN_MAX);
    assert!((60..75).contains(&sent), "{sent}");
}

#[test]
fn a_file_of_rules_with_a_quote_in_its_name() {
    let mut client = Client::new(RULES);
    client.files.0.insert("/it's".into(), "type is text\nplumb to other\n".into());
    client.plumber.load("/it's");
    client.settle();
    assert!(client.shown.is_empty(), "{:?}", client.shown);
    assert_eq!(client.open(2, "other", OREAD), Reply::Done);
}

#[test]
fn a_message_without_a_directory() {
    let mut client = Client::new(RULES);
    client.open(2, "send", OWRITE);
    assert_eq!(client.write(5, 2, b"a\n\n\ntext\n\n5\nls(1)"), [(5, Reply::Wrote)]);
}

/// The tree that is mounted before `/mnt` has the root as `plumb`, and only that.
#[test]
fn the_tree_to_mount() {
    let mut client = Client::new(RULES);
    let attach = T::Attach { fid: 50, afid: NOFID, uname: "ann", aname: "mnt" };
    assert_eq!(client.only(&attach), Reply::Done);
    let walk = |client: &mut Client, newfid, names: &[&str]| {
        client.only(&T::Walk { fid: 50, newfid, names: Names::new(names).unwrap() })
    };
    assert_eq!(walk(&mut client, 51, &["plumb", "one", "edit"]), Reply::Done);
    assert_eq!(client.only(&T::Open { fid: 51, mode: OREAD }), Reply::Done);
    assert_eq!(client.open(52, "one/edit", OREAD), error(ERR_IN_USE));
    assert_eq!(walk(&mut client, 53, &["send"]), error("file does not exist"));
    assert_eq!(client.only(&T::Open { fid: 50, mode: OREAD }), Reply::Done);
    let Reply::Data(data) = client.only(&T::Read { fid: 50, offset: 0, count: 8000 }) else {
        panic!("no directory")
    };
    let stat = Stat::decode(&data).unwrap();
    assert_eq!((stat.name, stat.mode), ("plumb", DMDIR | 0o500));
    let of = |node| client.plumber.qid(node).path;
    assert_eq!(stat.qid.path, of(Node::Root));
    assert_ne!(of(Node::Outer), of(Node::Root));
}

#[test]
fn copies_of_the_rules_and_the_log_have_a_limit() {
    let mut client = Client::new(RULES);
    for fid in 10..26 {
        assert_eq!(
            client.open(fid, if fid % 2 == 0 { "log" } else { "rules" }, OREAD),
            Reply::Done
        );
    }
    assert_eq!(client.open(26, "log", OREAD), error(ERR_BUSY));
    assert_eq!(client.open(26, "rules", OREAD), error(ERR_BUSY));
}
