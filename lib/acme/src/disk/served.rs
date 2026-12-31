//! The files of the editor, as a program reads and writes them.

mod again;
mod hard;

use super::*;
use crate::commands::Action;
use crate::editor::Side;
use crate::events::QUEUE_MAX;
use crate::played::Player;
use crate::report::Request;
use crate::server::Server;
use crate::testalloc::with_large_allocations;
use crate::tests::{Random, rounds};
use ninep::msg::{NOFID, NOTAG, Names, ORDWR, OREAD, OWRITE, R, T, VERSION, message_len};

/// The size from which on allocations are to be fallible.
const LARGE: usize = 1 << 12;

const NOENT: &str = "file does not exist";
const GONE: &str = "window is gone";

/// What a request got.
#[derive(Clone, PartialEq, Eq, Debug)]
enum Reply {
    Error(String),
    Data(Vec<u8>),
    Stat(String, u64),
    Done,
}

impl Reply {
    fn of(reply: &R) -> Reply {
        match reply {
            R::Error { name } => Reply::Error((*name).into()),
            R::Read { data } => Reply::Data(data.to_vec()),
            R::Stat { stat } => {
                assert_eq!([stat.uid, stat.gid, stat.muid], ["none"; 3]);
                Reply::Stat(stat.name.into(), stat.length)
            }
            _ => Reply::Done,
        }
    }
}

/// The replies in `out`, each with its tag.
fn replies(mut out: &[u8]) -> Vec<(u16, Reply)> {
    let mut all = vec![];
    while !out.is_empty() {
        let (message, rest) = out.split_at(message_len(out).unwrap());
        let (tag, reply) = R::decode(message).unwrap();
        all.push((tag, Reply::of(&reply)));
        out = rest;
    }
    all
}

/// A user, and a program that has the files.
struct Client {
    user: User,
    server: Server,
    tag: u16,
    fid: u32,
    /// Whether the editor is to end.
    is_end: bool,
    /// How many large allocations each request may make.
    memory: usize,
}

/// The reply that a program must get at once.
fn only(mut replies: Vec<(u16, Reply)>, tag: u16) -> Reply {
    assert_eq!(replies.len(), 1, "{replies:?}");
    let (of, reply) = replies.remove(0);
    assert_eq!(of, tag);
    reply
}

fn text(reply: Reply) -> Result<String, String> {
    match reply {
        Reply::Data(data) => Ok(String::from_utf8(data).unwrap()),
        Reply::Error(why) => Err(why),
        reply => panic!("{reply:?}"),
    }
}

impl Client {
    fn new(user: User) -> Client {
        let mut client = Client {
            user,
            server: Server::new("none"),
            tag: 0,
            fid: 1,
            is_end: false,
            memory: usize::MAX,
        };
        let reply = client.ask_as(NOTAG, &T::Version { msize: 1 << 20, version: VERSION });
        assert_eq!(only(reply, NOTAG), Reply::Done);
        client.attach(0, "/w").unwrap();
        client
    }

    /// With one window, for the file `/d/f`.
    fn with_file(text: &str) -> (Client, WindowId) {
        let (user, id) = User::with_file(text);
        (Client::new(user), id)
    }

    fn send(&mut self, message: &[u8]) -> Result<Vec<(u16, Reply)>, &'static str> {
        let mut out = vec![];
        let User { session, disk } = &mut self.user;
        let request = || self.server.request(message, session, disk, &mut out);
        self.is_end |= with_large_allocations(self.memory, LARGE, request)?;
        Ok(replies(&out))
    }

    fn ask_as(&mut self, tag: u16, request: &T) -> Vec<(u16, Reply)> {
        let mut message = vec![0; request.encoded_len().unwrap()];
        request.encode(tag, &mut message).unwrap();
        self.send(&message).unwrap()
    }

    fn ask(&mut self, request: &T) -> Reply {
        self.tag += 1;
        let replies = self.ask_as(self.tag, request);
        only(replies, self.tag)
    }

    fn done(&mut self, request: &T) -> Result<(), String> {
        match self.ask(request) {
            Reply::Error(why) => Err(why),
            _ => Ok(()),
        }
    }

    fn attach(&mut self, fid: u32, aname: &str) -> Result<(), String> {
        self.done(&T::Attach { fid, afid: NOFID, uname: "none", aname })
    }

    /// A fid for `path`, by way of `acme`.
    fn walk(&mut self, path: &str) -> Result<u32, String> {
        self.fid += 1;
        let names: Vec<_> =
            ["acme"].into_iter().chain(path.split('/')).filter(|name| !name.is_empty()).collect();
        let newfid = self.fid;
        let names = Names::new(&names).unwrap();
        self.done(&T::Walk { fid: 0, newfid, names })?;
        let is_there = self.done(&T::Stat { fid: newfid });
        is_there.map(|()| newfid).map_err(|_| NOENT.into())
    }

    fn open(&mut self, path: &str, mode: u8) -> Result<u32, String> {
        let fid = self.walk(path)?;
        self.done(&T::Open { fid, mode }).map(|()| fid)
    }

    fn close(&mut self, fid: u32) {
        self.done(&T::Clunk { fid }).unwrap();
    }

    fn read_at(&mut self, fid: u32, offset: u64, count: u32) -> Result<String, String> {
        text(self.ask(&T::Read { fid, offset, count }))
    }

    fn read(&mut self, fid: u32) -> Result<String, String> {
        self.read_at(fid, 0, 8000)
    }

    fn write(&mut self, fid: u32, data: &str) -> Result<(), String> {
        self.done(&T::Write { fid, offset: 0, data: data.as_bytes() })
    }

    /// All that `cat path` prints.
    fn cat(&mut self, path: &str) -> Result<String, String> {
        let fid = self.open(path, OREAD)?;
        let mut all = String::new();
        loop {
            match self.read_at(fid, all.len() as u64, 1000)? {
                part if part.is_empty() => break,
                part => all += &part,
            }
        }
        self.close(fid);
        Ok(all)
    }

    /// What `echo -n data > path` does.
    fn echo(&mut self, data: &str, path: &str) -> Result<(), String> {
        let fid = self.open(path, OWRITE | ninep::msg::OTRUNC)?;
        let result = self.write(fid, data);
        self.close(fid);
        result
    }

    fn ctl(&mut self, id: WindowId, message: &str) -> Result<(), String> {
        self.echo(message, &format!("{}/ctl", id.0))
    }

    /// The names in a directory, read in parts.
    fn list(&mut self, path: &str) -> Vec<String> {
        let fid = self.open(path, OREAD).unwrap();
        let (mut names, mut offset) = (vec![], 0);
        loop {
            let Reply::Data(data) = self.ask(&T::Read { fid, offset, count: 150 }) else {
                panic!("no directory")
            };
            if data.is_empty() {
                break;
            }
            offset += data.len() as u64;
            let mut left = &data[..];
            while !left.is_empty() {
                let (record, rest) = left.split_at(ninep::record_len(left).unwrap());
                let stat = Stat::decode(record).unwrap();
                assert_eq!([stat.uid, stat.gid, stat.muid], ["none"; 3]);
                names.push(stat.name.into());
                left = rest;
            }
        }
        self.close(fid);
        names
    }

    fn type_all(&mut self, text: &str) {
        text.chars().for_each(|c| self.user.session.key(Key::Typed(c)));
    }

    /// Select a range with button 1, for what is typed.
    fn select(&mut self, id: WindowId, range: Range<usize>) {
        let body = TextId::Body(id);
        self.hold(&[(body, range.start, 0), (body, range.start, 1), (body, range.end, 1)]);
        self.click(body, range.end, 0);
    }

    /// Click a button at a place of a text.
    fn click(&mut self, text: TextId, at: usize, button: u32) -> bool {
        self.hold(&[(text, at, 0), (text, at, button), (text, at, 0)])
    }

    fn hold(&mut self, steps: &[(TextId, usize, u32)]) -> bool {
        steps.iter().fold(false, |is_end, &(text, at, buttons)| {
            let (x, y) = self.user.session.editor.spot(text, at).unwrap().unwrap();
            let pointer = Pointer { x, y, buttons, ms: 0 };
            self.user.session.mouse(pointer, &mut self.user.disk) | is_end
        })
    }

    /// Have replies come that waited for the user.
    fn answer(&mut self) -> Vec<(u16, Reply)> {
        let mut out = vec![];
        self.server.answer(&mut self.user.session, &mut self.user.disk, &mut out);
        replies(&out)
    }

    /// Commands that were to be started.
    fn started(&mut self) -> Vec<String> {
        let actions = core::iter::from_fn(|| self.user.session.next_action());
        let commands = actions.filter_map(|action| match action {
            Action::Start { request, .. } => {
                let (id, len) = Request::head(request.first_chunk().unwrap());
                let bytes = &request[request.len() - len..];
                Some(Request::parse(id, bytes).unwrap().command.into())
            }
            Action::Kill { .. } => None,
        });
        commands.collect()
    }
}

#[test]
fn directories_list_what_can_be_walked_to() {
    let (mut client, id) = Client::with_file("one\n");
    let own = format!("{}", id.0);
    let shared = ["acme", "cons", "consctl", "index", "label", "new"];
    assert_eq!(client.list(""), [&shared[..], &[&own]].concat());
    let files = ["addr", "body", "ctl", "data", "errors", "event", "tag", "xdata"];
    assert_eq!(client.list(&own), files);
    assert_eq!(client.list("new"), files);
    assert_eq!(client.list("acme"), [""; 0]);
    for name in files {
        for dir in ["new", &own] {
            client.walk(&format!("{dir}/{name}")).unwrap();
        }
    }
    client.walk(&format!("{own}/../../wsys/new/../{own}/body")).unwrap();
    client.walk("../../acme/index").unwrap();
    for path in ["99", "0", "01", "+2", "none", "new/none", "acme/none", "index/x", "2/body/x"] {
        assert_eq!(client.walk(path), Err(NOENT.into()), "{path}");
    }
    assert_eq!(client.user.names(), ["/d/f"]);
}

#[test]
fn files_are_open_only_for_what_they_can_do() {
    let (mut client, id) = Client::with_file("one\n");
    let denied = || Err("permission denied".into());
    let not_open = "fid not open for that";
    for path in ["index", "consctl", "", "new", "acme"] {
        assert_eq!(client.open(path, OWRITE), denied(), "{path}");
        assert_eq!(client.open(path, ORDWR), denied(), "{path}");
        client.open(path, OREAD).unwrap();
    }
    assert_eq!(client.open(&format!("{}/errors", id.0), OREAD), denied());
    assert_eq!(client.open("new/errors", OREAD), denied());
    let body = client.open(&format!("{}/body", id.0), OREAD).unwrap();
    assert_eq!(client.write(body, "x"), Err(not_open.into()));
    client.done(&T::Remove { fid: body }).unwrap_err();
    assert_eq!(client.read(body), Err("unknown fid".into()));
    let body = client.walk(&format!("{}/body", id.0)).unwrap();
    assert_eq!(client.read(body), Err(not_open.into()));
    assert_eq!(client.cat("consctl").unwrap(), "");
    assert_eq!(client.cat("label").unwrap(), "");
    assert_eq!(client.cat("cons").unwrap(), "");
    client.echo("name", "label").unwrap();
    assert_eq!(client.user.names(), ["/d/f"]);
}

/// To look for a file in `new` makes no window, and to open one does each time.
#[test]
fn a_window_is_made_when_a_file_of_a_new_one_is_opened() {
    let (mut client, first) = Client::with_file("one\n");
    let fid = client.walk("new/body").unwrap();
    assert_eq!(client.user.names().len(), 1);
    client.done(&T::Open { fid, mode: OWRITE }).unwrap();
    client.write(fid, "some text\n").unwrap();
    let id = WindowId(first.0 + 1);
    assert_eq!(client.user.body(id), "some text\n");
    let ctl = client.open("new/ctl", ORDWR).unwrap();
    let said = client.read(ctl).unwrap();
    assert_eq!(said[..12], format!("{:>11} ", id.0 + 1));
    assert_eq!(client.user.names().len(), 3);
}

#[test]
fn writes_to_body_and_tag_go_to_the_end() {
    let (mut client, id) = Client::with_file("one\n");
    client.echo("twö\n", &format!("{}/body", id.0)).unwrap();
    client.echo(" Mine", &format!("{}/tag", id.0)).unwrap();
    assert_eq!(client.user.body(id), "one\ntwö\n");
    let tag = client.user.text(TextId::Tag(id));
    assert!(tag.ends_with("| Look  Mine"), "{tag}");
    assert_eq!(client.cat(&format!("{}/tag", id.0)), Ok(tag));
    let body = client.open(&format!("{}/body", id.0), OREAD).unwrap();
    assert_eq!(client.read_at(body, 5, 1).unwrap(), "w");
    let half = client.ask(&T::Read { fid: body, offset: 7, count: 5 });
    assert_eq!(half, Reply::Data(b"\xb6\n".to_vec()));
    assert_eq!(client.read_at(body, u64::MAX, 5).unwrap(), "");
    assert!(client.user.is_unsaved(id));
    client.user.run(id, "Undo");
    assert_eq!(client.user.body(id), "one\n");
}

/// The rest of a character may come with the next write, or never.
#[test]
fn characters_are_put_together_from_two_writes() {
    let (mut client, id) = Client::with_file("");
    let body = client.open(&format!("{}/body", id.0), OWRITE).unwrap();
    for data in [&b"a\xe2"[..], b"\x82", b"\xacb\xe2"] {
        client.done(&T::Write { fid: body, offset: 0, data }).unwrap();
    }
    assert_eq!(client.user.body(id), "a€b");
    client.close(body);
    let text = client.user.session.editor.text(TextId::Body(id)).unwrap();
    assert_eq!(text.slices(0..text.len()).concat(), b"a\xe2\x82\xacb\xe2");
}

#[test]
fn data_is_read_and_written_at_the_address() {
    let (mut client, id) = Client::with_file("one\ntwö\nthree\n");
    let dir = format!("{}", id.0);
    assert_eq!(client.cat(&format!("{dir}/addr")).unwrap(), format!("{:>11} {:>11} ", 0, 0));
    client.echo("2", &format!("{dir}/addr")).unwrap();
    assert_eq!(client.cat(&format!("{dir}/addr")).unwrap(), format!("{:>11} {:>11} ", 4, 8));
    let xdata = client.open(&format!("{dir}/xdata"), OREAD).unwrap();
    assert_eq!(client.read_at(xdata, 0, 3).unwrap(), "tw");
    assert_eq!(client.read_at(xdata, 7, 100).unwrap(), "");
    client.echo("2", &format!("{dir}/addr")).unwrap();
    let data = client.open(&format!("{dir}/data"), ORDWR).unwrap();
    assert_eq!(client.read_at(data, 0, 4).unwrap(), "twö");
    assert_eq!(client.read_at(data, 0, 100).unwrap(), "\nthree\n");
    client.echo("/wö/\n", &format!("{dir}/addr")).unwrap();
    assert_eq!(client.read_at(data, 0, 2).unwrap(), "w");
    assert_eq!(client.read_at(data, 0, 1), Err("count too small for a character".into()));
    client.echo("/one/", &format!("{dir}/addr")).unwrap();
    client.write(data, "1").unwrap();
    client.write(data, "2").unwrap();
    assert_eq!(client.user.body(id), "12\ntwö\nthree\n");
    assert_eq!(client.cat(&format!("{dir}/addr")).unwrap(), format!("{:>11} {:>11} ", 2, 2));
    assert_eq!(client.user.session.editor.selection(TextId::Body(id)), Ok(0..0));
    for (address, why) in [("/none/", "no match for regexp"), ("99", "address out of range")] {
        assert!(client.echo(address, &format!("{dir}/addr")).is_err(), "{why}");
    }
    for address in ["2 x", "", "2,x/", "("] {
        let result = client.echo(address, &format!("{dir}/addr"));
        assert!(address.is_empty() || result.is_err(), "{address}");
    }
    assert_eq!(client.cat(&format!("{dir}/addr")).unwrap(), format!("{:>11} {:>11} ", 2, 2));
}

/// A write of nothing to the data takes away the text at the address, and one to the body or the tag
/// changes nothing.
#[test]
fn a_write_of_nothing_deletes_at_the_address() {
    for name in ["data", "xdata"] {
        let (mut client, id) = Client::with_file("one two three\n");
        client.echo("/two /", &format!("{}/addr", id.0)).unwrap();
        for other in ["body", "tag"] {
            let fid = client.open(&format!("{}/{other}", id.0), OWRITE).unwrap();
            client.write(fid, "").unwrap();
        }
        assert_eq!(client.user.body(id), "one two three\n");
        let fid = client.open(&format!("{}/{name}", id.0), OWRITE).unwrap();
        client.write(fid, "").unwrap();
        assert_eq!(client.user.body(id), "one three\n", "{name}");
    }
}

/// The address moves with its text, and with a second window when the first is closed.
#[test]
fn the_address_stays_at_its_text() {
    let (mut client, id) = Client::with_file("one\ntwo\n");
    let addr = format!("{}/addr", id.0);
    client.echo("2", &addr).unwrap();
    client.user.session.editor.change(TextId::Body(id), 0..0, b"zero\n").unwrap();
    assert_eq!(client.cat(&addr).unwrap(), format!("{:>11} {:>11} ", 9, 13));
    client.user.run(id, "Zerox");
    let twin = client.user.session.editor.windows().max_by_key(|id| id.0).unwrap();
    client.echo("1", &format!("{}/addr", twin.0)).unwrap();
    client.ctl(id, "delete").unwrap();
    let addr = format!("{}/addr", twin.0);
    assert_eq!(client.cat(&addr).unwrap(), format!("{:>11} {:>11} ", 0, 5));
}

#[test]
fn searches_are_in_the_limit() {
    let (mut client, id) = Client::with_file("a\nb\na\nb\na\n");
    let dir = format!("{}", id.0);
    let ctl = client.open(&format!("{dir}/ctl"), ORDWR).unwrap();
    let find = |client: &mut Client, address: &str| {
        client.echo(address, &format!("{dir}/addr")).map(|()| {
            let said = client.cat(&format!("{dir}/addr")).unwrap();
            let mut numbers = said.split_whitespace().map(|n| n.parse::<usize>().unwrap());
            (numbers.next().unwrap(), numbers.next().unwrap())
        })
    };
    find(&mut client, "2,4").unwrap();
    client.write(ctl, "limit=addr").unwrap();
    assert_eq!(find(&mut client, "0/a/"), Ok((4, 5)));
    assert_eq!(find(&mut client, "/a/"), Ok((4, 5)));
    client.close(ctl);
    assert_eq!(find(&mut client, "/a/"), Ok((4, 5)));
    let ctl = client.open(&format!("{dir}/ctl"), ORDWR).unwrap();
    assert_eq!(find(&mut client, "/a/"), Ok((8, 9)));
    client.close(ctl);
}

#[test]
fn ctl_and_index_say_what_a_window_is() {
    let (mut client, id) = Client::with_file("twö\n");
    client.user.disk.put("/d/", 0o755, b"");
    client.user.session.open(".", &mut client.user.disk);
    let dir = client.user.session.editor.windows().last().unwrap();
    client.user.edit(id, "twö!\n");
    let numbers = |id: WindowId, tag: &str, body: usize, is_dir: u8, is_unsaved: u8| {
        let tag = tag.chars().count();
        format!("{:>11} {tag:>11} {body:>11} {is_dir:>11} {is_unsaved:>11} ", id.0)
    };
    let tags = [id, dir].map(|id| client.user.text(TextId::Tag(id)));
    let body = client.user.body(dir).chars().count();
    let said = [numbers(id, &tags[0], 5, 0, 1), numbers(dir, &tags[1], body, 1, 0)];
    let index = format!("{}{}\n{}{}\n", said[0], tags[0], said[1], tags[1]);
    assert_eq!(client.cat("index").unwrap(), index);
    let ctl = client.cat(&format!("{}/ctl", id.0)).unwrap();
    let rest = ctl.strip_prefix(&said[0]).unwrap();
    let rest: Vec<_> = rest.split_whitespace().collect();
    assert_eq!(rest[1..], ["fixed", "80"]);
    assert!(rest[0].parse::<usize>().unwrap() > 100);
    client.echo("\nmore", &format!("{}/tag", id.0)).unwrap();
    let index = client.cat("index").unwrap();
    assert_eq!(index.lines().next().unwrap()[60..], tags[0]);
    assert!(!index.contains("more"));
}

/// Of two windows with one text the index has the one that was used last.
#[test]
fn the_index_has_each_text_once() {
    let (mut client, id) = Client::with_file("one\n");
    client.user.run(id, "Zerox");
    let twin = client.user.session.editor.windows().max_by_key(|id| id.0).unwrap();
    for used in [id, twin, id] {
        client.user.session.editor.select(TextId::Body(used), 0..1).unwrap();
        let index = client.cat("index").unwrap();
        assert_eq!(index.lines().count(), 1);
        assert_eq!(index[..12], format!("{:>11} ", used.0));
    }
}

#[test]
fn ctl_does_what_its_messages_say() {
    let (mut client, id) = Client::with_file("one\ntwo\n");
    let body = TextId::Body(id);
    client.echo("2", &format!("{}/addr", id.0)).unwrap();
    client.ctl(id, "dot=addr\n").unwrap();
    assert_eq!(client.user.session.editor.selection(body), Ok(4..8));
    client.user.session.editor.select(body, 0..3).unwrap();
    client.ctl(id, "addr=dot\nshow\n").unwrap();
    assert_eq!(client.cat(&format!("{}/addr", id.0)).unwrap(), format!("{:>11} {:>11} ", 0, 3));
    client.ctl(id, "dirty").unwrap();
    assert!(client.user.is_unsaved(id));
    client.ctl(id, "clean").unwrap();
    assert!(!client.user.is_unsaved(id));
    client.echo(" Mine", &format!("{}/tag", id.0)).unwrap();
    client.ctl(id, "cleartag").unwrap();
    assert_eq!(client.user.text(TextId::Tag(id)), "/d/f Del Snarf |");
    client.ctl(id, "name /d/other\nname").unwrap_err();
    assert_eq!(client.user.name(id), "/d/other");
    for wrong in ["name a b", "name \u{1}", "nonsense", "clean x", "font x", "\0"] {
        assert!(client.ctl(id, wrong).is_err(), "{wrong}");
    }
    assert_eq!(client.user.name(id), "/d/other");
}

#[test]
fn ctl_puts_and_gets_and_says_what_goes_wrong() {
    let (mut client, id) = Client::with_file("one\n");
    client.echo("two\n", &format!("{}/body", id.0)).unwrap();
    assert!(client.ctl(id, "get").is_err());
    client.ctl(id, "put").unwrap();
    assert_eq!(client.user.disk.said("/d/f"), "one\ntwo\n");
    client.user.disk.put("/d/f", 0o644, b"other\n");
    client.ctl(id, "get").unwrap();
    assert_eq!(client.user.body(id), "other\n");
    client.user.disk.faults = vec![("read /d/f", "no such luck")];
    assert_eq!(client.ctl(id, "get"), Err("no such luck".into()));
    client.echo("x", &format!("{}/body", id.0)).unwrap();
    assert!(client.ctl(id, "del").is_err());
    assert_eq!(client.user.names().len(), 1);
    client.ctl(id, "del").unwrap();
    assert_eq!(client.user.names().len(), 0);
    assert_eq!(client.user.errors("/d"), "");
}

#[test]
fn without_a_menu_the_tag_has_none() {
    let (mut client, id) = Client::with_file("one\n");
    let tag = TextId::Tag(id);
    client.ctl(id, "nomenu").unwrap();
    client.echo("x", &format!("{}/body", id.0)).unwrap();
    assert!(client.user.text(tag).starts_with("/d/f Del Snarf |"));
    client.ctl(id, "menu").unwrap();
    assert!(client.user.text(tag).starts_with("/d/f Del Snarf Undo Put |"));
}

/// Directories and windows for messages have no menu until a program says so.
#[test]
fn only_a_text_that_is_to_be_saved_begins_with_a_menu() {
    let (mut client, id) = Client::with_file("one\n");
    client.user.disk.put("/d/", 0o755, b"");
    client.user.session.open(".", &mut client.user.disk);
    let dir = client.user.session.editor.windows().last().unwrap();
    client.echo("wrong\n", &format!("{}/errors", id.0)).unwrap();
    let errors = client.user.session.editor.windows().max_by_key(|id| id.0).unwrap();
    assert_ne!(dir, errors);
    for window in [dir, errors] {
        client.echo("x", &format!("{}/body", window.0)).unwrap();
        let tag = client.user.text(TextId::Tag(window));
        assert!(tag.contains(" Del Snarf |"), "{tag}");
        client.ctl(window, "menu").unwrap();
        let tag = client.user.text(TextId::Tag(window));
        assert!(tag.contains(" Del Snarf Undo |"), "{tag}");
    }
}

/// Each write can be undone, or all between `nomark` and `mark` together.
#[test]
fn writes_are_undone_one_by_one_or_together() {
    let (mut client, id) = Client::with_file("");
    let body = format!("{}/body", id.0);
    client.echo("a", &body).unwrap();
    client.echo("b", &body).unwrap();
    client.ctl(id, "nomark").unwrap();
    client.echo("c", &body).unwrap();
    client.echo("d", &body).unwrap();
    client.ctl(id, "mark").unwrap();
    client.echo("e", &body).unwrap();
    for left in ["abcd", "ab", "a", ""] {
        client.user.run(id, "Undo");
        assert_eq!(client.user.body(id), left);
    }
}

#[test]
fn what_is_written_is_in_sight_unless_the_program_says_no() {
    let (mut client, id) = Client::with_file("");
    let (body, end) = (TextId::Body(id), format!("{}/body", id.0));
    let lines = "line\n".repeat(200);
    client.echo(&lines, &end).unwrap();
    let is_seen =
        |client: &Client, at| client.user.session.editor.spot(body, at).unwrap().is_some();
    assert!(is_seen(&client, 1000) && !is_seen(&client, 0));
    client.ctl(id, "noscroll").unwrap();
    client.echo(&lines, &end).unwrap();
    assert!(!is_seen(&client, 2000));
    client.echo("0", &format!("{}/addr", id.0)).unwrap();
    client.ctl(id, "dot=addr").unwrap();
    assert!(!is_seen(&client, 0));
    client.ctl(id, "show").unwrap();
    assert!(is_seen(&client, 0));
    client.ctl(id, "scroll").unwrap();
    client.echo("x", &end).unwrap();
    assert!(is_seen(&client, 2001));
}

#[test]
fn errors_and_cons_go_to_the_windows_for_messages() {
    let (mut client, id) = Client::with_file("one\n");
    let errors = client.open(&format!("{}/errors", id.0), OWRITE).unwrap();
    assert_eq!(client.user.names().len(), 1);
    client.write(errors, "wrong\n").unwrap();
    client.echo("said\n", "cons").unwrap();
    client.attach(1000, "").unwrap();
    let names = Names::new(&["wsys", "cons"]).unwrap();
    client.done(&T::Walk { fid: 1000, newfid: 1001, names }).unwrap();
    client.done(&T::Open { fid: 1001, mode: OWRITE }).unwrap();
    client.write(1001, "own\n").unwrap();
    assert_eq!(client.user.errors("/d"), "wrong\nown\n");
    assert_eq!(client.user.errors("/w"), "said\n");
}

/// The files are for the user who runs the editor.
#[test]
fn an_attach_of_another_user_is_refused() {
    let (mut client, _) = Client::with_file("text");
    for uname in ["ann", ""] {
        let attach = T::Attach { fid: 9, afid: NOFID, uname, aname: "" };
        assert_eq!(client.done(&attach), Err("permission denied".into()));
    }
    client.attach(9, "").unwrap();
}

#[test]
fn an_attach_is_for_a_directory() {
    let mut client = Client::new(User::new(&[]));
    for (fid, aname) in [(1, "x"), (2, " "), (3, "./x")] {
        assert_eq!(client.attach(fid, aname), Err("bad attach specifier".into()));
    }
    assert_eq!(client.attach(0, ""), Err("fid in use".into()));
    let auth = T::Attach { fid: 5, afid: 6, uname: "none", aname: "" };
    assert_eq!(client.done(&auth), Err("authentication not required".into()));
}

#[test]
fn typing_and_writes_are_events() {
    let (mut client, id) = Client::with_file("one\ntwo\n");
    let dir = format!("{}", id.0);
    let event = client.open(&format!("{dir}/event"), ORDWR).unwrap();
    client.select(id, 0..3);
    client.type_all("ö");
    let said = "KD0 3 0 0 \nKI0 1 0 1 ö\nKi15 24 0 9 Undo Put \n";
    assert_eq!(client.read(event).unwrap(), said);
    client.echo("x\n", &format!("{dir}/body")).unwrap();
    client.echo("y", &format!("{dir}/tag")).unwrap();
    let len = client.user.text(TextId::Tag(id)).len();
    let said = format!("EI6 8 0 2 x\n\nEi{} {len} 0 1 y\n", len - 1);
    assert_eq!(client.read(event).unwrap(), said);
    client.echo("2", &format!("{dir}/addr")).unwrap();
    client.echo("", &format!("{dir}/data")).unwrap();
    client.echo("z", &format!("{dir}/data")).unwrap();
    assert_eq!(client.read(event).unwrap(), "FD2 6 0 0 \nFI2 3 0 1 z\n");
    client.echo(&"é".repeat(255), &format!("{dir}/body")).unwrap();
    client.echo(&"é".repeat(256), &format!("{dir}/body")).unwrap();
    let said = format!("EI5 260 0 255 {}\nEI260 516 0 0 \n", "é".repeat(255));
    assert_eq!(client.read(event).unwrap(), said);
}

/// A click has a second message for what it stands for, and nothing is done.
#[test]
fn buttons_are_events_while_a_program_reads_them() {
    let (mut client, id) = Client::with_file("ls -l Del f:2 none\n");
    let body = TextId::Body(id);
    let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
    client.click(body, 1, 2);
    client.click(body, 7, 2);
    client.click(body, 10, 4);
    client.click(body, 16, 4);
    client.click(body, 19, 2);
    client.hold(&[(body, 0, 0), (body, 0, 2), (body, 5, 2), (body, 5, 0)]);
    let said = ["MX1 1 2 0 ", "MX0 2 0 2 ls", "MX7 7 3 0 ", "MX6 9 0 3 Del", "ML10 10 7 0 "]
        .into_iter()
        .chain(["ML10 13 0 3 f:2", "ML16 16 3 0 ", "ML14 18 0 4 none", "MX0 5 0 5 ls -l"]);
    let said: String = said.map(|line| format!("{line}\n")).collect();
    assert_eq!(client.read(event).unwrap(), said);
    assert_eq!(client.user.names(), ["/d/f"]);
    assert!(client.started().is_empty());
    client.close(event);
    client.click(body, 1, 2);
    assert_eq!(client.started(), ["ls"]);
}

/// The argument and where it is come after the command, and a click written back has it again.
#[test]
fn an_argument_is_an_event_of_its_own() {
    let (mut client, id) = Client::with_file("ls\n/d x\n");
    let body = TextId::Body(id);
    let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
    client.user.session.editor.select(body, 3..5).unwrap();
    let steps = [0, 2, 3, 2, 0].map(|buttons| (body, 1, buttons));
    client.hold(&steps);
    let said = "MX1 1 10 0 \nMX0 2 0 2 ls\nMX0 0 0 2 /d\nMX0 0 0 10 /d/f:#3,#5\n";
    assert_eq!(client.read(event).unwrap(), said);
    client.write(event, "MX1 1\n").unwrap();
    client.write(event, "MX1 1\n").unwrap();
    assert_eq!(client.started(), ["ls '/d'", "ls"]);
}

/// What the program doesn't want it writes back, and that is done as the buttons do it.
#[test]
fn events_that_are_written_back_are_done() {
    let (mut client, id) = Client::with_file("Zerox f:2 Exit\ntwo\n");
    client.user.disk.put("/d/g", 0o644, b"");
    let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
    client.write(event, "MX0 5\n").unwrap();
    assert_eq!(client.user.names(), ["/d/f", "/d/f"]);
    client.write(event, "ML7 7").unwrap();
    assert_eq!(client.user.session.editor.selection(TextId::Body(id)), Ok(15..19));
    let tag = client.user.text(TextId::Tag(id));
    let del = tag.find("Snarf").unwrap();
    client.write(event, &format!("Kx{del} {}\n", del + 5)).unwrap();
    for wrong in ["X0 5", "MX5 0", "MX0", "MX0 5 0 0 ", "MZ0 5", "QX0 5", "MX0 99", "MI0 1", "é"] {
        assert!(client.write(event, wrong).is_err(), "{wrong}");
    }
    client.write(event, "MX18446744073709551615 18446744073709551615\n").unwrap_err();
    assert!(!client.is_end);
    client.write(event, "MX10 14\n").unwrap();
    assert!(client.is_end);
    client.is_end = false;
    client.write(event, "ML7 7").unwrap();
    assert!(!client.is_end);
}

#[test]
fn the_events_of_a_window_have_one_reader() {
    let (mut client, id) = Client::with_file("");
    let path = format!("{}/event", id.0);
    let event = client.open(&path, OREAD).unwrap();
    assert_eq!(client.open(&path, OREAD), Err("file in use".into()));
    let other = client.open(&path, OWRITE).unwrap();
    client.close(other);
    client.type_all("");
    client.close(event);
    client.open(&path, ORDWR).unwrap();
}

/// Both windows of a text have what is typed in one, and only that one the change of its tag.
#[test]
fn both_windows_of_a_text_have_its_events() {
    let (mut client, id) = Client::with_file("");
    client.user.run(id, "Zerox");
    let twin = client.user.session.editor.windows().max_by_key(|id| id.0).unwrap();
    let events = [id, twin].map(|id| client.open(&format!("{}/event", id.0), OREAD).unwrap());
    client.echo("x", &format!("{}/body", id.0)).unwrap();
    for event in events {
        let said = client.read(event).unwrap();
        assert!(said.starts_with("EI0 1 0 1 x\nEi"), "{said}");
    }
    client.echo("y", &format!("{}/tag", id.0)).unwrap();
    assert!(client.read(events[0]).unwrap().ends_with(" 0 1 y\n"));
    let request = T::Read { fid: events[1], offset: 0, count: 10 };
    assert_eq!(client.ask_as(700, &request), []);
}

/// What no file here can do is refused, and leaves the fids as they were.  A wstat that changes
/// nothing can be done.
#[test]
fn what_the_files_cannot_do_is_refused() {
    let (mut client, _) = Client::with_file("");
    let refused = |client: &mut Client, request: &T, why: &str| {
        assert_eq!(client.ask(request), Reply::Error(why.into()), "{request:?}");
    };
    let auth = T::Auth { afid: 90, uname: "none", aname: "" };
    refused(&mut client, &auth, "authentication not required");
    refused(&mut client, &T::Clunk { fid: 90 }, "unknown fid");
    let create = T::Create { fid: 0, name: "new", perm: 0o644, mode: OREAD };
    refused(&mut client, &create, "permission denied");
    let wanted = Stat { name: "other", ..Stat::unchanged() };
    refused(&mut client, &T::Wstat { fid: 0, stat: wanted }, "permission denied");
    let nothing = |fid| T::Wstat { fid, stat: Stat::unchanged() };
    assert_eq!(client.ask(&nothing(0)), Reply::Done);
    refused(&mut client, &nothing(90), "unknown fid");
    let index = client.open("index", OREAD).unwrap();
    refused(&mut client, &T::Open { fid: index, mode: OREAD }, "fid already open");
    fn walk<'a>(fid: u32, newfid: u32, names: &[&'a str]) -> T<'a> {
        T::Walk { fid, newfid, names: Names::new(names).unwrap() }
    }
    let names = ["acme", "nothing"];
    assert_eq!(client.ask(&walk(0, 91, &names)), Reply::Done);
    refused(&mut client, &T::Stat { fid: 91 }, "unknown fid");
    refused(&mut client, &walk(0, 91, &names[1..]), "file does not exist");
    refused(&mut client, &walk(0, index, &names[..1]), "fid in use");
    refused(&mut client, &walk(index, 91, &[]), "fid already open");
    client.read(index).unwrap();
}

/// Only a version may have no tag, and it starts again: no fid is left and no read is answered.
/// One that isn't known starts nothing.
#[test]
fn a_version_is_first_and_alone_without_a_tag() {
    let (mut client, id) = Client::with_file("");
    client.select(id, 0..0);
    for request in [T::Stat { fid: 0 }, T::Flush { oldtag: 1 }, T::Clunk { fid: 0 }] {
        let bad = Reply::Error("bad tag".into());
        assert_eq!(client.ask_as(NOTAG, &request), [(NOTAG, bad)]);
    }
    let event = client.open(&format!("{}/event", id.0), OREAD).unwrap();
    assert_eq!(client.ask_as(700, &T::Read { fid: event, offset: 0, count: 5 }), []);
    let mut version = |msize, version| {
        let mut message = [0; 64];
        let len = T::Version { msize, version }.encode(NOTAG, &mut message).unwrap();
        let (mut out, User { session, disk }) = (vec![], &mut client.user);
        client.server.request(&message[..len], session, disk, &mut out).unwrap();
        match R::decode(&out).unwrap() {
            (NOTAG, R::Version { msize, version }) => Ok((msize, String::from(version))),
            (NOTAG, R::Error { name }) => Err(String::from(name)),
            reply => panic!("{reply:?}"),
        }
    };
    assert!(matches!(version(8192, "9P1999"), Ok((_, version)) if version == "unknown"));
    assert_eq!(client.attach(1, ""), Err("no version agreed".into()));
    assert_eq!(client.ask(&T::Stat { fid: event }), Reply::Error("unknown fid".into()));
    client.type_all("a");
    assert_eq!(client.answer(), []);
    let again = |client: &mut Client, msize| {
        only(client.ask_as(NOTAG, &T::Version { msize, version: VERSION }), NOTAG)
    };
    assert_eq!(again(&mut client, 511), Reply::Error("message size too small".into()));
    assert_eq!(client.attach(1, ""), Err("no version agreed".into()));
    assert_eq!(again(&mut client, 512), Reply::Done);
    client.attach(0, "").unwrap();
    assert_eq!(client.cat(&format!("{}/body", id.0)).unwrap(), "a");
}

/// A directory is read from its start, or from where the last read ended.
#[test]
fn a_directory_is_read_on_only_from_where_it_was() {
    let mut client = Client::new(User::new(&[]));
    let dir = client.open("", OREAD).unwrap();
    let mut read = |offset, count| client.ask(&T::Read { fid: dir, offset, count });
    let Reply::Data(first) = read(0, 100) else { panic!("no directory") };
    let len = first.len() as u64;
    let bad = Reply::Error("bad offset in directory".into());
    for offset in [1, len - 1, len + 1, u64::MAX] {
        assert_eq!(read(offset, 100), bad);
    }
    let Reply::Data(second) = read(len, 100) else { panic!("no directory") };
    assert!(!second.is_empty() && second != first);
    assert_eq!(read(len, 100), bad);
    assert_eq!(read(0, 100), Reply::Data(first));
    assert_eq!(read(0, 10), Reply::Error("count too small for a directory entry".into()));
}

/// Each of several flushes of a request has its answer, as has one of a request that nobody made.
#[test]
fn every_flush_is_answered() {
    let (mut client, id) = Client::with_file("");
    let event = client.open(&format!("{}/event", id.0), OREAD).unwrap();
    assert_eq!(client.ask_as(700, &T::Read { fid: event, offset: 0, count: 5 }), []);
    for (tag, oldtag) in [(701, 700), (702, 700), (703, 703), (704, 999)] {
        assert_eq!(client.ask_as(tag, &T::Flush { oldtag }), [(tag, Reply::Done)]);
    }
}

/// A read waits for an event, whatever else is asked for meanwhile, and ends with a flush.
#[test]
fn a_read_of_events_waits() {
    let (mut client, id) = Client::with_file("");
    client.select(id, 0..0);
    let event = client.open(&format!("{}/event", id.0), OREAD).unwrap();
    let read = T::Read { fid: event, offset: 0, count: 5 };
    assert_eq!(client.ask_as(700, &read), []);
    assert_eq!(client.ask_as(701, &read), []);
    assert_eq!(client.cat(&format!("{}/body", id.0)).unwrap(), "");
    assert_eq!(client.answer(), []);
    assert_eq!(client.ask(&T::Flush { oldtag: 700 }), Reply::Done);
    let nothing = T::Read { fid: event, offset: 0, count: 0 };
    assert_eq!(client.ask(&nothing), Reply::Data(vec![]));
    client.type_all("a");
    assert_eq!(client.answer(), [(701, Reply::Data(b"KI0 1".to_vec()))]);
    assert!(client.read(event).unwrap().starts_with(" 0 1 a\n"));
    assert_eq!(client.ask_as(702, &read), []);
    let replies = client.ask_as(703, &T::Clunk { fid: event });
    assert_eq!(replies, [(702, Reply::Error("file was closed".into())), (703, Reply::Done)]);
    client.type_all("b");
    assert_eq!(client.answer(), []);
}

/// What a file said is let go of when it is read again and when it is closed, and until then it
/// counts to the limit.
#[test]
fn what_was_read_is_kept_only_as_long_as_the_file() {
    let (mut client, _) = Client::with_file("");
    let held = |client: &Client| client.server.held();
    for _ in 0..3 {
        let index = client.open("index", OREAD).unwrap();
        assert_eq!(held(&client), 0);
        client.read(index).unwrap();
        let once = held(&client);
        assert!(once > 0);
        client.read(index).unwrap();
        assert_eq!(held(&client), once);
        client.close(index);
        assert_eq!(held(&client), 0);
    }
}

/// The event file of a window that goes ends, and all others are errors.
#[test]
fn files_of_a_window_that_is_gone_fail() {
    for how in 0..3 {
        let (mut client, id) = Client::with_file("one\n");
        let files = ["addr", "body", "ctl", "data", "tag", "xdata"];
        let fids = files.map(|name| client.open(&format!("{}/{name}", id.0), ORDWR).unwrap());
        let errors = client.open(&format!("{}/errors", id.0), OWRITE).unwrap();
        let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
        let dir = client.open(&format!("{}", id.0), OREAD).unwrap();
        let read = T::Read { fid: event, offset: 0, count: 5 };
        assert_eq!(client.ask_as(700, &read), []);
        let replies = match how {
            0 => {
                client.user.session.editor.close(id).unwrap();
                client.answer()
            }
            1 => {
                let mut replies = client
                    .ask_as(701, &T::Write { fid: fids[2], offset: 0, data: b"delete\nshow" });
                assert_eq!(replies.remove(0), (701, Reply::Error(GONE.into())));
                replies
            }
            _ => {
                let id = client.user.open("g");
                client.user.run(id, "Dump");
                client.user.run(id, "Load");
                client.answer()
            }
        };
        assert_eq!(replies, [(700, Reply::Data(vec![]))]);
        assert_eq!(client.walk(&format!("{}", id.0)), Err(NOENT.into()));
        for fid in fids.into_iter().chain([dir]) {
            assert_eq!(client.read(fid), Err(GONE.into()));
        }
        for fid in fids.into_iter().chain([errors, event]) {
            assert_eq!(client.write(fid, "x"), Err(GONE.into()));
        }
        assert_eq!(client.read(event).unwrap(), "");
        fids.into_iter().chain([errors, event, dir]).for_each(|fid| client.close(fid));
        assert_eq!(client.user.errors("/d"), "");
        let next = client.open("new/ctl", OREAD).unwrap();
        let said = client.read(next).unwrap();
        assert!(said.split_whitespace().next().unwrap().parse::<u64>().unwrap() > id.0);
    }
}

/// A program that doesn't read has no more events, which is said once, and buttons work again.
#[test]
fn a_program_that_does_not_read_loses_its_events() {
    let (mut client, id) = Client::with_file("ls\n");
    let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
    client.click(TextId::Body(id), 1, 2);
    assert!(client.started().is_empty());
    for _ in 0..QUEUE_MAX / 200 {
        client.echo(&"x".repeat(200), &format!("{}/body", id.0)).unwrap();
    }
    assert_eq!(
        client.user.errors("/d"),
        "/d/f: the program that has its events doesn't read them\n"
    );
    client.click(TextId::Tag(id), 1, 2);
    assert_eq!(client.started().len(), 1);
    assert_eq!(client.read(event), Err("events were lost, as nobody read them".into()));
    client.close(event);
    client.open(&format!("{}/event", id.0), OREAD).unwrap();
}

/// When programs have the files no longer, the user has all again.
#[test]
fn the_end_of_the_files_leaves_the_windows_to_the_user() {
    let (mut client, id) = Client::with_file("ls\n");
    let event = client.open(&format!("{}/event", id.0), ORDWR).unwrap();
    client.echo("1", &format!("{}/addr", id.0)).unwrap();
    let request = T::Read { fid: event, offset: 0, count: 10 };
    assert_eq!(client.ask_as(700, &request), []);
    client.server.end(&mut client.user.session, &mut client.user.disk);
    assert_eq!(client.answer(), []);
    assert!(client.user.session.editor.watches.is_empty());
    client.click(TextId::Body(id), 1, 2);
    assert_eq!(client.started(), ["ls"]);
    client.type_all("x");
    assert_eq!(client.answer(), []);
    assert_eq!(client.read(event), Err("unknown fid".into()));
}

/// What takes text away and can't be undone is refused once.
#[test]
fn a_change_that_is_too_large_is_asked_for_twice() {
    let (mut client, id) = Client::with_file("");
    client.user.edit(id, &"0123456789abcde\n".repeat(10 << 16));
    client.echo(",", &format!("{}/addr", id.0)).unwrap();
    let data = client.open(&format!("{}/data", id.0), OWRITE).unwrap();
    assert!(client.write(data, "x").unwrap_err().contains("do it again"));
    client.write(data, "x").unwrap();
    assert_eq!(client.user.body(id), "x");
}

#[test]
fn a_tag_and_the_count_of_windows_have_an_end() {
    let (mut client, id) = Client::with_file("");
    let tag = client.open(&format!("{}/tag", id.0), OWRITE).unwrap();
    client.write(tag, &"x".repeat(8000)).unwrap();
    assert_eq!(client.write(tag, &"x".repeat(200)), Err("too large".into()));
    client.ctl(id, "delete").unwrap();
    let editor = &mut client.user.session.editor;
    for _ in 0..crate::server::WINDOWS_MAX {
        editor.open(b"", vec![], Side::Right).unwrap();
    }
    assert_eq!(client.open("new/body", OWRITE), Err("too many windows".into()));
    assert!(client.list("").len() > 1000);
}

/// `Load` has the program make its window again, unless there are changes to lose.
#[test]
fn a_dump_has_the_command_of_a_window() {
    for is_unsaved in [false, true] {
        let mut client = Client::new(User::new(&[]));
        let ctl = client.open("new/ctl", ORDWR).unwrap();
        client.write(ctl, "name /d/made\ndump make it\ndumpdir /w\n").unwrap();
        let id = client.user.session.editor.windows().next().unwrap();
        client.echo("text", &format!("{}/body", id.0)).unwrap();
        if !is_unsaved {
            client.write(ctl, "clean").unwrap();
        }
        client.user.run(id, "Dump");
        client.user.run(id, "Load");
        if is_unsaved {
            client.user.run(id, "Load");
        }
        assert_eq!(client.started(), ["make it"]);
        let names: &[&str] = if is_unsaved { &["/d/made"] } else { &[] };
        assert_eq!(client.user.names(), names);
    }
}

#[test]
fn id_says_the_number_of_the_window() {
    let (mut user, id) = User::with_file("");
    user.run(id, "ID");
    assert_eq!(user.errors("/d"), format!("{}\n", id.0));
}

/// Without memory a request is an error, and nothing is lost.
#[test]
fn requests_without_memory_are_errors() {
    let (mut client, id) = Client::with_file(&"some text\n".repeat(2000));
    let dir = format!("{}", id.0);
    let event = client.open(&format!("{dir}/event"), ORDWR).unwrap();
    let paths = ["addr", "body", "ctl", "data", "tag", "xdata"];
    let fids = paths.map(|name| client.open(&format!("{dir}/{name}"), ORDWR).unwrap());
    let errors = client.open(&format!("{dir}/errors"), OWRITE).unwrap();
    let long = "y".repeat(7000);
    let mut player = Player::sized(1, 1600, 900);
    for n in 0..6 {
        for fid in fids.into_iter().chain([event, errors]) {
            for data in ["", "1,3", "/text/", "clean\ndirty", "MX0 4\n", "ML0 0\n", &long] {
                let before = client.user.body(id).len();
                let write = T::Write { fid, offset: 0, data: data.as_bytes() };
                client.memory = n;
                let reply = client.ask(&write);
                client.memory = usize::MAX;
                let after = client.user.body(id).len();
                assert!(reply == Reply::Done || after == before || after > before, "{reply:?}");
            }
            let read = T::Read { fid, offset: 0, count: 8000 };
            client.tag += 1;
            let tag = client.tag;
            client.memory = n;
            client.ask_as(tag, &read);
            client.memory = usize::MAX;
        }
        client.memory = n;
        let _ = client.cat("index");
        client.memory = usize::MAX;
        with_large_allocations(n, LARGE, || client.type_all("z"));
        check_picture(&mut client, &mut player);
    }
}

/// Expect the picture drawn from what changed to be the one drawn anew.
fn check_picture(client: &mut Client, player: &mut Player) {
    core::mem::swap(&mut player.editor, &mut client.user.session.editor);
    player.check_layout();
    player.check_picture();
    core::mem::swap(&mut player.editor, &mut client.user.session.editor);
}

/// Messages that are cut, or no messages, and what no kernel sends.
#[test]
fn hostile_messages_are_errors() {
    for seed in 0..rounds(300, 1) {
        let mut random = Random::new(seed);
        let (mut client, id) = Client::with_file("Zerox ls f:1\n");
        client.open(&format!("{}/event", id.0), ORDWR).unwrap();
        for _ in 0..60 {
            let mut message: Vec<u8> = (0..random.below(60) + 7).map(|_| 0).collect();
            for byte in &mut message[4..] {
                *byte = if random.below(3) == 0 {
                    random.below(256) as u8
                } else {
                    random.below(4) as u8
                };
            }
            message[4] = 100 + random.below(28) as u8;
            let len = if random.below(20) == 0 { random.below(99) } else { message.len() };
            message[..4].copy_from_slice(&(len as u32).to_le_bytes());
            let is_right = len == message.len();
            assert_eq!(client.send(&message).is_ok(), is_right);
        }
        let _ = client.send(&[1, 2]);
    }
}

/// The messages that a random program writes.
const WRITTEN: [&str; 47] = [
    "clean",
    "dirty",
    "del",
    "delete",
    "dot=addr",
    "addr=dot",
    "limit=addr",
    "mark",
    "nomark",
    "name /d/g",
    "name x",
    "show",
    "get",
    "put",
    "menu",
    "nomenu",
    "cleartag",
    "scroll",
    "noscroll",
    "dump ls",
    "dumpdir /",
    "1",
    "2,3",
    "/two/",
    "$",
    ",",
    "0",
    "#3,/x/",
    "-/^/",
    "+-",
    "one\ntwo\n",
    "ü",
    "MX0 4\n",
    "MX0 0\n",
    "ML3 3\n",
    "Mx1 1\n",
    "Mx6 9\n",
    "Ml0 0\n",
    "KX2 9",
    "MX9 2",
    "MX0 4 0 0 \n",
    "",
    "Edit ,s/o/0/g",
    "New Del Undo",
    "\nPut Zerox Look",
    "Sort Redo Cut",
    " Paste",
];

/// Programs that ask for anything, and a user, and windows that come and go: nothing panics, each
/// request has one reply, and the picture is right.
#[test]
fn random_requests_leave_a_picture_that_is_right() {
    for seed in 0..rounds(100, 1) {
        let mut random = Random::new(seed);
        let files = [("/d/f", "one two\nthree\n"), ("/d/g", "x\n"), ("/d/", "")];
        let mut client = Client::new(User::new(&files));
        client.user.session.editor.resize(600, 400).unwrap();
        client.user.open("f");
        let mut player = Player::sized(1, 600, 400);
        let mut fids: Vec<u32> = vec![];
        let mut waiting: Vec<u16> = vec![];
        for _ in 0..80 {
            client.tag += 1;
            let tag = client.tag;
            let mut replies = vec![];
            let fid = fids.get(random.below(fids.len().max(1))).copied().unwrap_or(99);
            let is_asked = match random.below(12) {
                0..=2 => {
                    let ids: Vec<_> = client.user.session.editor.windows().collect();
                    let id = ids.get(random.below(ids.len() + 1)).map_or(1, |id| id.0);
                    let name = ["addr", "body", "ctl", "data", "event", "tag", "xdata", "errors"]
                        [random.below(8)];
                    let path = match random.below(6) {
                        0 => format!("new/{name}"),
                        1 => ["index", "cons", "", "new"][random.below(4)].into(),
                        _ => format!("{id}/{name}"),
                    };
                    let mode = [ORDWR, ORDWR, OREAD, OWRITE][random.below(4)];
                    fids.extend(client.open(&path, mode));
                    false
                }
                3..=6 => {
                    let data = WRITTEN[random.below(WRITTEN.len())].as_bytes();
                    replies = client.ask_as(tag, &T::Write { fid, offset: 0, data });
                    true
                }
                7 | 8 => {
                    let offset = random.below(3) as u64;
                    let count = [0, 1, 7, 8000][random.below(4)];
                    replies = client.ask_as(tag, &T::Read { fid, offset, count });
                    waiting.push(tag);
                    false
                }
                9 if random.below(3) == 0 => {
                    let oldtag = waiting.pop().unwrap_or(7);
                    replies = client.ask_as(tag, &T::Flush { oldtag });
                    true
                }
                9 => {
                    fids.retain(|&held| held != fid);
                    replies = client.ask_as(tag, &T::Clunk { fid });
                    true
                }
                10 => {
                    let parts = random.below(3);
                    let typed = String::from_utf8_lossy(&random.bytes(parts)).into_owned();
                    client.type_all(&typed);
                    false
                }
                _ => {
                    let (x, y) = (random.below(600) as i32, random.below(400) as i32);
                    for buttons in [0, 1 << random.below(3), 0] {
                        let pointer = Pointer { x, y, buttons, ms: 0 };
                        client.user.session.mouse(pointer, &mut client.user.disk);
                    }
                    false
                }
            };
            if is_asked {
                assert_eq!(replies.iter().filter(|(of, _)| *of == tag).count(), 1);
                replies.retain(|(of, _)| *of != tag);
            }
            replies.extend(client.answer());
            for (of, _) in replies {
                let at = waiting.iter().position(|&waits| waits == of);
                waiting.remove(at.expect("a second reply"));
            }
            client.started();
            check_picture(&mut client, &mut player);
        }
        for fid in fids {
            assert_eq!(client.ask_as(9999, &T::Clunk { fid }).pop(), Some((9999, Reply::Done)));
        }
        assert!(client.user.session.editor.watches.is_empty());
    }
}
