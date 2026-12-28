//! The server asked one message at a time, as a client on a connection asks it.

extern crate std;

use std::string::{String, ToString};
use std::vec::Vec;
use std::{format, vec};

use ninep::msg::{
    MAXWELEM, NOFID, NOTAG, Names, OEXEC, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, R, T, VERSION,
};
use ninep::{DMAPPEND, DMDIR, QTDIR, Qid, Stat, record_len};

use super::*;
use crate::server::*;
use crate::table::*;
use crate::testalloc::{in_use, with_allocations};
use crate::tree::*;

/// The tag of every request but a version.
const TAG: u16 = 7;

/// The fid of the root in every test.
const ROOT_FID: u32 = 0;

/// The budget of a server whose test is not about it.
const BUDGET: usize = 64 * 1024 * 1024;

/// How many times a test does what must leave nothing behind.
const CYCLES: usize = if cfg!(miri) { 20 } else { 10_000 };

/// A server and the client's side of its connection, and the most allocations the
/// server may make for one request.
struct Client {
    server: Server,
    allocations: usize,
}

impl Client {
    /// A client that has agreed on a version and attached to the root.
    fn new() -> Client {
        Client::with_budget(BUDGET)
    }

    /// The same, of a server with a budget of `budget` bytes.
    fn with_budget(budget: usize) -> Client {
        let mut client = Client::not_started(budget);
        client.start(MSIZE as u32);
        client
    }

    /// A client that has sent nothing.
    fn not_started(budget: usize) -> Client {
        let server = Server::new(budget).expect("room for the root");
        Client { server, allocations: usize::MAX }
    }

    /// Agree on a version with messages of up to `msize` bytes, and attach.
    fn start(&mut self, msize: u32) {
        self.ok(T::Version { msize, version: VERSION });
        self.ok(T::Attach { fid: ROOT_FID, afid: NOFID, uname: "none", aname: "" });
    }

    /// Send `request` and give the bytes of the reply.
    fn ask(&mut self, request: T) -> Vec<u8> {
        let tag = if matches!(request, T::Version { .. }) { NOTAG } else { TAG };
        self.ask_as(tag, request)
    }

    /// Send `request` with the tag `tag` and give the bytes of the reply.
    fn ask_as(&mut self, tag: u16, request: T) -> Vec<u8> {
        let mut message = [0; MSIZE];
        let len = request.encode(tag, &mut message).expect("the request fits");
        self.send(&message[..len])
    }

    /// Send the bytes `message` and give those of the reply, which must fit the
    /// connection and have the same tag.
    fn send(&mut self, message: &[u8]) -> Vec<u8> {
        let mut out = vec![0; MSIZE];
        let len = with_allocations(self.allocations, || self.server.reply(message, &mut out))
            .expect("the server goes on");
        assert!(len <= self.server.msize());
        out.truncate(len);
        R::decode(&out).expect("the reply decodes");
        assert_eq!(out[5..7], message[5..7]);
        out
    }

    /// Send `request`, which the server must grant.
    fn ok(&mut self, request: T) {
        let reply = self.ask(request);
        let reply = R::decode(&reply).unwrap().1;
        assert!(!matches!(reply, R::Error { .. }), "{request:?}: {reply:?}");
    }

    /// Send `request`, which the server must refuse with `want`.
    fn refused(&mut self, request: T, want: &str) {
        let reply = self.ask(request);
        assert_eq!(R::decode(&reply).unwrap().1, R::Error { name: want }, "{request:?}");
    }

    /// Walk from the fid `fid` to the new one `newfid`, and give the qids.
    fn walk(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Vec<Qid> {
        let reply = self.ask(walk(fid, newfid, names));
        match R::decode(&reply).unwrap().1 {
            R::Walk { qids } => qids.as_slice().to_vec(),
            reply => panic!("{names:?}: {reply:?}"),
        }
    }

    /// Make `name` in the root, open as the new fid `fid`.
    fn create(&mut self, fid: u32, name: &str, perm: u32, mode: u8) {
        self.walk(ROOT_FID, fid, &[]);
        self.ok(T::Create { fid, name, perm, mode });
    }

    /// Make the file `name` in the root with `data` in it, and no fid left.
    fn file(&mut self, name: &str, data: &[u8]) {
        self.create(900, name, 0o644, OWRITE);
        self.write(900, 0, data);
        self.ok(T::Clunk { fid: 900 });
    }

    fn write(&mut self, fid: u32, offset: u64, data: &[u8]) {
        let reply = self.ask(T::Write { fid, offset, data });
        assert_eq!(R::decode(&reply).unwrap().1, R::Write { count: data.len() as u32 });
    }

    fn read(&mut self, fid: u32, offset: u64, count: u32) -> Vec<u8> {
        let reply = self.ask(T::Read { fid, offset, count });
        match R::decode(&reply).unwrap().1 {
            R::Read { data } => data.to_vec(),
            reply => panic!("{reply:?}"),
        }
    }

    /// The qid, mode, length and name of the file `fid`.
    fn stat(&mut self, fid: u32) -> (Qid, u32, u64, String) {
        let reply = self.ask(T::Stat { fid });
        match R::decode(&reply).unwrap().1 {
            R::Stat { stat } => (stat.qid, stat.mode, stat.length, stat.name.to_string()),
            reply => panic!("{reply:?}"),
        }
    }

    fn mtime(&mut self, fid: u32) -> u32 {
        match R::decode(&self.ask(T::Stat { fid })).unwrap().1 {
            R::Stat { stat } => stat.mtime,
            reply => panic!("{reply:?}"),
        }
    }

    /// The names in the directory `fid`, open, read `count` bytes at a time from
    /// the start.
    fn list(&mut self, fid: u32, count: u32) -> Vec<String> {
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
fn names_of(mut records: &[u8]) -> Vec<String> {
    let mut names = Vec::new();
    while !records.is_empty() {
        names.push(Stat::decode(records).expect("a whole record").name.to_string());
        records = &records[record_len(records).unwrap()..];
    }
    names
}

fn walk<'a>(fid: u32, newfid: u32, names: &[&'a str]) -> T<'a> {
    T::Walk { fid, newfid, names: Names::new(names).unwrap() }
}

/// What an empty root costs.
const ROOT_COST: usize = NODE_COST + 1;

/// A server with nothing but its root and that attached.
const EMPTY: (usize, usize, usize) = (1, 1, ROOT_COST + FID_COST);

#[test]
fn a_version_takes_the_smaller_msize_and_drops_every_fid() {
    let mut client = Client::new();
    client.file("kept", b"data");
    client.create(1, "brief", 0o644, OWRITE | ORCLOSE);
    for (asked, given) in [(100_000, MSIZE as u32), (4096, 4096), (512, 512)] {
        let reply = client.ask(T::Version { msize: asked, version: VERSION });
        assert_eq!(R::decode(&reply).unwrap().1, R::Version { msize: given, version: VERSION });
        assert_eq!(client.server.msize(), given as usize);
        assert_eq!(client.server.usage().0, 0);
    }
    client.start(8192);
    client.ok(walk(0, 1, &["kept"]));
    client.refused(walk(0, 2, &["brief"]), ERR_NOENT);
}

#[test]
fn a_version_that_is_not_known_is_answered_unknown_and_starts_nothing() {
    let mut client = Client::new();
    let reply = client.ask(T::Version { msize: 8192, version: "9P1999" });
    assert_eq!(R::decode(&reply).unwrap().1, R::Version { msize: 8192, version: "unknown" });
    let attach = T::Attach { fid: 0, afid: NOFID, uname: "none", aname: "" };
    client.refused(attach, ERR_NOVERSION);
    client.refused(T::Version { msize: 511, version: VERSION }, ERR_MSIZE);
    client.refused(attach, ERR_NOVERSION);
}

#[test]
fn an_attach_needs_a_new_fid_and_no_authentication() {
    let mut client = Client::new();
    let attach = |fid, afid, aname| T::Attach { fid, afid, uname: "none", aname };
    client.refused(attach(ROOT_FID, NOFID, ""), ERR_FIDUSED);
    client.refused(attach(NOFID, NOFID, ""), ERR_FIDUSED);
    client.refused(attach(1, 2, ""), ERR_NOAUTH);
    client.refused(attach(1, NOFID, "other"), ERR_NOTREE);
    client.refused(T::Auth { afid: 1, uname: "none", aname: "" }, ERR_NOAUTH);
    client.ok(attach(1, NOFID, ""));
}

#[test]
fn a_flush_is_always_granted() {
    let mut client = Client::not_started(BUDGET);
    client.ok(T::Flush { oldtag: 3 });
    client.start(8192);
    client.ok(T::Flush { oldtag: TAG });
}

#[test]
fn a_walk_takes_several_names_and_stops_at_the_first_missing() {
    let mut client = Client::new();
    client.create(1, "a", DMDIR | 0o755, OREAD);
    client.walk(0, 2, &["a"]);
    client.ok(T::Create { fid: 2, name: "b", perm: DMDIR | 0o755, mode: OREAD });
    let qids = client.walk(0, 3, &["a", "b", "..", "..", "..", "a"]);
    let paths: Vec<u64> = qids.iter().map(|qid| qid.path).collect();
    assert_eq!(paths, [2, 3, 2, 1, 1, 2]);
    assert!(qids.iter().all(|qid| qid.ty == QTDIR));
    assert_eq!(client.stat(3).3, "a");
    assert_eq!(client.walk(0, 4, &["a", "none", "b"]).len(), 1);
    client.refused(T::Stat { fid: 4 }, ERR_NOFID);
    client.refused(walk(0, 4, &["none", "a"]), ERR_NOENT);
    assert_eq!(client.walk(0, 4, &[".."; MAXWELEM]).len(), MAXWELEM);
}

#[test]
fn a_walk_of_no_names_makes_a_second_fid_of_the_file() {
    let mut client = Client::new();
    client.file("f", b"data");
    client.walk(0, 1, &["f"]);
    assert!(client.walk(1, 2, &[]).is_empty());
    client.ok(T::Clunk { fid: 1 });
    assert_eq!(client.stat(2).3, "f");
    client.refused(walk(2, 3, &["x"]), ERR_NOTDIR);
    client.refused(walk(2, 3, &[".."]), ERR_NOTDIR);
}

#[test]
fn a_walk_onto_its_own_fid_moves_it_only_when_it_is_whole() {
    let mut client = Client::new();
    client.create(1, "d", DMDIR | 0o755, OREAD);
    client.walk(0, 2, &[]);
    assert_eq!(client.walk(2, 2, &["d", "none"]).len(), 1);
    assert_eq!(client.stat(2).3, "/");
    client.walk(2, 2, &["d"]);
    assert_eq!(client.stat(2).3, "d");
}

#[test]
fn fids_that_are_open_in_use_or_unknown_are_refused() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, ORDWR);
    client.refused(walk(1, 2, &[]), ERR_OPEN);
    client.refused(T::Open { fid: 1, mode: OREAD }, ERR_OPEN);
    client.refused(T::Create { fid: 1, name: "g", perm: 0, mode: OREAD }, ERR_OPEN);
    client.refused(walk(0, 1, &[]), ERR_FIDUSED);
    client.refused(walk(0, NOFID, &[]), ERR_FIDUSED);
    client.refused(T::Read { fid: 0, offset: 0, count: 1 }, ERR_ACCESS);
    for request in [
        walk(9, 10, &[]),
        T::Open { fid: 9, mode: OREAD },
        T::Create { fid: 9, name: "g", perm: 0, mode: OREAD },
        T::Read { fid: 9, offset: 0, count: 1 },
        T::Write { fid: 9, offset: 0, data: b"" },
        T::Clunk { fid: 9 },
        T::Remove { fid: 9 },
        T::Stat { fid: 9 },
        T::Wstat { fid: 9, stat: Stat::unchanged() },
    ] {
        client.refused(request, ERR_NOFID);
    }
}

/// Not under Miri, where so many messages take minutes.
#[test]
#[cfg_attr(miri, ignore)]
fn there_are_so_many_fids_and_no_more() {
    let mut client = Client::new();
    for fid in 1..NFID as u32 {
        client.walk(0, fid, &[]);
    }
    client.refused(walk(0, NFID as u32, &[]), ERR_TOOMANY);
    client.ok(T::Clunk { fid: 5 });
    client.walk(0, NFID as u32, &[]);
    client.refused(walk(0, 5, &[]), ERR_TOOMANY);
}

#[test]
fn a_file_is_written_and_read_at_any_offset() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, ORDWR);
    client.write(1, 0, b"hello");
    client.write(1, 8, b"there");
    client.write(1, 1, b"E");
    client.write(1, 11, b"re!");
    assert_eq!(client.read(1, 0, 100), b"hEllo\0\0\0there!");
    assert_eq!(client.read(1, 8, 2), b"th");
    for offset in [14, 15, u64::MAX] {
        assert!(client.read(1, offset, 10).is_empty());
    }
    client.write(1, 100, b"");
    assert_eq!(client.stat(1).2, 14);
}

#[test]
fn a_large_file_takes_many_messages() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, ORDWR);
    let data: Vec<u8> = (0..100 * 1024).map(|i| (i % 251) as u8).collect();
    let most = MSIZE - 24;
    for (i, part) in data.chunks(most).enumerate() {
        client.write(1, (i * most) as u64, part);
    }
    let mut back = Vec::new();
    while back.len() < data.len() {
        let part = client.read(1, back.len() as u64, u32::MAX);
        assert_eq!(part.len(), most.min(data.len() - back.len()));
        back.extend(part);
    }
    assert!(back == data);
}

#[test]
fn a_file_has_a_largest_size() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, ORDWR);
    let end = FILE_MAX as u64;
    for offset in [end, end - 1, u64::MAX] {
        client.refused(T::Write { fid: 1, offset, data: b"ab" }, ERR_FILEMAX);
    }
    assert_eq!(client.stat(1).2, 0);
    client.write(1, end - 2, b"ab");
    assert_eq!(client.read(1, end - 3, 9), b"\0ab");
    let stat = Stat { length: end + 1, ..Stat::unchanged() };
    client.refused(T::Wstat { fid: 1, stat }, ERR_FILEMAX);
}

#[test]
fn a_fid_does_only_what_it_was_opened_for() {
    let mut client = Client::new();
    client.file("f", b"data");
    for (fid, mode, reads, writes) in
        [(1, OREAD, true, false), (2, OWRITE, false, true), (3, ORDWR, true, true)]
            .into_iter()
            .chain([(4, OEXEC, true, false)])
    {
        client.walk(0, fid, &["f"]);
        client.ok(T::Open { fid, mode });
        let read = T::Read { fid, offset: 0, count: 4 };
        let write = T::Write { fid, offset: 0, data: b"d" };
        if reads {
            client.ok(read)
        } else {
            client.refused(read, ERR_ACCESS)
        }
        if writes { client.ok(write) } else { client.refused(write, ERR_ACCESS) }
    }
    client.walk(0, 5, &["f"]);
    client.refused(T::Open { fid: 5, mode: 0x20 }, ERR_OPENMODE);
    client.ok(T::Open { fid: 5, mode: OWRITE | OTRUNC });
    assert_eq!(client.stat(5).2, 0);
}

#[test]
fn a_create_refuses_bad_names_and_modes_and_makes_nothing() {
    let mut client = Client::new();
    client.file("f", b"");
    client.walk(0, 1, &[]);
    let create = |name, perm, mode| T::Create { fid: 1, name, perm, mode };
    let long = "x".repeat(NAME_MAX + 1);
    for name in ["", ".", "..", "a/b", "a\n", &long] {
        client.refused(create(name, 0o644, OREAD), ERR_BADNAME);
    }
    client.refused(create("f", 0o644, OREAD), ERR_EXISTS);
    client.refused(create("g", DMAPPEND | 0o644, OREAD), ERR_BADMODE);
    client.refused(create("g", 0o644, 0x80), ERR_OPENMODE);
    client.refused(create("g", DMDIR | 0o755, OWRITE), ERR_ISDIR);
    assert_eq!(client.server.usage(), (2, 2, ROOT_COST + NODE_COST + 1 + 2 * FID_COST));
    client.walk(0, 2, &["f"]);
    client.refused(T::Create { fid: 2, name: "g", perm: 0, mode: OREAD }, ERR_NOTDIR);
    client.ok(create(&long[1..], 0o644, OREAD));
    assert_eq!(client.stat(1).3, long[1..]);
}

#[test]
fn a_directory_reads_as_whole_records_however_small_the_reads() {
    let mut client = Client::new();
    let count = if cfg!(miri) { 20 } else { 200 };
    let names: Vec<String> = (0..count).map(|i| format!("file{i}")).collect();
    for name in &names {
        client.file(name, b"");
    }
    client.walk(0, 1, &[]);
    client.ok(T::Open { fid: 1, mode: OREAD });
    for count in [70, 100, 1000, 8192, u32::MAX] {
        assert_eq!(client.list(1, count), names, "{count}");
    }
}

#[test]
fn a_directory_reads_on_only_from_where_it_was() {
    let mut client = Client::new();
    for name in ["a", "b", "c"] {
        client.file(name, b"");
    }
    client.walk(0, 1, &[]);
    client.ok(T::Open { fid: 1, mode: OREAD });
    let read = |offset, count| T::Read { fid: 1, offset, count };
    client.refused(read(0, 10), ERR_COUNT);
    let one = client.read(1, 0, 70).len() as u64;
    client.refused(read(one, 10), ERR_COUNT);
    client.refused(read(one + 1, 100), ERR_DIROFFSET);
    assert_eq!(names_of(&client.read(1, one, 70)), ["b"]);
    client.refused(read(one, 100), ERR_DIROFFSET);
    assert_eq!(names_of(&client.read(1, 0, 70)), ["a"]);
}

#[test]
fn a_directory_that_changes_while_it_is_read_skips_nothing_that_stays() {
    let mut client = Client::new();
    for name in ["a", "b", "c", "d"] {
        client.file(name, b"");
    }
    client.walk(0, 1, &[]);
    client.ok(T::Open { fid: 1, mode: OREAD });
    let first = client.read(1, 0, 130);
    assert_eq!(names_of(&first), ["a", "b"]);
    for name in ["a", "b", "c"] {
        client.walk(0, 2, &[name]);
        client.ok(T::Remove { fid: 2 });
    }
    client.file("e", b"");
    assert_eq!(names_of(&client.read(1, first.len() as u64, 8192)), ["d", "e"]);
}

#[test]
fn a_remove_clunks_the_fid_even_when_it_is_refused() {
    let mut client = Client::new();
    client.create(1, "d", DMDIR | 0o755, OREAD);
    client.walk(0, 2, &["d"]);
    client.ok(T::Create { fid: 2, name: "f", perm: 0o644, mode: OWRITE });
    client.walk(0, 3, &["d"]);
    client.refused(T::Remove { fid: 3 }, ERR_NOTEMPTY);
    client.refused(T::Clunk { fid: 3 }, ERR_NOFID);
    client.ok(T::Remove { fid: 2 });
    client.ok(T::Remove { fid: 1 });
    client.refused(walk(0, 3, &["d"]), ERR_NOENT);
    client.refused(T::Remove { fid: 0 }, ERR_ROOT);
    client.refused(T::Stat { fid: 0 }, ERR_NOFID);
    assert_eq!(client.server.usage(), (0, 1, ROOT_COST));
}

#[test]
fn a_removed_file_lives_until_nobody_has_it_open() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, ORDWR);
    client.write(1, 0, b"data");
    client.walk(0, 2, &["f"]);
    client.walk(0, 3, &["f"]);
    client.ok(T::Remove { fid: 2 });
    client.refused(walk(0, 2, &["f"]), ERR_NOENT);
    assert_eq!(client.read(1, 0, 10), b"data");
    client.refused(T::Open { fid: 3, mode: OREAD }, ERR_GONE);
    client.refused(walk(3, 4, &[]), ERR_GONE);
    client.refused(T::Remove { fid: 3 }, ERR_GONE);
    client.file("f", b"new");
    assert_eq!(client.read(1, 0, 10), b"data");
    const KEEP: Stat<'static> = Stat::unchanged();
    client.ok(T::Wstat { fid: 1, stat: Stat { length: 2, ..KEEP } });
    assert_eq!(client.read(1, 0, 10), b"da");
    client.refused(T::Wstat { fid: 1, stat: Stat { name: "g", ..KEEP } }, ERR_GONE);
    client.ok(T::Clunk { fid: 1 });
    client.walk(0, 1, &["f"]);
    client.ok(T::Remove { fid: 1 });
    assert_eq!(client.server.usage(), EMPTY);
}

#[test]
fn a_removed_directory_takes_no_files_and_leads_nowhere() {
    let mut client = Client::new();
    client.create(1, "d", DMDIR | 0o755, OREAD);
    client.walk(0, 2, &["d"]);
    client.walk(0, 3, &["d"]);
    client.ok(T::Remove { fid: 2 });
    let create = T::Create { fid: 3, name: "f", perm: 0, mode: OREAD };
    client.refused(create, ERR_GONE);
    client.refused(walk(3, 4, &[".."]), ERR_GONE);
    assert!(client.read(1, 0, 100).is_empty());
    client.ok(T::Clunk { fid: 1 });
    client.refused(create, ERR_GONE);
    client.refused(walk(3, 4, &[".."]), ERR_GONE);
    client.ok(T::Clunk { fid: 3 });
    assert_eq!(client.server.usage(), EMPTY);
}

#[test]
fn a_file_opened_to_go_on_close_goes_with_its_fid() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, OWRITE | ORCLOSE);
    client.write(1, 0, b"data");
    client.ok(T::Clunk { fid: 1 });
    client.refused(walk(0, 1, &["f"]), ERR_NOENT);
    assert_eq!(client.server.usage(), EMPTY);
}

#[test]
fn a_wstat_renames_cuts_and_sets_permissions() {
    let mut client = Client::new();
    client.file("f", b"some data");
    client.file("g", b"");
    client.walk(0, 1, &["f"]);
    let wstat = |stat| T::Wstat { fid: 1, stat };
    const KEEP: Stat<'static> = Stat::unchanged();
    client.ok(wstat(Stat { name: "h", mode: 0o600, length: 4, ..KEEP }));
    client.refused(walk(0, 2, &["f"]), ERR_NOENT);
    client.walk(0, 2, &["h"]);
    let (qid, mode, length, name) = client.stat(2);
    assert_eq!((qid.path, mode, length, name.as_str()), (2, 0o600, 4, "h"));
    client.ok(wstat(KEEP));
    client.ok(wstat(Stat { name: "h", ..KEEP }));
    client.ok(wstat(Stat { length: 6, ..KEEP }));
    client.ok(T::Open { fid: 2, mode: OREAD });
    assert_eq!(client.read(2, 0, 10), b"some\0\0");
    let before = client.stat(2);
    client.refused(wstat(Stat { name: "g", length: 0, ..KEEP }), ERR_EXISTS);
    client.refused(wstat(Stat { name: "a/b", length: 0, ..KEEP }), ERR_BADNAME);
    client.refused(wstat(Stat { mode: DMDIR | 0o755, name: "i", ..KEEP }), ERR_BADMODE);
    let others = [
        Stat { atime: 1, mtime: 1, length: 0, ..KEEP },
        Stat { gid: "sys", ..KEEP },
        Stat { qid: Qid::default(), ..KEEP },
    ];
    for stat in others {
        client.refused(wstat(stat), ERR_FIXED);
    }
    assert_eq!(client.stat(2), before);
}

#[test]
fn a_wstat_sets_the_time_of_a_file_and_nothing_else() {
    let mut client = Client::new();
    client.file("f", b"some data");
    client.walk(0, 1, &["f"]);
    client.create(2, "d", DMDIR | 0o755, OREAD);
    const KEEP: Stat<'static> = Stat::unchanged();
    for fid in [0, 1, 2] {
        let before = client.stat(fid);
        assert_eq!(client.mtime(fid), 0);
        for mtime in [240_598_232, 0, u32::MAX - 1] {
            client.ok(T::Wstat { fid, stat: Stat { mtime, ..KEEP } });
            assert_eq!((client.mtime(fid), client.stat(fid)), (mtime, before.clone()));
        }
        client.ok(T::Wstat { fid, stat: KEEP });
        assert_eq!(client.mtime(fid), u32::MAX - 1);
    }
    let stat = Stat { mtime: 5, name: "a/b", ..KEEP };
    client.refused(T::Wstat { fid: 1, stat }, ERR_BADNAME);
    assert_eq!(client.mtime(1), u32::MAX - 1);
}

#[test]
fn a_wstat_of_a_directory_changes_no_length_and_of_the_root_no_name() {
    let mut client = Client::new();
    client.create(1, "d", DMDIR | 0o755, OREAD);
    const KEEP: Stat<'static> = Stat::unchanged();
    let stat = Stat { name: "e", length: 0, ..KEEP };
    client.refused(T::Wstat { fid: 1, stat }, ERR_ISDIR);
    assert_eq!(client.stat(1).3, "d");
    client.ok(T::Wstat { fid: 1, stat: Stat { name: "e", mode: DMDIR | 0o700, ..KEEP } });
    assert_eq!(client.stat(1).1, DMDIR | 0o700);
    client.refused(T::Wstat { fid: 0, stat: Stat { name: "r", ..KEEP } }, ERR_ROOT);
}

#[test]
fn a_qid_path_is_never_used_again_and_a_write_makes_a_new_version() {
    let mut client = Client::new();
    let mut last = 1;
    for _ in 0..10 {
        client.create(1, "f", 0o644, OWRITE);
        let qid = client.stat(1).0;
        assert!(qid.path > last);
        last = qid.path;
        client.write(1, 0, b"a");
        client.write(1, 0, b"a");
        assert_eq!(client.stat(1).0, Qid { version: qid.version + 2, ..qid });
        client.ok(T::Remove { fid: 1 });
    }
}

#[test]
fn many_files_leave_nothing_behind() {
    let mut client = Client::new();
    let mut before = None;
    for i in 0..CYCLES {
        client.create(1, "f", 0o644, OWRITE);
        client.write(1, 0, &[1; 4000]);
        client.walk(0, 2, &["f"]);
        if i % 2 == 0 {
            client.ok(T::Remove { fid: 2 });
            client.ok(T::Clunk { fid: 1 });
        } else {
            client.ok(T::Remove { fid: 1 });
            client.ok(T::Clunk { fid: 2 });
        }
        client.create(1, "d", DMDIR | 0o755, OREAD);
        client.ok(T::Remove { fid: 1 });
        assert_eq!(client.server.usage(), EMPTY);
        assert_eq!(in_use(), *before.get_or_insert(in_use()), "{i}");
    }
}

#[test]
fn a_directory_gives_its_memory_back_as_it_empties() {
    let mut client = Client::new();
    let before = in_use();
    let count = if cfg!(miri) { 30 } else { 300 };
    let names: Vec<String> = (0..count).map(|i| format!("{i}")).collect();
    let named = in_use();
    for name in &names {
        client.file(name, b"");
    }
    let full = in_use() - named;
    for (i, name) in names.iter().enumerate() {
        client.walk(0, 1, &[name]);
        client.ok(T::Remove { fid: 1 });
        if i == count * 9 / 10 {
            assert!(in_use() - named < full / 4);
        }
    }
    assert_eq!(client.server.usage(), EMPTY);
    drop(names);
    assert!(in_use() <= before);
}

#[test]
fn a_full_tree_refuses_more_and_goes_on() {
    let mut client = Client::with_budget(64 * 1024);
    client.create(1, "data", 0o644, ORDWR);
    let mut len = 0;
    while !is_refused(&client.ask(T::Write { fid: 1, offset: len, data: &[7; 100] })) {
        len += 100;
        assert!(len < 64 * 1024);
    }
    assert!(len > 40_000);
    client.refused(T::Write { fid: 1, offset: len, data: &[7; 100] }, ERR_FULL);
    let longer = Stat { length: 60_000, ..Stat::unchanged() };
    client.refused(T::Wstat { fid: 1, stat: longer }, ERR_FULL);
    client.walk(0, 2, &[]);
    client.refused(T::Create { fid: 2, name: "more", perm: 0o644, mode: OWRITE }, ERR_FULL);
    assert_eq!(client.stat(1).2, len);
    assert_eq!(client.read(1, len - 1, 10), [7]);
    client.walk(0, 3, &["data"]);
    client.ok(T::Remove { fid: 3 });
    client.ok(T::Clunk { fid: 1 });
    client.ok(T::Clunk { fid: 2 });
    assert_eq!(client.server.usage(), EMPTY);
    client.file("more", &[1; 8000]);
}

#[test]
fn a_tree_of_many_small_files_fills_too() {
    let mut client = Client::with_budget(64 * 1024);
    let mut made = 0;
    let refused = loop {
        client.walk(0, 1, &[]);
        let name = format!("{made}");
        let reply = client.ask(T::Create { fid: 1, name: &name, perm: 0, mode: OREAD });
        client.ok(T::Clunk { fid: 1 });
        if is_refused(&reply) {
            break reply;
        }
        made += 1;
        assert!(made < 100);
    };
    assert_eq!(R::decode(&refused).unwrap().1, R::Error { name: ERR_FULL });
    assert_eq!(made, (64 * 1024 - Budget::FOR_FIDS - ROOT_COST - 2 * FID_COST) / (NODE_COST + 2));
    client.walk(0, 1, &["0"]);
    let rename = |name| T::Wstat { fid: 1, stat: Stat { name, ..Stat::unchanged() } };
    let taken = "x".repeat(NAME_MAX);
    client.ok(rename(&taken));
    client.ok(T::Clunk { fid: 1 });
    client.walk(0, 1, &["1"]);
    client.refused(rename(&"y".repeat(NAME_MAX)), ERR_FULL);
    client.ok(T::Remove { fid: 1 });
    client.file("one", b"");
}

#[test]
fn a_fid_over_the_budget_is_refused() {
    let mut client = Client::with_budget(ROOT_COST + Budget::FOR_FIDS);
    let most = (Budget::FOR_FIDS / FID_COST) as u32;
    for fid in 1..most {
        client.walk(0, fid, &[]);
    }
    client.refused(walk(0, most, &[]), ERR_FULL);
    client.ok(T::Clunk { fid: 1 });
    client.walk(0, most, &[]);
}

#[test]
fn a_budget_with_no_room_for_the_root_starts_nothing() {
    assert_eq!(Server::new(ROOT_COST + Budget::FOR_FIDS - 1).err(), Some(ERR_FULL));
    assert_eq!(serve(0, |_| Some(0), |_| true), Err(ERR_FULL));
}

#[test]
fn one_byte_far_into_a_file_costs_no_more_than_the_file() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, OWRITE);
    let before = client.server.usage().2;
    for offset in [FILE_MAX - 2, FILE_MAX - 1] {
        client.write(1, offset as u64, b"x");
        assert_eq!(client.server.usage().2, before + offset + 1);
    }
}

#[test]
fn a_cut_file_gives_its_memory_back() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, ORDWR);
    client.write(1, 0, &[1; 8000]);
    let (before, used) = (in_use(), client.server.usage().2);
    client.ok(T::Wstat { fid: 1, stat: Stat { length: 10, ..Stat::unchanged() } });
    assert_eq!(in_use(), before - 7990);
    assert_eq!(client.server.usage().2, used - 7990);
    client.walk(0, 2, &["f"]);
    client.ok(T::Open { fid: 2, mode: OWRITE | OTRUNC });
    assert_eq!(client.server.usage().2, used - 8000 + FID_COST);
}

/// With no memory left at any point every request is granted or refused, and what
/// is refused can be done later.  An allocation that cannot fail would end this
/// test, and all the others.
#[test]
fn no_request_ends_a_server_without_memory() {
    for allocations in 0..4 {
        let mut client = Client::new();
        client.file("old", &[1; 100]);
        client.walk(0, 1, &["old"]);
        client.ok(T::Open { fid: 1, mode: ORDWR });
        client.allocations = allocations;
        let far = T::Write { fid: 1, offset: 5000, data: b"far" };
        if allocations == 0 {
            client.refused(far, ERR_NOMEM);
            assert_eq!(client.stat(1).2, 100);
        }
        for fid in 2..12 {
            client.ask(walk(0, fid, &[]));
        }
        for fid in 2..12 {
            let name = format!("new{fid}");
            client.ask(T::Create { fid, name: &name, perm: 0o644, mode: ORDWR });
            client.ask(T::Write { fid, offset: 0, data: b"new" });
            client.ask(T::Wstat { fid, stat: Stat { name: "a", length: 1, ..Stat::unchanged() } });
            client.ask(T::Remove { fid });
        }
        client.ask(T::Wstat { fid: 1, stat: Stat { length: 10, ..Stat::unchanged() } });
        client.ask(T::Version { msize: 8192, version: VERSION });
        client.ask(T::Attach { fid: 0, afid: NOFID, uname: "none", aname: "" });
        client.allocations = usize::MAX;
        client.start(8192);
        client.file("later", b"data");
        client.server.usage();
    }
}

#[test]
fn every_reply_fits_the_smallest_messages() {
    let mut client = Client::new();
    let long = "n".repeat(NAME_MAX);
    client.file(&long, &[1; 1000]);
    client.file("other", b"");
    client.start(MSIZE_MIN as u32);
    client.walk(0, 1, &[&long]);
    let reply = client.ask(T::Open { fid: 1, mode: OREAD });
    assert!(matches!(R::decode(&reply).unwrap().1, R::Open { iounit: 488, .. }));
    assert_eq!(client.read(1, 0, u32::MAX), [1; 488]);
    assert_eq!(client.stat(1).3, long);
    client.walk(0, 2, &[]);
    client.ok(T::Open { fid: 2, mode: OREAD });
    assert_eq!(client.list(2, u32::MAX), [&long, "other"]);
    assert_eq!(client.walk(0, 3, &[".."; MAXWELEM]).len(), MAXWELEM);
}

#[test]
fn the_record_of_a_directory_says_so_everywhere() {
    let mut client = Client::new();
    client.create(1, "d", DMDIR | 0o750, OREAD);
    let record = Stat {
        ty: 0,
        dev: 0,
        qid: Qid { path: 2, version: 0, ty: QTDIR },
        mode: DMDIR | 0o750,
        atime: 0,
        mtime: 0,
        length: 0,
        name: "d",
        uid: OWNER,
        gid: OWNER,
        muid: OWNER,
    };
    let reply = client.ask(T::Stat { fid: 1 });
    assert_eq!(R::decode(&reply).unwrap().1, R::Stat { stat: record });
}

#[test]
fn a_directory_has_a_new_version_when_a_file_comes_or_goes() {
    let mut client = Client::new();
    let version = |client: &mut Client| client.stat(0).0.version;
    assert_eq!(version(&mut client), 0);
    client.create(1, "f", 0o644, OWRITE);
    assert_eq!(version(&mut client), 1);
    client.write(1, 0, b"data");
    assert_eq!(version(&mut client), 1);
    client.ok(T::Remove { fid: 1 });
    assert_eq!(version(&mut client), 2);
}

#[test]
fn a_write_of_nothing_or_one_that_fails_makes_no_new_version() {
    let mut client = Client::with_budget(64 * 1024);
    client.create(1, "f", 0o644, OWRITE);
    client.write(1, 0, b"data");
    let before = client.stat(1);
    client.write(1, 0, b"");
    client.refused(T::Write { fid: 1, offset: u64::MAX, data: b"x" }, ERR_FILEMAX);
    client.refused(T::Write { fid: 1, offset: 60_000, data: b"x" }, ERR_FULL);
    client
        .refused(T::Wstat { fid: 1, stat: Stat { length: 60_000, ..Stat::unchanged() } }, ERR_FULL);
    assert_eq!(client.stat(1), before);
}

#[test]
fn only_a_version_has_no_tag() {
    let mut client = Client::new();
    for request in [T::Stat { fid: 0 }, T::Clunk { fid: 0 }, T::Flush { oldtag: 1 }] {
        let reply = client.ask_as(NOTAG, request);
        assert_eq!(R::decode(&reply).unwrap().1, R::Error { name: ERR_TAG });
    }
    client.ok(T::Stat { fid: 0 });
}

/// Whether `reply` is an Rerror.
fn is_refused(reply: &[u8]) -> bool {
    matches!(R::decode(reply).unwrap().1, R::Error { .. })
}

/// The replies as the bytes the protocol says, written out by hand.
#[test]
fn replies_are_the_bytes_of_the_protocol() {
    let mut client = Client::new();
    client.file("ab", b"xyz");
    let mut ask = |request| client.ask(request);
    let qid = b"\0\x01\0\0\0\x02\0\0\0\0\0\0\0";
    let walked = [&b"\x16\0\0\0\x6f\x07\0\x01\0"[..], qid].concat();
    assert_eq!(ask(walk(0, 1, &["ab"])), walked);
    let opened = [&b"\x18\0\0\0\x71\x07\0"[..], qid, b"\xe8\x1f\0\0"].concat();
    assert_eq!(ask(T::Open { fid: 1, mode: OREAD }), opened);
    let record = [
        &b"\x3d\0\0\0\0\0\0\0"[..],
        qid,
        b"\xa4\x01\0\0\0\0\0\0\0\0\0\0\x03\0\0\0\0\0\0\0",
        b"\x02\0ab\x04\0none\x04\0none\x04\0none",
    ]
    .concat();
    let stat = [&b"\x48\0\0\0\x7d\x07\0\x3f\0"[..], &record].concat();
    assert_eq!(ask(T::Stat { fid: 1 }), stat);
    ask(walk(0, 2, &[]));
    ask(T::Open { fid: 2, mode: OREAD });
    let listed = [&b"\x4a\0\0\0\x75\x07\0\x3f\0\0\0"[..], &record].concat();
    assert_eq!(ask(T::Read { fid: 2, offset: 0, count: 8192 }), listed);
    let refused = b"\x1c\0\0\0\x6b\x07\0\x13\0file does not exist";
    assert_eq!(ask(walk(0, 3, &["c"])), refused);
}

#[test]
fn a_message_that_makes_no_sense_is_refused_and_the_next_is_answered() {
    let mut client = Client::new();
    let tag = TAG.to_le_bytes();
    let bad: [&[u8]; 4] = [
        &[7, 0, 0, 0, 200, tag[0], tag[1]],
        &[7, 0, 0, 0, 106, tag[0], tag[1]],
        &[7, 0, 0, 0, 120, tag[0], tag[1]],
        &[12, 0, 0, 0, 120, tag[0], tag[1], 0, 0, 0, 0, 9],
    ];
    for message in bad {
        let reply = client.send(message);
        assert!(matches!(R::decode(&reply).unwrap().1, R::Error { .. }), "{message:?}");
    }
    client.ok(T::Stat { fid: 0 });
    assert!(client.server.reply(&[9, 0, 0, 0, 120, 0, 0], &mut [0; MSIZE]).is_err());
}

/// Serve the bytes `input`, given `step` at a time, and give the result and all
/// that was written.
fn serve_bytes(mut input: &[u8], step: usize) -> (Result<(), &'static str>, Vec<u8>) {
    let mut output = Vec::new();
    let read = |buf: &mut [u8]| {
        let n = buf.len().min(input.len()).min(step);
        buf[..n].copy_from_slice(&input[..n]);
        input = &input[n..];
        Some(n)
    };
    let served = serve(BUDGET, read, |reply| {
        output.extend_from_slice(reply);
        true
    });
    (served, output)
}

/// A version and an attach, with messages of 8192 bytes, and their replies.
const HELLO: &[u8] = b"\x13\0\0\0\x64\xff\xff\0\x20\0\0\x06\09P2000\
    \x17\0\0\0\x68\x01\0\0\0\0\0\xff\xff\xff\xff\x04\0none\0\0";
const HELLO_REPLY: &[u8] = b"\x13\0\0\0\x65\xff\xff\0\x20\0\0\x06\09P2000\
    \x14\0\0\0\x69\x01\0\x80\0\0\0\0\x01\0\0\0\0\0\0\0";

#[test]
fn a_connection_is_served_however_its_bytes_come_and_ends_quietly() {
    assert_eq!(NOTAG, 0xffff);
    for step in [1, 2, 3, 5, 19, 4096] {
        assert_eq!(serve_bytes(HELLO, step), (Ok(()), HELLO_REPLY.to_vec()), "{step}");
    }
    assert_eq!(serve_bytes(b"", 1), (Ok(()), Vec::new()));
}

#[test]
fn a_connection_cut_inside_a_message_fails() {
    for len in (1..HELLO.len()).filter(|&len| len != 19) {
        assert_eq!(serve_bytes(&HELLO[..len], 4).0, Err(ERR_READ), "{len}");
    }
}

#[test]
fn a_message_of_a_size_the_connection_does_not_allow_ends_it() {
    let after = |size: u32| {
        let input = [HELLO, &size.to_le_bytes(), &[0; 9000]].concat();
        let (served, output) = serve_bytes(&input, 4096);
        assert!(output.starts_with(HELLO_REPLY));
        served
    };
    for size in [0, 4, 6] {
        assert_eq!(after(size), Err(ninep::ERR_BADLEN));
    }
    for size in [8193, u32::MAX] {
        assert_eq!(after(size), Err(ERR_TOOBIG));
    }
    let mut small = HELLO.to_vec();
    small[7..11].copy_from_slice(&512u32.to_le_bytes());
    small.extend_from_slice(&513u32.to_le_bytes());
    assert_eq!(serve_bytes(&small, 4096).0, Err(ERR_TOOBIG));
}

#[test]
fn a_connection_that_does_not_read_or_write_fails() {
    assert_eq!(serve(BUDGET, |_| None, |_| true), Err(ERR_READ));
    let mut input = HELLO;
    let read = |buf: &mut [u8]| {
        let (now, rest) = input.split_at(buf.len());
        buf.copy_from_slice(now);
        input = rest;
        Some(now.len())
    };
    assert_eq!(serve(BUDGET, read, |_| false), Err(ERR_WRITE));
}

/// A request that is held gets no reply, and its flush does, after which the tag is
/// used again.  The bytes of the flush are those of the manual's flush(5).
#[test]
fn a_flush_overtakes_a_reply_that_is_held() {
    let stat = b"\x0b\0\0\0\x7c\x05\0\0\0\0\0";
    let flush = b"\x09\0\0\0\x6c\x06\0\x05\0";
    let mut input = &[HELLO, stat, flush, stat].concat()[..];
    let mut output = Vec::new();
    let mut held = Vec::new();
    let is_held = |message: &[u8]| {
        let is_held = message[4] == 124 && held.is_empty();
        if is_held {
            held.extend_from_slice(message);
        }
        is_held
    };
    let read = |buf: &mut [u8]| {
        let n = buf.len().min(input.len());
        buf[..n].copy_from_slice(&input[..n]);
        input = &input[n..];
        Some(n)
    };
    let write = |reply: &[u8]| {
        output.extend_from_slice(reply);
        true
    };
    assert_eq!(serve_holding(BUDGET, is_held, read, write), Ok(()));
    assert_eq!(held, stat);
    let replies = output.strip_prefix(HELLO_REPLY).expect("the replies to the start");
    let rest = replies.strip_prefix(b"\x07\0\0\0\x6d\x06\0").expect("the reply to the flush");
    assert_eq!(rest[4..7], [125, 5, 0]);
}
