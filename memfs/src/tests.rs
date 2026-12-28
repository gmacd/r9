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
use crate::tree::*;

/// The tag of every request but a version.
const TAG: u16 = 7;

/// The fid of the root in every test.
const ROOT_FID: u32 = 0;

/// A server and the client's side of its connection.
struct Client(Server);

impl Client {
    /// A client that has agreed on a version and attached to the root.
    fn new() -> Client {
        let mut client = Client(Server::new());
        client.start(MSIZE as u32);
        client
    }

    /// Agree on a version with messages of up to `msize` bytes, and attach.
    fn start(&mut self, msize: u32) {
        self.ok(T::Version { msize, version: VERSION });
        self.ok(T::Attach { fid: ROOT_FID, afid: NOFID, uname: "none", aname: "" });
    }

    /// Send `request` and give the bytes of the reply, whose tag must be the
    /// request's.
    fn ask(&mut self, request: T) -> Vec<u8> {
        let mut message = [0; MSIZE];
        let len = request.encode(TAG, &mut message).expect("the request fits");
        self.send(&message[..len])
    }

    /// Send the bytes `message` and give those of the reply.
    fn send(&mut self, message: &[u8]) -> Vec<u8> {
        let mut out = vec![0; MSIZE];
        let len = self.0.reply(message, &mut out).expect("the server goes on");
        out.truncate(len);
        assert_eq!(R::decode(&out).expect("the reply decodes").0, TAG);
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

/// A server with nothing but its root and that attached.
const EMPTY: (usize, usize, usize) = (1, 1, 0);

#[test]
fn a_version_takes_the_smaller_msize_and_drops_every_fid() {
    let mut client = Client::new();
    client.file("kept", b"data");
    client.create(1, "brief", 0o644, OWRITE | ORCLOSE);
    for (asked, given) in [(100_000, MSIZE as u32), (4096, 4096), (512, 512)] {
        let reply = client.ask(T::Version { msize: asked, version: VERSION });
        assert_eq!(R::decode(&reply).unwrap().1, R::Version { msize: given, version: VERSION });
        assert_eq!(client.0.msize(), given as usize);
        assert_eq!(client.0.usage().0, 0);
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
    let mut client = Client(Server::new());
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

#[test]
fn there_are_so_many_fids_and_no_more() {
    let mut client = Client::new();
    for fid in 1..NFID as u32 {
        client.walk(0, fid, &[]);
    }
    client.refused(walk(0, NFID as u32, &[]), ERR_TOOMANY);
    client.ok(T::Clunk { fid: 5 });
    client.walk(0, NFID as u32, &[]);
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
    assert_eq!(client.0.usage(), (2, 2, 0));
    client.walk(0, 2, &["f"]);
    client.refused(T::Create { fid: 2, name: "g", perm: 0, mode: OREAD }, ERR_NOTDIR);
    client.ok(create(&long[1..], 0o644, OREAD));
    assert_eq!(client.stat(1).3, long[1..]);
}

#[test]
fn a_directory_reads_as_whole_records_however_small_the_reads() {
    let mut client = Client::new();
    let names: Vec<String> = (0..200).map(|i| format!("file{i}")).collect();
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
    assert_eq!(client.0.usage(), (0, 1, 0));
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
    client.ok(T::Clunk { fid: 1 });
    client.walk(0, 1, &["f"]);
    client.ok(T::Remove { fid: 1 });
    assert_eq!(client.0.usage(), EMPTY);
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
    assert_eq!(client.0.usage(), EMPTY);
}

#[test]
fn a_file_opened_to_go_on_close_goes_with_its_fid() {
    let mut client = Client::new();
    client.create(1, "f", 0o644, OWRITE | ORCLOSE);
    client.write(1, 0, b"data");
    client.ok(T::Clunk { fid: 1 });
    client.refused(walk(0, 1, &["f"]), ERR_NOENT);
    assert_eq!(client.0.usage(), EMPTY);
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
        Stat { mtime: 1, length: 0, ..KEEP },
        Stat { gid: "sys", ..KEEP },
        Stat { qid: Qid::default(), ..KEEP },
    ];
    for stat in others {
        client.refused(wstat(stat), ERR_FIXED);
    }
    assert_eq!(client.stat(2), before);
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
fn ten_thousand_files_leave_nothing_behind() {
    let mut client = Client::new();
    for i in 0..10_000 {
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
        assert_eq!(client.0.usage(), EMPTY);
    }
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
    assert!(client.0.reply(&[9, 0, 0, 0, 120, 0, 0], &mut [0; MSIZE]).is_err());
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
    let served = serve(read, |reply| {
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
    assert_eq!(serve(|_| None, |_| true), Err(ERR_READ));
    let mut input = HELLO;
    let read = |buf: &mut [u8]| {
        let (now, rest) = input.split_at(buf.len());
        buf.copy_from_slice(now);
        input = rest;
        Some(now.len())
    };
    assert_eq!(serve(read, |_| false), Err(ERR_WRITE));
}
