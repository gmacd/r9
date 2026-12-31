//! What the server and its tree take of the budget and of memory, and the bytes of a
//! connection.  What requests do that is the same for every tree is tested in the
//! `fileserver` crate.

extern crate std;

#[allow(dead_code)]
#[path = "../../fileserver/tests/common/client.rs"]
mod client;

use std::boxed::Box;
use std::format;
use std::string::String;
use std::vec::Vec;

use fileserver::*;
use ninep::msg::{NOFID, NOTAG, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, R, T, VERSION};
use ninep::{DMAPPEND, DMDIR, Stat};

use super::serve;
use crate::budget::*;
use crate::testalloc::{in_use, with_allocations};
use crate::tree::{Tree, *};
use client::*;

/// The budget of a server whose test is not about it.
const BUDGET: usize = 64 * 1024 * 1024;

/// How many times a test does what must leave nothing behind.
const CYCLES: usize = if cfg!(miri) { 20 } else { 10_000 };

fn new_tree() -> Tree {
    Tree::new(BUDGET, "none").expect("room for the root")
}

fn new_client() -> Client<Tree> {
    Client::new(new_tree())
}

/// A client of a server with a budget of `budget` bytes.
fn client_with(budget: usize) -> Client<Tree> {
    Client::new(Tree::new(budget, "none").expect("room for the root"))
}

trait Usage {
    /// The number of fids and of files, and what is used of the budget, which must
    /// be what they cost.
    fn usage(&self) -> (usize, usize, usize);
}

impl<C: FnMut() -> u32> Usage for Server<Tree, C> {
    fn usage(&self) -> (usize, usize, usize) {
        let (files, cost) = self.tree().usage();
        let used = self.tree().budget.used();
        assert_eq!(used, cost + self.fid_count() * FID_COST);
        (self.fid_count(), files, used)
    }
}

/// What an empty root costs.
const ROOT_COST: usize = NODE_COST + 1;

/// A server with nothing but its root and that attached.
const EMPTY: (usize, usize, usize) = (1, 1, ROOT_COST + FID_COST);

#[test]
fn a_version_takes_the_smaller_msize_and_drops_every_fid() {
    let mut client = new_client();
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
fn a_create_refuses_bad_names_and_modes_and_makes_nothing() {
    let mut client = new_client();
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
fn a_remove_clunks_the_fid_even_when_it_is_refused() {
    let mut client = new_client();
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
    let mut client = new_client();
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
    let mut client = new_client();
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
    let mut client = new_client();
    client.create(1, "f", 0o644, OWRITE | ORCLOSE);
    client.write(1, 0, b"data");
    client.ok(T::Clunk { fid: 1 });
    client.refused(walk(0, 1, &["f"]), ERR_NOENT);
    assert_eq!(client.server.usage(), EMPTY);
}

#[test]
fn many_files_leave_nothing_behind() {
    let mut client = new_client();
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
    let mut client = new_client();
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
    let mut client = client_with(64 * 1024);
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
    /// Room for one more long name when it is full, and not for two.
    const FULL: usize = 64 * 1024 + 200;
    let mut client = client_with(FULL);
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
    assert_eq!(made, (FULL - Budget::FOR_FIDS - ROOT_COST - 2 * FID_COST) / (NODE_COST + 2));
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
    let mut client = client_with(ROOT_COST + Budget::FOR_FIDS);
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
    assert_eq!(Tree::new(ROOT_COST + Budget::FOR_FIDS - 1, "none").err(), Some(ERR_FULL));
    assert_eq!(serve(0, "none", || 0, |_| Some(0), |_| true), Err(ERR_FULL));
}

#[test]
fn one_byte_far_into_a_file_costs_no_more_than_the_file() {
    let mut client = new_client();
    client.create(1, "f", 0o644, OWRITE);
    let before = client.server.usage().2;
    for offset in [FILE_MAX - 2, FILE_MAX - 1] {
        client.write(1, offset as u64, b"x");
        assert_eq!(client.server.usage().2, before + offset + 1);
    }
}

#[test]
fn a_cut_file_gives_its_memory_back() {
    let mut client = new_client();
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
        let mut client = new_client();
        client.file("old", &[1; 100]);
        client.walk(0, 1, &["old"]);
        client.ok(T::Open { fid: 1, mode: ORDWR });
        client.around = Box::new(move |f| with_allocations(allocations, f));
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
        client.around = Box::new(|f| f());
        client.start(8192);
        client.file("later", b"data");
        client.server.usage();
    }
}

#[test]
fn a_write_of_nothing_or_one_that_fails_makes_no_new_version() {
    let mut client = client_with(64 * 1024);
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

/// The replies as the bytes the protocol says, written out by hand.
#[test]
fn replies_are_the_bytes_of_the_protocol() {
    let mut client = new_client();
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
    let mut client = new_client();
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
    let served = serve(
        BUDGET,
        "none",
        || 0,
        read,
        |reply| {
            output.extend_from_slice(reply);
            true
        },
    );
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
    assert_eq!(serve(BUDGET, "none", || 0, |_| None, |_| true), Err(ERR_READ));
    let mut input = HELLO;
    let read = |buf: &mut [u8]| {
        let (now, rest) = input.split_at(buf.len());
        buf.copy_from_slice(now);
        input = rest;
        Some(now.len())
    };
    assert_eq!(serve(BUDGET, "none", || 0, read, |_| false), Err(ERR_WRITE));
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
    assert_eq!(serve_holding(&mut Server::new(new_tree(), || 0), is_held, read, write), Ok(()));
    assert_eq!(held, stat);
    let replies = output.strip_prefix(HELLO_REPLY).expect("the replies to the start");
    let rest = replies.strip_prefix(b"\x07\0\0\0\x6d\x06\0").expect("the reply to the flush");
    assert_eq!(rest[4..7], [125, 5, 0]);
}

/// Whether `reply` is an Rerror.
fn is_refused(reply: &[u8]) -> bool {
    matches!(R::decode(reply).unwrap().1, R::Error { .. })
}

/// A file has who made it as its owner and who wrote it last, and the group of its directory.  Only
/// the owner of the root makes files there, until its mode lets others.
#[test]
fn files_belong_to_who_makes_them() {
    const BOB: u32 = 90;
    const NONE: u32 = 91;
    let mut client = Client::new(Tree::new(BUDGET, "ann").expect("room for the root"));
    client.server.set_checks(true);
    for (fid, uname) in [(ROOT_FID + 1, "ann"), (BOB, "bob"), (NONE, "none")] {
        client.ok(T::Attach { fid, afid: NOFID, uname, aname: "" });
    }
    const ANN: u32 = ROOT_FID + 1;
    let keep = Stat::unchanged();
    let make = |name, perm| T::Create { fid: 2, name, perm, mode: OWRITE };
    let owners = |client: &mut Client<Tree>, name| {
        client.walk(ANN, 3, &[name]);
        let reply = client.ask(T::Stat { fid: 3 });
        client.ok(T::Clunk { fid: 3 });
        let R::Stat { stat } = R::decode(&reply).unwrap().1 else { panic!("no stat of {name}") };
        (String::from(stat.uid), String::from(stat.gid), String::from(stat.muid))
    };
    let are = |uid: &str, gid: &str, muid: &str| (uid.into(), gid.into(), muid.into());

    for user in [BOB, NONE] {
        client.walk(user, 2, &[]);
        client.refused(make("theirs", 0o600), ERR_PERM);
        client.ok(T::Clunk { fid: 2 });
    }
    client.walk(ANN, 2, &[]);
    client.ok(make("shared", 0o666));
    client.ok(T::Wstat { fid: 2, stat: Stat { mode: 0o666, ..keep } });
    client.ok(T::Clunk { fid: 2 });
    client.walk(ANN, 2, &[]);
    client.ok(make("own", 0o600));
    client.ok(T::Clunk { fid: 2 });
    assert_eq!(owners(&mut client, "own"), are("ann", "ann", "ann"));

    client.walk(BOB, 2, &["own"]);
    client.refused(T::Open { fid: 2, mode: OREAD }, ERR_PERM);
    client.refused(T::Wstat { fid: 2, stat: Stat { mode: 0o666, ..keep } }, ERR_PERM);
    client.refused(T::Remove { fid: 2 }, ERR_PERM);
    client.walk(BOB, 2, &["shared"]);
    client.ok(T::Open { fid: 2, mode: OWRITE });
    client.write(2, 0, b"bob's");
    client.ok(T::Clunk { fid: 2 });
    assert_eq!(owners(&mut client, "shared"), are("ann", "ann", "bob"));

    client.walk(ANN, 2, &[]);
    client.ok(T::Wstat { fid: 2, stat: Stat { mode: DMDIR | 0o777, ..keep } });
    client.ok(T::Clunk { fid: 2 });
    for (user, name) in [(BOB, "bobs"), (NONE, "nobodys")] {
        client.walk(user, 2, &[]);
        client.ok(make(name, 0o600));
        client.refused(T::Wstat { fid: 2, stat: Stat { uid: "ann", ..keep } }, ERR_PERM);
        client.ok(T::Clunk { fid: 2 });
    }
    assert_eq!(owners(&mut client, "bobs"), are("bob", "ann", "bob"));
    assert_eq!(owners(&mut client, "nobodys"), are("none", "ann", "none"));
}

/// The root of a tree that nobody owns is open to all.
#[test]
fn a_root_of_nobody_is_for_all() {
    for (owner, mode) in [("none", 0o777), ("ann", 0o755)] {
        let mut tree = Tree::new(BUDGET, owner).expect("room for the root");
        assert_eq!(fileserver::Tree::attributes(&mut tree, ROOT).unwrap().mode, DMDIR | mode);
    }
}
