//! Requests that are refused, odd ones, and what is left after them, asked of a server of
//! files in memory and of one of files on a disk; and what only the disk has: reads that fail.

mod common;

use common::client::*;
use common::disk::{BLOCKS, Disk};
use diskfs::*;
use fileserver::{
    ERR_APPEND, ERR_EXCL, ERR_FIDUSED, ERR_NOFID, ERR_OPENMODE, ERR_TOOMANY as ERR_FIDS, NFID,
    Tree, serve,
};
use ninep::msg::{NOFID, NOTAG, OEXEC, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, R, T, VERSION};
use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP, QTAPPEND, Stat};

const KEEP: Stat<'static> = Stat::unchanged();

/// Run `f` with a client of each tree.
macro_rules! both {
    ($f:ident) => {
        $f(&mut Client::new(memfs::Tree::new(64 << 20, "none").unwrap()));
        $f(&mut Client::new(Disk::formatted(BLOCKS).mount()));
    };
}

/// The names in the root.
fn names<F: Tree>(client: &mut Client<F>) -> Vec<String> {
    client.walk(0, 901, &[]);
    client.ok(T::Open { fid: 901, mode: OREAD });
    let names = client.list(901, 8192);
    client.ok(T::Clunk { fid: 901 });
    names
}

#[test]
fn a_create_that_is_refused_leaves_the_fid_and_the_directory() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.file("f", b"data");
        client.walk(0, 1, &[]);
        let create = |name, perm, mode| T::Create { fid: 1, name, perm, mode };
        let long = "x".repeat(NAME_MAX + 1);
        for name in ["", ".", "..", "a/b", "a\n", &long] {
            client.refused(create(name, 0o644, OREAD), ERR_BADNAME);
        }
        client.refused(create("f", 0o644, OWRITE | OTRUNC), ERR_EXISTS);
        for mode in [0x04, 0x20, 0x80] {
            client.refused(create("g", 0o644, mode), ERR_OPENMODE);
        }
        for mode in [OWRITE, ORDWR, OEXEC, OREAD | OTRUNC, OREAD | ORCLOSE] {
            client.refused(create("g", DMDIR | 0o755, mode), ERR_ISDIR);
        }
        client.refused(create("g", 0x0100_0000 | 0o644, OREAD), ERR_BADMODE);
        assert_eq!((client.stat(1).3.as_str(), names(client)), ("/", vec!["f".into()]));
        client.walk(0, 2, &["f"]);
        client.refused(T::Create { fid: 2, name: "g", perm: 0, mode: OREAD }, ERR_NOTDIR);
        client.ok(create(&long[1..], 0o644, OREAD));
        assert_eq!(client.stat(1).3, long[1..]);
    }
    both!(run);
}

#[test]
fn a_directory_is_not_opened_to_be_changed() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.walk(0, 1, &[]);
        for mode in [OWRITE, ORDWR, OREAD | OTRUNC, OREAD | ORCLOSE] {
            client.refused(T::Open { fid: 1, mode }, ERR_ISDIR);
        }
        client.ok(T::Open { fid: 1, mode: OREAD });
    }
    both!(run);
}

#[test]
fn a_remove_clunks_the_fid_even_when_it_is_refused() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.create(1, "d", DMDIR | 0o755, OREAD);
        client.walk(0, 2, &["d"]);
        client.ok(T::Create { fid: 2, name: "f", perm: 0o644, mode: OWRITE });
        client.walk(0, 3, &["d"]);
        client.refused(T::Remove { fid: 3 }, ERR_NOTEMPTY);
        client.refused(T::Clunk { fid: 3 }, ERR_NOFID);
        client.ok(T::Remove { fid: 2 });
        client.ok(T::Remove { fid: 1 });
        client.refused(T::Remove { fid: 0 }, ERR_ROOT);
        client.refused(T::Stat { fid: 0 }, ERR_NOFID);
    }
    both!(run);
}

/// A removed directory that is still open takes no files, leads nowhere, and is empty.
#[test]
fn what_was_removed_is_in_no_directory() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.create(1, "d", DMDIR | 0o755, OREAD);
        client.create(2, "f", 0o644, ORDWR);
        client.write(2, 0, b"data");
        for (name, at) in [("d", 3), ("f", 4)] {
            client.walk(0, at, &[name]);
            client.walk(0, 10, &[name]);
            client.ok(T::Remove { fid: 10 });
            client.refused(walk(at, 10, &[]), ERR_GONE);
            client.refused(T::Remove { fid: at }, ERR_GONE);
        }
        client.refused(T::Wstat { fid: 1, stat: Stat { name: "e", ..KEEP } }, ERR_GONE);
        assert!(client.read(1, 0, 100).is_empty());
        client.file("f", b"new");
        client.write(2, 4, b" more");
        client.ok(T::Wstat { fid: 2, stat: Stat { length: 6, ..KEEP } });
        client.refused(T::Wstat { fid: 2, stat: Stat { name: "g", length: 0, ..KEEP } }, ERR_GONE);
        assert_eq!(client.read(2, 0, 100), b"data m");
        client.ok(T::Clunk { fid: 2 });
        client.refused(T::Stat { fid: 2 }, ERR_NOFID);
        assert_eq!(names(client), ["f"]);
    }
    both!(run);
}

#[test]
fn a_rename_takes_only_a_good_and_new_name() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.create(1, "d", DMDIR | 0o755, OREAD);
        client.file("f", b"data");
        client.walk(0, 2, &["f"]);
        let long = "x".repeat(NAME_MAX + 1);
        let before = client.stat(2);
        for (name, err) in [
            (".", ERR_BADNAME),
            ("..", ERR_BADNAME),
            ("a/b", ERR_BADNAME),
            ("a\x7f", ERR_BADNAME),
            (&long, ERR_BADNAME),
            ("d", ERR_EXISTS),
        ] {
            let stat = Stat { name, mode: 0o600, mtime: 9, length: 1, ..KEEP };
            client.refused(T::Wstat { fid: 2, stat }, err);
        }
        assert_eq!(client.stat(2), before);
        assert_eq!(client.mtime(2), 0);
        client.ok(T::Wstat { fid: 2, stat: Stat { name: &long[1..], ..KEEP } });
        client.ok(T::Wstat { fid: 2, stat: Stat { name: "f", ..KEEP } });
        assert_eq!(names(client).len(), 2);
    }
    both!(run);
}

/// The table is full of fids: one can still move, and nothing else makes a new one.
#[test]
#[cfg_attr(miri, ignore)]
fn a_full_table_of_fids_still_lets_one_move() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.create(1, "d", DMDIR | 0o755, OREAD);
        for fid in 2..NFID as u32 {
            client.walk(0, fid, &[]);
        }
        let attach = T::Attach { fid: 5000, afid: NOFID, uname: USER, aname: "" };
        client.refused(attach, ERR_FIDS);
        client.refused(walk(0, 5000, &["d"]), ERR_FIDS);
        client.refused(walk(0, 2, &["d"]), ERR_FIDUSED);
        client.walk(2, 2, &["d"]);
        assert_eq!(client.stat(2).3, "d");
        client.ok(T::Remove { fid: 1 });
        client.ok(attach);
        client.ok(T::Version { msize: 8192, version: VERSION });
        assert_eq!(client.server.fid_count(), 0);
    }
    both!(run);
}

/// Bytes that are no request have an error for their reply, with the tag they came with.
#[test]
fn a_message_that_makes_no_sense_is_answered() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.file("f", b"");
        let messages: [&[u8]; 6] = [
            &[7, 0, 0, 0, 120, 5, 0],
            &[7, 0, 0, 0, 106, 5, 0],
            &[7, 0, 0, 0, 0, 5, 0],
            &[11, 0, 0, 0, 121, 5, 0, 0, 0, 0, 0],
            &[12, 0, 0, 0, 120, 5, 0, 0, 0, 0, 0, 0],
            &[17, 0, 0, 0, 110, 5, 0, 0, 0, 0, 0, 1, 0, 0, 0, 17, 0],
        ];
        for message in messages {
            let reply = client.send(message);
            assert!(matches!(R::decode(&reply).unwrap(), (5, R::Error { .. })), "{message:?}");
        }
        assert_eq!(names(client), ["f"]);
    }
    both!(run);
}

/// An open that empties does not touch a file to append to: nor does an offset say where
/// a write to it goes.
#[test]
fn a_file_to_append_to_is_neither_emptied_nor_written_elsewhere() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.time.set(10);
        client.create(1, "log", DMAPPEND | 0o666, OWRITE);
        client.write(1, u64::MAX, b"one");
        client.time.set(20);
        client.walk(0, 2, &["log"]);
        let before = client.stat(1);
        client.ok(T::Open { fid: 2, mode: OWRITE | OTRUNC });
        assert_eq!((client.stat(1), client.mtime(1)), (before, 10));
        client.write(2, 0, b"two");
        client.refused(T::Wstat { fid: 2, stat: Stat { length: 0, ..KEEP } }, ERR_APPEND);
        client.ok(T::Clunk { fid: 2 });
        client.walk(0, 2, &["log"]);
        client.ok(T::Open { fid: 2, mode: OREAD });
        assert_eq!(client.read(2, 0, 100), b"onetwo");
        assert_eq!(client.stat(2).0.ty, QTAPPEND);
        client.ok(T::Wstat { fid: 2, stat: Stat { mode: 0o666, ..KEEP } });
        client.write(1, 0, b"T");
        assert_eq!(client.read(2, 0, 100), b"Tnetwo");
    }
    both!(run);
}

/// One fid at a time has a file for exclusive use, and the mark comes and goes by a wstat.
#[test]
fn a_file_for_exclusive_use_has_one_fid() {
    fn run<F: Tree>(client: &mut Client<F>) {
        let mode = DMEXCL | DMTMP | 0o666;
        client.create(1, "lock", mode, OWRITE);
        assert_eq!(client.stat(1).0.ty, (mode >> 24) as u8);
        client.walk(0, 2, &["lock"]);
        client.refused(T::Open { fid: 2, mode: OREAD }, ERR_EXCL);
        client.ok(T::Wstat { fid: 1, stat: Stat { mode: DMTMP | 0o666, ..KEEP } });
        client.ok(T::Open { fid: 2, mode: OREAD });
        client.ok(T::Clunk { fid: 2 });
        client.ok(T::Wstat { fid: 1, stat: Stat { mode, ..KEEP } });
        client.ok(T::Clunk { fid: 1 });
        client.walk(0, 2, &["lock"]);
        client.ok(T::Open { fid: 2, mode: OREAD });
    }
    both!(run);
}

/// The one fid that has a file for exclusive use lets go of it however it ends.
#[test]
fn a_file_for_exclusive_use_is_let_go_by_every_end_of_a_fid() {
    let disk = Disk::formatted(BLOCKS);
    let mut client = Client::new(disk.mount());
    client.create(1, "lock", DMEXCL | 0o666, OWRITE);
    client.start(8192);
    client.walk(0, 1, &["lock"]);
    client.ok(T::Open { fid: 1, mode: OWRITE });
    assert_eq!(serve(&mut client.server, |_| Some(0), |_| true), Ok(()));
    client.start(8192);
    client.walk(0, 1, &["lock"]);
    let empty = |fid| T::Open { fid, mode: OWRITE | OTRUNC };
    disk.0.borrow_mut().reads_left = 4;
    client.refused(empty(1), common::disk::ERR_DISK);
    disk.mend();
    client.walk(0, 2, &["lock"]);
    client.ok(empty(2));
    client.refused(empty(1), ERR_EXCL);
    client.ok(T::Remove { fid: 2 });
    client.refused(empty(1), ERR_GONE);
    client.create(3, "lock", DMEXCL | 0o666, OWRITE);
}

/// Each read of the disk fails in turn, with all after it until the request ends.  What had been
/// written before and was granted is there, and what is granted after is too.  Where the disk
/// couldn't undo a write either, that takes a repair first.
#[test]
fn a_read_that_fails_loses_nothing_that_was_granted() {
    let step = if cfg!(miri) { 17 } else { 1 };
    let (one, two) = ([1; 8000], [2; 8000]);
    let (mut refused, mut stopped) = (0, 0);
    for reads in (0..).step_by(step) {
        let mut disk = Disk::formatted(BLOCKS);
        let mut client = Client::new(disk.mount());
        client.create(1, "f", 0o644, ORDWR);
        let mut want = Vec::new();
        for at in 0..8 {
            client.write(1, at * 8000, &one);
            want.extend_from_slice(&one);
        }
        client.file("gone", &one);
        disk.0.borrow_mut().reads_left = reads;
        client.ask(walk(0, 2, &["gone"]));
        client.ask(T::Remove { fid: 2 });
        for at in 8..12 {
            let write = T::Write { fid: 1, offset: at * 8000, data: &two };
            let reply = client.ask(write);
            let is_over = disk.0.borrow().reads_left > 0;
            if matches!(R::decode(&reply).unwrap().1, R::Error { .. }) {
                assert!(!is_over);
                disk.mend();
                refused += 1;
                if R::decode(&client.ask(write)).unwrap().1 == (R::Error { name: ERR_STOPPED }) {
                    stopped += 1;
                    client.server.clunk_all().unwrap();
                    disk.repair();
                    client = Client::new(disk.mount());
                    client.walk(0, 1, &["f"]);
                    client.ok(T::Open { fid: 1, mode: ORDWR });
                }
                client.write(1, at * 8000, &two);
            }
            want.extend_from_slice(&two);
        }
        let is_done = (1..usize::MAX / 2).contains(&disk.0.borrow().reads_left);
        disk.mend();
        client.file("later", &two);
        client.server.clunk_all().unwrap();
        disk.repair();
        assert_eq!(disk.check().0, []);
        let mut client = Client::new(disk.mount());
        client.walk(0, 1, &["f"]);
        client.ok(T::Open { fid: 1, mode: OREAD });
        let mut got = Vec::new();
        while got.len() < want.len() {
            let part = client.read(1, got.len() as u64, 8000);
            assert!(!part.is_empty(), "{reads}");
            got.extend(part);
        }
        assert!(got == want, "{reads}");
        client.walk(0, 2, &["later"]);
        assert_eq!(client.stat(2).2, 8000);
        if is_done {
            assert!(reads > 20);
            break;
        }
    }
    assert!(stopped * 2 < refused, "{stopped} of {refused}");
}

/// A second version, or one that is refused, in the middle: the tag may be any.
#[test]
fn a_version_starts_again_whatever_came_before() {
    fn run<F: Tree>(client: &mut Client<F>) {
        client.create(1, "f", 0o644, OWRITE | ORCLOSE);
        client.ask_as(TAG, T::Version { msize: 100, version: VERSION });
        client.refused(T::Stat { fid: 0 }, ERR_NOFID);
        let reply = client.ask_as(NOTAG, T::Version { msize: 600, version: VERSION });
        let version = R::Version { msize: 600, version: VERSION };
        assert_eq!(R::decode(&reply).unwrap().1, version);
        client.start(8192);
        assert!(names(client).is_empty());
    }
    both!(run);
}
