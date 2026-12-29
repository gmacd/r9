//! What requests do, asked of a server of files in memory and of one of files on a disk.
//!
//! The two answer alike, but for this:
//!
//! - A file made while a directory is read may be in the rest of it or not.
//! - Every wstat makes a new version of a file on the disk, and in memory only one that
//!   changes its length.
//! - The errors for a wstat of what cannot change are different texts, for on the disk the
//!   user and group can.

mod common;

use common::client::*;
use common::disk::{BLOCKS, Disk};
use diskfs::*;
use fileserver::{ERR_ISDIR, ERR_TOOMANY, *};
use ninep::msg::{
    MAXWELEM, NOFID, NOTAG, OEXEC, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, R, T, VERSION,
};
use ninep::{DMDIR, QTDIR, Qid, Stat};

/// A tree to test.
trait Subject: Tree + Sized {
    const IS_DISK: bool;
    const FILE_MAX: u64;
    const ERR_FIXED: &'static str;

    fn empty_tree() -> Self;

    /// Fail unless the tree has all the room it had when it was empty.
    fn assert_empty(server: &mut Server<Self, Clock>, before: usize);

    /// The room there is.
    fn room(server: &Server<Self, Clock>) -> usize;
}

impl Subject for memfs::Tree {
    const IS_DISK: bool = false;
    const FILE_MAX: u64 = memfs::FILE_MAX as u64;
    const ERR_FIXED: &'static str = "only name, mode, mtime and length can change";

    fn empty_tree() -> memfs::Tree {
        memfs::Tree::new(64 * 1024 * 1024).unwrap()
    }

    fn assert_empty(server: &mut Server<memfs::Tree, Clock>, before: usize) {
        assert_eq!(<Self as Subject>::room(server), before);
    }

    fn room(server: &Server<memfs::Tree, Clock>) -> usize {
        server.tree().room() + server.fid_count() * FID_COST
    }
}

impl Subject for Fs<Disk> {
    const IS_DISK: bool = true;
    const FILE_MAX: u64 = diskfs::FILE_MAX;
    const ERR_FIXED: &'static str = diskfs::ERR_FIXED;

    fn empty_tree() -> Fs<Disk> {
        Disk::formatted(BLOCKS).mount()
    }

    fn assert_empty(server: &mut Server<Fs<Disk>, Clock>, before: usize) {
        assert_eq!(<Self as Subject>::room(server), before);
        assert_eq!(server.tree_mut().device_mut().check(), (vec![], 1));
    }

    fn room(server: &Server<Fs<Disk>, Clock>) -> usize {
        server.tree().free_blocks() as usize
    }
}

/// Make a test of each function for each tree.
macro_rules! test_both {
    ($($(#[$attr:meta])* $name:ident,)*) => {
        mod memory {
            $(#[test] $(#[$attr])* fn $name() { super::$name::<memfs::Tree>() })*
        }

        mod disk {
            type Tree = diskfs::Fs<super::Disk>;
            $(#[test] $(#[$attr])* fn $name() { super::$name::<Tree>() })*
        }
    };
}

test_both! {
    a_version_that_is_not_known_is_answered_unknown_and_starts_nothing,
    an_attach_needs_a_new_fid_and_no_authentication,
    a_flush_is_always_granted,
    a_walk_takes_several_names_and_stops_at_the_first_missing,
    a_walk_of_no_names_makes_a_second_fid_of_the_file,
    a_walk_onto_its_own_fid_moves_it_only_when_it_is_whole,
    fids_that_are_open_in_use_or_unknown_are_refused,
    #[cfg_attr(miri, ignore)]
    there_are_so_many_fids_and_no_more,
    a_file_is_written_and_read_at_any_offset,
    a_large_file_takes_many_messages,
    a_file_has_a_largest_size,
    a_fid_does_only_what_it_was_opened_for,
    a_directory_reads_as_whole_records_however_small_the_reads,
    a_directory_reads_on_only_from_where_it_was,
    a_directory_that_changes_while_it_is_read_skips_nothing_that_stays,
    a_wstat_renames_cuts_and_sets_permissions,
    a_wstat_sets_the_time_of_a_file_and_nothing_else,
    a_wstat_of_a_directory_changes_no_length_and_of_the_root_no_name,
    a_qid_path_is_never_used_again_and_a_write_makes_a_new_version,
    every_reply_fits_the_smallest_messages,
    the_record_of_a_directory_says_so_everywhere,
    a_directory_has_a_new_version_when_a_file_comes_or_goes,
    only_a_version_has_no_tag,
    the_clock_gives_the_times,
    a_clock_that_goes_back_or_stops_is_believed,
    a_new_file_has_no_permission_its_directory_lacks,
    a_removed_file_lives_until_nobody_has_it_open,
    a_file_opened_to_go_on_close_goes_with_its_fid,
    a_new_version_and_the_end_clunk_every_fid,
}

fn a_version_that_is_not_known_is_answered_unknown_and_starts_nothing<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    let reply = client.ask(T::Version { msize: 8192, version: "9P1999" });
    assert_eq!(R::decode(&reply).unwrap().1, R::Version { msize: 8192, version: "unknown" });
    let attach = T::Attach { fid: 0, afid: NOFID, uname: "none", aname: "" };
    client.refused(attach, ERR_NOVERSION);
    client.refused(T::Version { msize: 511, version: VERSION }, ERR_MSIZE);
    client.refused(attach, ERR_NOVERSION);
}

fn an_attach_needs_a_new_fid_and_no_authentication<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    let attach = |fid, afid, aname| T::Attach { fid, afid, uname: "none", aname };
    client.refused(attach(ROOT_FID, NOFID, ""), ERR_FIDUSED);
    client.refused(attach(NOFID, NOFID, ""), ERR_FIDUSED);
    client.refused(attach(1, 2, ""), ERR_NOAUTH);
    client.refused(attach(1, NOFID, "other"), ERR_NOTREE);
    client.refused(T::Auth { afid: 1, uname: "none", aname: "" }, ERR_NOAUTH);
    for uname in ["", "a\nb", "\x7f"] {
        let attach = T::Attach { fid: 1, afid: NOFID, uname, aname: "" };
        client.refused(attach, ERR_BADUSER);
    }
    client.ok(attach(1, NOFID, ""));
}

fn a_flush_is_always_granted<S: Subject>() {
    let mut client = Client::not_started(S::empty_tree());
    client.ok(T::Flush { oldtag: 3 });
    client.start(8192);
    client.ok(T::Flush { oldtag: TAG });
}

fn a_walk_takes_several_names_and_stops_at_the_first_missing<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.create(1, "a", DMDIR | 0o755, OREAD);
    client.walk(0, 2, &["a"]);
    client.ok(T::Create { fid: 2, name: "b", perm: DMDIR | 0o755, mode: OREAD });
    let qids = client.walk(0, 3, &["a", "b", "..", "..", "..", "a"]);
    let paths: Vec<u64> = qids.iter().map(|qid| qid.path).collect();
    let (root, a, b) = (client.stat(0).0.path, paths[0], paths[1]);
    assert!(root != a && root != b && a != b);
    assert_eq!(paths, [a, b, a, root, root, a]);
    assert!(qids.iter().all(|qid| qid.ty == QTDIR));
    assert_eq!(client.stat(3).3, "a");
    assert_eq!(client.walk(0, 4, &["a", "none", "b"]).len(), 1);
    client.refused(T::Stat { fid: 4 }, ERR_NOFID);
    client.refused(walk(0, 4, &["none", "a"]), ERR_NOENT);
    assert_eq!(client.walk(0, 4, &[".."; MAXWELEM]).len(), MAXWELEM);
}

fn a_walk_of_no_names_makes_a_second_fid_of_the_file<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.file("f", b"data");
    client.walk(0, 1, &["f"]);
    assert!(client.walk(1, 2, &[]).is_empty());
    client.ok(T::Clunk { fid: 1 });
    assert_eq!(client.stat(2).3, "f");
    client.refused(walk(2, 3, &["x"]), ERR_NOTDIR);
    client.refused(walk(2, 3, &[".."]), ERR_NOTDIR);
}

fn a_walk_onto_its_own_fid_moves_it_only_when_it_is_whole<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.create(1, "d", DMDIR | 0o755, OREAD);
    client.walk(0, 2, &[]);
    assert_eq!(client.walk(2, 2, &["d", "none"]).len(), 1);
    assert_eq!(client.stat(2).3, "/");
    client.walk(2, 2, &["d"]);
    assert_eq!(client.stat(2).3, "d");
}

fn fids_that_are_open_in_use_or_unknown_are_refused<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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

#[cfg_attr(miri, ignore)]
fn there_are_so_many_fids_and_no_more<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    for fid in 1..NFID as u32 {
        client.walk(0, fid, &[]);
    }
    client.refused(walk(0, NFID as u32, &[]), ERR_TOOMANY);
    client.ok(T::Clunk { fid: 5 });
    client.walk(0, NFID as u32, &[]);
    client.refused(walk(0, 5, &[]), ERR_TOOMANY);
}

fn a_file_is_written_and_read_at_any_offset<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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

fn a_large_file_takes_many_messages<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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

fn a_file_has_a_largest_size<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.create(1, "f", 0o644, ORDWR);
    let end = S::FILE_MAX;
    for offset in [end, end - 1, u64::MAX] {
        client.refused(T::Write { fid: 1, offset, data: b"ab" }, ERR_FILEMAX);
    }
    assert_eq!(client.stat(1).2, 0);
    client.write(1, end - 2, b"ab");
    assert_eq!(client.read(1, end - 3, 9), b"\0ab");
    let stat = Stat { length: end + 1, ..Stat::unchanged() };
    client.refused(T::Wstat { fid: 1, stat }, ERR_FILEMAX);
}

fn a_fid_does_only_what_it_was_opened_for<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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

fn a_directory_reads_as_whole_records_however_small_the_reads<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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

fn a_directory_reads_on_only_from_where_it_was<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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

fn a_directory_that_changes_while_it_is_read_skips_nothing_that_stays<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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
    let rest = names_of(&client.read(1, first.len() as u64, 8192));
    assert_eq!(rest, if S::IS_DISK { &["d"][..] } else { &["d", "e"] });
}

fn a_wstat_renames_cuts_and_sets_permissions<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.file("f", b"some data");
    client.file("g", b"");
    client.walk(0, 1, &["f"]);
    let path = client.stat(1).0.path;
    let wstat = |stat| T::Wstat { fid: 1, stat };
    const KEEP: Stat<'static> = Stat::unchanged();
    client.ok(wstat(Stat { name: "h", mode: 0o600, length: 4, ..KEEP }));
    client.refused(walk(0, 2, &["f"]), ERR_NOENT);
    client.walk(0, 2, &["h"]);
    let (qid, mode, length, name) = client.stat(2);
    assert_eq!((qid.path, mode, length, name.as_str()), (path, 0o600, 4, "h"));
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
        Stat { ty: 1, ..KEEP },
        Stat { qid: Qid::default(), ..KEEP },
    ];
    for stat in others {
        client.refused(wstat(stat), S::ERR_FIXED);
    }
    assert_eq!(client.stat(2), before);
}

fn a_wstat_sets_the_time_of_a_file_and_nothing_else<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.file("f", b"some data");
    client.walk(0, 1, &["f"]);
    client.create(2, "d", DMDIR | 0o755, OREAD);
    const KEEP: Stat<'static> = Stat::unchanged();
    for fid in [0, 1, 2] {
        let before = client.stat(fid);
        assert_eq!(client.mtime(fid), 0);
        for mtime in [240_598_232, 0, u32::MAX - 1] {
            client.ok(T::Wstat { fid, stat: Stat { mtime, ..KEEP } });
            let mut after = client.stat(fid);
            if S::IS_DISK {
                assert_ne!(after.0.version, before.0.version);
                after.0.version = before.0.version;
            }
            assert_eq!((client.mtime(fid), after), (mtime, before.clone()));
        }
        client.ok(T::Wstat { fid, stat: KEEP });
        assert_eq!(client.mtime(fid), u32::MAX - 1);
    }
    let stat = Stat { mtime: 5, name: "a/b", ..KEEP };
    client.refused(T::Wstat { fid: 1, stat }, ERR_BADNAME);
    assert_eq!(client.mtime(1), u32::MAX - 1);
}

fn a_wstat_of_a_directory_changes_no_length_and_of_the_root_no_name<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.create(1, "d", DMDIR | 0o755, OREAD);
    const KEEP: Stat<'static> = Stat::unchanged();
    let stat = Stat { name: "e", length: 0, ..KEEP };
    client.refused(T::Wstat { fid: 1, stat }, ERR_ISDIR);
    assert_eq!(client.stat(1).3, "d");
    client.ok(T::Wstat { fid: 1, stat: Stat { name: "e", mode: DMDIR | 0o700, ..KEEP } });
    assert_eq!(client.stat(1).1, DMDIR | 0o700);
    client.refused(T::Wstat { fid: 0, stat: Stat { name: "r", ..KEEP } }, ERR_ROOT);
}

fn a_qid_path_is_never_used_again_and_a_write_makes_a_new_version<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    let mut last = 1;
    for _ in 0..10 {
        client.create(1, "f", 0o644, OWRITE);
        let qid = client.stat(1).0;
        assert!(qid.path as u32 as u64 > last);
        last = qid.path as u32 as u64;
        client.write(1, 0, b"a");
        client.write(1, 0, b"a");
        assert_eq!(client.stat(1).0, Qid { version: qid.version + 2, ..qid });
        client.ok(T::Remove { fid: 1 });
    }
}

fn every_reply_fits_the_smallest_messages<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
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

fn the_record_of_a_directory_says_so_everywhere<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.create(1, "d", DMDIR | 0o750, OREAD);
    let record = Stat {
        ty: 0,
        dev: 0,
        qid: Qid { path: client.stat(1).0.path, version: 0, ty: QTDIR },
        mode: DMDIR | 0o750,
        atime: 0,
        mtime: 0,
        length: 0,
        name: "d",
        uid: USER,
        gid: USER,
        muid: USER,
    };
    let reply = client.ask(T::Stat { fid: 1 });
    assert_eq!(R::decode(&reply).unwrap().1, R::Stat { stat: record });
}

fn a_directory_has_a_new_version_when_a_file_comes_or_goes<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    let version = |client: &mut Client<S>| client.stat(0).0.version;
    assert_eq!(version(&mut client), 0);
    client.create(1, "f", 0o644, OWRITE);
    assert_eq!(version(&mut client), 1);
    client.write(1, 0, b"data");
    assert_eq!(version(&mut client), 1);
    client.ok(T::Remove { fid: 1 });
    assert_eq!(version(&mut client), 2);
}

fn only_a_version_has_no_tag<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    for request in [T::Stat { fid: 0 }, T::Clunk { fid: 0 }, T::Flush { oldtag: 1 }] {
        let reply = client.ask_as(NOTAG, request);
        assert_eq!(R::decode(&reply).unwrap().1, R::Error { name: ERR_TAG });
    }
    client.ok(T::Stat { fid: 0 });
}

/// The times of the root, and of the file called `name` in it.
fn times<S: Subject>(client: &mut Client<S>, name: &str) -> [(u32, u32); 2] {
    client.walk(0, 800, &[name]);
    let times = [client.times(0), client.times(800)];
    client.ok(T::Clunk { fid: 800 });
    times
}

fn the_clock_gives_the_times<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    let at = |client: &Client<S>, time| client.time.set(time);
    const KEEP: Stat<'static> = Stat::unchanged();
    at(&client, 10);
    client.create(1, "f", 0o644, ORDWR);
    assert_eq!(times(&mut client, "f"), [(0, 10), (10, 10)]);
    at(&client, 20);
    client.write(1, 0, b"data");
    assert_eq!(times(&mut client, "f"), [(0, 10), (10, 20)]);
    at(&client, 30);
    client.write(1, 0, b"");
    client.refused(T::Write { fid: 1, offset: u64::MAX, data: b"x" }, ERR_FILEMAX);
    client.read(1, 0, 10);
    assert_eq!(times(&mut client, "f"), [(0, 10), (10, 20)]);
    at(&client, 40);
    client.ok(T::Clunk { fid: 1 });
    assert_eq!(times(&mut client, "f"), [(0, 10), (40, 20)]);

    at(&client, 50);
    client.walk(0, 1, &["f"]);
    client.ok(T::Open { fid: 1, mode: OWRITE | OTRUNC });
    client.ok(T::Clunk { fid: 1 });
    assert_eq!(times(&mut client, "f"), [(0, 10), (40, 50)]);
    client.walk(0, 1, &["f"]);
    at(&client, 60);
    client.ok(T::Wstat { fid: 1, stat: Stat { length: 9, ..KEEP } });
    assert_eq!(times(&mut client, "f"), [(0, 10), (40, 60)]);
    at(&client, 70);
    client.ok(T::Wstat { fid: 1, stat: Stat { mode: 0o600, ..KEEP } });
    assert_eq!(times(&mut client, "f"), [(0, 10), (40, 60)]);
    client.ok(T::Wstat { fid: 1, stat: Stat { mtime: 5, length: 1, ..KEEP } });
    assert_eq!(times(&mut client, "f"), [(0, 10), (40, 5)]);
    client.ok(T::Wstat { fid: 1, stat: Stat { name: "g", ..KEEP } });
    assert_eq!(times(&mut client, "g"), [(0, 70), (40, 5)]);

    at(&client, 80);
    client.create(2, "d", DMDIR | 0o755, OREAD);
    assert_eq!(times(&mut client, "d"), [(0, 80), (80, 80)]);
    at(&client, 90);
    client.ok(T::Remove { fid: 1 });
    assert_eq!(client.times(0), (0, 90));
    client.walk(0, 1, &[]);
    client.ok(T::Open { fid: 1, mode: OREAD });
    client.list(1, 8192);
    at(&client, 100);
    client.ok(T::Clunk { fid: 1 });
    assert_eq!(client.times(0), (100, 90));
}

fn a_clock_that_goes_back_or_stops_is_believed<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.create(1, "f", 0o644, ORDWR);
    for (now, time) in [(1000, 1000), (3, 3), (0, 0), (0, 0), (u32::MAX, u32::MAX - 1)] {
        client.time.set(now);
        client.write(1, 0, b"data");
        assert_eq!(client.mtime(1), time);
        assert_eq!(client.read(1, 0, 10), b"data");
    }
    client.ok(T::Clunk { fid: 1 });
}

fn a_new_file_has_no_permission_its_directory_lacks<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.create(1, "d", DMDIR | 0o750, OREAD);
    for (at, (perm, mode)) in [
        (0o666, 0o640),
        (0o777, 0o751),
        (0o604, 0o600),
        (DMDIR | 0o777, DMDIR | 0o750),
        (DMDIR | 0o705, DMDIR | 0o700),
    ]
    .into_iter()
    .enumerate()
    {
        client.walk(0, 2, &["d"]);
        client.ok(T::Create { fid: 2, name: &format!("{at}"), perm, mode: OREAD });
        assert_eq!(client.stat(2).1, mode, "{perm:o}");
        client.ok(T::Clunk { fid: 2 });
    }
}

fn a_removed_file_lives_until_nobody_has_it_open<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.file("kept", b"");
    client.walk(0, 1, &["kept"]);
    client.ok(T::Remove { fid: 1 });
    let before = <S as Subject>::room(&client.server);
    client.create(1, "f", 0o644, ORDWR);
    client.write(1, 0, &[7; 8000]);
    client.walk(0, 2, &["f"]);
    client.ok(T::Open { fid: 2, mode: OREAD });
    client.walk(0, 3, &["f"]);
    client.walk(0, 4, &["f"]);
    client.ok(T::Remove { fid: 3 });
    client.refused(walk(0, 3, &["f"]), ERR_NOENT);
    client.refused(T::Open { fid: 4, mode: OREAD }, ERR_GONE);
    client.ok(T::Clunk { fid: 4 });
    client.ok(T::Clunk { fid: 1 });
    assert!(<S as Subject>::room(&client.server) < before);
    assert_eq!(client.read(2, 7999, 10), [7]);
    client.ok(T::Clunk { fid: 2 });
    S::assert_empty(&mut client.server, before);
}

fn a_file_opened_to_go_on_close_goes_with_its_fid<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.file("f", b"");
    client.walk(0, 1, &["f"]);
    client.ok(T::Remove { fid: 1 });
    let before = <S as Subject>::room(&client.server);
    client.create(1, "f", 0o644, OWRITE | ORCLOSE);
    client.write(1, 0, b"data");
    client.ok(T::Clunk { fid: 1 });
    client.refused(walk(0, 1, &["f"]), ERR_NOENT);
    client.create(1, "f", 0o644, OWRITE | ORCLOSE);
    client.ok(T::Remove { fid: 1 });
    client.create(1, "f", 0o644, OWRITE | ORCLOSE);
    client.walk(0, 2, &["f"]);
    client.ok(T::Remove { fid: 2 });
    client.ok(T::Clunk { fid: 1 });
    S::assert_empty(&mut client.server, before);
}

fn a_new_version_and_the_end_clunk_every_fid<S: Subject>() {
    let mut client = Client::new(S::empty_tree());
    client.file("f", b"");
    client.walk(0, 1, &["f"]);
    client.ok(T::Remove { fid: 1 });
    let before = <S as Subject>::room(&client.server);
    for is_end in [false, true] {
        client.create(1, "f", 0o644, OWRITE | ORCLOSE);
        client.write(1, 0, b"data");
        client.create(2, "g", 0o644, OWRITE);
        client.write(2, 0, b"data");
        client.walk(0, 3, &["g"]);
        client.ok(T::Remove { fid: 3 });
        if is_end {
            assert_eq!(serve(&mut client.server, |_| Some(0), |_| true), Ok(()));
        } else {
            client.ok(T::Version { msize: 8192, version: VERSION });
        }
        assert_eq!(client.server.fid_count(), 0);
        S::assert_empty(&mut client.server, before);
        client.start(8192);
    }
}
