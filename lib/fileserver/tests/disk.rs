//! What the server makes of a file system on a disk that memory does not have: users,
//! files for one fid at a time and files to append to, a disk that fails, and what a
//! connection that ends leaves on the disk.

mod common;

use common::client::*;
use common::disk::{BLOCKS, Disk, ERR_DISK};
use diskfs::*;
use fileserver::{ERR_BADUSER, ERR_EXCL, ERR_MANYUSERS, MSIZE, NUSER, Server, serve};
use ninep::msg::{NOFID, NOTAG, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, R, T, VERSION};
use ninep::{DMAPPEND, DMDIR, DMEXCL, DMTMP, Stat};

fn new_client() -> (Client<Fs<Disk>>, Disk) {
    let disk = Disk::formatted(BLOCKS);
    (Client::new(disk.mount()), disk)
}

/// The uid, gid and muid of the file `fid`.
fn owners(client: &mut Client<Fs<Disk>>, fid: u32) -> [String; 3] {
    match R::decode(&client.ask(T::Stat { fid })).unwrap().1 {
        R::Stat { stat } => [stat.uid, stat.gid, stat.muid].map(String::from),
        reply => panic!("{reply:?}"),
    }
}

/// The error that `reply` is, if it is one.
fn error(reply: &[u8]) -> Option<String> {
    match R::decode(reply).unwrap().1 {
        R::Error { name } => Some(name.into()),
        _ => None,
    }
}

#[test]
fn a_file_belongs_to_the_user_of_the_attach_and_the_group_of_its_directory() {
    let (mut client, _) = new_client();
    let long = "u".repeat(OWNER_MAX + 1);
    let names: Vec<String> = (3..NUSER).map(|at| format!("{at}")).collect();
    let attach = |fid, uname| T::Attach { fid, afid: NOFID, uname, aname: "" };
    client.ok(attach(10, "glenda"));
    client.ok(attach(11, "rob"));
    client.walk(10, 1, &[]);
    client.ok(T::Create { fid: 1, name: "f", perm: 0o666, mode: OWRITE });
    assert_eq!(owners(&mut client, 1), ["glenda", "none", "glenda"]);
    client.walk(11, 2, &["f"]);
    client.ok(T::Open { fid: 2, mode: OWRITE });
    client.write(2, 0, b"x");
    assert_eq!(owners(&mut client, 1), ["glenda", "none", "rob"]);
    assert_eq!(owners(&mut client, 0), ["none", "none", "glenda"]);
    client.walk(11, 3, &["f"]);
    let stat = Stat { gid: "sys", uid: "rob", ..Stat::unchanged() };
    client.ok(T::Wstat { fid: 3, stat });
    assert_eq!(owners(&mut client, 1), ["rob", "sys", "rob"]);

    client.refused(attach(12, &long), ERR_BADUSER);
    for (fid, name) in (20..).zip(&names) {
        client.ok(attach(fid, name));
    }
    client.refused(attach(12, "one more"), ERR_MANYUSERS);
    client.ok(attach(12, "rob"));
    client.ok(T::Clunk { fid: 20 });
    client.ok(attach(20, "one more"));
    client.refused(attach(13, "and one more"), ERR_MANYUSERS);
    client.walk(20, 4, &[]);
    client.ok(T::Create { fid: 4, name: "g", perm: 0o666, mode: OWRITE });
    assert_eq!(owners(&mut client, 4)[0], "one more", "who came in place of another");
    client.start(8192);
    client.ok(attach(12, "one more"));
}

#[test]
fn a_file_for_exclusive_use_is_open_once() {
    let (mut client, _) = new_client();
    client.create(1, "lock", DMEXCL | 0o666, OWRITE);
    client.walk(0, 2, &["lock"]);
    client.refused(T::Open { fid: 2, mode: OREAD }, ERR_EXCL);
    client.refused(T::Open { fid: 2, mode: OWRITE | OTRUNC }, ERR_EXCL);
    client.ok(T::Clunk { fid: 1 });
    client.ok(T::Open { fid: 2, mode: OREAD });
    client.walk(0, 1, &["lock"]);
    client.refused(T::Open { fid: 1, mode: OREAD }, ERR_EXCL);
    client.ok(T::Clunk { fid: 2 });
    client.ok(T::Open { fid: 1, mode: OREAD });
}

#[test]
fn a_file_to_append_to_keeps_what_it_has() {
    let (mut client, _) = new_client();
    client.create(1, "log", DMAPPEND | DMTMP | 0o666, ORDWR);
    client.write(1, 0, b"one");
    client.write(1, 0, b"two");
    client.walk(0, 2, &["log"]);
    client.ok(T::Open { fid: 2, mode: ORDWR | OTRUNC });
    client.write(2, 1, b"three");
    assert_eq!(client.read(1, 0, 100), b"onetwothree");
}

#[test]
fn a_create_that_cannot_be_opened_makes_no_file() {
    let (mut client, mut disk) = new_client();
    for fid in 0..NOPEN as u32 {
        client.create(1000 + fid, &format!("{fid}"), 0o644, OREAD);
    }
    client.walk(0, 1, &[]);
    let before = client.stat(1);
    let create = T::Create { fid: 1, name: "more", perm: 0o644, mode: OREAD };
    client.refused(create, ERR_TOOMANY);
    assert_eq!(client.stat(1), before);
    client.refused(walk(0, 2, &["more"]), ERR_NOENT);
    client.refused(T::Read { fid: 1, offset: 0, count: 1 }, fileserver::ERR_ACCESS);
    client.ok(T::Clunk { fid: 1000 });
    client.ok(create);
    client.server.clunk_all().unwrap();
    assert_eq!(disk.check(), (vec![], NOPEN as u32 + 2));
}

/// An open that is to empty the file fails at each read of the disk in turn.  The file is
/// not open then, so a remove frees it.
#[test]
fn an_open_that_cannot_empty_the_file_does_not_open_it() {
    for reads in 0.. {
        let (mut client, mut disk) = new_client();
        client.file("f", b"data");
        client.walk(0, 1, &["f"]);
        disk.0.borrow_mut().reads_left = reads;
        let open = T::Open { fid: 1, mode: OWRITE | OTRUNC };
        let failed = error(&client.ask(open));
        disk.mend();
        if failed.is_none() {
            assert!(reads > 5);
            break;
        }
        client.refused(T::Write { fid: 1, offset: 0, data: b"x" }, fileserver::ERR_ACCESS);
        client.ok(T::Remove { fid: 1 });
        assert_eq!(disk.check(), (vec![], 1), "{reads}");
    }
}

/// Requests that change files in most of the ways there are.
fn changes() -> Vec<T<'static>> {
    const KEEP: Stat<'static> = Stat::unchanged();
    vec![
        walk(0, 1, &[]),
        T::Create { fid: 1, name: "f", perm: 0o644, mode: ORDWR },
        T::Write { fid: 1, offset: 5000, data: &[7; 8000] },
        walk(0, 2, &[]),
        T::Create { fid: 2, name: "d", perm: DMDIR | 0o755, mode: OREAD },
        walk(0, 3, &["d"]),
        T::Create { fid: 3, name: "gone", perm: 0o644, mode: OWRITE | ORCLOSE },
        T::Write { fid: 3, offset: 0, data: &[8; 5000] },
        walk(0, 4, &["f"]),
        T::Wstat { fid: 4, stat: Stat { name: "g", length: 9000, ..KEEP } },
        T::Remove { fid: 4 },
        T::Read { fid: 1, offset: 0, count: 100 },
        T::Clunk { fid: 3 },
        T::Clunk { fid: 1 },
        walk(0, 5, &["old"]),
        T::Open { fid: 5, mode: OWRITE | OTRUNC },
        T::Clunk { fid: 5 },
    ]
}

/// The disk fails at each write in turn.  The request that meets that has an error for its
/// reply, unless it is a clunk that sets the time of a read, and so has each change after
/// it, but the file that was there is still read, and the end of the connection is orderly.
#[test]
fn a_disk_that_fails_to_write_gives_errors_and_is_still_read() {
    let step = if cfg!(miri) { 7 } else { 1 };
    for writes in (0..).step_by(step) {
        let (mut client, mut disk) = new_client();
        client.file("old", b"old data");
        client.file("other", b"other data");
        disk.0.borrow_mut().writes_left = writes;
        let replies: Vec<_> = changes().into_iter().map(|t| error(&client.ask(t))).collect();
        if disk.0.borrow().writes_left > 0 {
            assert!(replies.iter().all(Option::is_none), "{replies:?}");
            assert!(writes > 30);
            break;
        }
        let first = replies.iter().flatten().next();
        assert!(first.is_none_or(|err| err == ERR_DISK), "{replies:?}");
        client.walk(0, 100, &[]);
        let create = T::Create { fid: 100, name: "new", perm: 0o644, mode: OREAD };
        let refused = error(&client.ask(create)).unwrap();
        assert!([ERR_DISK, ERR_STOPPED].contains(&&*refused), "{refused}");
        disk.mend();
        client.refused(create, ERR_STOPPED);
        client.walk(0, 101, &["other"]);
        client.ok(T::Open { fid: 101, mode: OREAD });
        assert_eq!(client.read(101, 0, 100), b"other data");
        client.ok(T::Clunk { fid: 101 });
        let _ = serve(&mut client.server, |_| Some(0), |_| true);
        assert_eq!(client.server.fid_count(), 0);
        disk.repair();
        assert_eq!(disk.check().0, []);
        let mut client = Client::new(disk.mount());
        client.walk(0, 1, &["other"]);
        assert_eq!(client.stat(1).2, 10);
    }
}

/// The disk fails at each read in turn, and only then: what follows is served.
#[test]
fn a_disk_that_fails_to_read_gives_an_error_and_goes_on() {
    let step = if cfg!(miri) { 17 } else { 1 };
    for reads in (0..).step_by(step) {
        let (mut client, mut disk) = new_client();
        client.file("old", b"old data");
        disk.0.borrow_mut().reads_left = reads;
        let mut errors = 0;
        for request in changes() {
            let err = error(&client.ask(request));
            if disk.0.borrow().reads_left == 0 {
                errors += err.is_some_and(|err| err == ERR_DISK) as u32;
            }
        }
        if disk.0.borrow().reads_left > 0 {
            assert!(reads > 50);
            break;
        }
        assert!(errors > 0 || reads > 50, "{reads}");
        disk.mend();
        client.file("later", b"data");
        client.server.clunk_all().unwrap();
        disk.repair();
        assert_eq!(disk.check().0, []);
    }
}

/// The connection ends after each message in turn, and inside each.  Every request that
/// came whole was done, so nothing is wrong with the disk, though files were open, some
/// that were removed and one that was to go.
#[test]
fn a_connection_that_ends_anywhere_leaves_nothing_wrong_on_the_disk() {
    let mut requests = vec![
        T::Version { msize: MSIZE as u32, version: VERSION },
        T::Attach { fid: 0, afid: NOFID, uname: USER, aname: "" },
        walk(0, 9, &[]),
        T::Create { fid: 9, name: "old", perm: 0o644, mode: OREAD },
    ];
    requests.extend(changes());
    let mut input = Vec::new();
    let mut ends = vec![0];
    for request in &requests {
        let mut message = [0; MSIZE];
        let tag = if matches!(request, T::Version { .. }) { NOTAG } else { TAG };
        let len = request.encode(tag, &mut message).unwrap();
        input.extend_from_slice(&message[..len]);
        ends.push(input.len());
    }
    let cuts = ends.iter().flat_map(|&end| [end, end + 5]).filter(|&cut| cut <= input.len());
    for cut in cuts {
        for can_write in [true, false] {
            let mut disk = Disk::formatted(500);
            let mut left = &input[..cut];
            let mut replies = 0;
            let read = |buf: &mut [u8]| {
                let len = buf.len().min(left.len()).min(1000);
                buf[..len].copy_from_slice(&left[..len]);
                left = &left[len..];
                Some(len)
            };
            let write = |reply: &[u8]| {
                assert_eq!(error(reply), None);
                replies += 1;
                can_write || replies < 5
            };
            let mut server = Server::new(disk.mount(), || 5);
            server.set_checks(false);
            let served = serve(&mut server, read, write);
            let is_whole = ends.contains(&cut) && (can_write || replies < 5);
            assert_eq!(served.is_ok(), is_whole, "{cut}: {served:?}");
            assert_eq!(server.fid_count(), 0);
            let (found, _) = disk.check();
            assert_eq!(found, [], "{cut}");
        }
    }
}
