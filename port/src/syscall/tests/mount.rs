//! The `mount` call and what processes do in a mounted tree, against the scripted
//! server of the mount device's tests, which checks that the client keeps to the
//! protocol and gives every fid back once.

use super::*;
use crate::chan::{Chan, ERR_CLAIMED, ERR_INUSE};
use crate::dev::{
    ERR_BADARG, ERR_BADCHAR, ERR_BADFD, ERR_BADPATH, ERR_LONGNAME, ERR_NOENT, ERR_NOMEM,
};
use crate::devmnt::ERR_HUNGUP;
use crate::devmnt::tests::{
    REFUSED, assert_over, connection, encoded, listed, server, sessions, stall_in_request,
};
use crate::namespace::{create, lookup};
use crate::proc::{current_fds, current_ns, end_for_test, up};
use crate::testalloc::without_allocation;
use alloc::sync::Arc;
use ninep::msg::{R, T};

/// Where in the page the name of the tree and the pair that gives it are.
const ANAME: usize = 1024;
const PAIR: usize = 1536;

/// Run `f` in a process that has a connection to a new server as descriptor 0,
/// end the process, and check that nothing is left of any mount.
pub(super) fn in_a_process(f: impl FnOnce(&mut UserPage, &Arc<Chan>)) {
    in_a_process_of(2048, f);
}

/// Do as [`in_a_process`] does with `len` bytes of user memory.
pub(super) fn in_a_process_of(len: usize, f: impl FnOnce(&mut UserPage, &Arc<Chan>)) {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(len);
    let fds = current_process_with(0, &mut page);
    let conn = connection();
    assert_eq!(fds.alloc(&conn, false), Ok(0));
    drop(fds);
    f(&mut page, &conn);
    end_for_test(up().expect("a process"));
    assert_over(conn);
}

/// Mount the tree `aname` of the server at the other end of `fd` on `old`.
pub(super) fn mount_call(
    page: &mut UserPage,
    fd: u64,
    old: &[u8],
    flags: u64,
    aname: &[u8],
) -> u64 {
    page[..old.len()].copy_from_slice(old);
    page[ANAME..ANAME + aname.len()].copy_from_slice(aname);
    let at = page.as_ptr() as u64;
    page[PAIR..PAIR + 8].copy_from_slice(&(at + ANAME as u64).to_le_bytes());
    page[PAIR + 8..PAIR + 16].copy_from_slice(&(aname.len() as u64).to_le_bytes());
    let args = [fd, u64::MAX, at, old.len() as u64, flags, at + PAIR as u64];
    dispatch(MOUNT, args, 0)
}

fn unmount_call(page: &mut UserPage, old: &[u8]) -> u64 {
    page[..old.len()].copy_from_slice(old);
    dispatch(UNMOUNT, [0, 0, page.as_ptr() as u64, old.len() as u64, 0, 0], 0)
}

fn close_call(fd: u64) {
    assert_eq!(dispatch(CLOSE, [fd, 0, 0, 0, 0, 0], 0), 0);
}

/// The call that gave `result` must have failed with `err`.
pub(super) fn failed_with(result: u64, err: &str) {
    assert_eq!((result, String::from_utf8(last_error()).expect("text")), (ERR, err.into()));
}

/// The number of fids the server at the other end of `conn` knows.
pub(super) fn live(conn: &Chan) -> usize {
    server(conn, |server| server.live())
}

/// A file of a mounted tree is stat'ed, read, written, made and removed by name,
/// and what the server says went wrong is the process's error string.
#[test]
fn a_mounted_tree_is_used_by_name() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL | MCREATE, b"d7"), 0);
        close_call(0);
        let buf = page.as_mut_ptr() as u64 + 1024;
        let n = path_call(page, STATH, b"/bin/d1/f2", [buf, 512]);
        assert_eq!(names_in(&page[1024..1024 + n as usize]), ["f2"]);
        let fd = path_call(page, OPEN, b"/bin/d1/f300", [ORDWR, 0]);
        assert_eq!(fd, 0);
        assert_eq!(dispatch(PREAD, [fd, buf, 1000, u64::MAX, 0, 0], 0), 300);
        assert_eq!(dispatch(PREAD, [fd, buf, 1000, u64::MAX, 0, 0], 0), 0);
        assert_eq!(write_call(page, fd, b"text"), 4);
        let fd = path_call(page, OPEN, b"/bin", [OREAD, 0]);
        assert_eq!(listing(page, fd, 200).concat(), listed(7));
        let made = path_call(page, CREATE, b"/bin/new", [OWRITE, 0o600]);
        assert_eq!(path_of(page, made), b"/bin/new");
        assert_eq!(path_call(page, REMOVE, b"/bin/f3", [0, 0]), 0);

        for (call, path) in
            [(OPEN, &b"/bin/f999"[..]), (CREATE, b"/bin/bad"), (REMOVE, b"/bin/f999")]
        {
            failed_with(path_call(page, call, path, [OREAD, 0]), REFUSED);
        }
        assert_eq!(live(conn), 4);
    });
}

/// What a mount refuses, for its arguments or for where it is to go, leaves no
/// session, no fid and no mount, and a connection that nothing was sent on is
/// still the process's.
#[test]
fn a_mount_that_fails_leaves_nothing() {
    in_a_process(|page, conn| {
        let at = page.as_ptr() as u64;
        page[..4].copy_from_slice(b"/bin");
        failed_with(dispatch(MOUNT, [0, 0, at, 4, 0, 0], 0), ERR_NOAUTH);
        failed_with(dispatch(MOUNT, [0, u64::MAX, at, 4, 0, 1], 0), crate::dev::ERR_BADADDR);
        failed_with(mount_call(page, 9, b"/bin", MREPL, b""), ERR_BADFD);
        failed_with(mount_call(page, 0, b"/none", MREPL, b""), ERR_NOENT);
        for len in [255, 256, 257] {
            failed_with(mount_call(page, 0, b"/bin", MREPL, &alloc::vec![b'x'; len]), ERR_LONGNAME);
        }
        failed_with(mount_call(page, 0, b"/bin", MREPL, b"\xff"), ERR_BADARG);
        failed_with(mount_call(page, 0, b"/bin", MBEFORE | MAFTER, b""), ERR_BADARG);
        failed_with(mount_call(page, 0, b"/bin", 1 << 9, b""), ERR_BADARG);
        failed_with(mount_call(page, 0, b"/dev/null", MAFTER, b"f1"), ERR_BADARG);
        assert_eq!(path_call(page, OPEN, b"/dev/null", [ORDWR, 0]), 1);
        failed_with(mount_call(page, 1, b"/bin", MREPL, b""), crate::devmnt::ERR_BADCONN);
        assert_eq!(server(conn, |server| server.sent.len()), 0);
        assert_eq!(conn.for_process(|| Ok(())), Ok(()));

        let mismatch = "bind: file and directory mismatch";
        failed_with(mount_call(page, 0, b"/bin", MREPL, b"f1"), mismatch);
        assert_eq!((sessions(), live(conn)), (0, 0));
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b"none"), ERR);
        assert!(crate::devmnt::tests::NO_FILE.as_bytes().starts_with(&last_error()));
        assert_eq!((sessions(), live(conn)), (0, 0));
        failed_with(unmount_call(page, b"/bin"), crate::namespace::ERR_NOTMOUNTED);
        failed_with(path_call(page, OPEN, b"#M", [OREAD, 0]), crate::dev::ERR_UNSUPPORTED);
        assert_eq!(mount_call(page, 0, b"/dev/null", MREPL, b"f1"), 0);
    });
}

/// Whichever allocation of the call fails, nothing is left, and the same for the
/// walks, opens and creates that go through the name space.
#[test]
fn a_mount_without_memory_leaves_nothing() {
    in_a_process(|page, conn| {
        for failing in 0.. {
            let mounted = without_allocation(failing, || mount_call(page, 0, b"/bin", MREPL, b""));
            if mounted == 0 {
                assert!(failing > 5);
                break;
            }
            failed_with(mounted, ERR_NOMEM);
            assert_eq!((sessions(), live(conn)), (0, 0));
        }
        assert_eq!(mount_call(page, 0, b"/bin", MAFTER | MCREATE, b"d2"), 0);
        let ns = current_ns();
        type Op<'a> = &'a dyn Fn() -> crate::Result<Arc<Chan>>;
        let ops: [Op; 3] = [
            &|| lookup(&ns, b"/bin/d1/d2/f3", true),
            &|| crate::dev::open(lookup(&ns, b"/bin", true)?, OREAD),
            &|| create(&ns, b"/bin/new", OWRITE, 0),
        ];
        for op in ops {
            for failing in 0.. {
                let done = without_allocation(failing, || op().map(drop));
                assert_eq!(live(conn), 2);
                if done.is_ok() {
                    assert!(failing > 5);
                    break;
                }
                assert_eq!(done, Err(ERR_NOMEM), "with allocation {failing} failing");
            }
        }
    });
}

/// Fids are given back once by whatever lets go of the last Chan: a lookup, a
/// union's close, the last of several descriptors, an unmount, a change of
/// directory, and the end of the last process that shares them.
#[test]
fn fids_go_with_the_last_of_their_chans() {
    for child_first in [true, false] {
        in_a_process(|page, conn| {
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b"d1"), 0);
            assert_eq!(mount_call(page, 0, b"/bin", MAFTER, b"d2"), 0);
            assert_eq!((sessions(), live(conn)), (1, 2));
            assert_ne!(path_call(page, STATH, b"/bin/d3/f4", [page.as_ptr() as u64, 512]), ERR);
            assert_eq!(live(conn), 2);
            let fd = path_call(page, OPEN, b"/bin", [OREAD, 0]);
            assert_eq!(live(conn), 5);
            assert_eq!(listing(page, fd, 2048), [listed(1).to_vec(), listed(2).to_vec()]);
            let dup = dispatch(DUP, [fd, u64::MAX, 0, 0, 0, 0], 0);
            close_call(fd);
            assert_eq!(live(conn), 5);
            close_call(dup);
            assert_eq!(live(conn), 2);
            assert_eq!(bind_call(page, b"/bin/d5", b"/tmp", MREPL), 0);
            assert_eq!(path_call(page, CHDIR, b"/tmp/d6", [0, 0]), 0);
            assert_eq!(path_call(page, OPEN, b"f7", [OREAD, 0]), 1);
            assert_eq!(live(conn), 5);
            assert_eq!(unmount_call(page, b"/tmp"), 0);
            assert_eq!(live(conn), 4);

            let parent = up().expect("a process");
            let flags = RFPROC | RFFDG | RFNAMEG;
            let child = crate::proc::rfork(flags, 1).expect("a child");
            let (first, last) = if child_first { (child, parent) } else { (parent, child) };
            end_for_test(first);
            assert_eq!(live(conn), 4);
            crate::mach::mach().current.store(last, core::sync::atomic::Ordering::Relaxed);
            assert_eq!(unmount_call(page, b"/bin"), 0);
            assert_eq!((sessions(), live(conn)), (1, 2));
        });
    }
}

/// A process ends quietly, with a file open and its current directory in a tree
/// whose server is gone.
#[test]
fn a_process_ends_when_its_server_has_gone() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(2048);
    let fds = current_process_with(0, &mut page);
    let conn = connection();
    assert_eq!(fds.alloc(&conn, false), Ok(0));
    drop(fds);
    assert_eq!(mount_call(&mut page, 0, b"/bin", MREPL, b""), 0);
    assert_eq!(path_call(&mut page, OPEN, b"/bin/f1", [OREAD, 0]), 1);
    assert_eq!(path_call(&mut page, CHDIR, b"/bin/d1", [0, 0]), 0);
    let sent = server(&conn, |server| {
        server.hung_up = true;
        server.sent.len()
    });
    let at = page.as_mut_ptr() as u64;
    failed_with(dispatch(PREAD, [1, at, 9, 0, 0, 0], 0), ERR_HUNGUP);
    failed_with(path_call(&mut page, OPEN, b"/bin/f1", [OREAD, 0]), ERR_HUNGUP);
    assert_eq!(unmount_call(&mut page, b"/bin"), 0);
    end_for_test(up().expect("a process"));
    assert_eq!((sessions(), server(&conn, |server| server.sent.len())), (0, sent));
}

/// A connection the kernel has is not read or written by a process, by whatever
/// descriptor, and one a process is reading is not mounted from.
#[test]
fn a_mounted_connection_is_the_kernels() {
    in_a_process(|page, conn| {
        let mounted = conn.for_process(|| Ok(mount_call(page, 0, b"/bin", MREPL, b"")));
        failed_with(mounted.expect("a transfer"), ERR_INUSE);
        assert_eq!((sessions(), server(conn, |server| server.sent.len())), (0, 0));

        assert_eq!(path_call(page, CREATE, b"/srv/kernels", [OWRITE, 0o600]), 1);
        assert_eq!(write_call(page, 1, b"0"), 1);
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        assert_eq!(path_call(page, OPEN, b"/fd/0", [ORDWR, 0]), 2);
        assert_eq!(path_call(page, OPEN, b"/srv/kernels", [ORDWR, 0]), 3);
        assert_eq!(path_call(page, REMOVE, b"/srv/kernels", [0, 0]), 0);
        let sent = server(conn, |server| server.sent.len());
        let at = page.as_mut_ptr() as u64;
        for fd in [0, 2, 3] {
            for offset in [0, u64::MAX] {
                failed_with(dispatch(PREAD, [fd, at, 1, offset, 0, 0], 0), ERR_CLAIMED);
                failed_with(dispatch(PWRITE, [fd, at, 1, offset, 0, 0], 0), ERR_CLAIMED);
            }
        }
        assert_eq!(server(conn, |server| server.sent.len()), sent);
        assert_eq!(mount_call(page, 3, b"/tmp", MREPL, b""), 0);
        assert_eq!(sessions(), 1);
        assert_ne!(path_call(page, OPEN, b"/tmp/f1", [OREAD, 0]), ERR);
    });
}

/// The error a union or a create gives back has the text it came with, though
/// another server's error has been in its place since.
#[test]
fn the_first_error_keeps_its_text() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL | MCREATE, b"d1"), 0);
        assert_eq!(mount_call(page, 0, b"/bin", MAFTER, b"d2"), 0);
        let mut asked = 0;
        let script = move |tag, request: &T| {
            let T::Walk { names, .. } = request else { return None };
            names.as_slice().first().filter(|name| **name == "gone")?;
            asked += 1;
            let name = std::format!("answer {asked}");
            Some(crate::devmnt::tests::encoded(tag, &R::Error { name: &name }))
        };
        server(conn, |server| server.script = Some(std::boxed::Box::new(script)));
        failed_with(path_call(page, OPEN, b"/bin/gone", [OREAD, 0]), "answer 1");
        failed_with(path_call(page, OPEN, b"/bin/gone", [OREAD, 0]), "answer 3");
        server(conn, |server| server.script = None);
        failed_with(path_call(page, CREATE, b"/bin/bad", [OWRITE, 0]), REFUSED);
    });
}

/// A read of a mounted directory at an explicit offset goes on from there, plain
/// or in a union, and the strict server sees its reads in order.
#[test]
fn an_explicit_offset_moves_a_mounted_directory_on() {
    in_a_process(|page, _| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b"d1"), 0);
        assert_eq!(mount_call(page, 0, b"/tmp", MREPL, b"d1"), 0);
        assert_eq!(mount_call(page, 0, b"/tmp", MAFTER, b"d2"), 0);
        for (path, names) in
            [(&b"/bin"[..], listed(1).to_vec()), (b"/tmp", [listed(1), listed(2)].concat())]
        {
            let fd = path_call(page, OPEN, path, [OREAD, 0]);
            let at = page.as_mut_ptr() as u64;
            for _ in 0..2 {
                let mut offset = 0;
                for (i, name) in names.iter().enumerate() {
                    let explicit = if i % 3 == 2 { u64::MAX } else { offset };
                    let n = dispatch(PREAD, [fd, at, 70, explicit, 0, 0], 0);
                    assert_eq!(names_in(&page[..n as usize]), [name.as_str()]);
                    offset += n;
                    failed_with(dispatch(PREAD, [fd, at, 70, offset + 1, 0, 0], 0), ERR_BADARG);
                }
                assert_eq!(dispatch(PREAD, [fd, at, 70, offset, 0, 0], 0), 0);
            }
        }
    });
}

/// The kernel keeps a connection whose descriptor has closed, until the last
/// mount goes, and the root's clunk is the last thing it sends.
#[test]
fn the_last_mount_lets_go_of_the_connection() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        close_call(0);
        assert!(current_fds().expect("a group").get(0).is_err());
        assert_eq!(server(conn, |server| server.closes), 0);
        assert_eq!(unmount_call(page, b"/bin"), 0);
        assert_eq!((sessions(), live(conn)), (0, 0));
        let sent = server(conn, |server| server.requests());
        assert!(sent.last().expect("a request").contains("Clunk"));
    });
}

/// A read of a union whose member runs out of memory fails, and the next one goes
/// on from there: no member is passed over.
#[test]
fn a_union_read_without_memory_loses_nothing() {
    in_a_process(|page, _| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b"d1"), 0);
        assert_eq!(mount_call(page, 0, b"/bin", MAFTER, b"d2"), 0);
        let fd = path_call(page, OPEN, b"/bin", [OREAD, 0]);
        let at = page.as_mut_ptr() as u64;
        let mut names = alloc::vec::Vec::new();
        let mut failures = 0;
        loop {
            let read = |failing| {
                without_allocation(failing, || dispatch(PREAD, [fd, at, 2048, u64::MAX, 0, 0], 0))
            };
            let n = (0..).map(read).find(|&n| {
                if n == ERR {
                    assert_eq!(last_error(), ERR_NOMEM.as_bytes());
                    failures += 1;
                }
                n != ERR
            });
            match n.expect("a read") as usize {
                0 => break,
                n => names.extend(names_in(&page[..n])),
            }
        }
        assert_eq!(names, [listed(1), listed(2)].concat());
        assert!(failures > 2);
    });
}

/// Where in the page a stat record to send is.
const RECORD: usize = 512;

/// Call `wstat` on `path` with `record`, giving `len` as its length.
fn wstat_call(page: &mut UserPage, path: &[u8], record: &[u8], len: usize) -> u64 {
    page[RECORD..RECORD + record.len()].copy_from_slice(record);
    let at = page.as_ptr() as u64 + RECORD as u64;
    path_call(page, WSTAT, path, [at, len as u64])
}

/// Call `fwstat` on `fd` with `record`, giving `len` as its length.
fn fwstat_call(page: &mut UserPage, fd: u64, record: &[u8], len: usize) -> u64 {
    page[RECORD..RECORD + record.len()].copy_from_slice(record);
    let at = page.as_ptr() as u64 + RECORD as u64;
    dispatch(FWSTAT, [fd, at, len as u64, 0, 0, 0], 0)
}

/// The record that renames a file to `new` and leaves all else alone, byte by byte
/// as the protocol has it.
fn rename_record() -> [u8; 52] {
    let mut record = [0xff; 52];
    record[..2].copy_from_slice(&[50, 0]);
    record[41..].copy_from_slice(&[3, 0, b'n', b'e', b'w', 0, 0, 0, 0, 0, 0]);
    record
}

/// The record that names a file `name`, and changes nothing else.
fn named_record(name: &str) -> alloc::vec::Vec<u8> {
    record_of(ninep::Stat { name, ..ninep::Stat::unchanged() })
}

/// The bytes of the record `stat`.
fn record_of(stat: ninep::Stat) -> alloc::vec::Vec<u8> {
    let mut record = std::vec![0; 2048];
    let n = stat.encode(&mut record).expect("a record");
    record.truncate(n);
    record
}

/// The requests the server at the other end of `conn` got after the first `from`,
/// without their tags.
fn sent_after(conn: &Chan, from: usize) -> alloc::vec::Vec<alloc::vec::Vec<u8>> {
    let untagged = |sent: &alloc::vec::Vec<u8>| [&sent[..5], &sent[7..]].concat();
    server(conn, |server| server.sent[from..].iter().map(untagged).collect())
}

/// The number of requests the server at the other end of `conn` got.
fn count_sent(conn: &Chan) -> usize {
    server(conn, |server| server.sent.len())
}

/// The bytes of the Twstat of `record` on `fid`, without the tag.
fn twstat(fid: u8, record: &[u8]) -> alloc::vec::Vec<u8> {
    let count = (record.len() as u16).to_le_bytes();
    let size = (13 + record.len() as u32).to_le_bytes();
    [&size[..], &[126, fid, 0, 0, 0], &count, record].concat()
}

/// Both calls send the record as it is with a fid of the file: a new one for a
/// path, which is given back, and the open one of a descriptor, though that only
/// reads.  A path that is a mount point, here of `d2` before `d1`, is the first of
/// what is mounted there.
#[test]
fn a_wstat_is_the_bytes_of_the_protocol() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b"d1"), 0);
        assert_eq!(mount_call(page, 0, b"/bin", MBEFORE, b"d2"), 0);
        let record = rename_record();
        let walk = |fid: u8, newfid: u8| [17, 0, 0, 0, 110, fid, 0, 0, 0, newfid, 0, 0, 0, 0, 0];
        let clunk = |fid: u8| [11, 0, 0, 0, 120, fid, 0, 0, 0];

        let from = count_sent(conn);
        assert_eq!(wstat_call(page, b"/bin", &record, 52), 0);
        let want = [walk(1, 2).to_vec(), twstat(2, &record), clunk(2).to_vec()];
        assert_eq!(sent_after(conn, from), want);

        assert_eq!(wstat_call(page, b"/bin/f3", &record, 52), 0);
        assert_eq!(sent_after(conn, from)[4..], [twstat(3, &record), clunk(3).to_vec()]);
        assert_eq!(live(conn), 2);

        let fd = path_call(page, OPEN, b"/bin/f4", [OREAD, 0]);
        let from = count_sent(conn);
        assert_eq!(fwstat_call(page, fd, &record, 52), 0);
        assert_eq!(sent_after(conn, from), [twstat(4, &record)]);
        assert_eq!(live(conn), 3);
    });
}

/// What the server says against a wstat is the process's error string, and the
/// descriptor is as good as before.
#[test]
fn a_refused_wstat_gives_the_servers_error() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let fd = path_call(page, OPEN, b"/bin/f9", [OREAD, 0]);
        let script = |tag, request: &T| {
            let T::Wstat { .. } = request else { return None };
            Some(crate::devmnt::tests::encoded(tag, &R::Error { name: "wstat prohibited" }))
        };
        server(conn, |server| server.script = Some(std::boxed::Box::new(script)));
        let record = rename_record();
        failed_with(wstat_call(page, b"/bin/f3", &record, 52), "wstat prohibited");
        failed_with(fwstat_call(page, fd, &record, 52), "wstat prohibited");
        assert_eq!(live(conn), 2);
        let at = page.as_mut_ptr() as u64;
        assert_eq!(dispatch(PREAD, [fd, at, 100, 0, 0, 0], 0), 9);
    });
}

/// A record whose size word is not its length, one cut short, one with a NUL in a
/// string, one that is too long, and one that is not the caller's memory are
/// refused with nothing sent, not even a walk, and so are a name no path can hold
/// and a descriptor that is not open.  An empty name and an owner of any text are
/// the server's to judge.
#[test]
fn a_bad_record_is_not_sent() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let fd = path_call(page, OPEN, b"/bin/f9", [ORDWR, 0]);
        let from = count_sent(conn);
        let good = rename_record();
        let sized = |size: u8| {
            let mut record = good;
            record[0] = size;
            record
        };
        let mut nul = good;
        nul[44] = 0;
        let mut long_name = good;
        long_name[41] = 200;
        let mut padded = good.to_vec();
        padded.push(0);
        let too_long = named_record(&"n".repeat(1025));
        assert_eq!(too_long.len(), WSTAT_MAX + 1);
        let cases: [(&[u8], usize, &str); 10] = [
            (&sized(49), 52, ninep::ERR_BADLEN),
            (&sized(51), 52, ninep::ERR_BADLEN),
            (&sized(0), 52, ninep::ERR_BADLEN),
            (&padded, 53, ninep::ERR_BADLEN),
            (&good, 51, ninep::ERR_BADLEN),
            (&good, 1, ninep::ERR_TRUNCATED),
            (&good, 0, ninep::ERR_TRUNCATED),
            (&nul, 52, ninep::ERR_BADSTR),
            (&long_name, 52, ninep::ERR_BADLEN),
            (&too_long, too_long.len(), ninep::ERR_BADLEN),
        ];
        for (record, len, err) in cases {
            failed_with(wstat_call(page, b"/bin/f3", record, len), err);
            failed_with(fwstat_call(page, fd, record, len), err);
        }
        failed_with(fwstat_call(page, fd, &good, usize::MAX), ninep::ERR_BADLEN);

        for (name, err) in [
            (".", ERR_BADPATH),
            ("..", ERR_BADPATH),
            ("/", ERR_BADPATH),
            ("/a", ERR_BADPATH),
            ("a/", ERR_BADPATH),
            ("a/b", ERR_BADPATH),
            ("a\nb", ERR_BADCHAR),
            ("a\x7f", ERR_BADCHAR),
            ("\x1b[2J", ERR_BADCHAR),
        ] {
            let record = named_record(name);
            failed_with(wstat_call(page, b"/bin/f3", &record, record.len()), err);
            failed_with(fwstat_call(page, fd, &record, record.len()), err);
        }

        let end = page.as_ptr() as u64 + page.len() as u64;
        for at in [0, end - 51, end, u64::MAX - 10] {
            let result = path_call(page, WSTAT, b"/bin/f3", [at, 52]);
            failed_with(result, crate::dev::ERR_BADADDR);
            failed_with(dispatch(FWSTAT, [fd, at, 52, 0, 0, 0], 0), crate::dev::ERR_BADADDR);
        }
        failed_with(fwstat_call(page, 9, &good, 52), ERR_BADFD);
        assert_eq!((count_sent(conn), live(conn)), (from, 2));

        let odd = ninep::Stat { uid: "a/b", gid: "..", muid: "\n", ..ninep::Stat::unchanged() };
        for record in [record_of(odd), named_record("..."), named_record("a b")] {
            let from = count_sent(conn);
            assert_eq!(fwstat_call(page, fd, &record, record.len()), 0);
            assert_eq!(sent_after(conn, from), [twstat(1, &record)]);
        }
    });
}

/// The longest record the calls take gets to the server whole, unless the server
/// takes only shorter messages, and then nothing but the walk is sent.
#[test]
fn a_wstat_is_as_long_as_the_server_takes() {
    let longest = named_record(&"n".repeat(1024));
    assert_eq!(longest.len(), WSTAT_MAX);
    for msize in [crate::devmnt::MSIZE, crate::devmnt::MSIZE_MIN] {
        in_a_process(|page, conn| {
            server(conn, |server| server.msize = msize);
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
            let fd = path_call(page, OPEN, b"/bin/f9", [OREAD, 0]);
            let from = count_sent(conn);
            let results = [
                fwstat_call(page, fd, &longest, WSTAT_MAX),
                wstat_call(page, b"/bin/f3", &longest, WSTAT_MAX),
            ];
            let sent = sent_after(conn, from);
            let wstats = sent.iter().filter(|sent| sent[4] == 126).count();
            if msize == crate::devmnt::MSIZE {
                assert_eq!((results, wstats), ([0, 0], 2));
                assert_eq!(sent[0], twstat(1, &longest));
            } else {
                assert_eq!((results, wstats), ([ERR, ERR], 0));
                assert_eq!(last_error(), crate::devmnt::ERR_TOOLONG.as_bytes());
            }
            assert_eq!(live(conn), 2);
        });
    }
}

/// Whichever allocation of either call fails, it fails for want of memory and
/// leaves no fid behind, and the next one works.
#[test]
fn a_wstat_without_memory_leaves_nothing() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let fd = path_call(page, OPEN, b"/bin/f9", [OREAD, 0]);
        let record = rename_record();
        type Call<'a> = &'a dyn Fn(&mut UserPage) -> u64;
        let calls: [(Call, usize); 2] = [
            (&|page| wstat_call(page, b"/bin/f3", &record, 52), 5),
            (&|page| fwstat_call(page, fd, &record, 52), 3),
        ];
        for (call, least) in calls {
            for failing in 0.. {
                let result = without_allocation(failing, || call(page));
                assert_eq!(live(conn), 2);
                if result == 0 {
                    assert!(failing >= least, "only {failing} allocations");
                    break;
                }
                failed_with(result, ERR_NOMEM);
            }
        }
    });
}

/// A device that has no wstat refuses both calls, and a path that names nothing
/// fails as it does for a stat.
#[test]
fn a_device_without_wstat_refuses() {
    in_a_process(|page, _| {
        let record = rename_record();
        for path in [&b"/dev/null"[..], b"/", b"/env", b"#c"] {
            let result = wstat_call(page, path, &record, 52);
            failed_with(result, crate::dev::ERR_UNSUPPORTED);
            let fd = path_call(page, OPEN, path, [OREAD, 0]);
            assert_ne!(fd, ERR);
            failed_with(fwstat_call(page, fd, &record, 52), crate::dev::ERR_UNSUPPORTED);
        }
        failed_with(wstat_call(page, b"/none", &record, 52), ERR_NOENT);
        failed_with(wstat_call(page, b"", &record, 52), ERR_BADPATH);
    });
}

/// Seek descriptor `fd` to `offset` from the end.
fn seek_end(fd: u64, offset: i64) -> u64 {
    dispatch(SEEK, [fd, offset as u64, SEEK_END, 0, 0, 0], 0)
}

/// A read and a write of nothing of a mounted file are asked of the server, whose error is the
/// call's, wherever the buffer is.  Those of a directory are not, nor those of a kernel's file.
#[test]
fn an_empty_transfer_is_the_servers() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let file = path_call(page, OPEN, b"/bin/f300", [ORDWR, 0]);
        let dir = path_call(page, OPEN, b"/bin", [OREAD, 0]);
        let own = path_call(page, CREATE, b"/env/x", [ORDWR, 0o600]);
        let empty = |call, fd| {
            let before = count_sent(conn);
            let result = dispatch(call, [fd, 0, 0, u64::MAX, 0, 0], 0);
            (result, count_sent(conn) - before)
        };
        for (call, kind) in [(PREAD, 116), (PWRITE, 118)] {
            assert_eq!(empty(call, own), (0, 0));
            assert_eq!(empty(call, file), (0, 1));
            assert_eq!(sent_after(conn, count_sent(conn) - 1)[0][4], kind);
        }
        assert_eq!(empty(PREAD, dir), (0, 0));
        server(conn, |server| {
            server.script = Some(std::boxed::Box::new(|tag, request| {
                let is_moved = matches!(request, T::Read { .. } | T::Write { .. });
                is_moved.then(|| encoded(tag, &R::Error { name: "not nothing" }))
            }));
        });
        for call in [PREAD, PWRITE] {
            failed_with(empty(call, file).0, "not nothing");
        }
        assert_eq!(dispatch(SEEK, [file, 0, SEEK_CUR, 0, 0, 0], 0), 0);
    });
}

/// A seek from the end asks the server how long the file is, each time, and one that
/// fails, for the server or for where it goes, leaves the offset.  A directory's
/// server is not asked.
#[test]
fn a_seek_from_the_end_asks_the_server() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let fd = path_call(page, OPEN, b"/bin/f300", [ORDWR, 0]);
        let dir = path_call(page, OPEN, b"/bin", [OREAD, 0]);
        let answer = |length: Option<u64>| {
            server(conn, |server| {
                server.script = Some(std::boxed::Box::new(move |tag, request| {
                    if !matches!(request, T::Stat { .. }) {
                        return None;
                    }
                    let Some(length) = length else {
                        return Some(encoded(tag, &R::Error { name: "the disk is broken" }));
                    };
                    let qid = crate::chan::Qid { path: 300, version: 0, ty: 0 };
                    let stat = crate::dev::record_with_len(3, qid, "f300", length);
                    Some(encoded(tag, &R::Stat { stat: stat.stat() }))
                }));
            });
        };
        answer(Some(300));
        assert_eq!(seek_end(fd, -10), 290);
        let buf = page.as_mut_ptr() as u64;
        assert_eq!(dispatch(PREAD, [fd, buf, 1000, u64::MAX, 0, 0], 0), 10);
        failed_with(seek_end(fd, -301), ERR_BADARG);
        answer(None);
        failed_with(seek_end(fd, 0), "the disk is broken");
        assert_eq!(dispatch(SEEK, [fd, 0, SEEK_CUR, 0, 0, 0], 0), 300);
        answer(Some(u64::MAX));
        failed_with(seek_end(fd, 1), ERR_BADARG);
        answer(Some(1000));
        assert_eq!(seek_end(fd, 5), 1005);

        let asked = server(conn, |server| server.sent.len());
        failed_with(seek_end(dir, 0), ERR_BADARG);
        assert_eq!(server(conn, |server| server.sent.len()), asked);
    });
}

/// A seek from the end that waits for the server is ended by a kill, and holds up no
/// other seek of the same Chan meanwhile.
#[test]
fn a_seek_from_the_end_waits_with_no_lock() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let fd = path_call(page, OPEN, b"/bin/f300", [OREAD, 0]);
        let chan = current_fds().expect("a group").get(fd).expect("it is open");
        let me = up().expect("a process");
        stall_in_request(conn, 0, move || {
            assert_eq!(chan.seek(|at| Ok(at + 7)), Ok(7));
            crate::proc::kill_for_test(me);
        });
        failed_with(seek_end(fd, 0), crate::dev::ERR_INTERRUPTED);
        let chan = current_fds().expect("a group").get(fd).expect("it is open");
        assert_eq!(chan.offset(), 7);
    });
}

/// The kernel's own files that have a length are sought from the end too, and the
/// others refuse.
#[test]
fn a_seek_from_the_end_of_a_kernel_file() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    assert_eq!(path_call(&mut page, CREATE, b"/env/v", [ORDWR, 0]), 0);
    assert_eq!(write_call(&mut page, 0, b"value"), 5);
    assert_eq!(seek_end(0, -2), 3);
    assert_eq!(path_call(&mut page, OPEN, b"/dev/cons", [ORDWR, 0]), 1);
    failed_with(seek_end(1, 0), crate::dev::ERR_UNSUPPORTED);
}

/// The name space says what was mounted: the server by its name in `/srv` once it is posted, and
/// the tree.
#[test]
fn a_mount_is_in_the_name_space() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/mnt", MREPL | MCREATE, b"d7"), 0);
        let read = || {
            let path = alloc::format!("/proc/{}/ns", up().expect("a process"));
            let file = lookup(&current_ns(), path.as_bytes(), true).expect("it is there");
            let file = crate::dev::open(file, OREAD).expect("it opens");
            let mut buf = [0; 1024];
            let len = file.read_next(&mut buf).expect("it reads");
            alloc::string::String::from_utf8(buf[..len].to_vec()).expect("text")
        };
        let own = alloc::string::String::from_utf8_lossy(conn.name());
        assert!(read().contains(&alloc::format!("\nmount -c {own} /mnt d7\n")), "{}", read());
        assert!(!read().contains("/d1 "), "{}", read());
        let dir = lookup(&current_ns(), b"/mnt/d1", true).expect("it is there");
        let tmp = lookup(&current_ns(), b"/tmp", false).expect("it is there");
        current_ns().bind(&dir, &tmp, MREPL).expect("it binds");
        assert!(read().contains("\nbind /mnt/d1 /tmp\n"), "{}", read());
        let (env, mnt) =
            (lookup(&current_ns(), b"#e", true), lookup(&current_ns(), b"/mnt", false));
        let mnt = mnt.expect("it is there");
        current_ns().bind(&env.expect("it is there"), &mnt, MAFTER).expect("it binds");
        let union = lookup(&current_ns(), b"/mnt", true).expect("it is there");
        current_ns().bind(&union, &tmp, MREPL).expect("it binds");
        assert!(read().contains("\nbind -a '#e' /mnt\nbind /mnt /tmp\n"), "{}", read());
        drop(union);
        current_ns().unmount(None, &tmp).expect("it goes");
        drop(dir);
        let null = path_call(page, OPEN, b"/dev/null", [ORDWR, 0]);
        let other = create(&current_ns(), b"/srv/another", OWRITE, 0o600).expect("it is made");
        other.write_next(alloc::format!("{null}").as_bytes()).expect("it is posted");
        let post = create(&current_ns(), b"/srv/a b", OWRITE, 0o600).expect("it is made");
        post.write_next(b"0").expect("it is posted");
        assert!(read().contains("\nmount -c '/srv/a b' /mnt d7\n"), "{}", read());
        drop((post, other));
        for path in [&b"/srv/a b"[..], b"/srv/another"] {
            crate::namespace::remove(&current_ns(), path).expect("it goes");
        }
        assert_eq!(unmount_call(page, b"/mnt"), 0);
    });
}

/// A read of nothing doesn't wait until another reader of the same Chan has its bytes.
#[test]
fn an_empty_read_takes_no_turn() {
    in_a_process(|page, _conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let file = path_call(page, OPEN, b"/bin/f300", [OREAD, 0]);
        let chan = crate::proc::current_fds().expect("a group").get(file).expect("a file");
        let read = || dispatch(PREAD, [file, 0, 0, u64::MAX, 0, 0], 0);
        assert_eq!(chan.turns().with_interruptible(|_| Ok(read())), Ok(0));
    });
}
