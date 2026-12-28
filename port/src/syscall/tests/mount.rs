//! The `mount` call and what processes do in a mounted tree, against the scripted
//! server of the mount device's tests, which checks that the client keeps to the
//! protocol and gives every fid back once.

use super::*;
use crate::chan::{Chan, ERR_CLAIMED, ERR_INUSE};
use crate::dev::{ERR_BADARG, ERR_BADFD, ERR_LONGNAME, ERR_NOENT, ERR_NOMEM};
use crate::devmnt::ERR_HUNGUP;
use crate::devmnt::tests::{REFUSED, assert_over, connection, listed, server, sessions};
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
pub(super) fn in_a_process(f: impl FnOnce(&mut [u8], &Arc<Chan>)) {
    let _lock = crate::proc::lock_for_test();
    let mut page = [0u8; 2048];
    let fds = current_process_with(0, &mut page);
    let conn = connection();
    assert_eq!(fds.alloc(&conn, false), Ok(0));
    drop(fds);
    f(&mut page, &conn);
    end_for_test(up().expect("a process"));
    assert_over(conn);
}

/// Mount the tree `aname` of the server at the other end of `fd` on `old`.
pub(super) fn mount_call(page: &mut [u8], fd: u64, old: &[u8], flags: u64, aname: &[u8]) -> u64 {
    page[..old.len()].copy_from_slice(old);
    page[ANAME..ANAME + aname.len()].copy_from_slice(aname);
    let at = page.as_ptr() as u64;
    page[PAIR..PAIR + 8].copy_from_slice(&(at + ANAME as u64).to_le_bytes());
    page[PAIR + 8..PAIR + 16].copy_from_slice(&(aname.len() as u64).to_le_bytes());
    let args = [fd, u64::MAX, at, old.len() as u64, flags, at + PAIR as u64];
    dispatch(MOUNT, args, 0)
}

fn unmount_call(page: &mut [u8], old: &[u8]) -> u64 {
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
        failed_with(mount_call(page, 0, b"/bin", MREPL, &[b'x'; 257]), ERR_LONGNAME);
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
    let mut page = [0u8; 2048];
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

        assert_eq!(path_call(page, CREATE, b"/srv/kernels", [OWRITE, 0]), 1);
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
