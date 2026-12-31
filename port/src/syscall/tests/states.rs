//! The states a device keeps for its Chans, followed with the counting device
//! through the calls that make, share and drop Chans.  [`accounted`] checks in
//! every test that each state is given back exactly once, and that the device
//! is never called with interrupts masked.

use super::*;
use crate::chan::tests::{Calls, KEPT, LONE, SEALED, STARVED, accounted, calls, live, new_tree};
use crate::dev::{ERR_NOENT, ERR_NOMEM, ERR_NOTDIR, ERR_PERM};
use crate::namespace::{ERR_MOUNTPOINT, create, lookup};
use crate::proc::{current_fds, current_ns, end_for_test, up};
use crate::testalloc::with_allocations;

/// Run `f` in a process that has one page of memory and no open file, end the
/// process, and give what the counting device did, all of it accounted for.
fn in_a_process(f: impl FnOnce(&mut UserPage)) -> Calls {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(1024);
    drop(current_process_with(0, &mut page));
    accounted(|| {
        f(&mut page);
        end_for_test(up().expect("a process"));
    })
}

/// The states given back in `calls`, however that was.
fn given_back(calls: Calls) -> usize {
    calls.released + calls.closed + calls.removed
}

/// Make the call `number` on `path`, which must fail with `err`.
fn refused(page: &mut UserPage, number: u64, path: &[u8], err: &str) {
    assert_eq!(path_call(page, number, path, [OREAD, 0]), ERR);
    assert_eq!(last_error(), err.as_bytes());
}

/// The stat of `path`, which must work.
fn stat_call(page: &mut UserPage, path: &[u8]) {
    let buf = page.as_mut_ptr() as u64 + 512;
    assert_ne!(path_call(page, STATH, path, [buf, 512]), ERR);
}

/// Undo all that is mounted on `old`.
fn unmount_call(page: &mut UserPage, old: &[u8]) -> u64 {
    page[..old.len()].copy_from_slice(old);
    dispatch(UNMOUNT, [0, 0, page.as_ptr() as u64, old.len() as u64, 0, 0], 0)
}

fn close_call(fd: u64) {
    assert_eq!(dispatch(CLOSE, [fd, 0, 0, 0, 0, 0], 0), 0);
}

/// Every Chan on the way of a walk is released, whether the walk gets to its
/// end, finds nothing half way, or meets a file there.
#[test]
fn a_walk_releases_every_chan_on_its_way() {
    let walked = in_a_process(|page| stat_call(page, b"#t/d1/d2/d3/d4/d5/f6"));
    assert_eq!(walked, Calls { attached: 1, walked: 6, released: 7, ..Calls::default() });
    let failed = in_a_process(|page| refused(page, OPEN, b"#t/d1/d2/none/d4", ERR_NOENT));
    assert_eq!(failed, Calls { attached: 1, walked: 2, released: 3, ..Calls::default() });
    let failed = in_a_process(|page| refused(page, OPEN, b"#t/d1/f2/d3", ERR_NOTDIR));
    assert_eq!(failed, Calls { attached: 1, walked: 2, released: 3, ..Calls::default() });
}

/// A walk that ends at a mount point gives a clone of what is mounted there,
/// and one that goes on from it walks from the mounted Chan, which stays
/// mounted.
#[test]
fn crossing_a_mount_point_leaves_the_mounted_chan_its_state() {
    let crossed = in_a_process(|page| {
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL), 0);
        let mounted = live();
        assert_eq!(mounted, 1);
        for _ in 0..2 {
            stat_call(page, b"/bin");
            stat_call(page, b"/bin/d2/f3");
            assert_eq!(live(), mounted);
        }
        refused(page, OPEN, b"/bin/none", ERR_NOENT);
        assert_eq!(live(), mounted);
    });
    assert_eq!((crossed.attached, crossed.walked, crossed.cloned), (1, 5, 2));
}

/// The Chans of a union, and those its members are read through, have states of
/// their own, all given back when the union closes.  A member whose clone fails
/// is passed over like one that does not open, and what is mounted alone and
/// has no clone fails the walk to it.
#[test]
fn a_union_gives_its_members_states_of_their_own() {
    let read = in_a_process(|page| {
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL), 0);
        let lone = std::format!("#t/d{LONE}");
        let sealed = std::format!("#t/d{SEALED}");
        for member in [&b"/tmp"[..], lone.as_bytes(), sealed.as_bytes(), b"#t/d2"] {
            assert_eq!(bind_call(page, member, b"/bin", MAFTER), 0);
        }
        let mounted = live();
        assert_eq!(mounted, 4);
        stat_call(page, b"/bin/d7");
        let fd = path_call(page, OPEN, b"/bin", [OREAD, 0]);
        assert_eq!(live(), mounted + 3);
        assert_eq!(listing(page, fd, 1024), [["a1", "b1"], ["a2", "b2"]]);
        assert_eq!(unmount_call(page, b"/bin"), 0);
        assert_eq!(live(), mounted + 3);
        close_call(fd);
        assert_eq!(live(), 0);

        assert_eq!(bind_call(page, lone.as_bytes(), b"/bin", MREPL), 0);
        refused(page, OPEN, b"/bin", ERR_PERM);
        stat_call(page, b"/bin/f1");
        assert_eq!(live(), 1);
    });
    assert_eq!(read.closed, 3);
}

/// The descriptors a `dup` makes share one state, which goes with the last of
/// them, and `fstat` and `fd2path` make none.
#[test]
fn descriptors_of_one_chan_share_its_state() {
    let shared = in_a_process(|page| {
        let fd = path_call(page, OPEN, b"#t/d1", [OREAD, 0]);
        let dup = dispatch(DUP, [fd, u64::MAX, 0, 0, 0, 0], 0);
        close_call(fd);
        let made = calls();
        let at = page.as_mut_ptr() as u64;
        assert_ne!(dispatch(FSTAT, [dup, at, 1024, 0, 0, 0], 0), ERR);
        assert_eq!(path_of(page, dup), b"#t/d1");
        assert_eq!((live(), calls()), (1, made));
        close_call(dup);
        assert_eq!(live(), 0);
        refused(page, OPEN, b"#t/f1", crate::dev::ERR_UNSUPPORTED);
    });
    let want = Calls { attached: 2, walked: 2, released: 3, closed: 1, ..Calls::default() };
    assert_eq!(shared, want);
}

/// A child with copies of the descriptors and the name space shares the states
/// in them with its parent, and the last of the two to end gives them back,
/// whichever it is.
#[test]
fn a_fork_shares_the_states_until_both_end() {
    for child_first in [true, false] {
        let forked = in_a_process(|page| {
            assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL), 0);
            assert_eq!(path_call(page, CHDIR, b"#t/d2", [0, 0]), 0);
            assert_eq!(path_call(page, OPEN, b"/bin", [OREAD, 0]), 0);
            let parent = up().expect("a process");
            let flags = RFPROC | RFFDG | RFNAMEG;
            let child = crate::proc::rfork(flags, 1).expect("a child");
            assert_eq!(live(), 3);
            let (first, last) = if child_first { (child, parent) } else { (parent, child) };
            end_for_test(first);
            assert_eq!(live(), 3);
            crate::mach::mach().current.store(last, core::sync::atomic::Ordering::Relaxed);
            assert_eq!(unmount_call(page, b"/bin"), 0);
            assert_eq!(live(), 2);
        });
        assert_eq!((forked.closed, given_back(forked)), (1, 5));
    }
}

/// A bind keeps the state of the Chan it mounts, and gives back that of the
/// mount point unless the union holds it.  What is refused, replaced or
/// unmounted is given back.
#[test]
fn a_mount_keeps_the_states_of_its_members() {
    in_a_process(|page| {
        assert_eq!(bind_call(page, b"#t/f1", b"/bin", MREPL), ERR);
        assert_eq!(live(), 0);
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL), 0);
        assert_eq!(bind_call(page, b"/tmp", b"/bin/d2", MREPL), 0);
        assert_eq!(live(), 1);
        refused(page, OPEN, b"/bin/d2/d3", ERR_NOENT);
        assert_eq!(bind_call(page, b"/dev", b"/bin/d4", MAFTER), 0);
        assert_eq!(live(), 2);
        stat_call(page, b"/bin/d4/d5");
        stat_call(page, b"/bin/d4/null");
        assert_eq!(unmount_call(page, b"/bin/d4"), 0);
        assert_eq!(live(), 1);
        assert_eq!(unmount_call(page, b"/bin/d4"), ERR);
        assert_eq!(bind_call(page, b"#t/d6", b"/bin", MREPL), 0);
        assert_eq!(live(), 1);
        assert_eq!(unmount_call(page, b"/bin"), 0);
        assert_eq!(live(), 0);
    });
}

/// A created file has a state besides the directory's, closed once, also when
/// the create fails after making it.  A remove gives the state back itself,
/// whether it works or not, and one refused before it gets to the device leaves
/// a release to do.
#[test]
fn a_remove_gives_the_state_back_itself() {
    let made = in_a_process(|page| {
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL | MCREATE), 0);
        let fd = path_call(page, CREATE, b"/bin/new", [OWRITE, 0]);
        assert_eq!((fd, live()), (0, 2));
        assert_eq!(write_call(page, fd, b"x"), 1);
        close_call(fd);
        refused(page, CREATE, b"/bin/bad", ERR_PERM);
        assert_eq!(live(), 1);
    });
    assert_eq!((made.created, made.closed), (2, 1));

    let kept = std::format!("#t/f{KEPT}");
    let removed = in_a_process(|page| {
        assert_eq!(path_call(page, REMOVE, b"#t/d1/f2", [0, 0]), 0);
        refused(page, REMOVE, kept.as_bytes(), ERR_PERM);
        assert_eq!(bind_call(page, b"/dev/null", b"#t/f3", MREPL), 0);
        refused(page, REMOVE, b"#t/f3", ERR_MOUNTPOINT);
    });
    assert_eq!(removed.removed, 2);
}

/// A second remove of one Chan fails and does not reach the device, and the
/// drop of a removed Chan does not either, open or not.
#[test]
fn a_chan_is_removed_once() {
    let removed = in_a_process(|_| {
        let walk = |path| lookup(&current_ns(), path, false).expect("it walks");
        let open = crate::dev::open(walk(b"#t/d1"), OREAD).expect("it opens");
        for chan in [walk(b"#t/f1"), open] {
            assert_eq!(crate::dev::remove(chan.clone()), Ok(()));
            assert_eq!(crate::dev::remove(chan), Err(ERR_NOENT));
        }
    });
    assert_eq!((removed.removed, removed.closed), (2, 0));
}

/// A pipe has no remove, so it refuses one and closes the end then, and not
/// again when the end drops: the other end reads the end of the file, and the
/// pipe is free once that end has closed too.
#[test]
fn a_refused_remove_closes_a_pipe_end_once() {
    in_a_process(|_| {
        let free = free_pipes();
        let (a, b) = crate::devpipe::make().expect("a pipe");
        assert_eq!(crate::dev::remove(a.clone()), Err(crate::dev::ERR_UNSUPPORTED));
        assert_eq!(crate::dev::read(&b, 0, &mut [0u8; 1]), Ok(0));
        drop(a);
        assert_eq!(free_pipes(), free - 1);
        drop(b);
        assert_eq!(free_pipes(), free);
    });
}

/// The current directory keeps its state until the process leaves it or ends,
/// and a `chdir` that fails changes nothing.
#[test]
fn the_current_directory_keeps_its_state() {
    in_a_process(|page| {
        assert_eq!(path_call(page, CHDIR, b"#t/d1", [0, 0]), 0);
        assert_eq!(live(), 1);
        stat_call(page, b"d2/f3");
        refused(page, CHDIR, b"f2", ERR_NOTDIR);
        refused(page, CHDIR, b"none", ERR_NOENT);
        assert_eq!(live(), 1);
        assert_eq!(path_call(page, CHDIR, b"/", [0, 0]), 0);
        assert_eq!(live(), 0);
        assert_eq!(path_call(page, CHDIR, b"#t/d4", [0, 0]), 0);
        assert_eq!(live(), 1);
    });
}

/// Two trees of a device have the same qids and are different places: a mount
/// on a file of one is not on the other's, below their roots too, and an
/// unmount tells their Chans apart.
#[test]
fn two_trees_of_a_device_are_different_places() {
    in_a_process(|page| {
        let ns = current_ns();
        let walk = |path: &[u8]| lookup(&ns, path, false).expect("it walks");
        let (one, two) = (new_tree(b"one"), new_tree(b"two"));
        assert!(!one.place().is(two.place()));
        ns.bind(&one, &walk(b"/bin"), MREPL).expect("the bind takes");
        ns.bind(&two, &walk(b"/tmp"), MREPL).expect("the bind takes");
        assert_eq!(bind_call(page, b"/dev", b"/bin/d1", MREPL), 0);
        stat_call(page, b"/bin/d1/null");
        refused(page, OPEN, b"/tmp/d1/null", ERR_NOENT);
        refused(page, OPEN, b"#t/d1/null", ERR_NOENT);

        let crossed = lookup(&ns, b"/bin", true).expect("it walks");
        assert!(crossed.place().is(one.place()));
        assert!(ns.unmount(Some(&two), &walk(b"/bin")).is_err());
        assert_eq!(ns.unmount(Some(&crossed), &walk(b"/bin")), Ok(()));
    });
}

/// Whichever allocation of a walk, an open of a union or a create fails, the
/// call fails for lack of memory and has given back every state it made.
#[test]
fn running_out_of_memory_leaves_no_state() {
    in_a_process(|page| {
        assert_eq!(bind_call(page, b"/env", b"/bin", MREPL), 0);
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MAFTER | MCREATE), 0);
        assert_eq!(bind_call(page, b"#t/d2", b"/bin", MAFTER), 0);
        assert_eq!(bind_call(page, b"#t/d3", b"/tmp", MREPL), 0);
        let ns = current_ns();
        let mounted = live();
        let walk = |path: &'static [u8]| lookup(&ns, path, true);
        let ops: [(&dyn Fn() -> crate::Result<_>, usize); 6] = [
            (&|| walk(b"#t/d1/d2/f3"), 4),
            (&|| walk(b"/bin/d2/f3"), 4),
            (&|| walk(b"/tmp"), 3),
            (&|| walk(b"/bin"), 4),
            (&|| crate::dev::open(walk(b"/bin")?, OREAD), 7),
            (&|| create(&ns, b"/tmp/d1/new", OWRITE, 0), 7),
        ];
        for (op, needs) in ops {
            for allocations in 0..needs {
                let failed = with_allocations(allocations, op);
                assert_eq!(failed.err(), Some(ERR_NOMEM), "with {allocations} of {needs}");
                assert_eq!(live(), mounted, "with {allocations} of {needs}");
            }
            assert!(with_allocations(needs, op).is_ok());
            assert_eq!(live(), mounted);
        }
    });
}

/// Read the directory `fd` at `offset` into a buffer that has room for one
/// record, and give the names read.
fn names_at(page: &mut UserPage, fd: u64, offset: u64) -> alloc::vec::Vec<String> {
    let n = dispatch(PREAD, [fd, page.as_mut_ptr() as u64, 70, offset, 0, 0], 0);
    assert_ne!(n, ERR);
    names_in(&page[..n as usize])
}

/// A read at offset 0 takes a directory, or a union, back to its start, and the
/// reads after it go on from there.  One that fails moves nothing.  The device
/// refuses a read that does not go on from the last one.
#[test]
fn a_read_at_the_start_rewinds_a_directory() {
    in_a_process(|page| {
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL), 0);
        assert_eq!(bind_call(page, b"#t/d2", b"/bin", MAFTER), 0);
        for (path, names) in
            [(&b"#t/d1"[..], &["a1", "b1"][..]), (b"/bin", &["a1", "b1", "a2", "b2"])]
        {
            let fd = path_call(page, OPEN, path, [OREAD, 0]);
            for read_before in 0..=names.len() + 1 {
                assert_eq!(dispatch(SEEK, [fd, 0, SEEK_SET, 0, 0, 0], 0), 0);
                for i in 0..read_before {
                    let next = &names[i.min(names.len())..(i + 1).min(names.len())];
                    assert_eq!(names_at(page, fd, u64::MAX), next);
                }
                let at = page.as_mut_ptr() as u64;
                assert_eq!(dispatch(PREAD, [fd, at, 8, 0, 0, 0], 0), ERR);
                if let Some(next) = names.get(read_before) {
                    assert_eq!(names_at(page, fd, u64::MAX), [*next]);
                }
                assert_eq!(names_at(page, fd, 0), names[..1]);
                assert_eq!(listing(page, fd, 70).concat(), names[1..]);
            }
            close_call(fd);
        }
    });
}

/// A member whose open runs out of memory fails the open of its union, which
/// gives back the states of the members opened before it.
#[test]
fn a_member_that_opens_without_memory_fails_the_union() {
    in_a_process(|page| {
        let starved = std::format!("#t/d{STARVED}");
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL), 0);
        assert_eq!(bind_call(page, starved.as_bytes(), b"/bin", MAFTER), 0);
        refused(page, OPEN, b"/bin", ERR_NOMEM);
        assert_eq!(live(), 2);
    });
}

/// An open that gives a Chan that is open already, of a descriptor or of a
/// posted file, shares the state of that Chan and makes none.
#[test]
fn an_open_of_an_open_file_shares_its_state() {
    let shared = in_a_process(|page| {
        let fd = path_call(page, OPEN, b"#t/d1", [OREAD, 0]);
        let post = path_call(page, CREATE, b"/srv/states", [OWRITE, 0o600]);
        assert_eq!((fd, post), (0, 1));
        assert_eq!(write_call(page, post, b"0"), 1);
        let made = calls();
        assert_eq!(path_call(page, OPEN, b"/fd/0", [OREAD, 0]), 2);
        assert_eq!(path_call(page, OPEN, b"/srv/states", [OREAD, 0]), 3);
        assert_eq!(path_call(page, OPEN, b"/fd/0", [OWRITE, 0]), ERR);
        assert_eq!(path_call(page, REMOVE, b"/srv/states", [0, 0]), 0);
        for fd in 0..3 {
            close_call(fd);
        }
        assert_eq!((live(), calls()), (1, made));
        close_call(3);
        assert_eq!(live(), 0);
    });
    assert_eq!(
        shared,
        Calls { attached: 1, walked: 1, released: 1, closed: 1, ..Calls::default() }
    );
}

/// A `dup` onto an open descriptor and an exec close what they displace, once
/// no other descriptor names it.
#[test]
fn a_displaced_descriptor_gives_its_state_back() {
    let displaced = in_a_process(|page| {
        for (path, flag) in [(&b"#t/d1"[..], 0), (b"#t/d2", 0), (b"#t/d3", OCEXEC)] {
            assert_ne!(path_call(page, OPEN, path, [OREAD | flag, 0]), ERR);
        }
        assert_eq!(dispatch(DUP, [0, 1, 0, 0, 0, 0], 0), 1);
        assert_eq!((live(), calls().closed), (2, 1));
        assert_eq!(dispatch(DUP, [1, 1, 0, 0, 0, 0], 0), 1);
        assert_eq!((live(), calls().closed), (2, 1));
        current_fds().expect("a group").close_on_exec();
        assert_eq!((live(), calls().closed), (1, 2));
    });
    assert_eq!(displaced.closed, 3);
}

/// An `rfork` that fails, for lack of memory or of a process slot, leaves the
/// states its copies shared to the parent.
#[test]
fn a_failed_fork_leaves_the_states_to_the_parent() {
    let failed = in_a_process(|page| {
        assert_eq!(bind_call(page, b"#t/d1", b"/bin", MREPL), 0);
        assert_eq!(path_call(page, CHDIR, b"#t/d2", [0, 0]), 0);
        assert_eq!(path_call(page, OPEN, b"/bin", [OREAD, 0]), 0);
        let made = calls();
        let fork = || crate::proc::rfork(RFPROC | RFFDG | RFNAMEG | RFENVG, 1);
        for allocations in 0..3 {
            assert_eq!(with_allocations(allocations, fork), Err(ERR_NOMEM));
        }
        for _ in 1..crate::proc::NPROC {
            crate::proc::kproc("filler", |_| {}, 0);
        }
        assert!(fork().is_err());
        assert_eq!((live(), calls()), (3, made));
        close_call(0);
        assert_eq!(unmount_call(page, b"/bin"), 0);
        assert_eq!(path_call(page, CHDIR, b"/", [0, 0]), 0);
        assert_eq!(live(), 0);
    });
    assert_eq!((failed.closed, given_back(failed)), (1, 5));
}
