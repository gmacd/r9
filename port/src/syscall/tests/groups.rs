//! The `rfork` call: the groups a process changes for itself, and the copy of a
//! program that is larger than one piece.

use super::*;
use crate::arch::{preempt_after, test_aspace_number, test_loaded_aspace};
use crate::chan::tests::{closes, masked_closes};
use crate::dev::ERR_NOMEM;
use crate::devenv::EnvGroup;
use crate::fd::FdGroup;
use crate::mach::mach;
use crate::mem::PAGE_SIZE_4K;
use crate::namespace::Nspace;
use crate::proc::{
    State, current_aspace, current_env, current_fds, current_ns, note, up, with_table,
};
use crate::segment::{Kind, Perms, UZERO};
use crate::testalloc::without_allocation;
use crate::testspace::{self, COPY_PAGES, with_free_pages, with_free_spaces};
use alloc::sync::Arc;
use core::sync::atomic::{AtomicUsize, Ordering};

const FLAGS: [u64; 6] = [RFFDG, RFCFDG, RFNAMEG, RFCNAMEG, RFENVG, RFCENVG];

fn rfork_call(flags: u64) -> u64 {
    dispatch(RFORK, [flags, 0, 0, 0, 0, 0], 0)
}

type Groups = (Arc<FdGroup>, Arc<Nspace>, Arc<EnvGroup>, usize);

/// The groups of the process `pid`.
fn groups_of(pid: usize) -> Groups {
    let me = mach().current.swap(pid, Ordering::Relaxed);
    let groups = (current_fds().expect("a group"), current_ns(), current_env());
    mach().current.store(me, Ordering::Relaxed);
    let notes = crate::proc::note::group(pid).expect("it lives");
    (groups.0, groups.1, groups.2, notes)
}

/// Which of two processes' groups are one.
fn shared(a: &Groups, b: &Groups) -> [bool; 4] {
    let groups = (Arc::ptr_eq(&a.0, &b.0), Arc::ptr_eq(&a.1, &b.1), Arc::ptr_eq(&a.2, &b.2));
    [groups.0, groups.1, groups.2, a.3 == b.3]
}

fn processes() -> usize {
    with_table(|table| table.procs.iter().filter(|proc| proc.state != State::Free).count())
}

/// A process that has a file open, a bind and a variable, and a child that shares
/// all its groups.
fn with_child(page: &mut UserPage) -> usize {
    let _fdg = current_process_with(1, page);
    assert_eq!(bind_call(page, b"/dev", b"/bin", MREPL), 0);
    let fd = path_call(page, CREATE, b"/env/v", [OWRITE, 0]);
    assert_eq!(dispatch(CLOSE, [fd, 0, 0, 0, 0, 0], 0), 0);
    rfork_call(RFPROC) as usize
}

/// Without [`RFPROC`] each flag changes the one group of the caller it is for, to a
/// copy or a clean one, and makes no process.  The child that shared the group keeps
/// it as it was, whatever the caller does in its own.
#[test]
fn a_flag_changes_a_group_of_the_caller_only() {
    let _lock = crate::proc::lock_for_test();
    let flags = FLAGS.into_iter().chain([RFNOTEG, RFFDG | RFCNAMEG | RFENVG | RFNOTEG]);
    for flags in flags {
        let mut page = UserPage::new(256);
        let child = with_child(&mut page);
        let me = up().expect("it runs");
        let (before, running) = (groups_of(child), processes());
        assert_eq!(shared(&groups_of(me), &before), [true; 4]);

        assert_eq!(rfork_call(flags), 0);
        let after = groups_of(me);
        let kept = |group: u64| flags & group == 0;
        let want =
            [kept(RFFDG | RFCFDG), kept(RFNAMEG | RFCNAMEG), kept(RFENVG | RFCENVG), kept(RFNOTEG)];
        assert_eq!(shared(&after, &before), want, "{flags:#x}");
        assert_eq!(shared(&groups_of(child), &before), [true; 4]);
        assert_eq!(processes(), running);

        let has_file = after.0.get(0).is_ok();
        let at = page.as_ptr() as u64;
        let has_bind = path_call(&mut page, STATH, b"/bin/null", [at, 200]);
        let has_variable = crate::namespace::lookup(&after.1, b"/env/v", true).is_ok();
        let is_whole = [RFCFDG, RFCNAMEG, RFCENVG].map(kept);
        assert_eq!([has_file, has_bind != ERR, has_variable], is_whole, "{flags:#x}");

        if has_file {
            assert_eq!(dispatch(CLOSE, [0, 0, 0, 0, 0, 0], 0), 0);
            assert_eq!(before.0.get(0).is_ok(), !want[0]);
        }
    }
}

/// Flags that ask for a child, or for two things of one group, change nothing without
/// [`RFPROC`].
#[test]
fn flags_that_do_not_go_together_change_nothing() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let child = with_child(&mut page);
    let me = up().expect("it runs");
    for flags in [0, RFNOWAIT, RFFDG | RFNOWAIT, RFFDG | RFCFDG, 1 << 5, RFNAMEG | 1 << 14] {
        assert_eq!(rfork_call(flags), ERR);
        assert_eq!(last_error(), b"bad flags");
        assert_eq!(shared(&groups_of(me), &groups_of(child)), [true; 4]);
    }
}

/// A call that finds no memory, at whichever allocation of whichever group, leaves
/// every group as it was, the note group too.
#[test]
fn a_call_without_memory_leaves_every_group() {
    let _lock = crate::proc::lock_for_test();
    let all = [RFFDG | RFNAMEG | RFENVG | RFNOTEG, RFCFDG | RFCNAMEG | RFCENVG | RFNOTEG];
    for flags in all {
        let mut page = UserPage::new(256);
        let child = with_child(&mut page);
        let me = up().expect("it runs");
        let mut refused = 0;
        while without_allocation(refused, || rfork_call(flags)) == ERR {
            assert_eq!(last_error(), ERR_NOMEM.as_bytes());
            assert_eq!(shared(&groups_of(me), &groups_of(child)), [true; 4]);
            refused += 1;
        }
        assert_eq!(shared(&groups_of(me), &groups_of(child)), [false; 4]);
        assert!(refused > 2, "hardly an allocation");
    }
}

/// What only the caller had goes when its group does, once no lock is held.
#[test]
fn the_old_group_goes_after_the_hold() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let fdg = current_process_with(0, &mut page);
    let qid = crate::chan::Qid { path: 1, version: 0, ty: 0 };
    let file = crate::chan::Chan::new_open(crate::dev::COUNTING, qid, b"/file", OREAD);
    fdg.alloc(&file.expect("there is memory"), false).expect("a free slot");
    drop(fdg);
    let (closed, masked) = (closes(), masked_closes());
    assert_eq!(rfork_call(RFFDG), 0);
    assert_eq!(closes(), closed);
    assert_eq!(rfork_call(RFCFDG), 0);
    assert_eq!((closes(), masked_closes()), (closed + 1, masked));
}

/// The pages of the large program: more than one piece of the copy, and in the host's
/// own time more than the 1024 that were once the most.
const PAGES: usize = if cfg!(miri) { 2 * COPY_PAGES + 3 } else { 1500 };

/// Give the running process [`PAGES`] more pages in two runs, text and data, with
/// different bytes in each, and return its space's number.
fn grow() -> usize {
    let aspace = current_aspace().expect("a space");
    let text = COPY_PAGES + 1;
    for (base, count, kind) in
        [(UZERO, text, Kind::Text), (UZERO + (1 << 30), PAGES - text, Kind::Data)]
    {
        assert!(crate::arch::aspace_map(aspace, base, count * PAGE_SIZE_4K, Perms::of(kind)));
        for i in 0..count {
            let bytes = (base / PAGE_SIZE_4K + i).to_le_bytes();
            let status = crate::arch::splhi();
            let filled = match kind {
                Kind::Text => {
                    crate::arch::aspace_fill_text(aspace, base + i * PAGE_SIZE_4K, &bytes)
                }
                _ => crate::arch::aspace_copy_in(aspace, base + i * PAGE_SIZE_4K, &bytes),
            };
            crate::arch::splx(status);
            assert!(filled);
        }
    }
    crate::arch::aspace_switch(aspace);
    test_aspace_number(aspace)
}

/// The number of the space of the process `pid`.
fn space_of(pid: usize) -> usize {
    let me = mach().current.swap(pid, Ordering::Relaxed);
    let aspace = current_aspace().expect("a space");
    mach().current.store(me, Ordering::Relaxed);
    test_aspace_number(aspace)
}

/// A program of many pieces is copied whole, each page once with its permissions, and
/// interrupts come in between the pieces.
#[test]
fn a_fork_copies_every_page() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    let own = grow();
    let copied = Arc::new(AtomicUsize::new(0));
    for after in 0.. {
        let seen = Arc::clone(&copied);
        let other = move || {
            seen.store(testspace::usage().1 - PAGES, Ordering::Relaxed);
        };
        let (pid, cut) = preempt_after(after, other, || rfork_call(RFPROC));
        assert_ne!(pid, ERR);
        assert_eq!(testspace::usage().1, 2 * PAGES);
        let copy = space_of(pid as usize);
        assert_eq!(testspace::pages(copy), testspace::pages(own));
        crate::proc::end_for_test(pid as usize);
        testspace::free(copy);
        assert!(cut, "nobody came in during the copy");
        if copied.load(Ordering::Relaxed) == 2 * COPY_PAGES {
            break;
        }
    }
}

/// A process that is killed, or whose group gets a note, while its space is copied makes
/// no child, which the note would have missed, and keeps nothing of the copy.  Once the
/// child is made it is in the group, and gets the note too.
#[test]
fn a_note_during_a_copy_misses_no_child() {
    let _lock = crate::proc::lock_for_test();
    let kill = |me: usize, _: usize| crate::proc::kill_for_test(me);
    let note = |_: usize, other: usize| {
        let me = mach().current.swap(other, Ordering::Relaxed);
        note::post_group(other, &note::CLOSED_PIPE).expect("it takes a note");
        mach().current.store(me, Ordering::Relaxed);
    };
    for interrupt in [kill as fn(usize, usize), note] {
        let mut in_copy = 0;
        for after in (0..).step_by(if cfg!(miri) { 1 } else { 7 }) {
            let mut page = UserPage::new(256);
            let _fdg = current_process_with(0, &mut page);
            let me = up().expect("it runs");
            let other = rfork_call(RFPROC) as usize;
            let own = grow();
            let before = (testspace::usage(), processes());
            let copied = Arc::new(AtomicUsize::new(0));
            let seen = Arc::clone(&copied);
            let hook = move || {
                seen.store(testspace::usage().1 - before.0.1, Ordering::Relaxed);
                interrupt(me, other);
            };
            let (pid, cut) = preempt_after(after, hook, || rfork_call(RFPROC));
            if pid == ERR {
                assert_eq!(last_error(), crate::dev::ERR_INTERRUPTED.as_bytes());
                assert_eq!((testspace::usage(), processes()), before);
                assert_eq!(test_aspace_number(test_loaded_aspace().expect("a space")), own);
                in_copy += usize::from(copied.load(Ordering::Relaxed) > 0);
            } else {
                assert_eq!(copied.load(Ordering::Relaxed), PAGES, "the child missed it");
                testspace::free(space_of(pid as usize));
                crate::proc::end_for_test(pid as usize);
            }
            testspace::free(own);
            crate::proc::end_for_test(other);
            crate::proc::end_for_test(me);
            if !cut || pid != ERR {
                break;
            }
        }
        assert!(in_copy > PAGES / COPY_PAGES / 8, "hardly cut");
    }
}

/// A fork that runs out of pages, in the first piece or a later one, or finds no space,
/// gives back all it took and leaves the caller's own space loaded.
#[test]
fn a_failed_fork_frees_every_page() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    grow();
    let own = current_aspace();
    let before = (testspace::usage(), processes());
    let refused = || {
        assert_eq!(rfork_call(RFPROC), ERR);
        assert_eq!(last_error(), b"rfork: cannot copy the address space");
        assert_eq!((testspace::usage(), processes()), before);
        assert_eq!(test_loaded_aspace(), own);
    };
    for pages in [0, 1, COPY_PAGES, COPY_PAGES + 1, PAGES - 1] {
        with_free_pages(pages, refused);
    }
    with_free_spaces(0, refused);
    assert_ne!(with_free_pages(PAGES, || rfork_call(RFPROC)), ERR);
}
