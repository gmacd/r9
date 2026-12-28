//! The `rfork` call: the groups a process changes for itself, and the pages that a program
//! larger than one piece has in common with its child until one of them writes.

use super::*;
use crate::arch::{Owned, preempt_after, test_aspace_number, test_loaded_aspace};
use crate::chan::tests::{closes, masked_closes};
use crate::dev::ERR_NOMEM;
use crate::devenv::EnvGroup;
use crate::elf::{Load, PF_X};
use crate::fd::FdGroup;
use crate::mach::mach;
use crate::mem::PAGE_SIZE_4K;
use crate::namespace::Nspace;
use crate::proc::{
    State, current_aspace, current_env, current_fds, current_ns, note, text::Hold, up, with_table,
};
use crate::segment::{Kind, Perms, Segment, Segments, UZERO};
use crate::testalloc::without_allocation;
use crate::testspace::{
    self, FORK_PAGES, Page, own_page, set_others, with_free_pages, with_free_spaces,
};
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

/// Where the data of the large program is.
const DATA: usize = UZERO + (1 << 30);

/// The pages of the text of the large program.
const TEXT: usize = if cfg!(miri) { 3 } else { FORK_PAGES + 1 };

/// The pages of its data, which its space owns: at least three pieces of the fork, and in
/// the host's own time more than the 1024 that were once the most.
const OWNED: usize = if cfg!(miri) { 2 * FORK_PAGES + 3 } else { 1500 };

/// All its pages.
const PAGES: usize = TEXT + OWNED;

/// The pages there are, those that spaces own and the text they share.
fn owned_pages() -> usize {
    testspace::owned_pages() + testspace::shared_pages()
}

/// Give the running process [`PAGES`] more pages in two runs, text and data, with
/// different bytes in each, and return its space's number.
fn grow() -> usize {
    let aspace = current_aspace().expect("a space");
    let mut image = std::vec![0; TEXT * PAGE_SIZE_4K];
    for (i, page) in image.chunks_mut(PAGE_SIZE_4K).enumerate() {
        page[..8].copy_from_slice(&(UZERO / PAGE_SIZE_4K + i).to_le_bytes());
    }
    let len = image.len();
    let load = Load { vaddr: UZERO, mem_size: len, offset: 0, file_size: len, flags: PF_X };
    let hold = Hold::read(&&image[..], None, &[load], &mut [0; IOUNIT]).expect("there is memory");
    assert!(hold.map(aspace));
    crate::proc::set_text_for_test(hold);
    let perms = Perms::of(Kind::Data);
    assert!(crate::arch::aspace_map(aspace, DATA, OWNED * PAGE_SIZE_4K, perms));
    for i in 0..OWNED {
        let bytes = (DATA / PAGE_SIZE_4K + i).to_le_bytes();
        assert!(crate::arch::aspace_copy_in(aspace, DATA + i * PAGE_SIZE_4K, &bytes));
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

/// A program of many pieces is all in the child, each page with its permissions, and
/// interrupts come in between the pieces.  No page is copied: both have the same ones, of
/// which those that can be written are to be copied first, and they have one text.
#[test]
fn a_fork_shares_every_page() {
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
        assert!(testspace::pages(own).values().all(|page| page.copies == page.perms.write));
        assert_eq!(owned_pages(), PAGES);
        crate::proc::end_for_test(pid as usize);
        assert!(cut, "nobody came in during the fork");
        if copied.load(Ordering::Relaxed) == 2 * FORK_PAGES {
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
        for after in (0..).step_by(if cfg!(miri) { 1 } else { 3 }) {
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
                in_copy += usize::from((1..OWNED).contains(&copied.load(Ordering::Relaxed)));
            } else {
                assert_eq!(copied.load(Ordering::Relaxed), PAGES, "the child missed it");
                crate::proc::end_for_test(pid as usize);
            }
            crate::proc::end_for_test(other);
            crate::proc::end_for_test(me);
            if !cut || pid != ERR {
                break;
            }
        }
        assert!(in_copy > OWNED / FORK_PAGES / 8, "hardly cut");
    }
}

/// Write each page the process whose space is `aspace` may write, without any memory for
/// a copy.
fn write_everything(aspace: usize) {
    with_free_pages(0, || {
        for (va, page) in testspace::pages(aspace) {
            let want = if page.perms.write { Owned::Yes } else { Owned::NotWritable };
            assert_eq!(own_page(aspace, va), want);
        }
    });
    assert!(testspace::pages(aspace).values().all(|page| !page.copies));
}

/// A fork that runs out of pages, at whichever table of the child, or finds no space,
/// gives back all it took and leaves the caller's own space loaded.  The caller can
/// still write all its memory, and needs no more for that.
#[test]
fn a_failed_fork_leaves_the_caller_all_its_pages() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    let own = grow();
    let loaded = current_aspace();
    let before = (testspace::usage(), owned_pages(), processes());
    let fails = || {
        let child = rfork_call(RFPROC);
        let failed = child == ERR;
        if !failed {
            crate::proc::end_for_test(child as usize);
        } else {
            assert_eq!(last_error(), b"rfork: cannot copy the address space");
            assert_eq!((testspace::usage(), owned_pages(), processes()), before);
            assert_eq!(test_loaded_aspace(), loaded);
            write_everything(own);
        }
        failed
    };
    assert!(with_free_spaces(0, fails));
    let tables = (0..).take_while(|&pages| with_free_pages(pages, fails)).count();
    let (of_data, of_text) = (OWNED.div_ceil(512), TEXT.div_ceil(64));
    assert_eq!(tables, of_data + of_text, "one for each 2 MiB, one for each stretch");
}

/// A fork fails when one of the pages, in the first piece or a later one, is in as many
/// spaces as can be counted.  The count stays, and those of the other pages go back.
#[test]
fn a_fork_that_can_not_count_a_page_fails() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    let own = grow();
    let before = (testspace::usage(), owned_pages(), processes());
    let pages = testspace::pages(own);
    let owned = pages.values().filter(|page| page.shared.is_none());
    let numbers: Vec<usize> = owned.map(|page| page.number).collect();
    assert_eq!(numbers.len(), OWNED);
    for at in [0, 1, FORK_PAGES - 1, FORK_PAGES, OWNED - 1] {
        assert_eq!(set_others(numbers[at], u8::MAX), 0);
        assert_eq!(rfork_call(RFPROC), ERR);
        assert_eq!(set_others(numbers[at], 0), u8::MAX);
        assert_eq!((testspace::usage(), owned_pages(), processes()), before);
        write_everything(own);
    }
}

/// The page at `va` of the space `aspace`.
fn page_at(aspace: usize, va: usize) -> Page {
    testspace::pages(aspace).remove(&va).expect("it is mapped")
}

/// Write at `va` in the space `aspace`, as a program does.
fn write_at(aspace: usize, va: usize) {
    assert!(page_at(aspace, va).copies != testspace::fill(aspace, va, &[1]));
    assert_eq!(own_page(aspace, va), Owned::Yes);
    assert!(testspace::fill(aspace, va, &[1]));
}

/// A process, its child and its grandchild have one page until they write to it, and then
/// each has another.  The page is copied for all but the last, who keeps it.
#[test]
fn each_process_writes_its_own_page() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    let own = grow();
    let me = up().expect("it runs");
    let child = rfork_call(RFPROC) as usize;
    crate::proc::tests::set_running(child);
    let grandchild = rfork_call(RFPROC) as usize;
    crate::proc::tests::set_running(me);
    let spaces = [own, space_of(child), space_of(grandchild)];
    let numbers = || spaces.map(|space| page_at(space, DATA).number);
    let first = numbers()[0];
    assert_eq!((numbers(), owned_pages()), ([first; 3], PAGES));

    write_at(spaces[1], DATA);
    let second = numbers()[1];
    assert_ne!(second, first);
    assert_eq!((numbers(), owned_pages()), ([first, second, first], PAGES + 1));
    assert!([own, spaces[2]].map(|space| page_at(space, DATA).copies) == [true; 2]);
    write_at(own, DATA);
    let third = numbers()[0];
    assert!(third != first && third != second);
    with_free_pages(0, || write_at(spaces[2], DATA));
    assert_eq!((numbers(), owned_pages()), ([third, second, first], PAGES + 2));

    crate::proc::end_for_test(grandchild);
    crate::proc::end_for_test(child);
    assert_eq!(owned_pages(), PAGES);
    write_everything(own);
}

/// Memory that goes with a `brk` stays with the child, and is freed with the last of them.
#[test]
fn a_brk_leaves_the_pages_of_the_child() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    grow();
    let child = rfork_call(RFPROC) as usize;
    let copy = space_of(child);
    let aspace = current_aspace().expect("a space");
    assert!(crate::arch::aspace_unmap(aspace, DATA, 2 * PAGE_SIZE_4K));
    assert_eq!(owned_pages(), PAGES);
    assert_eq!(testspace::bytes(copy, DATA, 8), (DATA / PAGE_SIZE_4K).to_le_bytes());
    crate::proc::end_for_test(child);
    assert_eq!(owned_pages(), PAGES - 2);
}

/// Let calls of the process that runs have the first four pages of its data.
fn four_data_pages() {
    let mut segments = Segments::new();
    let data = Segment::new(Kind::Data, DATA, DATA + 4 * PAGE_SIZE_4K, Perms::of(Kind::Data));
    segments.push(data).expect("there is room");
    crate::proc::set_segments_for_test(segments);
}

/// An `await` with a large buffer has only the pages that a message can reach copied, and
/// needs memory for no others.
#[test]
fn an_await_owns_only_what_a_message_needs() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    let own = grow();
    four_data_pages();
    assert_ne!(rfork_call(RFPROC | RFNOWAIT), ERR);

    let at = DATA + PAGE_SIZE_4K - 4;
    let wait = |len: usize| dispatch(AWAIT, [at as u64, len as u64, 0, 0, 0, 0], 0);
    let copies = || [0, 1, 2, 3].map(|i| page_at(own, DATA + i * PAGE_SIZE_4K).copies);
    for (len, left) in [(4, [false, true, true, true]), (8192, [false, false, true, true])] {
        assert_eq!(with_free_pages(1, || wait(len)), ERR);
        assert_eq!((last_error(), copies()), (b"wait: no children".into(), left));
    }
}

/// A call that is to write into pages the process shares has them for its own before it
/// does anything, and says when there is no memory for that.  From then on it needs none.
#[test]
fn a_call_owns_the_pages_it_will_write() {
    let _lock = crate::proc::lock_for_test();
    let mut page = UserPage::new(256);
    let _fdg = current_process_with(0, &mut page);
    let own = grow();
    four_data_pages();
    assert_ne!(rfork_call(RFPROC), ERR);

    let at = DATA + 2 * PAGE_SIZE_4K - 4;
    let pipes = free_pipes();
    for free in [0, 1] {
        assert_eq!(with_free_pages(free, || crate::umem::check_writable(at, 8)), Err(ERR_NOMEM));
        assert_eq!(with_free_pages(0, || dispatch(PIPE, [at as u64, 0, 0, 0, 0, 0], 0)), ERR);
        assert_eq!((last_error(), free_pipes()), (ERR_NOMEM.into(), pipes));
        assert_eq!(with_free_pages(0, || crate::umem::copy_out(at, &[0; 8])), Err(ERR_NOMEM));
    }
    assert_eq!(with_free_pages(1, || crate::umem::check_writable(at, 8)), Ok(()));
    assert_eq!(with_free_pages(0, || crate::umem::check_writable(at, 8)), Ok(()));
    let copies = |i: usize| page_at(own, DATA + i * PAGE_SIZE_4K).copies;
    assert_eq!([0, 1, 2, 3].map(copies), [true, false, false, true]);
    let outside = crate::umem::check_writable(DATA + 4 * PAGE_SIZE_4K - 1, 2);
    assert_eq!((outside, copies(3)), (Err(crate::dev::ERR_BADADDR), true));
}
