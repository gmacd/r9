//! Processes that join the memory of another, and what is left of them.

use std::sync::MutexGuard;
use std::vec::Vec;

use super::load::{PARTS, program};
use super::*;
use crate::arch::Owned;
use crate::dev::{ERR_BADADDR, ERR_BADARG, ERR_INTERRUPTED, ERR_NOMEM};
use crate::mem::PAGE_SIZE_4K as PAGE;
use crate::segment::{Segment, THREAD_STACK_MIN as SMALL, USTACK_SIZE, UZERO};
use crate::shared::Shared;
use crate::syscall::RFMEM;
use crate::testalloc::with_allocations;
use crate::testspace::{shared_pages, usage, with_free_pages};
use crate::umem::check_writable;

const FLAGS: u64 = RFPROC | RFMEM;

/// The start of the data of [`PARTS`].
const DATA: usize = PARTS[1].1;

/// A process with a program and shared memory runs.  Also what the spaces of others have.
pub(super) fn setup() -> (MutexGuard<'static, ()>, Pid, (usize, usize)) {
    let guard = lock_for_test();
    reset_for_test();
    run_for_test("maker");
    let others = usage();
    let file = program(UZERO, 0, &PARTS);
    let loaded = load_image(&&file[..], None, &[]).expect("it loads");
    let pid = uproc_loaded("one", loaded, None);
    set_running(pid);
    attach(Shared::new(2 * PAGE).expect("memory"), true).expect("it is attached");
    (guard, pid, others)
}

pub(super) fn join(stack_len: usize) -> crate::Result<Pid> {
    rfork_thread(FLAGS, Thread { entry: UZERO, stack_len, arg: 77 })
}

pub(super) fn stacks(pid: Pid) -> Vec<Segment> {
    let all = segments(pid).expect("it lives");
    all.into_iter().map(|(segment, _)| segment).filter(|seg| seg.kind == Kind::Thread).collect()
}

pub(super) fn slot<R>(pid: Pid, f: impl FnOnce(&mut Proc) -> R) -> R {
    info::with_live(pid, |proc| Ok(f(proc))).expect("it lives")
}

/// End `pids` and find that nothing is left of them.
pub(super) fn end_all(pids: &[Pid], others: (usize, usize)) {
    pids.iter().for_each(|&pid| end_for_test(pid));
    assert_eq!((usage(), shared_pages()), (others, 0));
    reset_for_test();
}

/// A member has the same space, its argument, and a stack of its own with a free page below it.
/// Each that ends takes only its stack, the first process nothing.
#[test]
fn members_have_stacks_of_their_own() {
    let (_guard, one, others) = setup();
    let before = usage();
    let members: Vec<Pid> =
        [SMALL, SMALL + 1, USTACK_SIZE].map(|len| join(len).expect("it joins")).into();
    let mut all = stacks(one);
    assert_eq!(all.len(), 3);
    for (&pid, len) in members.iter().zip([SMALL, SMALL + PAGE, USTACK_SIZE]) {
        assert_eq!(space_of(pid), space_of(one));
        slot(pid, |proc| (proc.state, proc.cpu, proc.has_registers) = (State::Stopped, None, true));
        let start = slot(pid, |proc| proc.user_entry).expect("it has an entry");
        assert_eq!((start.entry, start.argc, start.argv, start.thread), (UZERO, 77, 0, 77));
        let own = all.iter().find(|stack| stack.top == start.sp).expect("a stack");
        assert_eq!(own.size(), len);
        let is_there = |at| read_memory(pid, space_of(pid).expect("it lives"), at, &mut [0]);
        assert_eq!((is_there(own.base), is_there(own.top - 1)), (Ok(1), Ok(1)));
        assert_eq!(is_there(own.base - 1), Err(ERR_BADADDR));
    }
    all.sort_by_key(|stack| stack.base);
    assert!(all.windows(2).all(|two| two[0].top + PAGE <= two[1].base));

    end_for_test(members[1]);
    assert_eq!(stacks(one).len(), 2);
    end_for_test(members[0]);
    end_for_test(members[2]);
    assert_eq!((stacks(one).len(), usage()), (0, before));
    let last = join(SMALL).expect("it joins");
    set_running(last);
    end_for_test(one);
    assert_eq!(stacks(last).len(), 1);
    end_all(&[last], others);
}

/// Whatever is short, or wrong, and a note that comes meanwhile: the call fails and leaves nothing.
#[test]
fn a_join_that_fails_leaves_nothing() {
    let (_guard, one, others) = setup();
    let warm = join(SMALL).expect("it joins");
    end_for_test(warm);
    wait(warm).expect("it ended");
    let before = usage();
    let is_clean = || assert_eq!((usage(), stacks(one).len()), (before, 0));
    for len in [0, SMALL - 1, USTACK_SIZE + 1, usize::MAX] {
        assert_eq!(join(len), Err(ERR_BADARG));
        is_clean();
    }
    for entry in [0, DATA, usize::MAX] {
        let thread = Thread { entry, stack_len: SMALL, arg: 0 };
        assert_eq!(rfork_thread(FLAGS, thread), Err(ERR_BADADDR));
        is_clean();
    }
    for free in 0..SMALL / PAGE {
        assert_eq!(with_free_pages(free, || join(SMALL)), Err(ERR_NOMEM));
        is_clean();
    }
    let mut failed = 0;
    let child = loop {
        match with_allocations(failed, || join(SMALL)) {
            Ok(child) => break child,
            Err(_) => is_clean(),
        }
        failed += 1;
    };
    assert!(failed > 0);
    end_for_test(child);
    wait(child).expect("it ended");
    kill_for_test(one);
    assert_eq!(join(SMALL), Err(ERR_INTERRUPTED));
    is_clean();
    end_all(&[one], others);
}

/// As many as there are slots join, and all of it is there again after them.
#[test]
fn the_table_is_filled_with_members() {
    let (_guard, one, others) = setup();
    let mut members = Vec::new();
    let err = loop {
        match join(SMALL) {
            Ok(pid) => members.push(pid),
            Err(err) => break err,
        }
    };
    assert_eq!(err, fork::ERR_NOPROCS);
    assert_eq!(stacks(one).len(), members.len());
    members.iter().for_each(|&pid| end_for_test(pid));
    end_all(&[one], others);
}

/// A stack isn't put right above another segment, where one that overflows would write.
#[test]
fn a_page_below_each_stack_stays_free() {
    let (_guard, one, others) = setup();
    let attached = |pages| attach(Shared::new(pages * PAGE).expect("memory"), true);
    let hole = attached(SMALL / PAGE).expect("it is attached");
    let below = attached(1).expect("it is attached");
    assert_eq!(below + PAGE, hole);
    detach(hole).expect("it was attached");
    let pid = join(SMALL).expect("it joins");
    let base = stacks(one)[0].base;
    assert!(with_layout(|layout| layout.find(base - 1).is_none()), "{base:#x} {hole:#x}");
    assert!(base + SMALL <= below);
    end_all(&[pid, one], others);
}

/// The end of the data stays below the free page of a stack.
#[test]
fn the_data_does_not_meet_a_stack() {
    let (_guard, one, others) = setup();
    let pid = join(SMALL).expect("it joins");
    let base = stacks(one)[0].base;
    let ends = [base - PAGE, base - PAGE + 1, base, base + SMALL];
    let can_be = ends.map(|end| with_layout(|layout| layout.brk_move(end).is_ok()));
    assert_eq!(can_be, [true, false, false, false]);
    end_all(&[pid, one], others);
}

/// The stacks that are left in a copy are counted, and are refused when they are too many.  They are
/// part of what is kept after a fault.
#[test]
fn stacks_of_others_are_counted() {
    let (_guard, one, others) = setup();
    let leave_one = |len| {
        let pid = join(len)?;
        while pop_ready().is_some() {}
        slot(pid, |proc| proc.thread_stack = None);
        end_for_test(pid);
        wait(pid).map(|_| ())
    };
    set_broken_limit(1).expect("it is a limit");
    let is_kept = || {
        with_table(|table| {
            super::super::broken::is_kept(table, table.slot_of(one).expect("a slot"))
        })
    };
    (0..20).for_each(|_| leave_one(USTACK_SIZE).expect("there is room"));
    assert!(is_kept());
    (0..12).for_each(|_| leave_one(USTACK_SIZE).expect("there is room"));
    assert!(!is_kept());
    (32..MAX_STACKS).for_each(|_| leave_one(SMALL).expect("there is room"));
    let kept = tests::broken::keep_one();
    assert_eq!(leave_one(SMALL), Err(stacks::ERR_STACKS));
    let state = slot(kept, |proc| proc.state);
    assert_eq!(state, State::Broken, "it was ended for a shortage");
    kill(kept).expect("it is there");
    set_broken_limit(0).expect("it is a limit");
    end_all(&[one], others);
}

/// A copy has all stacks, and its process, which is alone, unmaps that of the member it is a copy
/// of.  A member that execs unmaps its own, and the others keep theirs.
#[test]
fn a_copy_and_an_exec_of_a_member() {
    let (_guard, one, others) = setup();
    let [two, three] = [SMALL, SMALL].map(|len| join(len).expect("it joins"));
    set_running(two);
    let copy = rfork(RFPROC, 1).expect("a child");
    assert_ne!(space_of(copy), space_of(two));
    assert_eq!(stacks(copy), stacks(one));
    assert_eq!(slot(copy, |proc| proc.thread_stack), slot(two, |proc| proc.thread_stack));

    let own = slot(two, |proc| proc.thread_stack);
    let file = program(UZERO, 0, &PARTS);
    let loaded = load_image(&&file[..], None, &[]).expect("it loads");
    free_replaced(replace_image(loaded, b"new", b"/bin/new", None));
    assert_eq!((stacks(two).len(), stacks(one).len()), (0, 1));
    assert_ne!(Some(stacks(one)[0].base), own);
    assert_eq!(slot(two, |proc| proc.thread_stack), None);
    set_running(one);
    end_all(&[copy, two, three, one], others);
}

/// A member has the handler of the caller, but isn't in it as the caller is.
#[test]
fn a_member_has_the_handler_but_no_note() {
    let (_guard, one, others) = setup();
    slot(one, |proc| {
        proc.notes.as_mut().expect("notes").handle_for_test(0x1234);
    });
    let copy = rfork(RFPROC, 1).expect("a child");
    let member = join(SMALL).expect("it joins");
    let has = |pid| slot(pid, |proc| proc.notes.as_ref().expect("notes").handler_for_test());
    assert_eq!([copy, member].map(has), [(0x1234, true), (0x1234, false)]);
    end_all(&[copy, member, one], others);
}

/// Text is not written while a CPU has any member, and data is.
#[test]
fn text_is_written_when_no_member_runs() {
    let (_guard, one, others) = setup();
    let two = join(SMALL).expect("it joins");
    let space = space_of(two).expect("it lives");
    let write = |at| write_memory(two, space, at, b"x");
    slot(two, |proc| (proc.state, proc.cpu, proc.has_registers) = (State::Stopped, None, true));
    for (cpu, text) in [(Some(1), Err(ERR_RUNNING)), (None, Ok(1))] {
        slot(one, |proc| proc.cpu = cpu);
        assert_eq!((write(UZERO), write(DATA)), (text, Ok(1)));
    }
    slot(one, |proc| proc.cpu = Some(0));
    end_all(&[two, one], others);
}

/// After a neighbour has forked, a buffer that was checked is copied once more at the fault of the
/// write.  That fails when there is no memory for it, and can be done again.
#[test]
fn a_neighbours_fork_can_fail_a_checked_copy() {
    let (_guard, one, others) = setup();
    let two = join(SMALL).expect("it joins");
    check_writable(DATA, 1).expect("it can be written");
    set_running(two);
    let copy = rfork(RFPROC, 1).expect("a child");
    set_running(one);
    let fault = || with_free_pages(0, || own_page(DATA));
    assert_eq!(fault(), Owned::NoMemory);
    assert_eq!(own_page(DATA), Owned::Yes);
    assert_eq!(fault(), Owned::Yes);
    end_all(&[copy, two, one], others);
}
