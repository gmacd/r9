//! A space that more than one process has, which these tests make by hand, and what keeps others
//! out while one changes it.

use std::cell::Cell;
use std::rc::Rc;
use std::sync::MutexGuard;
use std::vec::Vec;

use super::super::space::{discard, load_own, only_of};
use super::load::{PARTS, program};
use super::*;
use crate::arch::{preempt_after, test_loaded_aspace};
use crate::mem::PAGE_SIZE_4K as PAGE;
use crate::segment::{Perms, Segment, USTKTOP, UZERO};
use crate::shared::Shared;
use crate::syscall::{BRK, dispatch};
use crate::testspace::{shared_pages, usage};

/// Where the end of the data is.
const BSS: usize = 0x4000_0000;

/// Where the stack starts, in a process that has no other memory.
const STACK: usize = USTKTOP - PAGE;

/// Have a process run that has a program and shared memory of two pages, and return what the
/// spaces of others have.
fn setup() -> (MutexGuard<'static, ()>, Pid, (usize, usize)) {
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

/// A child of the running process that has the space of it, and not a copy.
fn member() -> Pid {
    let child = rfork(RFPROC, 1).expect("a child");
    let own = current_space();
    let copy = info::with_live(child, |proc| Ok(core::mem::replace(&mut proc.space, own)));
    discard(copy.expect("it lives").expect("a space"));
    child
}

fn is_alone(pid: Pid) -> bool {
    with_table(|table| table.is_alone(table.slot_of(pid).expect("a slot")))
}

/// The bytes at the start of the text, those of what is attached, and what all spaces have.
fn state(pid: Pid) -> (Vec<u8>, usize, (usize, usize), usize) {
    let mut text = std::vec![0; 16];
    let space = info::with_live(pid, |proc| Ok(proc.space.clone())).expect("it lives");
    let space = space.expect("a space");
    assert!(crate::arch::aspace_copy_out(space.aspace(), UZERO, &mut text));
    let attached = space.layout.with_leaf(|contents| contents.attached.len());
    (text, attached, usage(), shared_pages())
}

/// A member that ends takes nothing from the others.  The last one leaves nothing.
#[test]
fn the_last_member_to_end_frees_the_space() {
    for first in 0..2 {
        let (_guard, one, others) = setup();
        assert!(is_alone(one));
        let two = member();
        assert!(!is_alone(one) && !is_alone(two));
        let before = state(one);
        assert_eq!(before.1, 1);

        let (first, last) = if first == 0 { (one, two) } else { (two, one) };
        set_running(last);
        end_for_test(first);
        assert!(is_alone(last));
        assert_eq!(state(last), before);
        end_for_test(last);
        assert_eq!((usage(), shared_pages()), (others, 0));
        reset_for_test();
    }
}

/// One that is ending is a member no more, though the space is there until its CPU is done.
#[test]
fn a_member_leaves_before_it_lets_go() {
    let (_guard, one, others) = setup();
    let two = member();
    let before = state(one);
    close_files(two);
    assert!(is_alone(one));
    assert_eq!(state(two), before);
    close_files(one);
    assert_eq!(shared_pages(), 0);
    for pid in [two, one] {
        assert_eq!(usage().0, others.0 + 1);
        end_for_test(pid);
    }
    assert_eq!(usage(), others);
    reset_for_test();
}

/// Only one that is alone is given its space to unmap things after a fault.  A process in a slot
/// that another has ended in is a member too.
#[test]
fn a_reused_slot_has_a_member() {
    let (_guard, one, _) = setup();
    let slot = |pid| with_table(|table| table.slot_of(pid));
    let first = member();
    let old = slot(first);
    end_for_test(first);
    wait(first).expect("it ended");
    assert!(only_of(one).is_some());
    let next = member();
    assert_eq!(slot(next), old);
    assert!(!is_alone(one) && !is_alone(next));
    assert!(only_of(one).is_none() && only_of(next).is_none());
    end_for_test(next);
    end_for_test(one);
    reset_for_test();
}

/// Two that move the end of the data at once do it one after the other: what the pages are and
/// what the segment says agree, whoever comes first.
#[test]
fn two_ends_of_the_data_do_not_mix() {
    let (_guard, ..) = setup();
    let space = current_space().expect("a space");
    let segment = Segment::new(Kind::Bss, BSS, BSS, Perms::of(Kind::Bss));
    space.layout.with_leaf(|contents| contents.segments.push(segment)).expect("there is room");
    let brk = |pages: usize| dispatch(BRK, [(BSS + pages * PAGE) as u64, 0, 0, 0, 0, 0], 0);
    let mut came_first = 0;
    for after in 0.. {
        let (its, has_moved) = (Arc::clone(&space), Rc::new(Cell::new(false)));
        let moved = Rc::clone(&has_moved);
        let other = move || {
            if its.changing.try_with(|()| ()).is_some() {
                moved.set(brk(5) == 0);
            }
        };
        let (result, cut) = preempt_after(after, other, || brk(3));
        assert_eq!(result, 0);
        came_first += usize::from(cut && has_moved.get());
        let top = space.with_layout(|layout| layout.own().find_kind(Kind::Bss).map(|bss| bss.top));
        let pages = crate::testspace::pages(crate::arch::test_aspace_number(space.aspace()));
        assert_eq!(top, Some(BSS + pages.range(BSS..BSS + 9 * PAGE).count() * PAGE), "{after}");
        assert_eq!(brk(0), 0);
        if !cut {
            break;
        }
    }
    assert!(came_first > 0);
    drop(space);
    end_for_test(up().expect("a process"));
    reset_for_test();
}

/// A member that execs has a space of its own, and the others keep theirs.  This CPU has not
/// loaded it any more.
#[test]
fn an_exec_of_a_member_leaves_the_others_their_memory() {
    let (_guard, one, others) = setup();
    let two = member();
    let before = state(one);
    set_running(two);
    let load = || {
        let file = program(UZERO, 0, &PARTS);
        load_image(&&file[..], None, &[]).expect("it loads")
    };
    let exec = || free_replaced(replace_image(load(), b"new", b"/bin/new", None));
    exec();
    assert_eq!(test_loaded_aspace(), None);
    assert!(is_alone(one) && is_alone(two));
    assert_ne!(space_of(one), space_of(two));
    let after = state(one);
    assert_eq!((after.0, after.1, after.2.0), (before.0, before.1, before.2.0 + 1));

    load_own();
    let held = usage();
    exec();
    assert_eq!(usage(), held);
    set_running(one);
    end_for_test(two);
    end_for_test(one);
    assert_eq!((usage(), shared_pages()), (others, 0));
    reset_for_test();
}

/// Whoever attaches, detaches, moves the end of the data or forks keeps others from changing the
/// space meanwhile, and nobody does after that.
#[test]
fn a_change_keeps_others_out() {
    let _guard = lock_for_test();
    reset_for_test();
    let others = usage();
    run_for_test("one");
    let one = pop_ready().expect("it is ready");
    set_running(one);
    let space = current_space().expect("a space");
    for (kind, base, top) in [(Kind::Bss, BSS, BSS), (Kind::Stack, STACK, STACK + PAGE)] {
        let segment = Segment::new(kind, base, top, Perms::of(kind));
        let added = space.layout.with_leaf(|contents| contents.segments.push(segment));
        added.expect("there is room");
    }
    let memory = Shared::new(PAGE).expect("memory");
    let attached = Cell::new(0);
    let attach = || attached.set(attach(Arc::clone(&memory), true).expect("it is attached"));
    let detach = || detach(attached.get()).expect("it was attached");
    let brk = |top: usize| move || assert_eq!(dispatch(BRK, [top as u64, 0, 0, 0, 0, 0], 0), 0);
    let fork = || {
        rfork(RFPROC | RFNOWAIT, 1).expect("a child");
    };
    let end = || {
        let newest = with_table(|table| table.procs.iter().map(|proc| proc.pid).max());
        assert_eq!(pop_ready(), newest);
        end_for_test(newest.expect("a child"));
    };
    let cases: [(&str, &dyn Fn(), &dyn Fn()); 5] = [
        ("attach", &attach, &detach),
        ("detach", &detach, &attach),
        ("grow", &brk(BSS + 3 * PAGE), &brk(BSS)),
        ("shrink", &brk(BSS), &brk(BSS + 3 * PAGE)),
        ("fork", &fork, &end),
    ];
    for (name, change, back) in cases {
        if matches!(name, "detach" | "shrink") {
            back();
        }
        let mut kept_out = 0;
        for after in 0.. {
            let is_free = Rc::new(Cell::new(true));
            let (its, seen) = (Arc::clone(&space), Rc::clone(&is_free));
            let look = move || seen.set(its.changing.try_with(|()| ()).is_some());
            let ((), cut) = preempt_after(after, look, change);
            kept_out += usize::from(!is_free.get());
            assert!(space.changing.try_with(|()| ()).is_some(), "{name}");
            back();
            if !cut {
                break;
            }
        }
        assert!(kept_out > 0, "{name}");
        if matches!(name, "detach" | "shrink") {
            change();
        }
    }
    drop(space);
    end_for_test(one);
    assert_eq!(usage(), others);
    reset_for_test();
}
