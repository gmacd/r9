//! What a debugger writes to a stopped process, and who sees it.

use std::sync::MutexGuard;
use std::vec::Vec;

use super::broken::keep_one;
use super::load::{PARTS, program};
use super::*;
use crate::arch::{FP_WORDS, FpState, UserRegisters, test_aspace_number};
use crate::dev::{ERR_BADADDR, ERR_NOMEM, ERR_PERM};
use crate::mem::PAGE_SIZE_4K as PAGE;
use crate::segment::{Perms, Segment, UZERO};
use crate::shared::Shared;
use crate::testspace::{bytes, pages, shared_pages, usage, with_free_pages};

/// The start of the data of [`PARTS`].
const DATA: usize = PARTS[1].1;

/// A process that debugs, which runs, and one with a program of its own that is stopped.
fn setup() -> (MutexGuard<'static, ()>, Pid) {
    let guard = lock_for_test();
    reset_for_test();
    run_for_test("debugger");
    let file = program(UZERO, 0, &PARTS);
    let loaded = load_image(&&file[..], None, &[b"x"]).expect("it loads");
    let target = uproc_loaded("target", loaded, None);
    halt(target);
    (guard, target)
}

/// Have the process `pid` be stopped.
fn halt(pid: Pid) {
    change(pid, |proc| {
        (proc.state, proc.cpu, proc.has_registers) = (State::Stopped, None, true);
    });
}

fn change<R>(pid: Pid, f: impl FnOnce(&mut Proc) -> R) -> R {
    info::with_live(pid, |proc| Ok(f(proc))).expect("it lives")
}

fn space(pid: Pid) -> Arc<Space> {
    change(pid, |proc| proc.space.clone()).expect("a space")
}

/// Add `segment` to those of the process `pid`.
fn add_segment(pid: Pid, segment: Segment) {
    let space = space(pid);
    let added = space.layout.with_leaf(|contents| contents.segments.push(segment));
    added.expect("there is room");
}

fn space_of(pid: Pid) -> usize {
    test_aspace_number(space(pid).aspace())
}

/// A child that the process `pid` forks, stopped too.
fn fork_of(pid: Pid) -> Pid {
    let me = mach().current.swap(pid, Ordering::Relaxed);
    let child = rfork(RFPROC, 0).expect("it forks");
    mach().current.store(me, Ordering::Relaxed);
    halt(child);
    child
}

fn read(pid: Pid, addr: usize, len: usize) -> Vec<u8> {
    let mut buf = std::vec![0; len];
    assert_eq!(read_now(pid, addr, &mut buf), Ok(len));
    buf
}

/// Registers and memory are written only while the process is stopped and no CPU has it.
#[test]
fn only_a_stopped_process_is_written() {
    let (_guard, target) = setup();
    let write = || {
        [
            set_registers(target, &[7; 34]),
            set_fp_registers(target, &FpState::new()),
            write_now(target, DATA, b"x").map(|_| ()),
        ]
    };
    for state in [State::Ready, State::Running, State::Sleeping, State::Broken] {
        change(target, |proc| proc.state = state);
        assert_eq!(write(), [Err(ERR_NOT_STOPPED); 3]);
    }
    change(target, |proc| (proc.state, proc.cpu) = (State::Stopped, Some(1)));
    assert_eq!(write(), [Err(ERR_RUNNING); 3]);
    change(target, |proc| proc.cpu = None);
    assert_eq!(write(), [Ok(()); 3]);
    end_for_test(target);
    assert_eq!(write(), [Err(ERR_GONE); 3]);
}

/// The registers are those that were written, each kind for itself.
#[test]
fn registers_are_written_whole() {
    let (_guard, target) = setup();
    let new: UserRegisters = core::array::from_fn(|i| 1000 + i as u64);
    assert_ne!(registers(target), Ok(new));
    assert_eq!((set_registers(target, &new), registers(target)), (Ok(()), Ok(new)));

    let words: [u64; FP_WORDS] = core::array::from_fn(|i| 2000 + i as u64);
    assert_eq!(set_fp_registers(target, &FpState::from_words(&words)), Ok(()));
    let state = fp_registers(target).expect("it is stopped");
    assert_eq!(core::array::from_fn(|i| state.word(i)), words);
    assert_eq!(registers(target), Ok(new));
}

/// A write goes over the end of a page and stops at the end of the segment.  An address in no
/// segment fails, and so do a page that isn't there and one that is only read.
#[test]
fn memory_is_written_up_to_the_end_of_a_segment() {
    let (_guard, target) = setup();
    let top = space(target).with_layout(|layout| layout.find(DATA).expect("a segment").top);
    let new: Vec<u8> = (0..top - DATA + 100).map(|i| (i % 249) as u8 ^ 0x55).collect();
    let at = DATA + 10;
    assert_eq!(write_now(target, at, &new), Ok(top - at));
    assert_eq!(read(target, at, top - at), new[..top - at]);
    assert_eq!(write_now(target, 0, &new), Err(ERR_BADADDR));
    assert_eq!(write_now(target, usize::MAX, &new), Err(ERR_BADADDR));

    let (base, len) = (0x4000_0000, 100);
    let segment = Segment::new(Kind::Bss, base, base + len, Perms::of(Kind::Bss));
    add_segment(target, segment);
    assert!(crate::arch::aspace_map(space(target).aspace(), base, PAGE, segment.perms));
    assert_eq!(write_now(target, base, &new), Ok(len));

    let base = 0x5000_0000;
    let add = |at, write| {
        let perms = Perms { write, exec: false };
        let segment = Segment::new(Kind::Data, at, at + PAGE, perms);
        add_segment(target, segment);
    };
    add(base, true);
    add(base + PAGE, false);
    assert_eq!(write_now(target, base, &new), Err(ERR_BADADDR));
    assert_eq!(write_now(target, base + PAGE, &new), Err(ERR_PERM));
}

/// The first write to a page of text gives the process a copy of that page alone, which still
/// executes and is not written by the program.  Neither a process that runs the same text nor a
/// child of a fork sees the change, and all pages come back at the end.
#[test]
fn text_is_written_for_one_process() {
    let (_guard, target) = setup();
    let other = fork_of(target);
    let before = bytes(space_of(target), UZERO, 2 * PAGE);
    let (spaces, owned) = (usage(), shared_pages());
    let at = UZERO + PAGE - 2;
    for (new, copies) in [(&b"ab"[..], 1), (b"cd", 1), (b"efgh", 2)] {
        assert_eq!(write_now(target, at, new), Ok(new.len()));
        assert_eq!(read(target, at, new.len()), new);
        let own = |space: usize| {
            let text = pages(space).into_iter().filter(|(_, page)| page.perms.exec);
            text.filter(|(_, page)| page.shared.is_none()).map(|(va, _)| va).collect::<Vec<_>>()
        };
        assert_eq!(own(space_of(target)), [UZERO, UZERO + PAGE][..copies]);
        assert_eq!(own(space_of(other)), []);
        assert!(
            pages(space_of(target)).values().all(|page| !(page.perms.exec && page.perms.write))
        );
    }
    let child = fork_of(target);
    for untouched in [other, child] {
        assert_eq!(bytes(space_of(untouched), UZERO, 2 * PAGE), before);
    }
    assert_eq!(read(target, at, 4), b"efgh");
    assert_eq!((usage().0, shared_pages()), (spaces.0 + 1, owned));
}

/// A page that a fork left in two spaces is written in one.  Shared memory is written for all.
#[test]
fn a_page_of_a_fork_is_copied_and_shared_memory_is_not() {
    let (_guard, target) = setup();
    let child = fork_of(target);
    let before = read(target, DATA, 8);
    assert_eq!(write_now(child, DATA, b"12345678"), Ok(8));
    assert_eq!((read(target, DATA, 8), read(child, DATA, 8)), (before, b"12345678".to_vec()));
    assert_eq!(write_now(target, DATA, b"87654321"), Ok(8));
    assert_eq!(
        (read(target, DATA, 8), read(child, DATA, 8)),
        (b"87654321".to_vec(), b"12345678".to_vec())
    );

    let memory = Shared::new(PAGE).expect("there is memory");
    let attached = |pid, writes| {
        let me = mach().current.swap(pid, Ordering::Relaxed);
        let at = attach(std::sync::Arc::clone(&memory), writes).expect("it is attached");
        mach().current.store(me, Ordering::Relaxed);
        at
    };
    let (at, only_read) = (attached(target, true), attached(child, false));
    assert_eq!(write_now(target, at, b"both"), Ok(4));
    assert_eq!(read(child, only_read, 4), b"both");
    assert_eq!(write_now(child, only_read, b"none"), Err(ERR_PERM));
}

/// When no page is left for a copy, those that are kept after a fault are ended, and then the write
/// is made or fails with nothing changed.
#[test]
fn a_write_without_memory_ends_the_broken() {
    let (_guard, target) = setup();
    let before = read(target, UZERO, 4);
    with_free_pages(0, || {
        assert_eq!(write_now(target, UZERO, b"brk!"), Err(ERR_NOMEM));
    });
    assert_eq!(read(target, UZERO, 4), before);
    let kept = keep_one();
    with_free_pages(0, || assert_eq!(write_now(target, UZERO, b"brk!"), Ok(4)));
    assert_eq!(registers(kept).err(), Some(ERR_GONE));
    assert_eq!(read(target, UZERO, 4), b"brk!");
}
