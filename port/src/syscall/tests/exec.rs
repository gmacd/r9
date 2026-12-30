//! The `exec` call on programs that a file server gives, a message at a time,
//! against the scripted server of the mount device's tests.

use super::mount::{failed_with, in_a_process, live, mount_call};
use super::*;
use crate::arch::{TestEntered, at_test_entry, test_aspace_number, test_loaded_aspace};
use crate::chan::Chan;
use crate::dev::{ERR_BADADDR, ERR_NOMEM};
use crate::devmnt::tests::{encoded, server};
use crate::elf::{PF_R, PF_W, PF_X};
use crate::proc::tests::load::{Part, part_bytes, program};
use crate::proc::{ARGS_MAX, ERR_CUT_SHORT, ERR_MANYARGS, PAIR_LEN, up};
use crate::segment::{Kind, USTKTOP, UZERO};
use crate::testalloc::{in_use, without_allocation_if_any};
use crate::testspace::{self, with_free_pages, with_free_spaces};
use alloc::sync::Arc;
use alloc::vec::Vec;
use ninep::msg::{R, T};
use std::boxed::Box;
use std::cell::Cell;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::rc::Rc;

/// The most bytes of a file one message carries.
const MESSAGE: usize = 8168;

/// Where the data of the program the server gives is.
const DATA: usize = UZERO + 0x10000;

/// The text and the data of that program.
pub(super) const PARTS: [Part; 2] =
    [(PF_R | PF_X, UZERO, 3 * MESSAGE, 3 * MESSAGE), (PF_R | PF_W, DATA, 9000, 0x4000)];

/// Where in the page the argument pairs and the arguments are.
const PAIRS: usize = 256;
const ARGS: usize = 512;

/// Exec `path` with the arguments `args`, and give what the program is entered
/// with, or the value of a call that returned.
pub(super) fn exec_call(
    page: &mut UserPage,
    path: &[u8],
    args: &[&[u8]],
) -> Result<TestEntered, u64> {
    let at = page.as_ptr() as u64;
    let mut end = ARGS;
    for (i, arg) in args.iter().enumerate() {
        page[end..end + arg.len()].copy_from_slice(arg);
        let pair = PAIRS + i * 16;
        page[pair..pair + 8].copy_from_slice(&(at + end as u64).to_le_bytes());
        page[pair + 8..pair + 16].copy_from_slice(&(arg.len() as u64).to_le_bytes());
        end += arg.len();
    }
    exec_pairs(page, path, at + PAIRS as u64, args.len() as u64)
}

/// Do as [`exec_call`] does with the `count` argument pairs at `pairs`.
pub(super) fn exec_pairs(
    page: &mut UserPage,
    path: &[u8],
    pairs: u64,
    count: u64,
) -> Result<TestEntered, u64> {
    let call = AssertUnwindSafe(|| path_call(page, EXEC, path, [pairs, count]));
    let entered: Box<TestEntered> = match catch_unwind(call) {
        Ok(value) => return Err(value),
        Err(payload) => payload.downcast().unwrap_or_else(|payload| resume_unwind(payload)),
    };
    Ok(*entered)
}

/// Make the server give `file` for every file, and an error for a read at
/// `fails_at` or after it.
pub(super) fn serve(conn: &Chan, file: Vec<u8>, fails_at: usize) {
    let script = move |tag, request: &T| {
        let T::Read { offset, count, .. } = *request else { return None };
        if offset >= fails_at as u64 {
            return Some(encoded(tag, &R::Error { name: "the disk is broken" }));
        }
        let from = file.len().min(offset as usize);
        let to = file.len().min(fails_at).min(from + count as usize);
        Some(encoded(tag, &R::Read { data: &file[from..to] }))
    };
    server(conn, |server| server.script = Some(Box::new(script)));
}

/// A program on a file server is loaded whole though one read gives no more than
/// a message, and runs with its arguments in the only address space left.
#[test]
fn a_program_comes_from_a_file_server() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO + 0x40, 0, &PARTS), usize::MAX);
        let spaces = testspace::usage().0;
        let entered = exec_call(page, b"/bin/f1", &[b"f1", b"two"]).expect("it is entered");
        assert_eq!((entered.entry, entered.argc), (UZERO + 0x40, 2));
        assert_eq!((entered.argv, entered.sp), (USTKTOP - 32, USTKTOP - 48));

        let aspace = test_aspace_number(test_loaded_aspace().expect("a space is loaded"));
        assert_eq!(testspace::usage(), (spaces, testspace::pages(aspace).len()));
        for (i, (_, vaddr, len, _)) in PARTS.into_iter().enumerate() {
            assert!(testspace::bytes(aspace, vaddr, len) == part_bytes(i, len), "segment {i}");
        }
        assert_eq!(testspace::bytes(aspace, DATA + 9000, 0x4000 - 9000), [0; 0x4000 - 9000]);
        let pairs = testspace::bytes(aspace, entered.argv, 32);
        let word = |i: usize| u64::from_le_bytes(pairs[i * 8..][..8].try_into().expect("eight"));
        assert_eq!((word(1), word(3)), (2, 3));
        assert_eq!(testspace::bytes(aspace, word(2) as usize, 3), b"two");

        assert_eq!(live(conn), 2, "the mount and the file that runs");
        let requests = server(conn, |server| server.requests());
        let reads = requests.iter().filter(|request| request.contains("Read {")).count();
        assert_eq!(reads, 1 + 3 + 2, "{requests:?}");
    });
}

/// An exec that fails, at any read, page or allocation, returns to the caller
/// with its own address space, a reason and nothing left open, and the next one
/// works.
#[test]
fn a_failed_exec_returns_to_the_caller() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let own = crate::proc::current_aspace().expect("a space");
        crate::arch::aspace_switch(own);
        let usage = testspace::usage();
        let mut refused = |err: &str| {
            let called = exec_call(page, b"/bin/f1", &[b"f1"]).expect_err("it is refused");
            failed_with(called, err);
            assert_eq!((testspace::usage(), live(conn)), (usage, 1));
            assert_eq!(test_loaded_aspace(), Some(own));
        };
        let file = program(UZERO, 0, &PARTS);
        let places = [0, 64, 200, 200 + MESSAGE, file.len() - 9000, file.len() - 1];
        for at in places.into_iter().step_by(if cfg!(miri) { 3 } else { 1 }) {
            serve(conn, file.clone(), at);
            refused("the disk is broken");
            serve(conn, file[..at].to_vec(), usize::MAX);
            refused(ERR_CUT_SHORT);
        }
        serve(conn, file.clone(), usize::MAX);
        with_free_pages(9, || refused("load: out of memory for pages"));
        crate::proc::tests::broken::keep_one();
        serve(conn, file.clone(), usize::MAX);
        with_free_pages(9, || assert!(exec_call(page, b"/bin/f1", &[b"f1"]).is_ok()));
    });
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
        crate::proc::tests::broken::keep_one();
        with_free_spaces(0, || assert!(exec_call(page, b"/bin/f1", &[b"f1"]).is_ok()));
    });
    let failures = without_each_allocation(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
    });
    assert!(failures > if cfg!(miri) { 1 } else { 5 }, "hardly an allocation");
}

/// More pairs than fit are refused before the file is opened.  Pairs or arguments that are not
/// in the caller's memory, wholly or in part, are refused after, and nothing is left.  No pairs
/// at all may be anywhere.
#[test]
fn bad_arguments_leave_nothing() {
    in_a_process(|page, conn| {
        for count in [(ARGS_MAX / PAIR_LEN) as u64 + 1, u64::MAX / 16 + 2, u64::MAX] {
            failed_with(exec_pairs(page, b"/none", 0, count).expect_err("many"), ERR_MANYARGS);
        }
        let most = exec_pairs(page, b"/none", 0, (ARGS_MAX / PAIR_LEN) as u64);
        failed_with(most.expect_err("no file"), "file does not exist");
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
        let (at, end) = (page.as_ptr() as u64, page.as_ptr() as u64 + page.len() as u64);
        let usage = (testspace::usage(), live(conn));
        let few = if cfg!(miri) { 1 } else { 4 };
        let bad = [(end - 16, 2), (end, 1), (0, 1), (u64::MAX - 15, 2)];
        for &(pairs, count) in &bad[..few] {
            let called = exec_pairs(page, b"/bin/f1", pairs, count);
            failed_with(called.expect_err("bad pairs"), ERR_BADADDR);
            assert_eq!((testspace::usage(), live(conn)), usage);
        }
        let bad = [(end - 1, 2u64), (0, 1), (u64::MAX, 2), (end - 9000, 9001)];
        for &(addr, len) in &bad[..few] {
            page[PAIRS..PAIRS + 8].copy_from_slice(&addr.to_le_bytes());
            page[PAIRS + 8..PAIRS + 16].copy_from_slice(&len.to_le_bytes());
            let called = exec_pairs(page, b"/bin/f1", at + PAIRS as u64, 1);
            failed_with(called.expect_err("a bad argument"), ERR_BADADDR);
            assert_eq!((testspace::usage(), live(conn)), usage);
        }
        let entered = exec_pairs(page, b"/bin/f1", u64::MAX, 0).expect("it is entered");
        assert_eq!((entered.argc, entered.sp), (0, USTKTOP));
    });
}

/// Memory that the caller shares may change at any point of the copies.  What the program gets
/// is of the old length or of the new one, and never outside of what the pair says.
#[test]
fn arguments_that_change_meanwhile_are_whole() {
    let (mut olds, mut news) = (0, 0);
    for after in (0..).step_by(if cfg!(miri) { 150 } else { 1 }) {
        let mut is_over = false;
        in_a_process(|page, conn| {
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
            serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
            let (at, pair) = (page.as_ptr() as usize, PAIRS + PAIR_LEN);
            page[ARGS..ARGS + 9].copy_from_slice(b"f1abcdefg");
            for (pair, (from, len)) in [(PAIRS, (ARGS, 2u64)), (pair, (ARGS + 2, 3))] {
                page[pair..pair + 8].copy_from_slice(&((at + from) as u64).to_le_bytes());
                page[pair + 8..pair + 16].copy_from_slice(&len.to_le_bytes());
            }
            let len_at = core::ptr::with_exposed_provenance_mut::<u64>(at + pair + 8);
            // SAFETY: the page outlives the call, and only the kernel's copies read it meanwhile.
            let change = move || unsafe { len_at.write_unaligned(7u64.to_le()) };
            let pairs = (at + PAIRS) as u64;
            let exec = || exec_pairs(page, b"/bin/f1", pairs, 2);
            let (entered, cut_in) = crate::arch::preempt_after(after, change, exec);
            let entered = entered.expect("it is entered");
            let aspace = test_aspace_number(test_loaded_aspace().expect("a space is loaded"));
            let word = |at| {
                let bytes = testspace::bytes(aspace, at, 8);
                usize::from_le_bytes(bytes.try_into().expect("eight bytes"))
            };
            let text = entered.argv + PAIR_LEN;
            let text = testspace::bytes(aspace, word(text), word(text + 8));
            match &text[..] {
                b"abc" => olds += 1,
                b"abcdefg" => news += 1,
                _ => panic!("the program got {text:?}"),
            }
            is_over = !cut_in;
        });
        if is_over {
            break;
        }
    }
    assert!(cfg!(miri) || olds > 1 && news > 1, "{olds} with the old length, {news} with the new");
}

/// Exec `/bin/f1` in a process that `start` has made ready, once for each allocation that can
/// fail, and return how many of them made the call fail, which left nothing behind.
pub(super) fn without_each_allocation(start: impl Fn(&mut UserPage, &Arc<Chan>)) -> usize {
    let (mut failures, mut is_done) = (0, false);
    for failing in (0..).step_by(if cfg!(miri) { 8 } else { 1 }) {
        in_a_process(|page, conn| {
            start(page, conn);
            let own = crate::proc::current_aspace().expect("a space");
            crate::arch::aspace_switch(own);
            let usage = testspace::usage();
            let exec = || exec_call(page, b"/bin/f1", &[b"f1"]);
            let (called, has_failed) = without_allocation_if_any(failing, exec);
            is_done = !has_failed;
            if let Err(called) = called {
                failed_with(called, ERR_NOMEM);
                assert_eq!((testspace::usage(), testspace::shared_pages()), (usage, 0));
                assert_eq!((live(conn), test_loaded_aspace()), (1, Some(own)));
                failures += 1;
            }
        });
        if is_done {
            break;
        }
    }
    failures
}

/// Nothing the call held is held any more when the program is ready to be entered: once the process lets go of its program,
/// the text and the file, no file is open and the heap is as it was before the call.
#[test]
fn an_exec_holds_nothing_at_the_entry() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
        let at_entry = Rc::new(Cell::new((0, 0)));
        let (seen, far) = (Rc::clone(&at_entry), Arc::clone(conn));
        at_test_entry(move || {
            crate::arch::splx(crate::arch::IntrStatus::Enabled);
            crate::proc::end_program_for_test();
            crate::arch::splhi();
            seen.set((in_use(), live(&far)));
        });
        let before = (in_use(), live(conn));
        exec_call(page, b"/bin/f1", &[b"f1", b"two"]).expect("it is entered");
        assert_eq!(at_entry.get(), before, "heap bytes, files open at the server");
    });
}

/// A process killed while it waits for a read of an exec stops loading when the
/// answer comes, whichever read that is, and nothing of the load is left.
#[test]
fn a_killed_exec_stops_loading() {
    for killed_in in (0..6).step_by(if cfg!(miri) { 3 } else { 1 }) {
        in_a_process(|page, conn| {
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
            let own = crate::proc::current_aspace().expect("a space");
            crate::arch::aspace_switch(own);
            let (me, file) = (up().expect("a process"), program(UZERO, 0, &PARTS));
            let mut reads = 0;
            let script = move |tag, request: &T| {
                let T::Read { offset, count, .. } = *request else { return None };
                if reads == killed_in {
                    crate::proc::kill(me).expect("it lives");
                }
                assert!(reads <= killed_in, "it reads on");
                reads += 1;
                let from = offset as usize;
                let to = file.len().min(from + count as usize);
                Some(encoded(tag, &R::Read { data: &file[from..to] }))
            };
            server(conn, |server| server.script = Some(Box::new(script)));
            let usage = testspace::usage();
            let called = exec_call(page, b"/bin/f1", &[]).expect_err("it is killed");
            failed_with(called, crate::dev::ERR_INTERRUPTED);
            assert_eq!((testspace::usage(), live(conn)), (usage, 1));
            assert_eq!(test_loaded_aspace(), Some(own));
        });
    }
}

/// What the server of [`serve_versions`] has: the version that it gives for every file, or
/// `None` to refuse the question, what it adds to each byte of the program's segments, and
/// the reads there were.
pub(super) struct Versions {
    version: Cell<Option<u32>>,
    seed: Cell<u8>,
    reads: Cell<usize>,
}

/// Where in the file of [`PARTS`] the bytes of the first segment start.
const TEXT_AT: usize = 64 + 2 * 56;

/// Make the server give the program of [`PARTS`] for every file, at a version, and run
/// `before` with the number of reads before it answers one.
pub(super) fn serve_versions(
    conn: &Chan,
    before: impl Fn(&Versions, usize) + 'static,
) -> Rc<Versions> {
    let versions =
        Versions { version: Cell::new(Some(1)), seed: Cell::new(0), reads: Cell::new(0) };
    let (versions, file) = (Rc::new(versions), program(UZERO, 0, &PARTS));
    let served = Rc::clone(&versions);
    let script = move |tag, request: &T| match *request {
        T::Read { offset, count, .. } => {
            before(&served, served.reads.replace(served.reads.get() + 1));
            let seeded = |(at, byte): (usize, &u8)| {
                if at < TEXT_AT { *byte } else { byte.wrapping_add(served.seed.get()) }
            };
            let from = file.len().min(offset as usize);
            let to = file.len().min(from + count as usize);
            let bytes: Vec<u8> = file.iter().enumerate().map(seeded).collect();
            Some(encoded(tag, &R::Read { data: &bytes[from..to] }))
        }
        T::Stat { .. } => {
            let Some(version) = served.version.get() else {
                return Some(encoded(tag, &R::Error { name: "ask me no questions" }));
            };
            let qid = crate::chan::Qid { path: 1, version, ty: 0 };
            let record = crate::dev::record_of(crate::dev::MOUNT, qid, "f1");
            Some(encoded(tag, &R::Stat { stat: record.stat() }))
        }
        _ => None,
    };
    server(conn, |server| server.script = Some(Box::new(script)));
    versions
}

/// Exec `path` in a child of the running process, and give the child, the seed that both
/// segments have there, and the pages of the text.
fn exec_in_child(page: &mut UserPage, path: &[u8]) -> (usize, Option<u8>, Vec<Option<u64>>) {
    let me = up().expect("a process");
    let child = dispatch(RFORK, [RFPROC, 0, 0, 0, 0, 0], 0) as usize;
    crate::proc::tests::set_running(child);
    exec_call(page, path, &[b"f1"]).expect("it is entered");
    let aspace = test_aspace_number(test_loaded_aspace().expect("a space is loaded"));
    crate::proc::tests::set_running(me);
    let seeds = [0, 1].map(|part| {
        let (_, vaddr, len, _) = PARTS[part];
        let (bytes, want) = (testspace::bytes(aspace, vaddr, len), part_bytes(part, len));
        let seed = bytes[0].wrapping_sub(want[0]);
        let is_whole = bytes.iter().zip(want).all(|(byte, want)| *byte == want.wrapping_add(seed));
        is_whole.then_some(seed)
    });
    let pages = testspace::pages(aspace);
    let text = pages.range(UZERO..DATA).map(|(_, page)| page.shared).collect();
    (child, seeds[0].filter(|_| seeds[0] == seeds[1]), text)
}

/// The number of reads for a program that is read whole, and for one whose text is there.
const ALL_READS: usize = 1 + 3 + 2;
const DATA_READS: usize = 1 + 2;

/// A second process that runs a file of a server has the pages of the first, and the server
/// is asked for the data alone.  A new version is read whole, though the name that leads to
/// it is as old as a bind before the change, and the first process keeps the old one.
#[test]
fn processes_share_the_text_of_a_mounted_program() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let versions = serve_versions(conn, |_, _| {});
        assert_eq!(bind_call(page, b"/bin/f1", b"/dev/null", MREPL), 0);
        let (first, seed, old) = exec_in_child(page, b"/bin/f1");
        assert_eq!((seed, versions.reads.take()), (Some(0), ALL_READS));
        let (second, seed, text) = exec_in_child(page, b"/dev/null");
        assert_eq!((seed, versions.reads.take()), (Some(0), DATA_READS));
        assert_eq!(text, old);

        versions.version.set(Some(2));
        versions.seed.set(1);
        let (third, seed, new) = exec_in_child(page, b"/dev/null");
        assert_eq!((seed, versions.reads.take()), (Some(1), ALL_READS));
        assert!(new.iter().all(|page| page.is_some() && !old.contains(page)));
        assert_eq!(testspace::shared_pages(), old.len() + new.len());
        let holders = |pid| {
            let segments = crate::proc::segments(pid).expect("it lives");
            let text = segments.iter().find(|(segment, _)| segment.kind == Kind::Text);
            text.expect("it has a text").1
        };
        assert_eq!([first, second, third].map(holders), [2, 2, 1]);

        for child in [first, second, third] {
            crate::proc::end_for_test(child);
        }
        assert_eq!(testspace::shared_pages(), 0);
    });
}

/// A server that has no version for its files, or refuses to say, has its programs read
/// whole each time.  They run, the question leaves no error behind, and each has its text
/// alone.
#[test]
fn a_server_without_versions_shares_no_text() {
    for version in [Some(0), None] {
        in_a_process(|page, conn| {
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
            let versions = serve_versions(conn, |_, _| {});
            versions.version.set(version);
            let children = [(); 2].map(|_| {
                let (child, seed, text) = exec_in_child(page, b"/bin/f1");
                assert_eq!((seed, versions.reads.take()), (Some(0), ALL_READS));
                let segments = crate::proc::segments(child).expect("it lives");
                assert!(segments.iter().all(|&(_, holders)| holders == 1));
                (child, text)
            });
            assert_ne!(children[0].1, children[1].1);
            for (child, _) in children {
                let me = up().expect("a process");
                crate::proc::tests::set_running(child);
                assert_eq!(last_error(), b"");
                crate::proc::tests::set_running(me);
                crate::proc::end_for_test(child);
            }
        });
    }
}

/// A process keeps which file it runs, and the version that this had before it was read: as the
/// stat of the file has them until it changes, during the exec or after it.
#[test]
fn a_process_keeps_which_file_it_runs() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let versions = serve_versions(conn, |versions, reads| {
            if reads == ALL_READS + 1 {
                versions.version.set(Some(8));
            }
        });
        let there = || {
            let ns = crate::proc::current_ns();
            let chan = crate::namespace::lookup(&ns, b"/bin/f1", true).expect("it is there");
            let mut record = [0; 200];
            let len = crate::dev::stat(&chan, &mut record).expect("a record");
            let stat = ninep::Stat::decode(&record[..len]).expect("a record");
            let (letter, qid) = (char::from(stat.ty as u8), stat.qid);
            Some(std::format!("{letter} {} {:#x} {}", stat.dev, qid.path, qid.version))
        };
        versions.version.set(Some(7));
        let (first, ..) = exec_in_child(page, b"/bin/f1");
        let edition = crate::proc::edition_for_test(first);
        assert!(edition.as_ref().is_some_and(|text| text.starts_with("M ")), "{edition:?}");
        assert_eq!(edition, there());
        crate::proc::end_for_test(first);

        let (second, ..) = exec_in_child(page, b"/bin/f1");
        assert_eq!(crate::proc::edition_for_test(second), edition);
        assert_ne!(there(), edition);
        crate::proc::end_for_test(second);

        versions.version.set(None);
        let (third, ..) = exec_in_child(page, b"/bin/f1");
        assert_eq!(crate::proc::edition_for_test(third), None);
        crate::proc::end_for_test(third);
    });
}

/// A file that changes while the data for a text that was there is read is read again from
/// the start, and the program that runs is the new one, all of it.
#[test]
fn an_exec_starts_again_when_the_file_changes() {
    for changes_in in 0..DATA_READS {
        in_a_process(|page, conn| {
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
            let versions = serve_versions(conn, move |versions, reads| {
                if reads == ALL_READS + changes_in {
                    versions.version.set(Some(2));
                    versions.seed.set(1);
                }
            });
            let (first, _, old) = exec_in_child(page, b"/bin/f1");
            let (second, seed, new) = exec_in_child(page, b"/bin/f1");
            assert_eq!(versions.reads.take(), ALL_READS + DATA_READS + ALL_READS);
            assert_eq!((seed, live(conn)), (Some(1), 1 + 2), "two run");
            assert!(new.iter().all(|page| page.is_some() && !old.contains(page)));
            crate::proc::end_for_test(second);
            crate::proc::end_for_test(first);
        });
    }
}

/// A process that runs a program and execs it again has the text it had, and lets go of it
/// for that of another.
#[test]
fn an_exec_gives_up_the_text_it_had() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let versions = serve_versions(conn, |_, _| {});
        let segments = crate::proc::segments_for_test();
        let mut exec = |reads| {
            crate::proc::set_segments_for_test(segments);
            exec_call(page, b"/bin/f1", &[b"f1"]).expect("it is entered");
            assert_eq!(versions.reads.take(), reads);
            let aspace = test_aspace_number(test_loaded_aspace().expect("a space is loaded"));
            let text = testspace::bytes(aspace, UZERO, 1)[0];
            assert_eq!(testspace::shared_pages(), (3 * MESSAGE).div_ceil(4096));
            text.wrapping_sub(part_bytes(0, 1)[0])
        };
        assert_eq!([exec(ALL_READS), exec(DATA_READS)], [0, 0]);
        versions.version.set(Some(2));
        versions.seed.set(1);
        assert_eq!([exec(ALL_READS), exec(DATA_READS)], [1, 1]);
    });
}

/// A child has a hold of its own on the text, which it runs on when its parent has gone on to
/// another program and nobody else has the old one.
#[test]
fn a_child_keeps_the_text_that_its_parent_gives_up() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let versions = serve_versions(conn, |_, _| {});
        let segments = crate::proc::segments_for_test();
        let exec = |page: &mut UserPage| {
            crate::proc::set_segments_for_test(segments);
            exec_call(page, b"/bin/f1", &[b"f1"]).expect("it is entered");
            test_aspace_number(test_loaded_aspace().expect("a space is loaded"))
        };
        let parent = exec(page);
        let pages = testspace::shared_pages();
        let child = dispatch(RFORK, [RFPROC, 0, 0, 0, 0, 0], 0) as usize;
        let me = up().expect("a process");
        crate::proc::tests::set_running(child);
        let aspace = crate::proc::current_aspace().expect("a child has a space");
        crate::proc::tests::set_running(me);
        assert_eq!(testspace::shared_pages(), pages);

        versions.version.set(Some(2));
        versions.seed.set(1);
        assert_ne!(exec(page), parent);
        assert_eq!(testspace::shared_pages(), 2 * pages);
        let len = PARTS[0].2;
        assert_eq!(testspace::bytes(test_aspace_number(aspace), UZERO, len), part_bytes(0, len));
        crate::proc::end_for_test(child);
        assert_eq!(testspace::shared_pages(), pages);
    });
}

/// An exec whose file changes again while it reads the new version ends there, and the last
/// of its loads takes no text and offers none, though another process runs what the file held
/// when that load began.
#[test]
fn a_second_change_does_not_start_an_exec_again() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let versions = serve_versions(conn, |versions, reads| {
            if reads == 2 * ALL_READS + 1 {
                versions.version.set(Some(2));
            } else if reads == 2 * ALL_READS + DATA_READS + 1 {
                versions.version.set(Some(3));
            }
        });
        versions.version.set(Some(2));
        let (new, ..) = exec_in_child(page, b"/bin/f1");
        versions.version.set(Some(1));
        let (old, ..) = exec_in_child(page, b"/bin/f1");
        let pages = testspace::shared_pages();
        let (third, seed, _) = exec_in_child(page, b"/bin/f1");
        assert_eq!((seed, live(conn)), (Some(0), 1 + 3), "three run");
        assert_eq!(versions.reads.take(), 3 * ALL_READS + DATA_READS);
        assert_eq!(testspace::shared_pages(), pages / 2 * 3);
        for child in [third, old, new] {
            crate::proc::end_for_test(child);
        }
    });
}

/// Files that two mounts have share no text, though their servers give them the same qid.
#[test]
fn programs_of_two_mounts_share_no_text() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let versions = serve_versions(conn, |_, _| {});
        assert_eq!(mount_call(page, 0, b"/dev", MREPL, b""), 0);
        let (first, _, one) = exec_in_child(page, b"/bin/f1");
        versions.seed.set(1);
        let (second, seed, other) = exec_in_child(page, b"/dev/f1");
        assert_eq!((seed, versions.reads.take()), (Some(1), 2 * ALL_READS));
        assert!(other.iter().all(|page| page.is_some() && !one.contains(page)));
        crate::proc::end_for_test(second);
        crate::proc::end_for_test(first);
    });
}
