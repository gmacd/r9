//! The `exec` call on programs that a file server gives, a message at a time,
//! against the scripted server of the mount device's tests.

use super::mount::{failed_with, in_a_process, live, mount_call};
use super::*;
use crate::arch::{TestEntered, at_test_entry, test_aspace_number, test_loaded_aspace};
use crate::chan::Chan;
use crate::dev::ERR_NOMEM;
use crate::devmnt::tests::{encoded, server};
use crate::elf::{PF_R, PF_W, PF_X};
use crate::proc::tests::load::{Part, part_bytes, program};
use crate::proc::{ERR_CUT_SHORT, up};
use crate::segment::UZERO;
use crate::testalloc::{in_use, without_allocation};
use crate::testspace::{self, with_free_pages};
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
    let rest = [at + PAIRS as u64, args.len() as u64];
    let call = AssertUnwindSafe(|| path_call(page, EXEC, path, rest));
    let entered: Box<TestEntered> = match catch_unwind(call) {
        Ok(value) => return Err(value),
        Err(payload) => payload.downcast().unwrap_or_else(|payload| resume_unwind(payload)),
    };
    assert!(entered.masked, "interrupts are on at the entry");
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
        assert_eq!((entered.entry, entered.argc, entered.argv), (UZERO + 0x40, 2, entered.sp));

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

        assert_eq!(live(conn), 1);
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
        serve(conn, file, usize::MAX);
        with_free_pages(9, || refused("load: out of memory for pages"));
        for failing in (0..).step_by(if cfg!(miri) { 8 } else { 1 }) {
            let called = without_allocation(failing, || exec_call(page, b"/bin/f1", &[b"f1"]));
            let Err(called) = called else {
                assert!(failing > 5, "hardly an allocation");
                break;
            };
            failed_with(called, ERR_NOMEM);
            assert_eq!((testspace::usage(), live(conn)), (usage, 1));
            assert_eq!(test_loaded_aspace(), Some(own));
        }
    });
}

/// Nothing the call held is held any more when the program is entered, from
/// where the kernel's stack is never unwound: the file is clunked by then, and
/// the heap is as it was before the call.
#[test]
fn an_exec_holds_nothing_at_the_entry() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        serve(conn, program(UZERO, 0, &PARTS), usize::MAX);
        let at_entry = Rc::new(Cell::new((0, 0)));
        let (seen, far) = (Rc::clone(&at_entry), alloc::sync::Arc::clone(conn));
        at_test_entry(move || seen.set((in_use(), live(&far))));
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
