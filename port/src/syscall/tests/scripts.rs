//! The `exec` call on scripts, whose files a server gives: what the interpreter is
//! entered with, what is refused, and that nothing is given up before all is well.

use super::exec::{PARTS, exec_call, without_each_allocation};
use super::mount::{failed_with, in_a_process, live, mount_call};
use super::*;
use crate::arch::{TestEntered, test_aspace_number, test_loaded_aspace};
use crate::chan::Chan;
use crate::devmnt::tests::{encoded, server};
use crate::proc::tests::load::program;
use crate::proc::up;
use crate::segment::UZERO;
use crate::testspace;
use alloc::vec::Vec;
use ninep::msg::{R, T};
use std::boxed::Box;
use std::collections::BTreeMap;

const BAD_HEADER: &str = "exec header invalid";

/// Make the server give the bytes `files` has for each file's number, at most `most` in
/// one reply, after `before` is run with the number of reads there were.
fn serve_files(
    conn: &Chan,
    files: &[(&str, &[u8])],
    most: usize,
    before: impl Fn(usize) + 'static,
) {
    let files: BTreeMap<String, Vec<u8>> =
        files.iter().map(|&(name, bytes)| (name.into(), bytes.to_vec())).collect();
    let mut names = BTreeMap::new();
    let mut reads = 0;
    let script = move |tag, request: &T| match *request {
        T::Walk { newfid, names: walked, .. } => {
            let name = walked.as_slice().last().map(|name| String::from(*name));
            names.insert(newfid, name.unwrap_or_default());
            None
        }
        T::Read { fid, offset, count } => {
            before(reads);
            reads += 1;
            let bytes = &files[&names[&fid]];
            let from = bytes.len().min(offset as usize);
            let to = bytes.len().min(from + most.min(count as usize));
            Some(encoded(tag, &R::Read { data: &bytes[from..to] }))
        }
        T::Stat { fid } => {
            let name = &names[&fid];
            let path = name.trim_start_matches('f').parse().unwrap_or(0);
            let qid = crate::chan::Qid { path, version: 5, ty: 0 };
            let stat = crate::dev::record_of(crate::dev::MOUNT, qid, name);
            Some(encoded(tag, &R::Stat { stat }))
        }
        _ => None,
    };
    server(conn, |server| server.script = Some(Box::new(script)));
}

/// The program `f2` in a tree of a server mounted on `/bin`, with the script `f1`
/// that has the first line `line`.
fn with_script(page: &mut UserPage, conn: &Chan, line: &[u8]) {
    if live(conn) == 0 {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
    }
    serve_files(conn, &[("f1", line), ("f2", &program(UZERO, 0, &PARTS))], usize::MAX, |_| {});
}

/// The arguments `entered` finds in the space that is loaded.
fn arguments(entered: &TestEntered) -> Vec<String> {
    let aspace = test_aspace_number(test_loaded_aspace().expect("a space is loaded"));
    let word = |at| {
        let bytes = testspace::bytes(aspace, at, 8);
        usize::from_le_bytes(bytes.try_into().expect("eight bytes"))
    };
    let pairs = (0..entered.argc).map(|i| entered.argv + i * 16);
    let text = pairs.map(|pair| testspace::bytes(aspace, word(pair), word(pair + 8)));
    text.map(|bytes| String::from_utf8(bytes).expect("text")).collect()
}

/// The interpreter gets its name and its argument as the line has them, the path as
/// it was given, and what the caller gave after its first argument.  Only the interpreter is
/// still open by then, and the process has the script's name.
#[test]
fn a_script_runs_its_interpreter() {
    let longest = [&b"#!/bin/f2 "[..], &[b'x'; 245], b"\n"].concat();
    let long = "x".repeat(245);
    let cases: [(&[u8], &[&[u8]], &[&str]); 7] = [
        (b"#!/bin/f2\n", &[b"f1"], &["/bin/f2", "/bin/f1"]),
        (b"#!/bin/f2\nrest\n", &[], &["/bin/f2", "/bin/f1"]),
        (b"#!/bin/f2\n", &[b"zero", b"", b"b c"], &["/bin/f2", "/bin/f1", "", "b c"]),
        (b"#!/bin/f2 -e\n", &[b"zero", b"a"], &["/bin/f2", "-e", "/bin/f1", "a"]),
        (b"#! \t /bin/f2\t -e  \nx", &[b"zero"], &["/bin/f2", "-e", "/bin/f1"]),
        (b"#!f2\n", &[b"zero"], &["f2", "/bin/f1"]),
        (&longest, &[b"zero"], &["/bin/f2", &long, "/bin/f1"]),
    ];
    for (line, args, want) in cases {
        in_a_process(|page, conn| {
            with_script(page, conn, line);
            assert_eq!(path_call(page, CHDIR, b"/bin", [0, 0]), 0);
            let open = live(conn);
            let entered = exec_call(page, b"/bin/f1", args).expect("it is entered");
            assert_eq!(
                (entered.entry, arguments(&entered)),
                (UZERO, want.iter().map(|&arg| arg.into()).collect())
            );
            assert_eq!(live(conn), open + 1);
            let runs = up().and_then(|me| crate::proc::text_file(me).ok()).expect("it runs a file");
            assert!(runs.name().ends_with(b"f2"));
            let info = crate::proc::info(up().expect("it runs")).expect("it runs");
            assert_eq!(info.name(27), "f1");
            assert_eq!(crate::proc::path_for_test(info.pid), b"/bin/f2");
            let edition = crate::proc::edition_for_test(info.pid);
            assert!(edition.is_some_and(|text| text.ends_with(" 0x2 5")));
        });
    }
}

/// A relative path reaches the interpreter as it was given.
#[test]
fn a_script_is_named_as_it_was_given() {
    in_a_process(|page, conn| {
        with_script(page, conn, b"#!/bin/f2\n");
        assert_eq!(path_call(page, CHDIR, b"/bin", [0, 0]), 0);
        let entered = exec_call(page, b"./f1", &[b"f1"]).expect("it is entered");
        assert_eq!(arguments(&entered), ["/bin/f2", "./f1"]);
    });
}

/// A first line that names no interpreter, one too long or without an end, one that
/// names a script or what is no program: each is refused with the old program as it
/// was, and nothing left open.
#[test]
fn a_script_that_cannot_run_is_refused() {
    let endless = [&b"#!/bin/f2 "[..], &[b'x'; 246], b"\n"].concat();
    let cases: [(&[u8], &str); 12] = [
        (b"#!", BAD_HEADER),
        (b"#!\n", BAD_HEADER),
        (b"#! \t\n/bin/f2\n", BAD_HEADER),
        (b"#!/bin/f2", BAD_HEADER),
        (b"#!/bin/f2 one two\n", BAD_HEADER),
        (&endless, BAD_HEADER),
        (b"#!/bin/f1\n", BAD_HEADER),
        (b"#!/bin/f3\n", "elf: not an ELF file"),
        (b"#!/none\n", crate::dev::ERR_NOENT),
        (b"#!/bin\n", crate::dev::ERR_BADARG),
        (b"#", crate::proc::ERR_CUT_SHORT),
        (b"", crate::proc::ERR_CUT_SHORT),
    ];
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let own = crate::proc::current_aspace().expect("a space");
        crate::arch::aspace_switch(own);
        let usage = testspace::usage();
        let fd = path_call(page, OPEN, b"/dev/null", [OREAD | OCEXEC, 0]);
        let is_open = |page: &mut UserPage| path_of(page, fd) == b"/dev/null";
        for (line, err) in cases {
            for most in [1, 3, usize::MAX] {
                let files = [("f1", line), ("f3", &[b'x'; 200][..])];
                serve_files(conn, &files, most, |_| {});
                let called = exec_call(page, b"/bin/f1", &[b"f1"]).expect_err("it is refused");
                failed_with(called, err);
                assert_eq!((testspace::usage(), live(conn)), (usage, 1));
                assert!(is_open(page), "a descriptor was closed for an exec that failed");
                assert_eq!(test_loaded_aspace(), Some(own));
            }
        }
    });
}

/// The arguments the first line adds count towards the most an exec takes, in number
/// and in bytes.
#[test]
fn the_limits_are_for_all_the_arguments() {
    const EACH: usize = 128;
    in_a_process(|page, conn| {
        let mut exec = |count: usize, len: usize, line: &[u8]| {
            with_script(page, conn, line);
            let at = page.as_ptr() as u64;
            for pair in page[512..1536].chunks_mut(16) {
                pair[..8].copy_from_slice(&(at + 1600).to_le_bytes());
                pair[8..].copy_from_slice(&(len as u64).to_le_bytes());
            }
            let call = std::panic::AssertUnwindSafe(|| {
                path_call(page, EXEC, b"/bin/f1", [at + 512, count as u64])
            });
            std::panic::catch_unwind(call).ok()
        };
        let many = "too many arguments";
        failed_with(exec(65, 1, b"#!/bin/f2\n").expect("it is refused"), many);
        failed_with(exec(64, 1, b"#!/bin/f2\n").expect("it is refused"), many);
        failed_with(exec(63, 1, b"#!/bin/f2 a\n").expect("it is refused"), many);
        let line = [&b"#!/bin/f2 "[..], &[b'x'; 115], b"\n"].concat();
        let bytes = "too many argument bytes";
        assert_eq!(61 * EACH + 7 + 7 + 115, EXEC_ARGS_MAX - 255);
        failed_with(exec(62, EACH + 5, &line).expect("it is refused"), bytes);
        assert!(exec(62, EACH + 4, &line).is_none(), "it was refused");
    });
}

/// A process killed while it reads the first line, or the interpreter, reads no more
/// and has its old program.
#[test]
fn a_killed_exec_stops_reading_a_script() {
    for killed_in in (0..14).step_by(if cfg!(miri) { 5 } else { 1 }) {
        in_a_process(|page, conn| {
            assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
            let own = crate::proc::current_aspace().expect("a space");
            crate::arch::aspace_switch(own);
            let (me, usage) = (up().expect("a process"), testspace::usage());
            let files = [("f1", &b"#!/bin/f2\n"[..]), ("f2", &program(UZERO, 0, &PARTS))];
            serve_files(conn, &files, 1, move |reads| {
                assert!(reads <= killed_in, "it reads on");
                if reads == killed_in {
                    crate::proc::kill(me).expect("it lives");
                }
            });
            let called = exec_call(page, b"/bin/f1", &[]).expect_err("it is killed");
            failed_with(called, crate::dev::ERR_INTERRUPTED);
            assert_eq!((testspace::usage(), live(conn)), (usage, 1));
            assert_eq!(test_loaded_aspace(), Some(own));
        });
    }
}

/// A kill during the read of the first line is seen before the line is.
#[test]
fn a_kill_goes_before_a_bad_first_line() {
    in_a_process(|page, conn| {
        assert_eq!(mount_call(page, 0, b"/bin", MREPL, b""), 0);
        let me = up().expect("a process");
        serve_files(conn, &[("f1", b"#!\n")], usize::MAX, move |_| {
            crate::proc::kill(me).expect("it lives");
        });
        let called = exec_call(page, b"/bin/f1", &[]).expect_err("it is killed");
        failed_with(called, crate::dev::ERR_INTERRUPTED);
    });
}

/// An exec of a script that finds no memory, whichever allocation it is, leaves
/// nothing behind.  It does without that for a question about the version of a file.
#[test]
fn a_script_without_memory_changes_nothing() {
    let failures = without_each_allocation(|page, conn| with_script(page, conn, b"#!/bin/f2 -e\n"));
    assert!(failures > if cfg!(miri) { 1 } else { 10 }, "hardly an allocation");
}

/// Two processes that run a script share the text of its interpreter.
#[test]
fn scripts_share_the_text_of_their_interpreter() {
    in_a_process(|page, conn| {
        with_script(page, conn, b"#!/bin/f2 -e\n");
        server(conn, |server| {
            let mut files = server.script.take().expect("it has the files");
            server.script = Some(Box::new(move |tag, request: &T| match *request {
                T::Stat { .. } => {
                    let qid = crate::chan::Qid { path: 1, version: 1, ty: 0 };
                    let stat = crate::dev::record_of(crate::dev::MOUNT, qid, "f");
                    Some(encoded(tag, &R::Stat { stat }))
                }
                _ => files(tag, request),
            }));
        });
        let me = up().expect("a process");
        let runs = [(); 2].map(|_| {
            let child = dispatch(RFORK, [RFPROC, 0, 0, 0, 0, 0], 0) as usize;
            crate::proc::tests::set_running(child);
            exec_call(page, b"/bin/f1", &[b"f1"]).expect("it is entered");
            crate::proc::tests::set_running(me);
            (child, testspace::shared_pages())
        });
        assert!(runs[0].1 > 0 && runs[0].1 == runs[1].1);
        runs.into_iter().for_each(|(child, _)| crate::proc::end_for_test(child));
    });
}
