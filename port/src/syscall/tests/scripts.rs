//! The `exec` call on scripts, whose files a server gives: what the interpreter is
//! entered with, what is refused, and that nothing is given up before all is well.

use super::exec::{PARTS, exec_call, exec_pairs, without_each_allocation};
use super::mount::{failed_with, in_a_process, in_a_process_of, live, mount_call};
use super::*;
use crate::arch::{TestEntered, test_aspace_number, test_loaded_aspace};
use crate::chan::Chan;
use crate::devmnt::tests::{encoded, server};
use crate::proc::tests::load::program;
use crate::proc::up;
use crate::proc::{ARGS_MAX, ERR_MANYARGS, PAIR_LEN};
use crate::segment::{USTKTOP, UZERO};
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
            let record = crate::dev::record_of(crate::dev::MOUNT, qid, name);
            Some(encoded(tag, &R::Stat { stat: record.stat() }))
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
    type Case<'a> = (&'a [u8], &'a [&'a [u8]], &'a [&'a str]);
    let cases: [Case; 7] = [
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

/// The arguments the first line adds count towards the most an exec takes, each with its pair,
/// and at the most every byte arrives.  A list that is one byte too long leaves the caller as it
/// was.
#[test]
fn the_limit_is_for_all_the_arguments() {
    const MANY: usize = 150;
    let line = [&b"#!/bin/f2 "[..], &[b'x'; 115], b"\n"].concat();
    let left = ARGS_MAX - (7 + 115 + 7) - (3 + MANY) * PAIR_LEN;
    let (each, last) = (left / MANY, left / MANY + left % MANY);
    in_a_process_of(8192, |page, conn| {
        with_script(page, conn, &line);
        let (at, texts) = (page.as_ptr() as u64, (MANY + 1) * PAIR_LEN);
        for (i, byte) in page[texts..].iter_mut().enumerate() {
            *byte = b'a' + (i % 23) as u8;
        }
        let text = String::from_utf8(page[texts..texts + last + 1].to_vec()).expect("text");
        let mut exec = |last: usize| {
            for i in 0..=MANY {
                let len = if i == MANY { last } else { each };
                let pair = &mut page[i * PAIR_LEN..][..PAIR_LEN];
                pair[..8].copy_from_slice(&(at + texts as u64).to_le_bytes());
                pair[8..].copy_from_slice(&(len as u64).to_le_bytes());
            }
            exec_pairs(page, b"/bin/f1", at, MANY as u64 + 1)
        };
        let usage = testspace::usage();
        for len in &[last + 1, ARGS_MAX, usize::MAX][..if cfg!(miri) { 1 } else { 3 }] {
            failed_with(exec(*len).expect_err("it is refused"), ERR_MANYARGS);
            assert_eq!(testspace::usage(), usage);
        }
        let entered = exec(last).expect("it is entered");
        assert_eq!((entered.argc, entered.sp), (MANY + 3, USTKTOP - ARGS_MAX));
        let found = arguments(&entered);
        assert_eq!(found[..3], ["/bin/f2", &"x".repeat(115), "/bin/f1"]);
        assert!(found[3..MANY + 2].iter().all(|arg| *arg == text[..each]));
        assert_eq!(found[MANY + 2], text[..last]);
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
                    let record = crate::dev::record_of(crate::dev::MOUNT, qid, "f");
                    Some(encoded(tag, &R::Stat { stat: record.stat() }))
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
