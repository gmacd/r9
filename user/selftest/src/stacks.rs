//! The checks of `stack`: the names of the functions of programs that crashed and the lines of
//! their calls, and what it does with a program's file that is not as it was.  What it prints for
//! a record is tested where the `debug` crate is.

use alloc::format;

use super::crashes::{HANDLER_CALL, crash_in_handler};
use super::harness::{Ran, capture, expect, read_file, remove_all, write_file, write_program};
use super::*;

/// The program that crashes, and where a copy of it is changed.
const PROGRAM: &str = "/boot/bin/chello";
const COPY: &str = "/tmp/stacked";

/// What is said of a file that isn't the one that ran.
const OTHER: &str = "not the file that ran, or changed since";

/// How a table of names starts in a file.
const TABLE: &[u8] = b"r9n\x02";

/// Run every check.  The path of this program, in `/bin`, leads to its file meanwhile.
pub fn check() {
    write_file("/proc/crash", b"clear");
    stack(&[]).expect_ok("");
    bind(libr9::path_bind("/boot/bin", "/bin", libr9::MREPL));
    let deep = check_names();
    let copy = check_files();
    let all = stack(&[]).output;
    let first = |pid| all.find(&format!("{pid} ")).unwrap_or(usize::MAX);
    expect(first(deep) == 0 && (1..all.len()).contains(&first(copy)), "the order of the crashes");

    let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    let errors = format!("stack: {own}: no crash is recorded\n");
    stack(&[&format!("{own}")]).expect_error("", &errors, "no crash is recorded");
    for wrong in [&["x"][..], &["+5"], &[""], &["1", "2"], &["-a"]] {
        stack(wrong).expect_error("", "usage: stack [pid]\n", "usage");
    }
    bind(libr9::path_unmount(None, "/bin"));
    write_file("/proc/crash", b"clear");
    libr9::println!("stack: ok");
}

/// Go on after a bind or an unmount that worked.
fn bind(done: Result<(), libr9::Error>) {
    done.unwrap_or_else(|err| libr9::fail("bind", err))
}

fn stack(args: &[&str]) -> Ran {
    capture("/boot/bin/stack", args, b"")
}

/// Expect what `stack` prints for the crash of `pid` to have `parts`, in that order.
#[track_caller]
fn shows(pid: u64, parts: &[&str]) {
    let ran = stack(&[&format!("{pid}")]);
    let mut rest = Some(ran.output.as_str());
    for part in parts {
        rest = rest.and_then(|rest| rest.split_once(part)).map(|(_, rest)| rest);
    }
    let is_right = rest.is_some() && ran.errors.is_empty() && ran.status.is_empty();
    if !is_right {
        libr9::eprintln!("{}{}", ran.output, ran.errors);
    }
    expect(is_right, "stack printed something else");
}

/// A program that crashed in a note handler is shown with the functions of the handler, and then
/// those that the note interrupted.  Returns its pid.
fn check_names() -> u64 {
    let (pid, status) = crash_in_handler();
    let first = format!("{pid} selftest: {status}\n    crashes_inner+0xc\n");
    let callers = "    crashes_middle+0xc\n    crashes_outer+0xc\n    selftest::";
    let call = format!(" user/selftest/src/crashes.rs:{HANDLER_CALL}\n");
    let interrupted = "  in a note handler, which interrupted\n    crashes_inner+0x18\n";
    shows(
        pid,
        &[
            &first,
            callers,
            "crashes::handle+",
            &call,
            interrupted,
            callers,
            "    main+",
            "    _start+",
        ],
    );
    pid
}

/// A program whose file changes after its crash.  Returns the pid that it had.
fn check_files() -> u64 {
    let program = read_file(PROGRAM);
    let make = |bytes: &[u8]| {
        write_program(COPY, bytes);
        libr9::path_wstat(COPY, &libr9::Stat { mode: 0o755, ..libr9::Stat::unchanged() })
            .unwrap_or_else(|err| libr9::fail(COPY, err));
    };
    make(&program);
    let crash = || capture(COPY, &["abort"], b"").pid;
    let without = |pid: u64, why: &str| {
        let why = format!("    no names: /tmp/stacked: {why}\n    0x");
        shows(pid, &[&why, "\n    0x", "\n    0x"]);
    };
    let pid = crash();
    let calls = [
        "    abort+",
        " user/libc/src/lib.rs:",
        "    chello_main+",
        " user/chello/c/chello.c:",
        "    main+",
        " user/chello/src/main.rs:",
        "    _start+",
        " user/libr9/src/lib.rs:",
    ];
    shows(pid, &calls);
    let is_damaged = stack(&[&format!("{pid}")]).output.contains("is damaged");
    expect(!is_damaged, "a stack was said to be damaged");

    bind(libr9::path_bind("/dev/cons", COPY, libr9::MREPL));
    without(pid, OTHER);
    bind(libr9::path_unmount(None, COPY));
    shows(pid, &["    abort+"]);
    write_program(COPY, &program);
    without(pid, OTHER);
    let again = crash();
    shows(again, &["    abort+"]);
    remove_all(&[COPY]);
    without(again, "file does not exist");
    make(&program);
    without(again, OTHER);

    let mut damaged = program;
    let table = damaged.windows(TABLE.len()).rposition(|bytes| bytes == TABLE).unwrap_or(0);
    damaged[table + 40] ^= 1;
    write_program(COPY, &damaged);
    without(crash(), "names of the program are damaged");
    write_program(COPY, &damaged[..table]);
    let pid = crash();
    without(pid, "not a program");
    remove_all(&[COPY]);
    pid
}
