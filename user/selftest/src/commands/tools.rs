//! The checks of the small programs that scripts use.  What `test` makes of an expression,
//! `sleep` of a time and `basename` of a path is tested where the `command` crate is.

use super::*;
use crate::scripts::in_child;

/// Run every check.
pub fn check() {
    check_test();
    check_sleep();
    check_tee();
    check_touch();
    check_basename();
    check_pwd();
    check_lc();
}

/// Start the program `name` on `args`, with `input` and `output` as its descriptors 0 and 1
/// where there is one, and without the descriptors `ours`.
#[track_caller]
fn start(name: &str, args: &[&str], [input, output]: [Option<&File>; 2], ours: &[&File]) -> u64 {
    let forked = libr9::fork(libr9::RFPROC | libr9::RFFDG);
    if let Ok(Forked::Child) = forked {
        for (fd, file) in (0..).zip([input, output]) {
            if let Some(file) = file {
                file.dup_to(fd).unwrap_or_else(|err| libr9::fail("dup", err));
            }
        }
        for file in [input, output].into_iter().flatten().chain(ours.iter().copied()) {
            let _ = libr9::close(file.fd());
        }
        libr9::exec(&format!("/boot/bin/{name}"), args);
        libr9::fail(name, libr9::last_error())
    }
    let Ok(Forked::Parent(pid)) = forked else { libr9::exits("selftest: a fork failed") };
    pid
}

/// Expect the child `pid` to end with `status`.
#[track_caller]
fn ends_with(pid: u64, status: &str) {
    let ended = libr9::wait().unwrap_or_else(|err| libr9::fail("wait", err));
    if ended.status != status {
        libr9::eprintln!("status {:?}", ended.status);
    }
    expect(ended.pid == pid && ended.status == status, "a program ended wrongly");
}

/// Wait until the child `pid` runs the program `name` and is asleep, and send it an
/// `interrupt`.
#[track_caller]
fn interrupt_asleep(pid: u64, name: &str) {
    loop {
        match libr9::process(pid) {
            Ok(Some(process)) if process.name == name && process.state == "Sleeping" => break,
            Ok(Some(_)) => libr9::sleep(1),
            _ => libr9::exits("selftest: a program ended too soon"),
        };
    }
    let path = format!("/proc/{pid}/note");
    let sent = File::open(&path, libr9::OWRITE).and_then(|file| file.write(b"interrupt"));
    sent.unwrap_or_else(|err| libr9::fail(&path, err));
}

fn pipe() -> (File, File) {
    File::pipe().unwrap_or_else(|err| libr9::fail("pipe", err))
}

/// The time of the console's device.
fn now() -> u64 {
    libr9::file_number(libr9::TIME).unwrap_or_else(|err| libr9::fail(libr9::TIME, err))
}

/// What `test` asks the kernel, and its statuses.
fn check_test() {
    enter("/tmp/test");
    make_file("a", b"abc", 0o644);
    make_dir("d");
    works("touch", &["-t", "10", "a"]);
    works("touch", &["-t", "20", "empty"]);
    works("touch", &["-t", "0", "first"]);
    for (args, is_true) in [
        (&["-f", "a", "-a", "-d", "d"][..], true),
        (&["-d", "a", "-o", "-f", "d", "-o", "-e", "none"], false),
        (&["-s", "a", "-a", "!", "-s", "empty"], true),
        (&["-r", "a"], true),
        (&["-w", "a"], false),
        (&["-x", "/boot/bin/test"], true),
        (&["-w", "/boot/bin/test"], false),
        (&["a", "-ot", "empty"], true),
        (&["a", "-nt", "empty"], false),
        (&["a", "-older", "11"], true),
        (&["a", "-older", "10"], false),
        (&["first", "-older", "0s"], true),
        (&["/dev/cons", "-nt", "none"], false),
        (&["-t"], false),
        (&["-t", "0"], false),
        (&["-t", "60"], false),
        (&["-l", "abc", "-eq", "3"], true),
        (&["text"], true),
        (&[""], false),
        (&[], false),
    ] {
        let status = if is_true { "" } else { "false" };
        capture("/boot/bin/test", args, b"").expect_error("", "", status);
    }
    let console = File::open("/dev/cons", libr9::OWRITE);
    let console = console.unwrap_or_else(|err| libr9::fail("/dev/cons", err));
    ends_with(start("test", &["-t"], [None, Some(&console)], &[]), "");
    fails("test", &["(", "a"], &[("(", "missing )")]);
    fails("test", &["-f"], &[("-f", "missing operand")]);
    fails("test", &["x", "-eq", "1"], &[("x", "not a number")]);
    leave("/tmp/test");
    libr9::println!("test: ok");
}

/// `sleep` lasts as long as it says, or until an interrupt.
fn check_sleep() {
    for (time, least) in [("0", 0), ("0.05", 50_000_000), (".0000001", 100)] {
        let before = libr9::nsec();
        works("sleep", &[time]);
        expect(libr9::nsec() - before >= least, "a sleep was too short");
    }
    let pid = start("sleep", &["9223372036.854"], [None; 2], &[]);
    interrupt_asleep(pid, "sleep");
    ends_with(pid, "interrupted");
    let wrong: [&[&str]; 6] = [&[], &["x"], &["-1"], &["1", "2"], &[""], &["9223372036.855"]];
    misused("sleep", "time", &wrong);
    libr9::println!("sleep: ok");
}

/// Where `tee` writes, and what ends it.
fn check_tee() {
    enter("/tmp/tee");
    let text = "one\ntwo\n".repeat(500);
    let tee = |args: &[&str], input: &str| capture("/boot/bin/tee", args, input.as_bytes());
    make_file("a", "old".repeat(3000).as_bytes(), 0o640);
    tee(&["a", "b"], &text).expect_ok(&text);
    expect_file("a", text.as_bytes(), 0o640);
    expect_file("b", text.as_bytes(), 0o666);
    tee(&["-a", "b", "c"], "more").expect_ok("more");
    expect_file("b", format!("{text}more").as_bytes(), 0o666);
    expect_file("c", b"more", 0o666);
    tee(&[], &text).expect_ok(&text);

    let errors = "tee: none/x: file does not exist\n";
    tee(&["none/x", "c"], "x").expect_error("x", errors, NOT_FOUND);
    expect_file("c", b"x", 0o666);
    let full = [b'x'; libr9::ENV_VALUE_MAX];
    libr9::putenv("tee", &full).unwrap_or_else(|err| libr9::fail("/env/tee", err));
    let errors = "tee: /env/tee: value too long\n";
    tee(&["-a", "/env/tee", "c"], "y").expect_error("y", errors, "value too long");
    expect_file("c", b"xy", 0o666);
    remove_all(&["/env/tee"]);

    for (args, text, status) in [(&["-i", "a"][..], &b"on"[..], ""), (&["a"], b"", "interrupt")] {
        let (reader, writer) = pipe();
        let null = File::open("/dev/null", libr9::OWRITE);
        let null = null.unwrap_or_else(|err| libr9::fail("/dev/null", err));
        let pid = start("tee", args, [Some(&reader), Some(&null)], &[&writer]);
        interrupt_asleep(pid, "tee");
        if status.is_empty() {
            writer.write(text).unwrap_or_else(|err| libr9::fail("pipe", err));
        }
        drop(writer);
        ends_with(pid, status);
        expect(read_file("a") == text, "tee went on wrongly after an interrupt");
    }

    let (input, to_input) = pipe();
    let (output, to_output) = pipe();
    let pid = start("tee", &["-i", "a"], [Some(&input), Some(&to_output)], &[&to_input, &output]);
    drop((input, output, to_output));
    to_input.write(b"x").unwrap_or_else(|err| libr9::fail("pipe", err));
    ends_with(pid, libr9::NOTE_CLOSED_PIPE);
    misused("tee", "[-i] [-a] [file ...]", &[&["-z", "none"]]);
    expect(is_gone("none"), "tee made a file when it was used wrongly");
    leave("/tmp/tee");
    libr9::println!("tee: ok");
}

/// The times `touch` sets, and what it makes and refuses.
fn check_touch() {
    enter("/tmp/touch");
    make_file("a", b"a", 0o640);
    make_dir("d");
    let mtime = |path| path_stat(path).map_or(0, |stat| u64::from(stat.mtime));
    let before = now();
    works("touch", &["a", "new"]);
    let since = before..=now();
    expect(since.contains(&mtime("a")) && since.contains(&mtime("new")), "touch set no time");
    expect_file("a", b"a", 0o640);
    expect_file("new", b"", 0o666);

    works("touch", &["-t", "240598232", "a", "old"]);
    expect([mtime("a"), mtime("old")] == [240_598_232; 2], "touch -t set another time");
    works("touch", &["-c", "-t5", "none", "a"]);
    expect(is_gone("none") && mtime("a") == 5, "touch -c did not do its work");
    let faults = [("d", IS_DIR), ("no/a", NOT_FOUND), ("/boot/lib/motd", "unsupported")];
    fails("touch", &["-t", "7", "d", "no/a", "/boot/lib/motd", "a"], &faults);
    expect(mtime("d") == 0 && mtime("a") == 7, "touch did not go on");
    let wrong: [&[&str]; 5] =
        [&[], &["-z", "none"], &["-t"], &["-t", "x", "none"], &["-t", "4294967295", "none"]];
    misused("touch", "[-c] [-t time] file ...", &wrong);
    expect(is_gone("none"), "touch made a file when it was used wrongly");
    leave("/tmp/touch");
    libr9::println!("touch: ok");
}

/// The parts of a path that `basename` prints.
fn check_basename() {
    for (args, output) in [
        (&["/usr/rob/file.c"][..], "file.c\n"),
        (&["/usr/rob/file.c", ".c"], "file\n"),
        (&["-d", "/usr/rob/file.c"], "/usr/rob\n"),
        (&["-d", "file.c", ".c"], ".\n"),
        (&["--", "-d"], "-d\n"),
    ] {
        prints("basename", args, output);
    }
    misused("basename", "[-d] string [suffix]", &[&[], &["-d"], &["a", "b", "c"], &["-z", "a"]]);
    libr9::println!("basename: ok");
}

/// The current directory as `pwd` and `pbd` print it, also where something is bound.
fn check_pwd() {
    enter("/tmp/pwd");
    make_dir("d e");
    let bound = libr9::path_bind("/tmp/pwd", "/mnt", libr9::MREPL);
    bound.unwrap_or_else(|err| libr9::fail("/mnt", err));
    for (dir, path, last) in [
        (".", "/tmp/pwd", "pwd"),
        ("d e", "/tmp/pwd/d e", "d e"),
        ("..", "/tmp/pwd", "pwd"),
        ("/mnt", "/mnt", "mnt"),
        ("d e//.", "/mnt/d e", "d e"),
        ("/", "/", "/"),
        ("#p", "#p", "#p"),
        ("/", "/", "/"),
    ] {
        libr9::path_chdir(dir).unwrap_or_else(|err| libr9::fail(dir, err));
        prints("pwd", &[], &format!("{path}\n"));
        prints("pbd", &[], last);
    }
    unbind("/mnt");
    for name in ["pwd", "pbd"] {
        let errors = format!("usage: {name}\n");
        capture(&format!("/boot/bin/{name}"), &["x"], b"").expect_error("", &errors, "usage");
    }
    leave("/tmp/pwd");
    libr9::println!("pwd: ok");
}

/// `mc`, and the files of the archive that are no programs, in the places that `init` gives
/// them: the script `lc` and the profile.
fn check_lc() {
    enter("/tmp/lc");
    for name in ["one", "two", "three"] {
        make_file(name, b"", 0o644);
    }
    let words: String = (0..12).map(|at| format!("{at:09}\n")).collect();
    let lines: String = [&[0, 2, 4, 6, 8, 10][..], &[1, 3, 5, 7, 9, 11]]
        .map(|line| line.iter().map(|at| format!("{at:09}")).collect::<Vec<_>>().join(" ") + "\n")
        .concat();
    capture("/boot/bin/mc", &[], words.as_bytes()).expect_ok(&lines);
    fails("mc", &["none"], &[("none", NOT_FOUND)]);
    in_child(libr9::RFNAMEG, || {
        for (new, old, how) in [
            ("/boot/bin", "/bin", libr9::MREPL),
            ("/boot/rc", "/rc", libr9::MREPL),
            ("/rc/bin", "/bin", libr9::MAFTER),
        ] {
            libr9::path_bind(new, old, how).unwrap_or_else(|err| libr9::fail(new, err));
        }
        capture("/bin/lc", &[], b"").expect_ok("one   three two\n");
        capture("/bin/lc", &["/rc", "one"], b"").expect_ok("bin lib one\n");
        capture("/bin/rc", &["-lc", "echo $#prompt; halt; echo no"], b"")
            .expect_error("2\n", "", "halt");
    });
    leave("/tmp/lc");
    libr9::println!("lc: ok");
}
