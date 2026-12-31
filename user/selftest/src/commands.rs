//! The checks of the file commands, one function for each.  Each works in `/tmp`,
//! leaves nothing there, and prints a line when its command is well.  [`check_in`] has them
//! work in another directory.

mod everyday;
mod tools;

use alloc::{format, string::String, vec::Vec};

use libr9::{Date, File, Forked, OwnedStat, Stat, path_stat};

use crate::harness::{capture, expect, read_file, remove_all, write_file};
use crate::interrupt::wait_asleep;
use crate::scripts::in_child;

/// Run every check in the directory `dir`, which must hold nothing: in a name space of its
/// own, it is `/tmp`.
pub fn check_in(dir: &str) {
    as_tmp(dir, check);
}

/// Run some of the checks in the directory `dir`, which need no more than a small and slow
/// disk.
pub fn check_some_in(dir: &str) {
    as_tmp(dir, || {
        check_wc();
        check_mkdir();
    });
}

/// Run `f` where the directory `dir` is `/tmp` and `/bin` is empty, as it is for the rest of
/// the checks, so that `ed` finds no shell.
fn as_tmp(dir: &str, f: impl FnOnce()) {
    in_child(libr9::RFNAMEG, || {
        let bound = libr9::path_bind(dir, "/tmp", libr9::MREPL | libr9::MCREATE);
        bound.unwrap_or_else(|err| libr9::fail(dir, err));
        while libr9::path_unmount(None, "/bin").is_ok() {}
        f();
    });
}

/// Run every check.
pub fn check() {
    check_wc();
    check_mkdir();
    check_rm();
    check_cp();
    check_mv();
    check_ls();
    check_date();
    check_grep();
    check_sed();
    check_ed();
    tools::check();
    everyday::check();
}

/// The counts and their columns, the total, and the errors that `wc` carries on
/// after.
fn check_wc() {
    const WC: &str = "/boot/bin/wc";
    const A: &str = "/tmp/wc-a";
    const B: &str = "/tmp/wc-b";
    const LONG: &str = "/tmp/wc-long";
    write_file(A, b"one two\n");
    write_file(B, b"three\nfour five six");
    write_file(LONG, "né dé é\n".repeat(2000).as_bytes());

    capture(WC, &[A], b"").expect_ok("      1       2       8 /tmp/wc-a\n");
    capture(WC, &["-l", B], b"").expect_ok("      1 /tmp/wc-b\n");
    capture(WC, &[], b"one two\n").expect_ok("      1       2       8 \n");
    capture(WC, &["-cbr"], b"\xe2\x82A\xc3\xa9\xff").expect_ok("      4       2       6 \n");
    capture(WC, &["-lwrbc", LONG], b"")
        .expect_ok("   2000    6000   16000       0   22000 /tmp/wc-long\n");

    let counts = "      1       2       8 /tmp/wc-a
      1       4      19 /tmp/wc-b
      2       6      27 total
";
    capture(WC, &[A, B], b"").expect_ok(counts);
    capture(WC, &[A, "/tmp/none", B], b"").expect_error(
        counts,
        "wc: /tmp/none: file does not exist\n",
        "file does not exist",
    );
    capture(WC, &["-z"], b"").expect_error("", "usage: wc [-lwrbc] [file ...]\n", "usage");

    remove_all(&[A, B, LONG]);
    libr9::println!("wc: ok");
}

/// What `mkdir` makes and with which permissions, and what it refuses.
fn check_mkdir() {
    const MKDIR: &str = "/boot/bin/mkdir";
    const A: &str = "/tmp/mkdir-a";
    const B: &str = "/tmp/mkdir-b";
    const FILE: &str = "/tmp/mkdir-file";
    let is_dir = |path, perm| {
        libr9::path_stat(path).is_ok_and(|stat| stat.is_dir() && stat.mode & 0o777 == perm)
    };
    write_file(FILE, b"data");

    capture(MKDIR, &[A], b"").expect_ok("");
    expect(is_dir(A, 0o777), "mkdir did not make a directory with 0777");
    let errors = "mkdir: /tmp/mkdir-a: file already exists\n";
    capture(MKDIR, &["-m", "750", A, B], b"").expect_error("", errors, "file already exists");
    expect(is_dir(A, 0o777) && is_dir(B, 0o750), "mkdir -m gave the wrong permissions");

    capture(MKDIR, &["-p", A, "/tmp/mkdir-a//c/d//"], b"").expect_ok("");
    expect(is_dir("/tmp/mkdir-a/c/d", 0o777), "mkdir -p did not make the parents");
    let errors = "mkdir: /tmp/mkdir-file: file already exists\n";
    capture(MKDIR, &["-p", FILE], b"").expect_error("", errors, "file already exists");
    for args in [&["/tmp/mkdir-file/x"][..], &["-p", "/tmp/mkdir-file/x"]] {
        let errors = "mkdir: /tmp/mkdir-file/x: not a directory\n";
        capture(MKDIR, args, b"").expect_error("", errors, "not a directory");
    }
    expect(read_file(FILE) == b"data", "mkdir changed a file");

    let none = "/tmp/mkdir-none";
    let wrong: [&[&str]; 6] =
        [&[], &["-z", none], &["-m"], &["-m", "8", none], &["-m", "+7", none], &["-m1777", none]];
    for args in wrong {
        let errors = "usage: mkdir [-p] [-m mode] dirname ...\n";
        capture(MKDIR, args, b"").expect_error("", errors, "usage");
    }

    remove_all(&["/tmp/mkdir-a/c/d", "/tmp/mkdir-a/c", A, B, FILE]);
    libr9::println!("mkdir: ok");
}

/// Make the directory `dir`, in which files can have any permission, and work there, so
/// that names in it are short.
fn enter(dir: &str) {
    let made = File::create(dir, libr9::OREAD, libr9::DMDIR | 0o777);
    made.map(drop).unwrap_or_else(|err| libr9::fail(dir, err));
    libr9::path_chdir(dir).unwrap_or_else(|err| libr9::fail(dir, err));
}

/// Remove the directory `dir` that [`enter`] made, and all that is in it.
fn leave(dir: &str) {
    libr9::path_chdir("/").unwrap_or_else(|err| libr9::fail("/", err));
    capture("/boot/bin/rm", &["-r", dir], b"").expect_ok("");
    expect(is_gone(dir), "a check left its directory");
}

fn make_dir(path: &str) {
    let made = File::create(path, libr9::OREAD, libr9::DMDIR | 0o755);
    made.map(drop).unwrap_or_else(|err| libr9::fail(path, err));
}

fn make_file(path: &str, data: &[u8], perm: u32) {
    let made = File::create(path, libr9::OWRITE, perm).and_then(|file| file.write(data));
    made.unwrap_or_else(|err| libr9::fail(path, err));
}

/// Have the file `path` be last written at `mtime`.
fn set_time(path: &str, mtime: u32) {
    let set = libr9::path_wstat(path, &Stat { mtime, ..Stat::unchanged() });
    set.unwrap_or_else(|err| libr9::fail(path, err));
}

fn is_gone(path: &str) -> bool {
    path_stat(path).is_err_and(|err| err.is_not_found())
}

/// Expect the file `path` to hold `data` and have the permissions `perm`.
#[track_caller]
fn expect_file(path: &str, data: &[u8], perm: u32) {
    expect(path_stat(path).is_ok_and(|stat| stat.mode == perm), "a file has the wrong mode");
    expect(read_file(path) == data, "a file has the wrong contents");
}

/// Expect the program `name` to do its work on `args` and say nothing.
#[track_caller]
fn works(name: &str, args: &[&str]) {
    capture(&format!("/boot/bin/{name}"), args, b"").expect_ok("");
}

/// Expect the program `name`, run on `args`, to report `faults`, each a path and an
/// error, and exit with the last of them.
#[track_caller]
fn fails(name: &str, args: &[&str], faults: &[(&str, &str)]) {
    let errors: String =
        faults.iter().map(|(path, err)| format!("{name}: {path}: {err}\n")).collect();
    let status = faults.last().map_or("", |fault| fault.1);
    capture(&format!("/boot/bin/{name}"), args, b"").expect_error("", &errors, status);
}

/// Expect the program `name` to refuse each of the command lines `wrong`.
#[track_caller]
fn misused(name: &str, synopsis: &str, wrong: &[&[&str]]) {
    for args in wrong {
        let errors = format!("usage: {name} {synopsis}\n");
        capture(&format!("/boot/bin/{name}"), args, b"").expect_error("", &errors, "usage");
    }
}

const NOT_FOUND: &str = "file does not exist";
const IS_DIR: &str = "is a directory";
const MOUNT_POINT: &str = "is a mount point";
const NOT_EMPTY: &str = "directory not empty";

/// More directories in each other than a program can have open.
const DEPTH: usize = 80;

/// What `rm` removes, what it refuses, and what `-f` and `-r` do.
fn check_rm() {
    enter("/tmp/rm");
    make_file("a", b"a", 0o644);
    make_file("b", b"b", 0o644);
    make_dir("empty");
    fails("rm", &["a", "none", "empty/", "no/b", "b"], &[("none", NOT_FOUND), ("no/b", NOT_FOUND)]);
    expect(["a", "b", "empty"].into_iter().all(is_gone), "rm left a file");

    make_file("a", b"a", 0o644);
    works("rm", &["-f", "none", "no/b"]);
    fails("rm", &["-f", "a/x", ""], &[("a/x", "not a directory"), ("", "bad path")]);
    works("rm", &["-r", "a"]);
    expect(is_gone("a"), "rm -r left a plain file");

    make_dir("d");
    make_dir("d/sub");
    for path in ["d/1", "d/sub/2", "d/sub/3", "d/sub/4", "d/5"] {
        make_file(path, b"x", 0o644);
    }
    fails("rm", &["-f", "d"], &[("d", NOT_EMPTY)]);
    bind_null("d/sub/3");
    let faults = [("d/sub/3", MOUNT_POINT), ("d/sub", NOT_EMPTY), ("d", NOT_EMPTY)];
    fails("rm", &["-rf", "d"], &faults);
    let is_right = ["d/1", "d/sub/2", "d/sub/4", "d/5"].into_iter().all(is_gone);
    unbind("d/sub/3");
    expect(is_right, "rm -r stopped at a file it could not remove");
    expect_file("d/sub/3", b"x", 0o644);
    works("rm", &["-r", "d/"]);
    expect(is_gone("d"), "rm -r left a tree");

    let mut path = String::from("deep");
    make_dir(&path);
    for _ in 1..DEPTH {
        path.push_str("/d");
        make_dir(&path);
    }
    works("rm", &["-r", "deep"]);
    expect(is_gone("deep"), "rm -r left a deep tree");

    let name = "n".repeat(240);
    make_dir("l");
    make_file(&format!("l/{name}"), b"x", 0o644);
    rename("l", "longer-by-far");
    let path = format!("/tmp/rm/longer-by-far/{name}");
    let faults = [(&*path, "name too long"), ("/tmp/rm/longer-by-far", NOT_EMPTY)];
    fails("rm", &["-r", "/tmp/rm/longer-by-far"], &faults);
    rename("longer-by-far", "l");

    misused("rm", "[-fr] file ...", &[&[], &["-f"], &["-z", "l"]]);
    expect(!is_gone("l"), "rm removed a file when it was used wrongly");
    leave("/tmp/rm");
    libr9::println!("rm: ok");
}

/// Have the file `path` be `/dev/null`, which cannot be removed or renamed there.
fn bind_null(path: &str) {
    let bound = libr9::path_bind("/dev/null", path, libr9::MREPL);
    bound.unwrap_or_else(|err| libr9::fail(path, err));
}

fn unbind(path: &str) {
    libr9::path_unmount(None, path).unwrap_or_else(|err| libr9::fail(path, err));
}

fn rename(path: &str, name: &str) {
    let renamed = libr9::path_wstat(path, &Stat { name, ..Stat::unchanged() });
    renamed.unwrap_or_else(|err| libr9::fail(path, err));
}

/// Make the file `large`, of [`LARGE`] zeros, and mount a tree on the new directory
/// `full` that does not hold it.
fn make_large() {
    make_file("large", b"", 0o644);
    let grown = libr9::path_wstat("large", &Stat { length: LARGE, ..Stat::unchanged() });
    grown.unwrap_or_else(|err| libr9::fail("large", err));
    make_dir("full");
    works("ramfs", &["-m", "1", "full"]);
}

/// Have a new server of files, and mount it on the new directories `one` and `two`.  It ends
/// when both are unbound.
fn mount_twice() {
    works("ramfs", &["-s", "twice"]);
    for dir in ["one", "two"] {
        make_dir(dir);
        works("mount", &["-c", "/srv/twice", dir]);
    }
    remove_all(&["/srv/twice"]);
}

/// Expect `name` to refuse to put a file on itself, with `error`, where the file is reached by
/// two mounts of its server, and to put it on another there.
#[track_caller]
fn keeps_twice_mounted(name: &str, error: &str) {
    mount_twice();
    make_file("one/f", b"kept", 0o644);
    make_file("one/g", b"other", 0o644);
    fails(name, &["one/f", "two/f"], &[("one/f", error)]);
    fails(name, &["one/f", "two"], &[("one/f", error)]);
    expect_file("one/f", b"kept", 0o644);
    works(name, &["one/f", "two/g"]);
    expect_file("one/g", b"kept", 0o644);
    keeps_while_written(name, error);
    unbind("one");
    unbind("two");
}

/// Expect the same where the file is written all the while, so that no two stats are alike.
#[track_caller]
fn keeps_while_written(name: &str, error: &str) {
    let old = [b'x'; 5000];
    make_file("one/log", &old, 0o644);
    let writer = match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(Forked::Child) => {
            let file = File::append("one/log", 0o644);
            let file = file.unwrap_or_else(|err| libr9::fail("one/log", err));
            for _ in 0..1_000_000 {
                file.write(b"y").unwrap_or_else(|err| libr9::fail("one/log", err));
            }
            libr9::exits("too many writes")
        }
        Ok(Forked::Parent(pid)) => pid,
        Err(err) => libr9::fail("fork", err),
    };
    while path_stat("one/log").is_ok_and(|stat| stat.length == 5000) {
        libr9::sleep(1);
    }
    for _ in 0..10 {
        fails(name, &["one/log", "two/log"], &[("one/log", error)]);
    }
    write_file(&format!("/proc/{writer}/ctl"), b"kill");
    expect(libr9::wait().is_ok_and(|ended| ended.pid == writer), "a writer did not end");
    expect(read_file("one/log").starts_with(&old), "a file that was written was lost");
}

/// Expect `name` to put a file in the place of one on another server that has the same stat, but
/// not when they hold the same, for then they may be one.
#[track_caller]
fn tells_twins_apart(name: &str, error: &str) {
    for (dir, text) in [("left", b"one"), ("right", b"two")] {
        make_dir(dir);
        works("ramfs", &[dir]);
        make_file(&format!("{dir}/f"), text, 0o644);
        make_file(&format!("{dir}/g"), b"same", 0o644);
        for file in ["f", "g"] {
            set_time(&format!("{dir}/{file}"), 0);
        }
    }
    for file in ["f", "g"] {
        let [left, right] = ["left", "right"].map(|dir| path_stat(&format!("{dir}/{file}")));
        let is_alike =
            left.is_ok_and(|left| right.is_ok_and(|right| left.may_be_same_file(&right)));
        expect(is_alike, "files of two servers had other stats");
    }
    fails(name, &["left/g", "right/g"], &[("left/g", error)]);
    works(name, &["left/f", "right/f"]);
    expect_file("right/f", b"one", 0o644);
    unbind("left");
    unbind("right");
}

/// The bytes of a file that does not fit in a tree of a megabyte.
const LARGE: u64 = 1200 * 1024;

/// What `cp` copies, what it keeps, and what it refuses.
fn check_cp() {
    const SELF: &str = "cannot copy a file onto itself";
    enter("/tmp/cp");
    let data: Vec<u8> = (0..20_000).map(|at| (at % 251) as u8).collect();
    make_file("a", &data, 0o600);
    make_file("b", b"old, and longer than new", 0o755);
    make_file("new", b"new", 0o640);
    make_file("empty", b"", 0o644);
    works("cp", &["a", "copy"]);
    expect_file("copy", &data, 0o600);
    works("cp", &["new", "b"]);
    expect_file("b", b"new", 0o755);
    works("cp", &["-x", "empty", "b"]);
    expect_file("b", b"", 0o644);

    make_dir("d");
    make_dir("d/new");
    fails(
        "cp",
        &["none", "a", "new", "d", "b//", "d/"],
        &[("none", NOT_FOUND), ("d/new", IS_DIR), ("d", IS_DIR)],
    );
    expect_file("d/a", &data, 0o600);
    expect_file("d/b", b"", 0o644);
    fails("cp", &["/", "..", "d"], &[("/", IS_DIR), ("..", IS_DIR)]);
    fails("cp", &["a", "no/a"], &[("no/a", NOT_FOUND)]);
    expect(is_gone("d/cp"), "cp copied a directory");

    for (file, target) in [("a", "a"), ("a", "/tmp/cp/./a"), ("d/a", "d"), ("a/", ".")] {
        fails("cp", &[file, target], &[(file, SELF)]);
    }
    expect_file("a", &data, 0o600);
    expect_file("d/a", &data, 0o600);

    keeps_twice_mounted("cp", SELF);
    tells_twins_apart("cp", SELF);

    make_large();
    fails("cp", &["large", "full"], &[("full/large", "file system full")]);
    let is_part = |stat: OwnedStat| stat.length > 0 && stat.length < LARGE;
    expect(path_stat("full/large").is_ok_and(is_part), "cp did not leave the part it wrote");
    works("rm", &["full/large"]);
    works("cp", &["new", "full"]);
    expect_file("full/new", b"new", 0o640);
    fails("cp", &["large", "full/new"], &[("full/new", "file system full")]);
    expect_file("full/new", b"new", 0o640);
    prints("ls", &["full"], "full/new\n");
    unbind("full");

    make_file("bound", b"old", 0o644);
    make_file("under", b"under", 0o644);
    let bound = libr9::path_bind("bound", "under", libr9::MREPL);
    bound.unwrap_or_else(|err| libr9::fail("under", err));
    works("cp", &["new", "under"]);
    unbind("under");
    expect_file("bound", b"new", 0o644);
    expect_file("under", b"under", 0o644);
    works("cp", &["new", "/dev/null"]);

    let wrong: [&[&str]; 5] = [&[], &["-x"], &["a"], &["-g", "a", "c"], &["a", "b", "c"]];
    misused("cp", "[-x] file ... target", &wrong);
    expect(is_gone("c"), "cp made a file when it was used wrongly");
    make_dir("new.~old");
    works("cp", &["a", "new"]);
    expect_file("new", &data, 0o640);
    expect(path_stat("new.~old").is_ok(), "cp removed a directory");
    make_dir("front");
    make_dir("back");
    make_file("front/f", b"front", 0o644);
    make_file("back/f", b"back", 0o644);
    make_dir("both");
    for (dir, flag) in [("front", libr9::MREPL), ("back", libr9::MAFTER | libr9::MCREATE)] {
        let bound = libr9::path_bind(dir, "both", flag);
        bound.unwrap_or_else(|err| libr9::fail(dir, err));
    }
    works("cp", &["b", "both/f"]);
    unbind("both");
    expect_file("front/f", b"", 0o644);
    expect_file("back/f", b"back", 0o644);
    prints("ls", &["back"], "back/f\n");
    ends_whole_when_interrupted("cp");
    leave("/tmp/cp");
    libr9::println!("cp: ok");
}

/// Interrupt the program `name` again and again while it replaces a file: later after each time that
/// was too early, and earlier after one that was too late, so most come close to the renames.  One of
/// the two files has the name afterwards, whole, and nothing else is left.
fn ends_whole_when_interrupted(name: &str) {
    const TRIES: i64 = 40;
    let (mut replaced, mut wait, mut step) = (0, 4_000_000, 2_000_000);
    make_dir("int");
    for _ in 0..TRIES {
        make_file("int/new", b"new", 0o644);
        make_file("int/f", b"old", 0o644);
        let pid = tools::start(name, &["int/new", "int/f"], [None, None], &[]);
        while matches!(libr9::process(pid), Ok(Some(process)) if process.name != name) {}
        let from = libr9::nsec();
        while libr9::nsec() - from < wait {}
        let note = File::open(&format!("/proc/{pid}/note"), libr9::OWRITE);
        let _ = note.and_then(|file| file.write(b"interrupt"));
        let _ = libr9::wait();
        let text = if is_gone("int/f") { Vec::new() } else { read_file("int/f") };
        expect(text == b"old" || text == b"new", "an interrupt left no whole file");
        if text == b"new" {
            replaced += 1;
            wait -= step;
            step = (step / 2).max(20_000);
        } else {
            wait += step;
            step = step * 3 / 2;
        }
        let _ = libr9::path_remove("int/new");
        prints("ls", &["int"], "int/f\n");
    }
    let is_near = (TRIES / 10..TRIES).contains(&replaced);
    libr9::println!("{name}: {replaced} of {TRIES} interrupts came too late, after {wait} ns");
    expect(is_near, "the interrupts were not near the renames");
}

/// What `mv` renames, moves across directories, and refuses.
fn check_mv() {
    const SELF: &str = "cannot move a file onto itself";
    const ACROSS: &str = "cannot move a directory to another directory";
    enter("/tmp/mv");
    make_file("a", b"one", 0o600);
    make_file("b", b"old", 0o644);
    let id = |path| path_stat(path).map(|stat| stat.qid.path).ok();
    let first = id("a");
    works("mv", &["a", "b"]);
    works("mv", &["b", "/tmp/mv/no/../c/"]);
    expect_file("c", b"one", 0o600);
    expect(is_gone("a") && is_gone("b") && id("c") == first, "mv did not rename a file");

    make_dir("d");
    make_file("d/in", b"in", 0o644);
    works("mv", &["d", "/tmp/./mv/e"]);
    expect(is_gone("d"), "mv left a directory it renamed");
    expect_file("e/in", b"in", 0o644);

    make_file("e/c", b"old", 0o644);
    make_file("f", b"f", 0o640);
    fails("mv", &["none", "c", "f", "e"], &[("none", NOT_FOUND)]);
    expect_file("e/c", b"one", 0o600);
    expect_file("e/f", b"f", 0o640);
    expect(is_gone("c") && is_gone("f"), "mv left a file it moved");

    make_dir("d");
    make_dir("d/in");
    fails("mv", &["d", "e"], &[("d", ACROSS)]);
    fails("mv", &["e/in", "d"], &[("d/in", IS_DIR)]);
    expect_file("e/in", b"in", 0o644);
    fails("mv", &["e/f", "no/f"], &[("no/f", NOT_FOUND)]);
    fails("mv", &["/", "/tmp"], &[("/tmp", IS_DIR)]);
    for (file, target) in [("e/f", "e/f"), ("e/f", "/tmp/mv/./e//f"), ("e/f", "e"), ("e", ".")] {
        fails("mv", &[file, target], &[(file, SELF)]);
    }
    expect_file("e/f", b"f", 0o640);
    for (file, target) in [("e/.", "e/x"), ("/tmp/mv/.", "x"), (".", "x")] {
        fails("mv", &[file, target], &[(file, ACROSS)]);
    }

    make_file("a", b"a", 0o644);
    make_file("b", b"b", 0o644);
    bind_null("a");
    fails("mv", &["a", "b"], &[("a", "unsupported")]);
    unbind("a");
    expect_file("b", b"b", 0o644);
    expect_file("a", b"a", 0o644);

    keeps_twice_mounted("mv", SELF);
    tells_twins_apart("mv", SELF);

    make_large();
    fails("mv", &["large", "a", "full"], &[("full/large", "file system full")]);
    expect(is_gone("full/large") && is_gone("a"), "mv left a file");
    expect_file("full/a", b"a", 0o644);
    let is_whole = path_stat("large").is_ok_and(|stat| stat.length == LARGE);
    expect(is_whole, "mv changed a file it could not move");
    unbind("full");

    make_file("g", b"new", 0o644);
    make_file("g.~old", b"old", 0o644);
    works("mv", &["g.~old", "g"]);
    expect_file("g", b"old", 0o644);
    expect(is_gone("g.~old"), "mv left what it moved back");
    ends_whole_when_interrupted("mv");

    let wrong: [&[&str]; 4] = [&[], &["large"], &["-z", "large", "c"], &["large", "e/f", "c"]];
    misused("mv", "file ... target", &wrong);
    expect(is_gone("c"), "mv made a file when it was used wrongly");
    leave("/tmp/mv");
    libr9::println!("mv: ok");
}

/// Expect the program `name`, run on `args`, to print `output` and nothing else.
#[track_caller]
fn prints(name: &str, args: &[&str], output: &str) {
    capture(&format!("/boot/bin/{name}"), args, b"").expect_ok(output);
}

/// More files than one read of a directory returns.
const MANY: usize = 300;

/// What `ls` lists, in which order, and how it shows it.
fn check_ls() {
    enter("/tmp/ls");
    make_dir("d");
    for name in ["b", "é", "a b", "Z"] {
        make_file(&format!("d/{name}"), b"x", 0o644);
        set_time(&format!("d/{name}"), 0);
    }
    make_dir("empty");

    let sorted = "d/Z\nd/a b\nd/b\nd/é\n";
    let reversed = "d/é\nd/b\nd/a b\nd/Z\n";
    let as_served = "d/b\nd/é\nd/a b\nd/Z\n";
    for (args, output) in [
        (&["d"][..], sorted),
        (&["d//"], sorted),
        (&["-t", "d"], sorted),
        (&["-muTQ", "d"], sorted),
        (&["-r", "d"], reversed),
        (&["-rt", "d"], reversed),
        (&["-n", "d"], as_served),
        (&["-nr", "d"], "d/Z\nd/a b\nd/é\nd/b\n"),
        (&["-p", "d", "d/b"], "Z\na b\nb\né\nb\n"),
        (&["empty", "d/b", "d", "/tmp/ls/"], &format!("d/b\n{sorted}/tmp/ls/d\n/tmp/ls/empty\n")),
        (&["-d", "empty", "d/", "d/b"], "empty\nd/\nd/b\n"),
        (&["-dp", "/", "/tmp/ls/d/"], "/\nd\n"),
        (&["-dF", "/", "d", "d/"], "/\nd/\nd/\n"),
        (&[], "d\nempty\n"),
        (&["."], "d\nempty\n"),
        (&["./"], "d\nempty\n"),
    ] {
        prints("ls", args, output);
    }
    let root = capture("/boot/bin/ls", &["-p", "/"], b"").output;
    expect(root.contains("tmp\n"), "ls did not list the root");
    prints("ls", &["/"], &root.lines().map(|name| format!("/{name}\n")).collect::<String>());
    check_ls_columns();

    capture("/boot/bin/ls", &["d/b", "none", "d"], b"").expect_error(
        &format!("d/b\n{sorted}"),
        "ls: none: file does not exist\n",
        NOT_FOUND,
    );
    fails("ls", &["-d", "none", ""], &[("none", NOT_FOUND), ("", "bad path")]);
    fails("ls", &["d/b/x"], &[("d/b/x", "not a directory")]);
    misused("ls", "[-dlmnpqrstuFQT] [name ...]", &[&["-z"], &["-lz", "d"]]);

    make_dir("many");
    let names: Vec<String> = (0..MANY).map(|at| format!("many/{at:03}\n")).collect();
    for name in names.iter().rev() {
        make_file(name.trim_end(), b"", 0o644);
    }
    prints("ls", &["many"], &names.concat());
    leave("/tmp/ls");
    libr9::println!("ls: ok");
}

/// The columns of `ls` and its `-F` marks, on files made for it in the directory `c`.
fn check_ls_columns() {
    make_dir("c");
    for (name, len, perm) in [("0", 0, 0o604), ("1", 1, 0o640), ("k", 1024, 0o711), ("l", 1025, 0)]
    {
        make_file(&format!("c/{name}"), &[0; 1025][..len], perm);
    }
    make_dir("c/m");
    make_file("-x", b"x", 0o001);
    for name in ["c/0", "c/1", "c/k", "c/l", "c/m", "c"] {
        set_time(name, 0);
    }

    prints("ls", &["-s", "c"], "   0 c/0\n   1 c/1\n   1 c/k\n   2 c/l\n   0 c/m\n");
    prints("ls", &["-F", "--", "-x"], "-x*\n");
    let dev = path_stat("c").map_or(0, |stat| stat.dev);
    let own = libr9::own_user().unwrap_or_else(|err| libr9::fail("/dev/user", err));
    let long =
        |mode, len, name| format!("{mode} M {dev} {own} {own} {len:>7} Jan  1 00:00 {name}\n");
    let lines = [
        long("--rw----r--", 0, "c/0"),
        long("--rw-r-----", 1, "c/1"),
        long("--rwx--x--x", 1024, "c/k*"),
        long("-----------", 1025, "c/l"),
        long("d-rwxr-xr-x", 0, "c/m/"),
    ];
    prints("ls", &["-lF", "c"], &lines.concat());
    prints("ls", &["-ld", "c"], &long("d-rwxr-xr-x", 0, "c"));

    let Ok(stat) = path_stat("c/m") else { libr9::exits("selftest: c/m is not there") };
    let qid = format!("({:016x} {} 80)", stat.qid.path, stat.qid.version);
    prints("ls", &["-dq", "c/m"], &format!("{qid} c/m\n"));
    let line = long("d-rwxr-xr-x", 0, "m");
    prints("ls", &["-dlpqs", "c/m"], &format!("   0 {qid} {line}"));
    capture("/boot/bin/rm", &["-r", "--", "c", "-x"], b"").expect_ok("");
}

/// The date `date` prints for a number of seconds, and for the time of the console's
/// device when it is given none, and what it refuses.
fn check_date() {
    for (args, output) in [
        (&["0"][..], "Thu Jan  1 00:00:00 GMT 1970\n"),
        (&["240598232"], "Tue Aug 16 16:50:32 GMT 1977\n"),
        (&["-u", "951782400"], "Tue Feb 29 00:00:00 GMT 2000\n"),
        (&["2147483648"], "Tue Jan 19 03:14:08 GMT 2038\n"),
        (&["4102444800"], "Fri Jan  1 00:00:00 GMT 2100\n"),
        (&["9223372036854775807"], "Sun Dec  4 15:30:07 GMT 292277026596\n"),
        (&["--", "5"], "Thu Jan  1 00:00:05 GMT 1970\n"),
        (&["-n", "-u", "5"], "5\n"),
        (&["-un", "5"], "5\n"),
    ] {
        prints("date", args, output);
    }

    let seconds = || {
        let seconds = libr9::file_number("/dev/time").map(u64::cast_signed);
        seconds.unwrap_or_else(|err| libr9::fail("/dev/time", err))
    };
    let before = seconds();
    let number = capture("/boot/bin/date", &["-n"], b"").output;
    let date = capture("/boot/bin/date", &[], b"").output;
    let mut since = before..=seconds();
    expect(since.any(|at| number == format!("{at}\n")), "date -n did not print the time");
    let mut since = before..=seconds();
    expect(since.any(|at| date == format!("{}\n", Date::from_seconds(at))), "date was wrong");

    let wrong: [&[&str]; 9] = [
        &["x"],
        &["5x"],
        &["+5"],
        &["-5"],
        &["--", "-5"],
        &[""],
        &["9223372036854775808"],
        &["1", "2"],
        &["-z"],
    ];
    misused("date", "[-un] [seconds]", &wrong);
    libr9::println!("date: ok");
}

/// The lines `grep` selects, how it prints them, the expressions it takes, and its
/// status.
fn check_grep() {
    const NONE: &str = "no matches";
    enter("/tmp/grep");
    make_file("a", b"one\ntwo\nThree *x\n", 0o644);
    make_file("b", b"-e\nfour\ntwo two\n\nlast one", 0o644);
    make_file("empty", b"", 0o644);
    make_file("pats", b"^t\n*e *\nur$", 0o644);
    make_file("bad", b"ok\n(\n", 0o644);
    make_file("blank", b"ok\n\n", 0o644);
    let long = "x".repeat(20_000);
    make_file("long", format!("{long}y\n{long}\n").as_bytes(), 0o644);

    for (args, output) in [
        (&["two", "a"][..], "two\n"),
        (&["two", "a", "b"], "a:two\nb:two two\n"),
        (&["-h", "two", "a", "b"], "two\ntwo two\n"),
        (&["-n", "two", "a"], "2:two\n"),
        (&["-n", "two", "a", "b"], "a:2:two\nb:3:two two\n"),
        (&["-hbn", "two", "a", "b"], "2:two\n3:two two\n"),
        (&["-c", "o", "b"], "3\n"),
        (&["-c", "T", "a", "b", "empty"], "a:1\nb:0\nempty:0\n"),
        (&["-ch", "T", "a", "b"], "1\n0\n"),
        (&["-l", "one|T", "a", "empty", "b"], "a\nb\n"),
        (&["-L", "T", "a", "empty", "b"], "empty\nb\n"),
        (&["-lL", "T", "a", "b"], "a\nb\n"),
        (&["-lcn", "o", "a"], "a\n"),
        (&["-v", "o", "a"], "Three *x\n"),
        (&["-vn", "o", "b"], "1:-e\n4:\n"),
        (&["-vc", "o", "b"], "2\n"),
        (&["-i", "^t", "a"], "two\nThree *x\n"),
        (&["-i", "[S-T]H", "a"], "Three *x\n"),
        (&["-s", "two", "a"], ""),
        (&["-snc", "two", "a", "b"], ""),
        (&["-e", "two", "-e", "^o", "a"], "one\ntwo\n"),
        (&["-f", "pats", "a", "b"], "a:two\na:Three *x\nb:four\nb:two two\n"),
        (&["-fpats", "-eone", "a"], "one\ntwo\nThree *x\n"),
        (&["one\n*e *", "a"], "one\nThree *x\n"),
        (&["-e", "-e", "b"], "-e\n"),
        (&["--", "-e", "b"], "-e\n"),
        (&["**x", "a"], "Three *x\n"),
        (&["one$", "b"], "last one\n"),
        (&["^one", "a", "b"], "a:one\n"),
        (&["^$", "b"], "\n"),
        (&["^[^a-n]", "a"], "one\ntwo\nThree *x\n"),
        (&["(two ?)+$", "b"], "two two\n"),
        (&["-c", "^x*$", "long"], "1\n"),
    ] {
        prints("grep", args, output);
    }
    for (args, output) in [
        (&["zero", "a", "b"][..], ""),
        (&["-c", "zero", "a", "b"], "a:0\nb:0\n"),
        (&["-l", "zero", "a"], ""),
        (&["-L", "zero", "a"], "a\n"),
        (&["-s", "zero", "a"], ""),
        (&["-v", ".*", "a"], ""),
    ] {
        capture(GREP, args, b"").expect_error(output, "", NONE);
    }
    check_grep_input();
    check_grep_errors();
    leave("/tmp/grep");
    libr9::println!("grep: ok");
}

const GREP: &str = "/boot/bin/grep";

/// What `grep` does with standard input.
fn check_grep_input() {
    let input = b"one\ntwo\none more";
    capture(GREP, &["one"], input).expect_ok("one\none more\n");
    capture(GREP, &["-n", "one"], input).expect_ok("1:one\n3:one more\n");
    capture(GREP, &["-c", "one"], input).expect_ok("2\n");
    capture(GREP, &["-l", "one"], input).expect_ok("stdin\n");
    capture(GREP, &["one"], b"").expect_error("", "", "no matches");
}

/// What `grep` reports, and what it goes on after.
fn check_grep_errors() {
    let missing = "grep: none: file does not exist\n";
    let found = "a:two\nb:two two\n";
    capture(GREP, &["two", "a", "none", "b"], b"").expect_error(found, missing, NOT_FOUND);
    capture(GREP, &["zero", "none"], b"").expect_error("", missing, NOT_FOUND);
    capture(GREP, &["-s", "two", "a", "none", "b"], b"").expect_error("", "", NOT_FOUND);
    fails("grep", &["-f", "none", "a"], &[("none", NOT_FOUND)]);
    fails("grep", &["-f", "bad", "a"], &[("bad:2", "unmatched (")]);
    fails("grep", &["-f", "blank", "a"], &[("blank:2", "empty pattern")]);
    capture(GREP, &["-s", "-f", "bad", "a"], b"").expect_error("", "", "unmatched (");

    for (pattern, error) in [
        ("(", "unmatched ("),
        ("a|*", "missing operand"),
        ("*", "empty pattern"),
        ("", "empty pattern"),
        ("a\n)", "unmatched )"),
        ("[b-a]", "descending range"),
    ] {
        capture(GREP, &[pattern, "a"], b"").expect_error("", &format!("grep: {error}\n"), error);
        capture(GREP, &["-s", pattern, "a"], b"").expect_error("", "", error);
    }
    capture(GREP, &["-f", "empty", "a"], b"").expect_error(
        "",
        "grep: empty pattern\n",
        "empty pattern",
    );
    let synopsis = "[-bchiLlnsv] [-e pattern] [-f file] [pattern] [file ...]";
    misused("grep", synopsis, &[&[], &["-n"], &["-s"], &["-z", "a"], &["-e"], &["-f"]]);
}

const SED: &str = "/boot/bin/sed";

/// What `sed` does with its flags, its files and standard input.  The commands of its
/// scripts are tested with the `sed` crate.
fn check_sed() {
    enter("/tmp/sed");
    make_file("a", b"one\ntwo\nthree\n", 0o644);
    make_file("b", b"four\n\nfive", 0o644);
    make_file("empty", b"", 0o644);
    make_file("script", b"/two/i\\\n\\ new\n$a\\\nend\n", 0o644);
    make_file("blank", b"\n\nz\n", 0o644);
    let long = "xy".repeat(10_000);
    make_file("long", format!("{long}\n{long}").as_bytes(), 0o644);

    for (args, output) in [
        (&["2p", "a"][..], "one\ntwo\ntwo\nthree\n"),
        (&["-n", "2,3p", "a"], "two\nthree\n"),
        (&["-n", "/o$/=", "a"], "2\n"),
        (&["s/e/<&>/", "a"], "on<e>\ntwo\nthr<e>e\n"),
        (&["-g", "s/e/3/", "a"], "on3\ntwo\nthr33\n"),
        (&["-gn", "s/e/3/p", "a"], "on3\nthr33\n"),
        (&["y/ow/OW/;2q", "a"], "One\ntWO\n"),
        (&["2,3c\\\ngone", "a"], "one\ngone\n"),
        (&["-n", "$!{n;p;}", "a"], "two\n"),
        (&["-f", "script", "a"], "one\n new\ntwo\nthree\nend\n"),
        (&["-e", "s/o/a/", "-fscript", "-es/a/b/", "a"], "bne\ntwb\nthree\nend\n"),
        (&["-e", "1a\\", "-e", "p", "a"], "one\np\ntwo\nthree\n"),
        (&["-f", "empty", "a"], "one\ntwo\nthree\n"),
        (&["-n", "-e", "4,$p", "a", "b"], "four\n\nfive\n"),
        (&["-n", "$=;$p", "b", "a", "empty"], "6\nthree\n"),
        (&["-n", "$p", "b"], "five\n"),
        (&["-n", "$s/x.*y$/ok/p", "long"], "ok\n"),
        (&["1!G;h;$!d", "a"], "three\ntwo\none\n"),
        (&["-n", "$!{h;d;};x;p", "a"], "two\n"),
        (&["$!N;s/^t.*\\n/>&/;P;D", "a", "b"], "one\n>two\n>three\nfour\n\nfive\n"),
        (&["$!N;2,3c\\\ngone", "a", "b"], "gone\nthree\nfour\n\nfive\n"),
        (&["$!N;s/\\n/+/", "a", "b"], "one+two\nthree+four\n+five\n"),
        (&[":a;N;$!ba;s/\\n/,/g", "a"], "one,two,three\n"),
        (&["$!{:a;N;$!ba};s/\\n/,/g", "a"], "one,two,three\n"),
        (&["-e", ":a", "-e", "s/e(-*)$/-\\1/;ta", "a"], "on-\ntwo\nthr--\n"),
        (&["-n", "s/o/0/;t\np", "a"], "three\n"),
        (&["-e", "1r b", "-e", "$r none", "a"], "one\nfour\n\nfivetwo\nthree\n"),
        (&["-e", "1r empty", "-e", "1a\\", "-e", "x", "a"], "one\nx\ntwo\nthree\n"),
        (&["r /tmp", "a"], "one\ntwo\nthree\n"),
        (&["w /dev/null", "a"], "one\ntwo\nthree\n"),
        (&["-n", "$r long", "a"], &format!("{long}\n{long}")),
    ] {
        prints("sed", args, output);
    }
    check_sed_writes();
    capture(SED, &["$s/$/!/"], b"one\n\ntwo").expect_ok("one\n\ntwo!\n");
    capture(SED, &["-n", "p"], b"").expect_ok("");
    check_sed_errors();
    leave("/tmp/sed");
    libr9::println!("sed: ok");
}

/// The files that `sed` writes.
fn check_sed_writes() {
    make_file("old", b"old\n", 0o644);
    let script = ["-n", "-e", "/o$/w old", "-e", "s/e/3/gw new", "-e", "9w none"];
    capture(SED, &[&script[..], &["a", "b"]].concat(), b"").expect_ok("");
    expect(read_file("old") == b"two\n", "sed wrote a file wrong");
    expect(read_file("new") == b"on3\nthr33\nfiv3\n", "sed wrote a file wrong");
    expect(read_file("none") == b"", "sed did not create a file");
    prints(
        "sed",
        &["-e", "w new", "-e", "r new", "a"],
        "one\none\ntwo\none\ntwo\nthree\none\ntwo\nthree\n",
    );
    works("rm", &["old", "new", "none"]);

    fails("sed", &["w none/x", "a"], &[("none/x", NOT_FOUND)]);
    capture(SED, &["-e", "w old", "-e", "bx", "a"], b"").expect_error(
        "",
        "sed: line 2: undefined label: x\n",
        "undefined label: x",
    );
    expect(is_gone("old"), "sed created a file for a wrong script");
}

/// What `sed` reports, and what it goes on after.
fn check_sed_errors() {
    let missing = "sed: none: file does not exist\n";
    let last = "one\ntwo\nfour\n\nfive!\n";
    let args = ["3d;$s/$/!/", "a", "none", "b", "none"];
    capture(SED, &args, b"").expect_error(last, &missing.repeat(2), NOT_FOUND);
    capture(SED, &["p", "none"], b"").expect_error("", missing, NOT_FOUND);
    fails("sed", &["-f", "none", "a"], &[("none", NOT_FOUND)]);

    for (args, line, error) in [
        (&["z", "a"][..], "", "unknown function: z"),
        (&["s/(/x/", "a"], "", "unmatched ("),
        (&["r", "a"], "", "missing blank and file name after r"),
        (&["b # x", "a"], "", "undefined label: # x"),
        (&["-e", "p", "-e", "{", "a"], "line 2: ", "unmatched {"),
        (&["-f", "blank", "a"], "line 3: ", "unknown function: z"),
        (&["-f", "script", "-e", "1,2q", "a"], "line 5: ", "extra address for q"),
    ] {
        capture(SED, args, b"").expect_error("", &format!("sed: {line}{error}\n"), error);
    }
    let synopsis = "[-gn] [-e script] [-f sfile] [file ...]";
    misused("sed", synopsis, &[&[], &["-n"], &["-z", "p"], &["-e"], &["-f"]]);
}

const ED: &str = "/boot/bin/ed";

/// Sessions of `ed`: its files, its flags, the shell, and how it ends.  Its commands are
/// tested with the `ed` crate.
fn check_ed() {
    enter("/tmp/ed");
    let long = "xy".repeat(10_000);
    make_file("long", format!("{long}\n").as_bytes(), 0o644);
    make_file("part", b"one\ntw\0o\nlost", 0o644);

    for (args, typed, output) in [
        (&[][..], "a\none\ntwo\nthree\n.\nw a\nq\n", "14\n"),
        (&["a"], "p\n,n\n/w/s/o/0/p\nw\nq\n", "14\nthree\n1\tone\n2\ttwo\n3\tthree\ntw0\n14\n"),
        (&["-", "a"], "g/e/s//E/\\\n.W b\nr b\n,p\nw a\nq\n", "onE\ntw0\nthrEe\nonE\nthrEe\n"),
        (&["none"], "f\na\nx\n.\nw\n", "?none\nnone\n2\n"),
        (&["/tmp"], "=\n", "?/tmp\n0\n"),
        (&["none/x"], "w\nW\n", "?none/x\n?none/x\n?none/x\n"),
        (&["part"], ",p\nw\n", "12\none\ntwo\nlost\n13\n"),
        (&["long"], "s/x/z/g\nw new\n", "20001\n20001\n"),
        (&["b"], "!echo x\n$p\n", "10\n?\nthrEe\n"),
        (&["b"], "d\nq\nz\nq\nq\np\n", "10\n?\n?\n?\n"),
        (&["-", "b"], "2d\nQ\n", ""),
        (&["b"], "$l", "10\nthrEe\n"),
    ] {
        capture(ED, args, typed.as_bytes()).expect_ok(output);
    }
    expect_file("a", b"onE\ntw0\nthrEe\nonE\nthrEe\n", 0o666);
    expect(read_file("b") == b"onE\nthrEe\n", "ed wrote a file wrong");
    expect(read_file("none") == b"x\n", "ed wrote a file wrong");
    expect(read_file("part") == b"one\ntwo\nlost\n", "ed wrote a file wrong");
    let new = format!("{}\n", long.replace('x', "z"));
    expect(read_file("new") == new.as_bytes(), "ed wrote a file wrong");

    capture(ED, &["-o"], b"a\none\n.\np\nw\n").expect_error("one\n", "one\n4\n", "");
    capture(ED, &["-", "-o", "b"], b"1p\n1w /fd/1\n").expect_error("onE\n", "onE\n", "");
    let lost = "buffer not written";
    capture(ED, &["b"], b"1d\nq\n").expect_error("10\n?\n", &format!("ed: {lost}\n"), lost);
    capture(ED, &["-"], b"a\nx").expect_error("", &format!("ed: {lost}\n"), lost);
    check_ed_interrupt();
    misused("ed", "[-] [-o] [file]", &[&["-x"], &["a", "b"]]);
    leave("/tmp/ed");
    libr9::println!("ed: ok");
}

/// An interrupt that comes while `ed` waits for a line ends input mode and not `ed`.
fn check_ed_interrupt() {
    fn wrong<T>(err: libr9::Error) -> T {
        libr9::fail("ed", err)
    }
    let pipe = || File::pipe().unwrap_or_else(wrong);
    let ((input, child_input), (output, child_output)) = (pipe(), pipe());
    let pid = match libr9::fork(libr9::RFPROC | libr9::RFFDG).unwrap_or_else(wrong) {
        Forked::Child => {
            let moved = child_input.dup_to(0).and_then(|()| child_output.dup_to(1));
            moved.unwrap_or_else(wrong);
            drop((input, output, child_input, child_output));
            libr9::exec(ED, &["-", "b"]);
            libr9::fail("exec", libr9::last_error())
        }
        Forked::Parent(pid) => pid,
    };
    drop((child_input, child_output));
    let answers = |typed: &[u8], expected: &[u8]| {
        input.write(typed).unwrap_or_else(wrong);
        let mut answer = Vec::new();
        while answer.len() < expected.len() {
            let mut piece = [0; 64];
            match output.read(&mut piece).unwrap_or_else(wrong) {
                0 => break,
                len => answer.extend_from_slice(&piece[..len]),
            }
        }
        expect(answer == expected, "ed gave a wrong answer around an interrupt");
    };
    answers(b"=\na\nx\n", b"2\n");
    wait_asleep(pid);
    let note = File::open(&format!("/proc/{pid}/note"), libr9::OWRITE);
    note.and_then(|note| note.write(b"interrupt")).unwrap_or_else(wrong);
    answers(b"", b"?\n");
    answers(b"n\nQ\n", b"3\tx\n");
    expect(libr9::wait().is_ok_and(|ended| ended.status.is_empty()), "ed did not end well");
}
