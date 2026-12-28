//! The checks of the file commands, one function for each.  Each works in `/tmp`,
//! leaves nothing there, and prints a line when its command is well.

use alloc::{format, string::String, vec::Vec};

use libr9::{File, OwnedStat, Stat, path_stat};

use crate::harness::{capture, expect, read_file, remove_all, write_file};

/// Run every check.
pub fn check() {
    check_wc();
    check_mkdir();
    check_rm();
    check_cp();
    check_mv();
    check_ls();
    check_date();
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

/// Make the directory `dir` and work there, so that names in it are short.
fn enter(dir: &str) {
    make_dir(dir);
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

    make_large();
    fails("cp", &["large", "new", "full"], &[("full/large", "file system full")]);
    let is_part = |stat: OwnedStat| stat.length > 0 && stat.length < LARGE;
    expect(path_stat("full/large").is_ok_and(is_part), "cp did not leave the part it wrote");
    expect_file("full/new", b"new", 0o640);
    unbind("full");

    let wrong: [&[&str]; 5] = [&[], &["-x"], &["a"], &["-g", "a", "c"], &["a", "b", "c"]];
    misused("cp", "[-x] file ... target", &wrong);
    expect(is_gone("c"), "cp made a file when it was used wrongly");
    leave("/tmp/cp");
    libr9::println!("cp: ok");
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
    let faults = [("b", "removed but not replaced"), ("a", "unsupported")];
    fails("mv", &["a", "b"], &faults);
    unbind("a");
    expect_file("a", b"a", 0o644);

    make_large();
    fails("mv", &["large", "a", "full"], &[("full/large", "file system full")]);
    expect(is_gone("full/large") && is_gone("a"), "mv left a file");
    expect_file("full/a", b"a", 0o644);
    let is_whole = path_stat("large").is_ok_and(|stat| stat.length == LARGE);
    expect(is_whole, "mv changed a file it could not move");
    unbind("full");

    let wrong: [&[&str]; 4] = [&[], &["large"], &["-z", "large", "c"], &["large", "e/f", "c"]];
    misused("mv", "file ... target", &wrong);
    expect(is_gone("c"), "mv made a file when it was used wrongly");
    leave("/tmp/mv");
    libr9::println!("mv: ok");
}

/// What `ls` lists and how it names what it lists, the order it puts them in, the
/// columns before the name, and what it says of a file that is not there.
fn check_ls() {
    const LS: &str = "/boot/bin/ls";
    enter("/tmp/ls");
    make_dir("d");
    make_file("d/one", b"one", 0o644);
    make_file("d/two", b"two", 0o644);
    make_file("d/three", b"three", 0o644);
    make_dir("g");
    make_dir("g/s");
    make_file("g/x", b"x", 0o755);
    make_file("f", b"hello", 0o640);
    make_file("empty", b"", 0o644);

    capture(LS, &["d"], b"").expect_ok("d/one\nd/three\nd/two\n");
    capture(LS, &["-p", "d"], b"").expect_ok("one\nthree\ntwo\n");
    capture(LS, &["-r", "d"], b"").expect_ok("d/two\nd/three\nd/one\n");

    let named = capture(LS, &["-n", "d"], b"");
    let mut names: Vec<&str> = named.output.lines().collect();
    names.sort();
    let is_right = named.status.is_empty()
        && named.errors.is_empty()
        && names == ["d/one", "d/three", "d/two"];
    expect(is_right, "ls -n listed the wrong names");

    capture(LS, &["f"], b"").expect_ok("f\n");
    capture(LS, &["-d", "d"], b"").expect_ok("d\n");
    capture(LS, &["f", "none", "d"], b"").expect_error(
        "f\nd/one\nd/three\nd/two\n",
        "ls: none: file does not exist\n",
        "file does not exist",
    );
    capture(LS, &["-F", "g"], b"").expect_ok("g/s/\ng/x*\n");
    capture(LS, &["-l", "f"], b"").expect_ok("--rw-r----- M 6 none none       5 Jan  1 00:00 f\n");
    capture(LS, &["-s", "f"], b"").expect_ok("   1 f\n");
    capture(LS, &["-s", "empty"], b"").expect_ok("   0 empty\n");

    let ran = capture(LS, &["-q", "f"], b"");
    let bytes = ran.output.as_bytes();
    let is_shaped = bytes.len() == 26
        && bytes[0] == b'('
        && bytes[17..] == *b" 1 00) f\n"
        && bytes[1..17].iter().all(|&byte| byte.is_ascii_hexdigit());
    expect(
        is_shaped && ran.status.is_empty() && ran.errors.is_empty(),
        "ls -q gave the wrong shape",
    );

    capture(LS, &["-z"], b"").expect_error("", "usage: ls [-dlmnpqrstuFQT] [name ...]\n", "usage");
    leave("/tmp/ls");
    libr9::println!("ls: ok");
}

/// What `date` prints for the seconds it is given, the seconds since boot it takes
/// for itself when none are given, and how it refuses a wrong command line.
fn check_date() {
    const DATE: &str = "/boot/bin/date";

    capture(DATE, &["0"], b"").expect_ok("Thu Jan  1 00:00:00 GMT 1970\n");
    capture(DATE, &["240598232"], b"").expect_ok("Tue Aug 16 16:50:32 GMT 1977\n");
    capture(DATE, &["-u", "951782400"], b"").expect_ok("Tue Feb 29 00:00:00 GMT 2000\n");
    capture(DATE, &["-n", "12345"], b"").expect_ok("12345\n");

    let seconds = capture(DATE, &["-n"], b"");
    let is_number = seconds.output.trim().parse::<i64>().is_ok_and(|n| n < 100_000);
    expect(
        is_number && seconds.status.is_empty() && seconds.errors.is_empty(),
        "date -n did not print the seconds since boot",
    );

    let now = capture(DATE, &[], b"");
    let line = now.output.as_bytes();
    let is_boot = line.len() == 29 && line.ends_with(b"GMT 1970\n");
    expect(
        is_boot && now.status.is_empty() && now.errors.is_empty(),
        "date did not print the boot date",
    );

    let wrong: [&[&str]; 4] = [&["x"], &["-5"], &["1", "2"], &["-z"]];
    for args in wrong {
        capture(DATE, args, b"").expect_error("", "usage: date [-un] [seconds]\n", "usage");
    }

    libr9::println!("date: ok");
}
