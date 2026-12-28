//! The checks of the file commands, one function for each.  Each works in `/tmp`,
//! leaves nothing there, and prints a line when its command is well.

use crate::harness::{capture, expect, read_file, remove_all, write_file};

/// Run every check.
pub fn check() {
    check_wc();
    check_mkdir();
    check_rm();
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

/// What `rm` removes, what it refuses, and what `-f` and `-r` do.
fn check_rm() {
    const RM: &str = "/boot/bin/rm";
    const A: &str = "/tmp/rm-a";
    const B: &str = "/tmp/rm-b";
    const NONE: &str = "/tmp/rm-none";
    const DIR: &str = "/tmp/rm-dir";
    const FILE: &str = "/tmp/rm-dir/one";
    const TREE: &str = "/tmp/rm-tree";
    const DEEP: &str = "/tmp/rm-tree/one/two/three";
    let made = |path| {
        let dir = libr9::create(path, libr9::OREAD, libr9::DMDIR | 0o755);
        expect(dir.is_some_and(libr9::close), "rm's check could not make a directory");
    };
    let gone = |path| libr9::path_stat(path).is_err_and(|err| err.is_not_found());

    write_file(A, b"a");
    capture(RM, &[A], b"").expect_ok("");
    expect(gone(A), "rm left the file");
    write_file(A, b"a");
    write_file(B, b"b");
    capture(RM, &[A, B], b"").expect_ok("");
    expect(gone(A) && gone(B), "rm left the two files");

    write_file(A, b"a");
    let missing = "rm: /tmp/rm-none: file does not exist\n";
    capture(RM, &[NONE, A], b"").expect_error("", missing, "file does not exist");
    expect(gone(A), "rm stopped at the missing file");
    capture(RM, &["-f", NONE], b"").expect_ok("");

    made(DIR);
    capture(RM, &[DIR], b"").expect_ok("");
    expect(gone(DIR), "rm left the empty directory");
    made(DIR);
    write_file(FILE, b"x");
    let errors = "rm: /tmp/rm-dir: directory not empty\n";
    capture(RM, &[DIR], b"").expect_error("", errors, "directory not empty");
    capture(RM, &["-f", DIR], b"").expect_error("", errors, "directory not empty");

    made(TREE);
    made("/tmp/rm-tree/one");
    made("/tmp/rm-tree/one/two");
    made(DEEP);
    write_file("/tmp/rm-tree/f1", b"1");
    write_file("/tmp/rm-tree/one/f2", b"2");
    write_file("/tmp/rm-tree/one/two/f3", b"3");
    write_file("/tmp/rm-tree/one/two/three/f4", b"4");
    capture(RM, &["-r", TREE], b"").expect_ok("");
    expect(gone(TREE), "rm -r left the tree");

    write_file(B, b"b");
    capture(RM, &["-r", B], b"").expect_ok("");
    expect(gone(B), "rm -r left the plain file");

    let usage = "usage: rm [-fr] file ...\n";
    let wrong: [&[&str]; 2] = [&[], &["-z", A]];
    for args in wrong {
        capture(RM, args, b"").expect_error("", usage, "usage");
    }

    remove_all(&[FILE, DIR]);
    libr9::println!("rm: ok");
}
