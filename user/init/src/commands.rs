//! The checks of the file commands, one function for each.  Each works in `/tmp`,
//! leaves nothing there, and prints a line when its command is well.

use crate::harness::{capture, expect, read_file, remove_all, write_file};

/// Run every check.
pub fn check() {
    check_wc();
    check_mkdir();
    check_rm();
    check_cp();
    check_mv();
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

/// What `cp` copies, what it keeps, and what it refuses.
fn check_cp() {
    const CP: &str = "/boot/bin/cp";
    const SRC1: &str = "/tmp/cp-src1";
    const DST1: &str = "/tmp/cp-dst1";
    const SRC2: &str = "/tmp/cp-src2";
    const DST2: &str = "/tmp/cp-dst2";
    const S1: &str = "/tmp/cp-s1";
    const S2: &str = "/tmp/cp-s2";
    const DIR: &str = "/tmp/cp-dir";
    const GOOD: &str = "/tmp/cp-good";
    const NONE: &str = "/tmp/cp-none";
    const DIR2: &str = "/tmp/cp-dir2";
    const SELF: &str = "/tmp/cp-self";
    const XS: &str = "/tmp/cp-xs";
    const XD: &str = "/tmp/cp-xd";
    let file = |path: &str, data: &[u8], perm: u32| {
        let made = libr9::File::create(path, libr9::OWRITE, perm).and_then(|file| {
            file.write(data)?;
            file.close()
        });
        made.unwrap_or_else(|err| libr9::fail(path, err));
    };
    let dir = |path: &str| {
        let made = libr9::create(path, libr9::OREAD, libr9::DMDIR | 0o755);
        expect(made.is_some_and(libr9::close), "cp's check could not make a directory");
    };
    let mode = |path: &str| libr9::path_stat(path).map(|stat| stat.mode & 0o777).unwrap_or(0);

    let mut data = [0u8; 20_000];
    for (byte, slot) in data.iter_mut().enumerate() {
        *slot = (byte % 251) as u8;
    }
    file(SRC1, &data, 0o600);
    capture(CP, &[SRC1, DST1], b"").expect_ok("");
    expect(read_file(DST1) == data, "cp did not copy the bytes");
    expect(mode(DST1) == 0o600, "cp did not give the copy the source's mode");

    file(SRC2, b"new", 0o600);
    file(DST2, b"old", 0o755);
    capture(CP, &[SRC2, DST2], b"").expect_ok("");
    expect(read_file(DST2) == b"new", "cp did not replace the contents");
    expect(mode(DST2) == 0o755, "cp changed the mode of an existing file");

    file(S1, b"one", 0o644);
    file(S2, b"two", 0o644);
    dir(DIR);
    capture(CP, &[S1, S2, DIR], b"").expect_ok("");
    expect(
        read_file("/tmp/cp-dir/cp-s1") == b"one",
        "cp did not copy the first file into the directory",
    );
    expect(
        read_file("/tmp/cp-dir/cp-s2") == b"two",
        "cp did not copy the second file into the directory",
    );

    file(GOOD, b"good", 0o644);
    let missing = "cp: /tmp/cp-none: file does not exist\n";
    capture(CP, &[NONE, GOOD, DIR], b"").expect_error("", missing, "file does not exist");
    expect(read_file("/tmp/cp-dir/cp-good") == b"good", "cp stopped at the missing file");

    dir(DIR2);
    let is_dir = "cp: /tmp/cp-dir2: is a directory\n";
    capture(CP, &[DIR2, DST1], b"").expect_error("", is_dir, "is a directory");

    file(SELF, b"keep", 0o644);
    let same = "cp: /tmp/cp-self: cannot copy a file onto itself\n";
    capture(CP, &[SELF, SELF], b"").expect_error("", same, "cannot copy a file onto itself");
    capture(CP, &[SELF, "/tmp/./cp-self"], b"").expect_error(
        "",
        same,
        "cannot copy a file onto itself",
    );
    expect(read_file(SELF) == b"keep", "cp emptied a file it was copying onto itself");

    file(XS, b"x", 0o600);
    file(XD, b"y", 0o755);
    capture(CP, &["-x", XS, XD], b"").expect_ok("");
    expect(read_file(XD) == b"x", "cp -x did not copy the contents");
    expect(mode(XD) == 0o600, "cp -x did not set the mode from the source");

    let usage = "usage: cp [-x] file1 file2 | cp [-x] file ... directory\n";
    let wrong: [&[&str]; 4] = [&[SRC1], &["-g", SRC1, DST1], &[SRC1, DST1, SRC1], &["-x"]];
    for args in wrong {
        capture(CP, args, b"").expect_error("", usage, "usage");
    }

    remove_all(&[
        SRC1,
        DST1,
        SRC2,
        DST2,
        S1,
        S2,
        "/tmp/cp-dir/cp-s1",
        "/tmp/cp-dir/cp-s2",
        "/tmp/cp-dir/cp-good",
        GOOD,
        SELF,
        XS,
        XD,
        DIR,
        DIR2,
    ]);
    libr9::println!("cp: ok");
}

/// What `mv` renames, moves across directories, and refuses.
fn check_mv() {
    const MV: &str = "/boot/bin/mv";
    const A: &str = "/tmp/mv-a";
    const B: &str = "/tmp/mv-b";
    const F: &str = "/tmp/mv-a/f";
    const G: &str = "/tmp/mv-a/g";
    const H: &str = "/tmp/mv-a/h";
    const D: &str = "/tmp/mv-a/d";
    const INNER: &str = "/tmp/mv-a/d/inner";
    const E: &str = "/tmp/mv-a/e";
    const DIR: &str = "/tmp/mv-dir";
    const S1: &str = "/tmp/mv-s1";
    const S2: &str = "/tmp/mv-s2";
    const NONE: &str = "/tmp/mv-none";
    const GOOD: &str = "/tmp/mv-good";
    const SELF: &str = "/tmp/mv-self";
    let file = |path: &str, data: &[u8], perm: u32| {
        let made = libr9::File::create(path, libr9::OWRITE, perm).and_then(|file| {
            file.write(data)?;
            file.close()
        });
        made.unwrap_or_else(|err| libr9::fail(path, err));
    };
    let dir = |path: &str| {
        let made = libr9::create(path, libr9::OREAD, libr9::DMDIR | 0o755);
        expect(made.is_some_and(libr9::close), "mv's check could not make a directory");
    };
    let gone = |path: &str| libr9::path_stat(path).is_err_and(|err| err.is_not_found());
    let mode = |path: &str| libr9::path_stat(path).map(|stat| stat.mode & 0o777).unwrap_or(0);

    dir(A);
    dir(B);
    file(F, b"one", 0o644);
    capture(MV, &[F, G], b"").expect_ok("");
    expect(gone(F) && read_file(G) == b"one", "mv did not rename in one directory");
    file(H, b"old", 0o644);
    capture(MV, &[G, H], b"").expect_ok("");
    expect(gone(G) && read_file(H) == b"one", "mv did not rename onto an existing file");

    dir(D);
    write_file(INNER, b"in");
    capture(MV, &[D, E], b"").expect_ok("");
    let is_dir = libr9::path_stat(E).is_ok_and(|stat| stat.is_dir());
    expect(
        gone(D) && is_dir && read_file("/tmp/mv-a/e/inner") == b"in",
        "mv did not rename a directory in place with its contents",
    );

    file(F, b"two", 0o600);
    capture(MV, &[F, "/tmp/mv-b/g"], b"").expect_ok("");
    expect(
        gone(F) && read_file("/tmp/mv-b/g") == b"two" && mode("/tmp/mv-b/g") == 0o600,
        "mv did not move a file across directories",
    );

    file(S1, b"s1", 0o644);
    dir(DIR);
    capture(MV, &[S1, DIR], b"").expect_ok("");
    expect(
        gone(S1) && read_file("/tmp/mv-dir/mv-s1") == b"s1",
        "mv did not move a file into a directory",
    );
    file(S1, b"a", 0o644);
    file(S2, b"b", 0o644);
    capture(MV, &[S1, S2, DIR], b"").expect_ok("");
    expect(
        gone(S1)
            && gone(S2)
            && read_file("/tmp/mv-dir/mv-s1") == b"a"
            && read_file("/tmp/mv-dir/mv-s2") == b"b",
        "mv did not move two files into a directory",
    );

    file(GOOD, b"good", 0o644);
    let missing = "mv: /tmp/mv-none: file does not exist\n";
    capture(MV, &[NONE, GOOD, DIR], b"").expect_error("", missing, "file does not exist");
    expect(read_file("/tmp/mv-dir/mv-good") == b"good", "mv stopped at the missing file");

    dir("/tmp/mv-x");
    dir(D);
    let across = "mv: /tmp/mv-a/d: cannot move a directory to another directory\n";
    capture(MV, &[D, "/tmp/mv-x"], b"").expect_error(
        "",
        across,
        "cannot move a directory to another directory",
    );
    expect(
        libr9::path_stat(D).is_ok_and(|stat| stat.is_dir()),
        "mv moved a directory across directories",
    );

    file(SELF, b"keep", 0o644);
    let same = "mv: /tmp/mv-self: cannot move a file onto itself\n";
    capture(MV, &[SELF, SELF], b"").expect_error("", same, "cannot move a file onto itself");
    capture(MV, &[SELF, "/tmp/./mv-self"], b"").expect_error(
        "",
        same,
        "cannot move a file onto itself",
    );
    expect(read_file(SELF) == b"keep", "mv changed a file it was moving onto itself");

    let usage = "usage: mv file ... target\n";
    let wrong: [&[&str]; 4] = [&[S1], &["-z", S1, S2], &[S1, S2, S1], &[]];
    for args in wrong {
        capture(MV, args, b"").expect_error("", usage, "usage");
    }

    remove_all(&[
        "/tmp/mv-a/e/inner",
        H,
        SELF,
        "/tmp/mv-dir/mv-s1",
        "/tmp/mv-dir/mv-s2",
        "/tmp/mv-dir/mv-good",
        "/tmp/mv-b/g",
        E,
        D,
        "/tmp/mv-x",
        DIR,
        B,
        A,
    ]);
    libr9::println!("mv: ok");
}
