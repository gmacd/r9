//! The checks of `diskfs`, the file server of a disk, on a file in `/tmp` that stands for
//! one.  Each prints a line, and nothing is left.

use alloc::{format, vec};

use libr9::{File, Stat, path_stat};

use crate::commands;
use crate::harness::{capture, expect, read_file, remove_all, write_file};

const DISKFS: &str = "/boot/bin/diskfs";

/// The file that is the disk.
const IMAGE: &str = "/tmp/image";

/// The bytes of a block.
const BLOCK: usize = 4096;

/// The bytes of the disk.
const SIZE: u64 = 1024 * 1024;

/// Run every check.
pub fn check() {
    check_format();
    check_serve();
    check_commands();
    check_repair();
    remove_all(&[IMAGE]);
}

/// Expect `diskfs` with `args` to fail with `error` and print `errors` before that.
#[track_caller]
fn fails(args: &[&str], errors: &str, error: &str) {
    let errors = format!("{errors}diskfs: {IMAGE}: {error}\n");
    capture(DISKFS, args, b"").expect_error("", &errors, error);
}

/// A disk is formatted when it has no file system, or when that is forced.
fn check_format() {
    write_file(IMAGE, b"");
    fails(&["-f", IMAGE], "", "disk too small");
    let size = Stat { length: SIZE, ..Stat::unchanged() };
    libr9::path_wstat(IMAGE, &size).unwrap_or_else(|err| libr9::fail(IMAGE, err));
    fails(&[IMAGE], "", "not a file system");
    capture(DISKFS, &["-f", IMAGE], b"").expect_ok("");
    fails(&["-f", IMAGE], "", "has a file system already: -F replaces it");
    capture(DISKFS, &["-F", IMAGE], b"").expect_ok("");
    for args in [&[][..], &["-f"], &["-r", "-f", IMAGE], &["-s"], &[IMAGE, IMAGE]] {
        let errors = "usage: diskfs [-r] [-s name] file | diskfs -f|-F file\n";
        capture(DISKFS, args, b"").expect_error("", errors, "usage");
    }
    libr9::println!("diskfs: format ok");
}

/// Start a server with `args` and mount what it posts as `name` on `/mnt`, with the post
/// removed, so that it ends when it is unmounted.
#[track_caller]
fn mount(args: &[&str], name: &str) {
    capture(DISKFS, args, b"").expect_ok("");
    let post = format!("/srv/{name}");
    capture("/boot/bin/mount", &["-c", &post, "/mnt"], b"").expect_ok("");
    remove_all(&[&post]);
}

/// Unmount the disk and wait until its server has ended.
#[track_caller]
fn unmount() {
    capture("/boot/bin/unmount", &["/mnt"], b"").expect_ok("");
    let is_served = || {
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        processes.iter().any(|process| process.name == "diskfs")
    };
    while is_served() {
        libr9::sleep(1);
    }
}

/// What is written is there after the server has ended and another has checked the disk,
/// with its time.
fn check_serve() {
    let data = vec![7; 60_000];
    let old = Stat { mtime: 240_598_232, ..Stat::unchanged() };
    mount(&[IMAGE], "tmpimage");
    write_file("/mnt/large", &data);
    write_file("/mnt/old", b"old");
    write_file("/mnt/gone", b"gone");
    libr9::path_wstat("/mnt/old", &old).unwrap_or_else(|err| libr9::fail("/mnt/old", err));
    remove_all(&["/mnt/gone"]);
    unmount();
    mount(&["-s", "disk", IMAGE], "disk");
    expect(read_file("/mnt/large") == data, "a file on a disk read back wrong");
    let is_right =
        path_stat("/mnt/old").is_ok_and(|stat| (stat.mtime, stat.length) == (old.mtime, 3));
    expect(is_right, "a file on a disk lost its time or length");
    expect(path_stat("/mnt/gone").is_err(), "a removed file was on the disk");
    remove_all(&["/mnt/large", "/mnt/old"]);
    unmount();
    libr9::println!("diskfs: serve ok");
}

/// Commands do on a disk what they do in memory.  All of them take a minute or more on a
/// disk that is a file, so these are a few.
fn check_commands() {
    mount(&[IMAGE], "tmpimage");
    commands::check_some_in("/mnt");
    unmount();
    libr9::println!("diskfs: commands ok");
}

/// A disk with something wrong is not served until it is repaired.  Here that is a block in
/// use by nothing.
fn check_repair() {
    let bitmap = 2 * BLOCK;
    let image = read_file(IMAGE);
    let at = image[bitmap..].iter().position(|&byte| byte == 0).unwrap_or(0);
    drop(image);
    let marked = File::open(IMAGE, libr9::OWRITE);
    let marked = marked.and_then(|file| file.write_at(&[1], (bitmap + at) as i64));
    marked.unwrap_or_else(|err| libr9::fail(IMAGE, err));
    let found = format!("diskfs: {IMAGE}: block {}: in use by nothing", 8 * at);
    fails(&[IMAGE], &format!("{found}\n"), "needs a repair: -r does it");
    let ran = capture(DISKFS, &["-r", IMAGE], b"");
    ran.expect_error("", &format!("{found}: repaired\n"), "");
    capture("/boot/bin/mount", &["/srv/tmpimage", "/mnt"], b"").expect_ok("");
    remove_all(&["/srv/tmpimage"]);
    unmount();
    mount(&[IMAGE], "tmpimage");
    unmount();
    libr9::println!("diskfs: repair ok");
}
