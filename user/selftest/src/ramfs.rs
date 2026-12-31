//! The checks of `ramfs`, a file server in user space, on `/tmp`, and what is
//! left there for the checks that follow.  Each prints a line, or has a command
//! print one.

use super::*;
use crate::harness::{PIECE, capture, expect, read_file, write_file};
use alloc::format;
use libr9::{File, Stat};

/// The bytes of the file that takes many messages.
const LARGE: usize = 100 * 1024;

/// The bytes of the file each of two processes writes at once with the other.
const SHARED: usize = 48 * 1024;

/// The pid of the process that runs the checks.
static FIRST: AtomicU64 = AtomicU64::new(0);

/// Run every check.  A `ramfs` is mounted on `/tmp` after them, for [`end`].  The pid
/// of this process is `own`.
pub fn check(own: u64) {
    watch_from(own);
    run("/boot/bin/ramfs", &["-s"], "usage");
    run("/boot/bin/ramfs", &["-m", "0"], "usage");
    run("/boot/bin/ramfs", &[], "");
    check_file();
    check_directory();
    check_remove();
    check_large_file();
    check_replace();
    check_new_file();
    check_exclusive();
    check_replace_bound();
    check_cat();
    check_exec();
    check_two_writers();
    check_rename();
    check_change();
    check_full();
    check_ends_with_name_space();
    check_posted();
    run("/boot/bin/ramfs", &["/tmp"], "");
    check_owner();
}

/// The files belong to who runs `ramfs`, and nobody else makes any there until it is opened for all,
/// as it is for the checks that follow.
fn check_owner() {
    let own = libr9::own_user().unwrap_or_else(|err| libr9::fail("/dev/user", err));
    let is_right = |mode| {
        libr9::path_stat("/tmp")
            .is_ok_and(|stat| (stat.mode & 0o777, &stat.uid, &stat.gid) == (mode, &own, &own))
    };
    expect(is_right(0o755), "the root of a ramfs is not its owner's");
    let changes = libr9::Stat { mode: libr9::DMDIR | 0o777, ..libr9::Stat::unchanged() };
    libr9::path_wstat("/tmp", &changes).unwrap_or_else(|err| libr9::fail("/tmp", err));
    expect(is_right(0o777), "the mode of a root did not change");
}

/// Look only at servers that are younger than the process `own`.
pub fn watch_from(own: u64) {
    FIRST.store(own, Ordering::Relaxed);
}

/// Unmount `/tmp` and wait until its server has ended.
pub fn end() {
    run("/boot/bin/unmount", &["/tmp"], "");
    wait_for_servers(&[]);
}

/// Mount a new `ramfs` on `/tmp`, with its root open to all as [`check_owner`] leaves it,
/// for a slice of the checks that one boot runs apart.  The pid of the process that runs
/// the checks is the baseline, so that [`end`] waits for this part's server alone.
pub fn mount() {
    watch_from(libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err)));
    run("/boot/bin/ramfs", &["/tmp"], "");
    let changes = libr9::Stat { mode: libr9::DMDIR | 0o777, ..libr9::Stat::unchanged() };
    libr9::path_wstat("/tmp", &changes).unwrap_or_else(|err| libr9::fail("/tmp", err));
}

/// The byte at `at` of a file made from `seed`.
fn pattern(at: usize, seed: usize) -> u8 {
    ((at + seed) % 251) as u8
}

/// A file is there with its bytes, its length, its permissions and its name, and
/// not when it was never made.
fn check_file() {
    write_file("/tmp/note", b"a note\n");
    expect(read_file("/tmp/note") == b"a note\n", "a file read back wrong");
    let mut buf = [0; STAT_BUF_LEN];
    let len = libr9::stat("/tmp/note", &mut buf).unwrap_or(0);
    let is_right = Stat::decode(&buf[..len])
        .is_ok_and(|stat| (stat.name, stat.length, stat.mode) == ("note", 7, 0o644));
    expect(is_right, "the stat of a file was wrong");
    let missing = libr9::File::open("/tmp/none", libr9::OREAD);
    expect(missing.is_err_and(|err| err.is_not_found()), "a missing file opened");
    libr9::println!("ramfs: file ok");
}

/// A directory with three files lists them all to a process that reads one record
/// at a time.  The kernel asks the server for as many as a message holds and gives
/// them out one by one, so this tests the kernel: small reads of the server are in
/// its own tests.
fn check_directory() {
    let made = libr9::create("/tmp/dir", libr9::OREAD, libr9::DMDIR | 0o755);
    expect(made.is_some_and(libr9::close), "a directory was not made");
    for path in ["/tmp/dir/one", "/tmp/dir/two", "/tmp/dir/three"] {
        write_file(path, path.as_bytes());
    }
    let mut names = Vec::new();
    let mut buf = [0; ONE_RECORD_LEN];
    let dir = libr9::open("/tmp/dir", libr9::OREAD).unwrap_or(BAD_FD);
    let count = libr9::read_dir(dir, &mut buf, |stat| names.push(String::from(stat.name)));
    expect(count == Some(3) && libr9::close(dir), "a directory was not read");
    expect(names == ["one", "two", "three"], "a directory listed the wrong files");
    libr9::println!("ramfs: directory ok");
}

/// A file is removed, and a directory only once it is empty.
fn check_remove() {
    let is_refused = !libr9::remove("/tmp/dir") && last_error_is("directory not empty");
    expect(is_refused, "a directory with files was removed");
    for path in ["/tmp/dir/two", "/tmp/dir/one", "/tmp/dir/three", "/tmp/dir"] {
        expect(libr9::remove(path), "a remove failed");
        expect(libr9::open(path, libr9::OREAD).is_none(), "a removed file opened");
    }
    check_lists("/tmp", &["note"]);
    libr9::println!("ramfs: remove ok");
}

/// A file of many messages reads back whole.
fn check_large_file() {
    let data: Vec<u8> = (0..LARGE).map(|at| pattern(at, 0)).collect();
    write_file("/tmp/large", &data);
    expect(read_file("/tmp/large") == data, "a large file read back wrong");
    expect(libr9::remove("/tmp/large"), "the remove of a large file failed");
    libr9::println!("ramfs: large file ok");
}

/// A file takes the place of another, also where that was cut short at any step before.
fn check_replace() {
    let (path, new, aside) = ("/tmp/saved", "/tmp/new", "/tmp/saved.~old");
    let is_there = |path: &str| libr9::path_stat(path).is_ok();
    // The files that are there before, and what they have.
    for before in [&[][..], &[path], &[aside], &[path, aside]] {
        for &file in before {
            write_file(file, b"old");
        }
        write_file(new, b"new");
        let is_done = libr9::path_replace(path, new).is_ok();
        expect(is_done && read_file(path) == b"new", "a file did not take another's place");
        expect(!is_there(new) && !is_there(aside), "a replaced file left something");
        expect(libr9::remove(path), "the remove of a replaced file failed");
    }
    write_file(aside, b"old");
    let is_done = libr9::finish_replace(path).is_ok() && libr9::finish_replace(path).is_ok();
    expect(is_done && read_file(path) == b"old", "the old file did not get its name back");
    let is_kept = libr9::path_replace(path, new).is_err() && read_file(path) == b"old";
    expect(is_kept && !is_there(aside), "a failed replacement lost the old file");
    for (path, new) in [(path, "/new"), (path, aside), ("/tmp/", path), ("/tmp/dir", path)] {
        let _ = libr9::File::create("/tmp/dir", libr9::OREAD, libr9::DMDIR | 0o755);
        expect(libr9::path_replace(path, new).is_err(), "a bad replacement was done");
    }
    expect(libr9::path_remove("/tmp/dir").is_ok(), "a directory was replaced");
    expect(libr9::remove(path), "the remove of a replaced file failed");
}

/// A file that is made for exclusive use, or with `OEXCL`, is one program's.
fn check_exclusive() {
    let path = "/tmp/lock";
    let make = || File::create(path, libr9::OWRITE | libr9::OEXCL, 0o600);
    let first = make().unwrap_or_else(|err| libr9::fail(path, err));
    expect(first.write(b"mine").is_ok(), "the write of a lock failed");
    let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    let files = String::from_utf8(read_file(&format!("/proc/{own}/fd"))).unwrap_or_default();
    let line = files.lines().find(|line| line.ends_with(path)).unwrap_or_default();
    let iounit = line.split_whitespace().rev().nth(3);
    expect(iounit == Some("8168"), "a mounted file has another iounit");
    expect(make().is_err_and(|err| err == *"file already exists"), "a lock was made twice");
    expect(read_file(path) == b"mine", "a refused create emptied the file");
    expect(libr9::remove(path) && make().is_ok(), "a lock was not made again");
    expect(libr9::remove(path), "the remove of a lock failed");
}

/// What is saved has the mark for temporary files until it has its name, and the mode of the old
/// file then.
fn check_new_file() {
    let path = "/tmp/marked";
    write_file(path, b"old");
    let mode = |path: &str| libr9::path_stat(path).map_or(0, |stat| stat.mode);
    let is_set = libr9::path_wstat(path, &Stat { mode: 0o640, ..Stat::unchanged() }).is_ok();
    expect(is_set, "the mode was not set");
    let new = libr9::NewFile::beside(path).unwrap_or_else(|err| libr9::fail(path, err));
    expect(new.write(b"new").is_ok(), "the write of a new file failed");
    let made = new.file().stat().map_or(0, |stat| stat.mode);
    expect(made == libr9::DMTMP | 0o640, "a new file has not the mark");
    expect(mode(path) == 0o640 && read_file(path) == b"old", "the old file is not whole");
    expect(new.finish().is_ok() && read_file(path) == b"new", "the new file has not the name");
    expect(mode(path) == 0o640, "the mode was not kept");
    expect(libr9::remove(path), "the remove of a saved file failed");
}

/// Where a file is bound to another, or a directory to another, a file takes no other's place, and
/// all stay as they were.
fn check_replace_bound() {
    let refused = |path: &str, why: &str| {
        let new = &format!("{}new", &path[..=path.rfind('/').unwrap_or(0)]);
        write_file(new, b"new");
        let result = libr9::path_replace(path, new);
        expect(result.is_err_and(|err| err == *why), "a bound file was replaced");
        expect(read_file(path) == b"old" && read_file(new) == b"new", "a refusal lost a file");
        expect(libr9::remove(new), "the remove of a refused file failed");
        expect(libr9::finish_replace(path).is_ok(), "there was something to finish");
        expect(read_file(path) == b"old", "a finish lost a file");
    };
    for dir in ["/tmp/a", "/tmp/b"] {
        let _ = libr9::File::create(dir, libr9::OREAD, libr9::DMDIR | 0o755);
    }
    write_file("/tmp/a/f", b"old");
    for path in ["/tmp/b/f", "/tmp/b/g", "/tmp/a/g"] {
        write_file(path, b"");
        let is_bound = libr9::path_bind("/tmp/a/f", path, libr9::MREPL).is_ok();
        expect(is_bound, "a file was not bound");
        refused(path, libr9::ERR_BOUND);
        expect(libr9::path_unmount(None, path).is_ok(), "a file was not unbound");
        expect(libr9::remove(path), "the remove of a file under a bind failed");
    }
    for order in [libr9::MAFTER, libr9::MBEFORE] {
        let is_bound = libr9::path_bind("/tmp/b", "/tmp/a", order | libr9::MCREATE).is_ok();
        expect(is_bound, "a directory was not bound");
        refused("/tmp/a/f", libr9::ERR_ELSEWHERE);
        expect(libr9::path_unmount(None, "/tmp/a").is_ok(), "a directory was not unbound");
    }
    write_file("/tmp/a/f.~old", b"");
    let is_bound = libr9::path_bind("/tmp/a/f.~old", "/tmp/a/f", libr9::MREPL).is_ok();
    write_file("/tmp/a/f", b"kept");
    expect(is_bound && libr9::finish_replace("/tmp/a/f").is_ok(), "a bound file was not kept");
    expect(read_file("/tmp/a/f.~old") == b"kept", "a finish removed the file itself");
    expect(libr9::path_unmount(None, "/tmp/a/f").is_ok(), "a file was not unbound");
    for path in ["/tmp/a/f", "/tmp/a/f.~old", "/tmp/a", "/tmp/b"] {
        expect(libr9::remove(path), "a remove failed");
    }
}

/// `cat` prints a file.
fn check_cat() {
    write_file("/tmp/note", b"ramfs: cat ok\n");
    run("/boot/bin/cat", &["/tmp/note"], "");
    check_cat_stops();
    check_each_input_carries_on();
}

/// `cat` stops at a file that is not there, after what it has read before it.
fn check_cat_stops() {
    write_file("/tmp/good", b"cat: a good file\n");
    let paths = ["/tmp/good", "/tmp/missing", "/tmp/good"];
    capture("/boot/bin/cat", &paths, b"").expect_error(
        "cat: a good file\n",
        "cat: /tmp/missing: file does not exist\n",
        "file does not exist",
    );
}

/// [`libr9::each_input`] goes on after a file that is not there, and a program that
/// exits with nothing to say then exits with that error.
fn check_each_input_carries_on() {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(libr9::Forked::Child) => {
            let mut lines = 0;
            let paths = ["/tmp/good", "/tmp/missing", "/tmp/good"];
            libr9::each_input(paths.into_iter(), |_, mut input| {
                while input.line()?.is_some() {
                    lines += 1;
                }
                Ok(())
            });
            libr9::exits(if lines == 2 { "" } else { "wrong lines" })
        }
        Ok(libr9::Forked::Parent(_)) => {}
        Err(err) => libr9::fail("fork", err),
    }
    let is_right = libr9::wait().is_ok_and(|ended| ended.status == "file does not exist");
    expect(is_right, "each_input did not carry on with the error as the status");
    expect(libr9::remove("/tmp/good"), "the remove of a file failed");
}

/// A command whose output does not fit in the file it goes to says so once, and
/// exits with the error.  `/dev/zero` has no end.
fn check_write_error(path: &str) {
    match libr9::fork(libr9::RFPROC | libr9::RFFDG) {
        Ok(libr9::Forked::Child) => {
            let file = libr9::File::create(path, libr9::OWRITE, 0o644);
            if let Err(err) = file.and_then(|file| file.dup_to(1)) {
                libr9::fail(path, err)
            }
            libr9::exec("/boot/bin/cat", &["/dev/zero"]);
            libr9::fail("exec", libr9::last_error())
        }
        Ok(libr9::Forked::Parent(_)) => {}
        Err(err) => libr9::fail("fork", err),
    }
    let is_right = libr9::wait().is_ok_and(|ended| ended.status == "file system full");
    expect(is_right, "a write error was not the status");
}

/// A program copied there runs from there, once its mode says that it may.
fn check_exec() {
    let program = read_file("/boot/bin/echo");
    write_file("/tmp/echo", &program);
    expect(read_file("/tmp/echo") == program, "the copy of a program was wrong");
    let ran = libr9::path_stat("/tmp/echo").map(|stat| stat.mode & 0o777);
    expect(ran == Ok(0o644), "a file has another mode than its create said");
    let changes = libr9::Stat { mode: 0o755, ..libr9::Stat::unchanged() };
    libr9::path_wstat("/tmp/echo", &changes).unwrap_or_else(|err| libr9::fail("/tmp/echo", err));
    run("/tmp/echo", &["ramfs: exec ok"], "");
    expect(libr9::remove("/tmp/echo"), "the remove of a program failed");
}

/// Two processes write a file each at the same time, and read it back.  Each
/// makes its file and then waits for the other to have made its own, at the other
/// end of a pipe, so neither has written before both are there.
fn check_two_writers() {
    let paths = ["/tmp/first", "/tmp/second"];
    let Some(ends) = libr9::pipe() else {
        libr9::exits("selftest: the pipe of the writers failed")
    };
    let ends = [ends.0, ends.1];
    for (seed, path) in paths.into_iter().enumerate() {
        match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                let _ = libr9::close(ends[1 - seed]);
                let data: Vec<u8> = (0..SHARED).map(|at| pattern(at, seed)).collect();
                let file = libr9::create(path, libr9::OWRITE, 0o644).unwrap_or(BAD_FD);
                let is_met = libr9::write_all(ends[seed], b"x")
                    && libr9::read(ends[seed], &mut [0]) == Some(1);
                expect(is_met, "a writer ended early");
                for piece in data.chunks(PIECE) {
                    expect(libr9::write_all(file, piece), "a writer did not write");
                }
                libr9::exits(if read_file(path) == data { "ok" } else { "wrong bytes" })
            }
            Some(libr9::Forked::Parent(_)) => {}
            None => libr9::exits("selftest: the fork of a writer failed"),
        }
    }
    expect(ends.into_iter().all(libr9::close), "the writers' pipe did not close");
    for _ in paths {
        let mut buf = [0; AWAIT_BUF_LEN];
        let msg = libr9::await_child(&mut buf);
        expect(msg.is_some_and(|msg| exited_with(msg, "ok")), "a writer failed");
    }
    for (seed, path) in paths.into_iter().enumerate() {
        let data = read_file(path);
        let is_right = data.iter().enumerate().all(|(at, &byte)| byte == pattern(at, seed));
        expect(data.len() == SHARED && is_right, "two writers mixed their files");
        expect(libr9::remove(path), "the remove of a writer's file failed");
    }
    libr9::println!("ramfs: two writers ok");
}

/// Whether a file at `path` opens.
fn is_there(path: &str) -> bool {
    libr9::open(path, libr9::OREAD).is_some_and(libr9::close)
}

/// A file has the new name after a rename and not the old, and takes no name that
/// is in use, which the server refuses, or that no path can hold, which the kernel
/// does.
fn check_rename() {
    let rename = |name| libr9::wstat("/tmp/old", &Stat { name, ..Stat::unchanged() });
    write_file("/tmp/old", b"old");
    expect(rename("new"), "a rename failed");
    expect(!is_there("/tmp/old"), "a renamed file kept its old name");
    expect(read_file("/tmp/new") == b"old", "a renamed file read back wrong");
    libr9::println!("ramfs: rename ok");

    write_file("/tmp/old", b"other");
    let is_refused = !rename("new") && last_error_is("file already exists");
    expect(is_refused && read_file("/tmp/new") == b"old", "a rename replaced a file");
    libr9::println!("ramfs: rename to a file refused");

    let is_refused = !rename("a/b") && last_error_is("bad path");
    expect(is_refused && is_there("/tmp/old"), "a rename took a path");
    libr9::println!("ramfs: rename to a path refused");
    expect(libr9::remove("/tmp/old") && libr9::remove("/tmp/new"), "a remove failed");
}

/// The length of an open file and the permissions of a closed one change.
fn check_change() {
    let fd = libr9::create("/tmp/note", libr9::OWRITE, 0o644).unwrap_or(BAD_FD);
    let shorter = Stat { length: 4, ..Stat::unchanged() };
    let is_cut = libr9::write_all(fd, b"cut here") && libr9::fwstat(fd, &shorter);
    expect(is_cut && libr9::close(fd), "a file was not cut");
    expect(read_file("/tmp/note") == b"cut ", "a cut file read back wrong");
    libr9::println!("ramfs: cut ok");

    let mode = Stat { mode: 0o400, ..Stat::unchanged() };
    expect(libr9::wstat("/tmp/note", &mode), "the permissions did not change");
    let mut buf = [0; STAT_BUF_LEN];
    let len = libr9::stat("/tmp/note", &mut buf).unwrap_or(0);
    let is_right = Stat::decode(&buf[..len]).is_ok_and(|s| (s.mode, s.length) == (0o400, 4));
    expect(is_right, "the stat did not show the new permissions");
    libr9::println!("ramfs: mode ok");
}

/// A server of one megabyte is full after that, and goes on.
fn check_full() {
    let others = servers();
    run("/boot/bin/ramfs", &["-m", "1", "/mnt"], "");
    let fd = libr9::create("/mnt/large", libr9::OWRITE, 0o644).unwrap_or(BAD_FD);
    let is_refused = libr9::pwrite(fd, b"x", 2 * 1024 * 1024).is_none();
    expect(is_refused && last_error_is("file system full"), "a server took too much");
    expect(libr9::close(fd) && libr9::remove("/mnt/large"), "a full server did not go on");
    check_write_error("/mnt/large");
    expect(libr9::remove("/mnt/large"), "a full server did not go on");
    write_file("/mnt/note", b"ramfs: full ok\n");
    run("/boot/bin/cat", &["/mnt/note"], "");
    run("/boot/bin/unmount", &["/mnt"], "");
    wait_for_servers(&others);
}

/// The server of a mount in a name space of its own ends with the last process
/// there, though nothing was unmounted.
fn check_ends_with_name_space() {
    let before = servers();
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG | libr9::RFNAMEG) {
        Some(libr9::Forked::Child) => {
            run("/boot/bin/ramfs", &["/mnt"], "");
            write_file("/mnt/note", b"private");
            libr9::exits(if servers().len() == before.len() + 1 { "ok" } else { "no server" })
        }
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("selftest: the fork for a private ramfs failed"),
    }
    let mut buf = [0; AWAIT_BUF_LEN];
    let msg = libr9::await_child(&mut buf);
    expect(msg.is_some_and(|msg| exited_with(msg, "ok")), "a private ramfs failed");
    wait_for_servers(&before);
    libr9::println!("ramfs: private mount ok");
}

/// A server that is posted does not keep the one on `/tmp`, which ends when it is
/// unmounted.  The posted one is mounted with the `mount` command, keeps its
/// files until it is mounted again, and ends when it is neither mounted nor
/// posted.
fn check_posted() {
    let first = servers();
    run("/boot/bin/ramfs", &["-s", "ram"], "");
    let posted: Vec<u64> = servers().into_iter().filter(|pid| !first.contains(pid)).collect();
    expect(first.len() == 1 && posted.len() == 1, "there were not two servers");
    run("/boot/bin/unmount", &["/tmp"], "");
    wait_for_servers(&posted);
    expect(libr9::open("/tmp/note", libr9::OREAD).is_none(), "a file outlived its server");
    libr9::println!("ramfs: unmount ok");

    let raw =
        File::open("/srv/ram", libr9::ORDWR).unwrap_or_else(|err| libr9::fail("/srv/ram", err));
    let is_refused = |result: Result<(), libr9::Error>| {
        result.is_err_and(|err| err == "connection is only for mounts")
    };
    expect(is_refused(raw.write(&[0xff; 4])), "a post for mounts was written");
    expect(is_refused(raw.read(&mut [0; 4]).map(drop)), "a post for mounts was read");
    drop(raw);

    run("/boot/bin/mount", &["-c", "/srv/ram", "/mnt"], "");
    write_file("/mnt/note", b"ramfs: posted ok\n");
    run("/boot/bin/unmount", &["/mnt"], "");
    run("/boot/bin/mount", &["/srv/ram", "/mnt"], "");
    expect(libr9::remove("/srv/ram"), "the remove of the post failed");
    expect(servers() == posted, "a mounted server ended");
    run("/boot/bin/cat", &["/mnt/note"], "");
    run("/boot/bin/unmount", &["/mnt"], "");
    wait_for_servers(&[]);
}

/// The pids of the processes called `ramfs` that are younger than [`FIRST`], which are
/// servers when no command is running.  One that serves the shell is older.
fn servers() -> Vec<u64> {
    let mut pids = Vec::new();
    let mut buf = [0; STAT_BUF_LEN];
    let dir = libr9::open("/proc", libr9::OREAD).unwrap_or(BAD_FD);
    let read = libr9::read_dir(dir, &mut buf, |stat| pids.extend(stat.name.parse::<u64>()));
    expect(read.is_some() && libr9::close(dir), "/proc was not read");
    let is_server =
        |pid: &u64| process(*pid, &mut [0; PROC_BUF_LEN]).is_some_and(|(name, ..)| name == "ramfs");
    pids.retain(|pid| *pid > FIRST.load(Ordering::Relaxed) && is_server(pid));
    pids
}

/// Wait until the only servers are those in `want`.  One that never ends holds up
/// the boot, which then fails its check.
fn wait_for_servers(want: &[u64]) {
    while servers() != want {
        libr9::sleep(1);
    }
}
