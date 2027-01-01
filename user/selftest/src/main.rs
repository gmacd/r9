//! The checks of the kernel, of the runtime and of the commands, for a shell to run:
//! `selftest`.
//!
//! The checks are written for the name space the kernel makes, an empty environment, and
//! no descriptors but 0, 1 and 2, all on the console.  So they run in a child that has
//! those, and leave the shell's alone.  The program says `selftest: ok`, or the status
//! of the child, which is what went wrong, and ends with that status.
//!
//! Some counts are of the whole machine.  The checks fail when something is posted in
//! `/srv`, when other processes hold more than four pipes, two of which are the shell's
//! `/tmp` and `/n/disk`, when a `cat` or a `kill` is running, and when a process that is not one of
//! theirs starts meanwhile and stays.
//!
//! The child runs one check after another, and then four children at once: one exits
//! `one`, one `two`, one first writes a value to a static, forks a grandchild that reads
//! the static, checks it sees the value the fork copied, changes its own copy of it, and
//! exits `ok`, so the third exits `three` only if its grandchild exited `ok`, and a fourth
//! that itself forks a child that exits `x` and collects it, twice in each of a tight loop
//! of twenty iterations while the other children run, exiting `four` only if every await
//! returned `x`.  Last it reads lines from descriptor 0 and writes each back prefixed with
//! `echo: `, until the end of the file.
//!
//! An interrupt ends it all; other notes are ignored.
//!
//! `selftest crowd` runs only the checks of many processes at once, which the kernel has done
//! before there is a shell.  From a shell it leaves the shell's `/tmp` as it is.
//!
//! `selftest storm` ends programs of many threads in several ways at once, 200 times or as often as a
//! number after it says.  It reads the disks and writes nothing there.
//!
//! `selftest cost` checks nothing: it prints what a call takes, for the board.
//!
//! `selftest saves` runs only the check of who can save over a file, with which program, and
//! prints what it finds.
//!
//! `selftest dir` runs only the checks of the commands, in `dir`, an empty directory such as
//! the root of a disk that is mounted.
//!
//! The checks are long, and one boot need not take them all: `selftest core`, `selftest
//! diskfs`, `selftest modules`, `selftest texts` and `selftest tail` each run one slice of
//! them, in the order [`check_all`] gives, so that no one boot is longer than the limit.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

#[allow(dead_code)]
#[path = "../../acme/src/disk.rs"]
mod acmedisk;
mod breaks;
mod broken;
mod commands;
mod cons;
mod cost;
mod crashes;
mod crowd;
mod disk;
mod diskfs;
mod forks;
mod harness;
mod input;
mod inspect;
mod interrupt;
mod menus;
mod notes;
mod passwords;
mod plumbing;
mod ramfs;
mod saves;
mod scripts;
mod segments;
mod shares;
mod shell;
mod stacks;
mod steps;
mod stops;
mod storm;
mod texts;
mod threads;
mod times;
mod traces;
mod usb;
mod users;
mod vectors;
mod windows;

/// What `acme`'s calls for files need of its processes.
mod processes {
    pub fn begin_alarm(ms: u64) {
        libr9::alarm(ms);
    }

    pub fn end_alarm() {
        libr9::alarm(0);
    }
}

use alloc::{boxed::Box, string::String, vec::Vec};
use core::hint::black_box;
use core::sync::atomic::{AtomicBool, AtomicU64, Ordering};

/// The value the third child writes to [`MARK`] for its grandchild: the
/// grandchild checks it sees the value — the copy the fork made — and
/// then changes its own copy of it.
static MARK: AtomicU64 = AtomicU64::new(0);

/// The value the third child writes to [`MARK`].
const MARK_VALUE: u64 = 0x5a5a_5a5a;

/// The most bytes a wait message takes: the pid in decimal, a space, and
/// a child's whole exits message, the most the kernel's `exits` reads.
const AWAIT_BUF_LEN: usize = 24 + 1 + 64;

/// The most bytes the kernel reads of the exits message, so the message
/// selftest exits with on a failed check is built to fit.
const EXITS_MSG_LEN: usize = 64;

/// The number of iterations the fourth child's loop runs: twice in each
/// iteration it forks a child that exits `x` and collects it.
const FORK_LOOP_COUNT: u64 = 20;

/// The most bytes a line read from descriptor 0 takes: the console's line
/// discipline holds at most this many, its newline included.
const LINE_BUF_LEN: usize = 256;

/// The most bytes an error string takes: the kernel's limit.
const ERR_BUF_LEN: usize = 64;

/// A descriptor that names no open file, for the check that a `pread` on
/// one fails: selftest's own descriptors are 0, 1 and 2, and the group holds
/// 64 slots.
const BAD_FD: u64 = 63;

/// The number of 8 KiB preads each of the two load children of the tick
/// check makes.
const TICK_PREAD_COUNT: u64 = 2000;

/// The bytes each pread of the tick check's load children moves.
const TICK_IO: usize = 8 * 1024;

/// The number of sleeps the sleeping child of the tick check makes.
const TICK_SLEEP_COUNT: u64 = 20;

/// The length of each sleep the sleeping child of the tick check makes, in
/// milliseconds.
const TICK_SLEEP_MS: u64 = 10;

/// The spinning children of the preemption check, which keep as many CPUs as the kernel uses.
const SPINNERS: usize = 4;

/// The turns a spinning child of the preemption check takes in user mode
/// between two looks at the descriptor it waits on, so that the tick mostly
/// finds it in user mode.
const SPIN_TURNS: u32 = 1_000_000;

/// The children of the concurrent exec check, and the rounds of them it runs.
const EXEC_CHILDREN: usize = 4;
const EXEC_ROUNDS: usize = 2;

/// The failing execs each child of the concurrent exec check makes before
/// the one that succeeds: those of a file that is no program, and those that
/// have three arguments of [`EXEC_LONG`] bytes, one more than fit.  One exec is
/// shorter than a tick; this many make the children cut into each other's
/// inside the call, the second kind also while arguments are copied.
const EXEC_FAILS: usize = 500;
const EXEC_LONG_FAILS: usize = 20;
const EXEC_LONG: usize = 200 * 1024;

/// How long after the first fork the children of the concurrent exec check
/// all exec, in milliseconds: time enough to fork them all.
const EXEC_START_MS: i64 = 60;

/// The most bytes a stat record holds: the header's bytes plus four
/// names of 256 bytes each with their lengths, the bound the kernel's
/// record cap holds.
const STAT_BUF_LEN: usize = libr9::HEADER_LEN + 4 * (libr9::STR_HEADER_LEN + 256);

/// The most bytes a path takes: the kernel's limit.
const PATH_BUF_LEN: usize = 256;

/// The files `/dev` holds, the console's, the watchdog's, PCI's, the screen's, the
/// mouse's and keyboard's, those of sound and the disks', in the order its read lists them.
/// [`dev_files`] gives those of this machine.
const DEV_FILES: [&str; 24] = [
    "cons",
    "null",
    "zero",
    "consctl",
    "pid",
    "ppid",
    "time",
    "user",
    "hostowner",
    "kmesg",
    "wdctl",
    "pci",
    "fb",
    "fbctl",
    "mouse",
    "mousein",
    "kbd",
    "kbdin",
    "audio",
    "volume",
    "audiostat",
    "sd0",
    "sd1",
    "usb",
];

/// The files `/dev` holds here: a disk's directory is there only with the disk.
fn dev_files() -> Vec<&'static str> {
    let is_there = |name: &&str| {
        !name.starts_with("sd") || libr9::path_stat(&alloc::format!("#S/{name}")).is_ok()
    };
    DEV_FILES.into_iter().filter(is_there).collect()
}

/// The programs of `/boot/bin`, in the archive's order.
const BOOT_PROGRAMS: [&str; 75] = [
    "acme",
    "awk",
    "basename",
    "bc",
    "bind",
    "cal",
    "cat",
    "chello",
    "chgrp",
    "chmod",
    "cmp",
    "comm",
    "cp",
    "date",
    "db",
    "dd",
    "diff",
    "diskfs",
    "du",
    "echo",
    "ed",
    "fbflip",
    "fbtext",
    "file",
    "fmt",
    "grep",
    "init",
    "join",
    "kill",
    "login",
    "ls",
    "man",
    "mc",
    "menu",
    "mkdir",
    "mount",
    "mv",
    "newuser",
    "none",
    "ns",
    "passwd",
    "pbd",
    "plumb",
    "plumber",
    "prep",
    "ps",
    "pwd",
    "ramfs",
    "ratrace",
    "rc",
    "rm",
    "screentest",
    "sed",
    "selftest",
    "sleep",
    "sort",
    "split",
    "stack",
    "strings",
    "sum",
    "tail",
    "tar",
    "tee",
    "test",
    "time",
    "tone",
    "touch",
    "tr",
    "uniq",
    "unmount",
    "usbd",
    "wc",
    "window",
    "wsys",
    "xd",
];

/// The most records of the union of `/boot/bin` and `/dev`.
const UNION_RECORDS: usize = BOOT_PROGRAMS.len() + DEV_FILES.len();
const _: () = assert!(UNION_RECORDS < 128, "each has a bit of a number");

/// A buffer that holds any one record of that union but never two.
const ONE_RECORD_LEN: usize = 100;

/// The directories the root holds, in the order the root's read lists
/// them.
const ROOT_DIRS: [&str; 12] =
    ["dev", "boot", "bin", "tmp", "env", "proc", "fd", "srv", "mnt", "rc", "n", "lib"];

/// The prefix the echo writes before each line it reads from descriptor
/// 0.
const ECHO_PREFIX: &[u8] = b"echo: ";

/// What the child that runs the checks exits with when all is well.
const ALL_WELL: &str = "well";

/// The names of the slices of the checks that one boot can run, so that no one boot takes
/// more than the time limit: each is a run of the checks in [`check_all`]'s order.  `disk`
/// is the disk driver checks alone, for a machine that has a disk and runs no other slice
/// in one boot.
const CORE: &str = "core";
const DISKFS: &str = "diskfs";
const MODULES: &str = "modules";
const TEXTS: &str = "texts";
const TAIL: &str = "tail";
const DISK: &str = "disk";

/// How often, and how long after one another in milliseconds, a look is taken for what the
/// checks left behind.
const LEFT_TRIES: usize = 500;
const LEFT_PAUSE_MS: u64 = 10;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    if libr9::args().any(|arg| arg == vectors::NEW) {
        vectors::check_new();
    }
    match libr9::args().nth(1) {
        Some(usb::UNPLUG) => {
            usb::stop_driver();
            usb::check_unplugs();
            usb::start_driver();
            return;
        }
        Some(usb::INPUT) => return usb::check_input(),
        Some(crashes::CRASH) => crashes::crash_now(),
        Some(cost::COST) => return cost::print(),
        Some(steps::MEET) => steps::meet(),
        Some(steps::TURN) => steps::turn(),
        Some(storm::STORM) => return storm::check(libr9::args().nth(2)),
        Some(saves::SAVES) => return saves::check(true),
        Some(crowd::CROWD) => {
            libr9::change_groups(libr9::RFCNAMEG).unwrap_or_else(|err| libr9::fail("rfork", err));
            ramfs::watch_from(libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err)));
            crowd::check();
            shares::check();
            threads::stress();
            inspect::stress();
            stops::stress();
            breaks::stress();
            broken::stress();
            return;
        }
        _ => {}
    }
    let part = match libr9::args().nth(1) {
        Some(CORE) => Some(CORE),
        Some(DISKFS) => Some(DISKFS),
        Some(MODULES) => Some(MODULES),
        Some(TEXTS) => Some(TEXTS),
        Some(TAIL) => Some(TAIL),
        Some(DISK) => Some(DISK),
        _ => None,
    };
    if part.is_none()
        && let Some(dir) = libr9::flags().operands().next()
    {
        commands::check_in(dir);
        libr9::println!("selftest: commands ok in {dir}");
        return;
    }
    usb::stop_driver();
    let posts = posts();
    let groups = libr9::RFFDG | libr9::RFCNAMEG | libr9::RFCENVG;
    match libr9::fork(libr9::RFPROC | groups) {
        Ok(libr9::Forked::Child) => {
            for fd in 3..=BAD_FD {
                let _ = libr9::close(fd);
            }
            libr9::path_chdir("/").unwrap_or_else(|err| libr9::fail("/", err));
            // The whole run and every slice of it goes on from any note except an interrupt,
            // as [`notes::go_on`] says, so that a note on the way of a check, such as a write
            // on a pipe that has closed, does not end the check or a child of it.
            notes::go_on();
            match part {
                Some(CORE) => {
                    check_core();
                    ramfs::end();
                }
                Some(DISKFS) => {
                    ramfs::mount();
                    check_diskfs();
                    ramfs::end();
                }
                Some(MODULES) => {
                    ramfs::mount();
                    check_modules();
                    ramfs::end();
                }
                Some(TEXTS) => {
                    ramfs::mount();
                    check_texts();
                    ramfs::end();
                }
                Some(TAIL) => {
                    ramfs::mount();
                    check_tail()
                }
                Some(DISK) => disk::check(),
                _ => check_all(),
            }
            libr9::exits(ALL_WELL)
        }
        Ok(libr9::Forked::Parent(_)) => {}
        Err(err) => libr9::fail("fork", err),
    }
    let status = libr9::wait().unwrap_or_else(|err| libr9::fail("wait", err)).status;
    let failure = if status.is_empty() {
        Some("ended early".into())
    } else if status != ALL_WELL {
        Some(status)
    } else {
        left_behind(&posts).map(|left| alloc::format!("left behind: {left}"))
    };
    usb::start_driver();
    if let Some(failure) = failure {
        libr9::println!("selftest: failed: {failure}");
        libr9::exits(&failure)
    }
    libr9::println!("selftest: ok");
}

/// The names of what is posted in `/srv`.
fn posts() -> Vec<String> {
    let entries = libr9::Dir::open("/srv").and_then(|mut dir| dir.read_all());
    let entries = entries.unwrap_or_else(|err| libr9::fail("/srv", err));
    entries.into_iter().map(|entry| entry.name).collect()
}

/// What the checks leave behind, if it doesn't go in the time it is given: a process that
/// is younger than this one and not kept after a fault, or a post that is not one of `posts`.
/// The shell's `halt` would clear it away before the kernel looks for leaks.
fn left_behind(posts: &[String]) -> Option<String> {
    let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    let is_left = |process: &libr9::Process| process.pid > own && !process.is_broken();
    let find = || {
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        let process = processes.into_iter().find(is_left);
        let process = process.map(|process| alloc::format!("{} {}", process.pid, process.name));
        let post = || self::posts().into_iter().find(|post| !posts.contains(post));
        process.or_else(|| post().map(|post| alloc::format!("/srv/{post}")))
    };
    for _ in 0..LEFT_TRIES {
        find()?;
        libr9::sleep(LEFT_PAUSE_MS);
    }
    find()
}

/// Run every check, the parts in their order, the last of them the fork test.
fn check_all() {
    check_core();
    check_diskfs();
    check_modules();
    check_texts();
    check_tail();
}

/// The checks of the kernel's own calls and of the commands: files, descriptors, the
/// heap, time, preemption, processes, the ramfs, interrupts, notes, and the commands.
fn check_core() {
    libr9::println!("selftest: hello");
    cons::check_kmesg();
    check_files();
    check_brk();
    check_heap();
    check_sleep_and_nsec();
    check_preemption();
    check_tick_under_load();
    check_stat();
    check_boot();
    check_pipes();
    check_env();
    check_fd();
    check_srv();
    let own = check_proc();
    check_ps_and_kill(own);
    times::check();
    ramfs::check(own);
    interrupt::check();
    notes::check(own);
    commands::check();
    passwords::check();
}

/// The check of `diskfs`.
fn check_diskfs() {
    diskfs::check();
}

/// The checks of what a shell and the kernel's modules need: `rc`, scripts, segments,
/// crashes, stacks, forks, threads, users, saves, and the plumber.
fn check_modules() {
    shell::check();
    scripts::check();
    segments::check();
    crashes::check();
    stacks::check();
    forks::check();
    threads::check();
    users::check();
    saves::check(false);
    plumbing::check();
}

/// The checks of texts, of inspecting a process, and of stopping, breaking, stepping,
/// tracing, a broken process and the vectors.
fn check_texts() {
    texts::check();
    inspect::check();
    stops::check();
    breaks::check();
    steps::check();
    traces::check();
    broken::check();
    vectors::check();
}

/// The checks of the name space, of the devices and of the screen, the last of them the
/// fork test.  Each child of the fork test goes on from the call that made it, so the
/// call site is the child's role: the first fork's child exits `one`, the second's `two`,
/// the third's runs the third child, the fourth's the fourth; the maker goes on to the
/// next fork and, having made all four, collects them.
fn check_tail() -> ! {
    check_namespace();
    check_watchdog();
    check_pci();
    input::check();
    disk::check();
    usb::check();
    check_screen();
    check_null_pointer();
    check_statuses();
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("one"),
        Some(libr9::Forked::Parent(first)) => fork_two(first),
        None => libr9::exits("selftest: first fork failed"),
    }
}

/// The file-descriptor checks: opening a missing file fails and the error
/// string says why, `/dev/null` reads the end of the file, `/dev/zero`
/// reads zeros, a `pread` on a descriptor that names no open file fails,
/// a child made with [`RFFDG`] closing descriptor 1 leaves the parent's
/// open, a descriptor does only what it was opened for, and an exec closes
/// the descriptors opened with [`OCEXEC`](libr9::OCEXEC).
fn check_files() {
    check_missing_file_fails();
    check_null_reads_eof();
    check_zero_reads_zeros();
    check_bad_fd_pread_fails();
    check_rffdg_close_leaves_parent_open();
    check_open_mode_is_kept_to();
    check_close_on_exec();
}

/// Whether the process's last error string is `want`.
fn last_error_is(want: &str) -> bool {
    let mut err = [0u8; ERR_BUF_LEN];
    libr9::errstr(&mut err) == Some(want)
}

/// A descriptor opened [`OREAD`](libr9::OREAD) does not write and one opened
/// [`OWRITE`](libr9::OWRITE) does not read.
fn check_open_mode_is_kept_to() {
    let (Some(reader), Some(writer)) =
        (libr9::open("/dev/null", libr9::OREAD), libr9::open("/dev/null", libr9::OWRITE))
    else {
        libr9::exits("selftest: the opens of /dev/null failed")
    };
    if libr9::write(reader, b"x").is_some() || !last_error_is("file not open for that") {
        libr9::exits("selftest: a descriptor opened to read was written");
    }
    if libr9::read(writer, &mut [0u8; 8]).is_some() || !last_error_is("file not open for that") {
        libr9::exits("selftest: a descriptor opened to write was read");
    }
    if libr9::write(writer, b"x") != Some(1) || libr9::read(reader, &mut [0u8; 8]) != Some(0) {
        libr9::exits("selftest: /dev/null did not do what it was opened for");
    }
    if !libr9::close(reader) || !libr9::close(writer) {
        libr9::exits("selftest: the closes of /dev/null failed");
    }
}

/// An exec closes a descriptor opened with [`OCEXEC`](libr9::OCEXEC) and no
/// other: `cat` with no arguments reads descriptor 0, which is the end of the
/// file at once on a plain `/dev/null` and fails when the exec closed it.
fn check_close_on_exec() {
    for (flag, want) in [(0, ""), (libr9::OCEXEC, "bad file descriptor")] {
        match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                if !libr9::close(0) || libr9::open("/dev/null", libr9::OREAD | flag) != Some(0) {
                    libr9::exits("the open did not take descriptor 0");
                }
                libr9::exec("/boot/bin/cat", &[]);
                libr9::exits("the exec of cat failed")
            }
            Some(libr9::Forked::Parent(_)) => {
                let mut buf = [0u8; AWAIT_BUF_LEN];
                match libr9::await_child(&mut buf) {
                    Some(msg) if exited_with(msg, want) => {}
                    _ => libr9::exits("selftest: the exec did not close what it should"),
                }
            }
            None => libr9::exits("selftest: the close-on-exec fork failed"),
        }
    }
}

/// Opening a missing file fails, and the error string the process carries
/// is a non-empty string saying why, by which a command knows a missing file.
/// A file used as a directory is known too, by the kernel's error for a walk through
/// it and by [`Dir`](libr9::Dir)'s for an open.
fn check_missing_file_fails() {
    if libr9::open("/no/such/file", libr9::OREAD).is_some() {
        libr9::exits("selftest: open of a missing file did not fail");
    }
    let mut err = [0u8; ERR_BUF_LEN];
    match libr9::errstr(&mut err) {
        Some(s) if !s.is_empty() => {}
        _ => libr9::exits("selftest: errstr after the failed open was empty"),
    }
    let error = |path| libr9::File::open(path, libr9::OREAD).err();
    if !error("/no/such/file").is_some_and(|err| err.is_not_found())
        || !error("/dev/null/file").is_some_and(|err| err.is_not_directory())
        || !libr9::Dir::open("/dev/null").is_err_and(|err| err.is_not_directory())
        || !libr9::Dir::open("/no/such/dir").is_err_and(|err| err.is_not_found())
    {
        libr9::exits("selftest: the errors commands decide by have other texts");
    }
}

/// `/dev/null` reads the end of the file: the read returns nothing.
fn check_null_reads_eof() {
    let null = match libr9::open("/dev/null", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: open of /dev/null failed"),
    };
    let mut buf = [0u8; 8];
    match libr9::read(null, &mut buf) {
        Some(0) => {}
        _ => libr9::exits("selftest: /dev/null did not read the end of the file"),
    }
    if !libr9::close(null) {
        libr9::exits("selftest: close of /dev/null failed");
    }
}

/// `/dev/zero` reads zeros: the read fills the buffer with zero bytes.
fn check_zero_reads_zeros() {
    let zero = match libr9::open("/dev/zero", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: open of /dev/zero failed"),
    };
    let mut buf = [0xff; 16];
    match libr9::read(zero, &mut buf) {
        Some(16) if buf.iter().all(|&b| b == 0) => {}
        _ => libr9::exits("selftest: /dev/zero did not read zeros"),
    }
    if !libr9::close(zero) {
        libr9::exits("selftest: close of /dev/zero failed");
    }
}

/// A `pread` on a descriptor that names no open file fails.
fn check_bad_fd_pread_fails() {
    let mut buf = [0u8; 8];
    if libr9::pread(BAD_FD, &mut buf, -1).is_some() {
        libr9::exits("selftest: pread on a bad descriptor did not fail");
    }
}

/// A child made with [`RFFDG`] gets a copy of the file-descriptor group,
/// so the child closing descriptor 1 leaves the parent's open: the child
/// closes its own 1, checks the close took and that descriptor 1 now
/// names no open file, and exits `ok`; the parent waits for it and checks
/// its own descriptor 1 still names its open file.
fn check_rffdg_close_leaves_parent_open() {
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            if !libr9::close(1) {
                libr9::exits("rffdg: close of descriptor 1 failed");
            }
            if libr9::write(1, b"x").is_some() {
                libr9::exits("rffdg: descriptor 1 survived the close");
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: rffdg child did not exit ok"),
            }
            if libr9::seek(1, 0, libr9::SEEK_CUR).is_none() {
                libr9::exits("selftest: the rffdg child closed the parent's descriptor 1");
            }
        }
        None => libr9::exits("selftest: rffdg fork failed"),
    }
}

/// The maker after the first fork: it makes the second child, which
/// exits `two`, and goes on to the third.
fn fork_two(first: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("two"),
        Some(libr9::Forked::Parent(second)) => fork_third(first, second),
        None => libr9::exits("selftest: second fork failed"),
    }
}

/// The maker after the second fork: it makes the third child, which
/// writes the value its grandchild checks, forks the grandchild, and
/// exits `three` only if the grandchild exited `ok`; then it goes on to
/// the fourth.
fn fork_third(first: u64, second: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            MARK.store(MARK_VALUE, Ordering::Relaxed);
            match libr9::rfork(libr9::RFPROC) {
                Some(libr9::Forked::Child) => grandchild(),
                Some(libr9::Forked::Parent(_)) => third_child(),
                None => libr9::exits("three: grandchild fork failed"),
            }
        }
        Some(libr9::Forked::Parent(third)) => fork_fourth(first, second, third),
        None => libr9::exits("selftest: third fork failed"),
    }
}

/// The maker after the third fork: it makes the fourth child, which
/// forks and collects children in a tight loop while the other children
/// run; then it collects the four children.
fn fork_fourth(first: u64, second: u64, third: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => fourth_child(),
        Some(libr9::Forked::Parent(fourth)) => collect_four(first, second, third, fourth),
        None => libr9::exits("selftest: fourth fork failed"),
    }
}

/// The grandchild: it reads the value the third child wrote, checks it
/// sees the copy the fork made, changes its own copy of it — which the
/// third child's copy does not change — and exits `ok`.
fn grandchild() -> ! {
    if MARK.load(Ordering::Relaxed) != MARK_VALUE {
        libr9::exits("grandchild: no copy of the value");
    }
    MARK.store(MARK_VALUE + 1, Ordering::Relaxed);
    libr9::exits("ok")
}

/// The third child after the grandchild fork: it waits for the
/// grandchild and exits `three` only if the grandchild exited `ok`.
fn third_child() -> ! {
    let mut buf = [0u8; AWAIT_BUF_LEN];
    match libr9::await_child(&mut buf) {
        Some(msg) if exited_with(msg, "ok") => libr9::exits("three"),
        _ => libr9::exits("three: grandchild did not exit ok"),
    }
}

/// The fourth child: twice in each of a tight loop of twenty iterations
/// it forks a child that exits `x` and collects it, while the other
/// children run, and exits `four` only if every await returned `x`.
fn fourth_child() -> ! {
    let mut buf = [0u8; AWAIT_BUF_LEN];
    for _ in 0..FORK_LOOP_COUNT {
        fork_and_collect_x(&mut buf);
        fork_and_collect_x(&mut buf);
    }
    libr9::exits("four")
}

/// Fork a child that exits `x` and collect it, exiting with a message
/// that names the failure when the fork or the collect does not come
/// back as it must.
fn fork_and_collect_x(buf: &mut [u8]) {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("x"),
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("four: fork failed"),
    }
    match libr9::await_child(buf) {
        Some(msg) if exited_with(msg, "x") => {}
        _ => libr9::exits("four: child did not exit x"),
    }
}

/// Whether a wait message's text — what follows the pid and the space —
/// is `want`.
fn exited_with(msg: &str, want: &str) -> bool {
    match msg.find(' ') {
        Some(space) => &msg[space + 1..] == want,
        None => false,
    }
}

/// One page in bytes, the unit the data segment grows in.
const PAGE: usize = 4096;

/// The nanoseconds in a millisecond.
const NS_PER_MS: i64 = 1_000_000;

/// The brk checks: a grow of three pages returns memory that reads as zero
/// and holds what is written, a fork after the grow gives the child the
/// written values, shrinking back and growing again gives zeroed memory,
/// and a brk into the stack fails.  Each leaves the data segment where it
/// found it, so the fork test that follows sees the program as it was.
fn check_brk() {
    let grown = grow_three_pages();
    check_written(grown);
    check_fork_sees_written(grown);
    check_shrink_grow_zeroed(grown);
    check_brk_into_stack_fails();
}

/// Grow the data segment by three pages and return the start of the new
/// memory — the end the segment grew from.
fn grow_three_pages() -> usize {
    // SAFETY: the pages the kernel maps for the grow lie at the returned
    // address, whole and writable, so the reads and writes below stay in
    // the segment.
    match libr9::sbrk(3 * PAGE as isize) {
        Some(base) => base,
        None => libr9::exits("selftest: sbrk grow failed"),
    }
}

/// The memory a grow returns reads as zero and holds what is written to
/// it, byte for byte.
fn check_written(base: usize) {
    let bytes = base as *mut u8;
    // SAFETY: the range is the three pages the grow mapped; it is whole and
    // writable, so the reads and writes stay in the segment.
    unsafe {
        for i in 0..3 * PAGE {
            if bytes.add(i).read_volatile() != 0 {
                libr9::exits("selftest: grown memory not zero");
            }
        }
        for i in 0..3 * PAGE {
            bytes.add(i).write_volatile((i & 0xff) as u8);
        }
        for i in 0..3 * PAGE {
            if bytes.add(i).read_volatile() != (i & 0xff) as u8 {
                libr9::exits("selftest: grown memory lost a write");
            }
        }
    }
}

/// A fork after the grow gives the child the written values: the child
/// reads the pattern the maker wrote and exits `ok`, and the maker waits
/// for it.
fn check_fork_sees_written(base: usize) {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            let bytes = base as *const u8;
            // SAFETY: the range is the three pages the child has from the
            // fork, whole and readable.
            unsafe {
                for i in 0..3 * PAGE {
                    if bytes.add(i).read_volatile() != (i & 0xff) as u8 {
                        libr9::exits("selftest: child did not see the written values");
                    }
                }
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: fork-after-grow child did not exit ok"),
            }
        }
        None => libr9::exits("selftest: fork-after-grow fork failed"),
    }
}

/// Shrinking back and growing again gives zeroed memory: the pages the
/// shrink frees come back zeroed, not holding the pattern the maker wrote.
fn check_shrink_grow_zeroed(base: usize) {
    if !libr9::brk(base) {
        libr9::exits("selftest: shrink to the initial end failed");
    }
    let regrown = match libr9::sbrk(3 * PAGE as isize) {
        Some(base) => base,
        None => libr9::exits("selftest: sbrk regrow failed"),
    };
    // SAFETY: the range is the three pages the regrow mapped; it is whole
    // and readable.
    let bytes = regrown as *const u8;
    unsafe {
        for i in 0..3 * PAGE {
            if bytes.add(i).read_volatile() != 0 {
                libr9::exits("selftest: regrown memory not zeroed");
            }
        }
    }
    if !libr9::brk(base) {
        libr9::exits("selftest: final shrink failed");
    }
}

/// A brk into the stack fails: the kernel refuses an end that would meet
/// the stack segment, and the data segment does not move.  The address of
/// `probe` lies in the stack segment, so an end there meets the stack.
fn check_brk_into_stack_fails() {
    let probe = 0u8;
    let into_stack = core::ptr::addr_of!(probe) as usize;
    if libr9::brk(into_stack) {
        libr9::exits("selftest: brk into the stack did not fail");
    }
}

/// The bytes the heap check's `Vec` grows to: past a megabyte.
const HEAP_BYTES: usize = 1024 * 1024 + 1;

/// The length of the heap check's pattern: a prime, so that bytes copied to the
/// wrong place do not match.
const HEAP_PATTERN_LEN: usize = 251;

/// The heap checks run in a child, whose memory goes with it, and print
/// `heap: ok` when it exits `ok`.
fn check_heap() {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => use_heap(),
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => libr9::println!("heap: ok"),
                _ => libr9::exits("selftest: the heap child did not exit ok"),
            }
        }
        None => libr9::exits("selftest: the heap fork failed"),
    }
}

/// The child of [`check_heap`]: a `Vec` that grows past a megabyte with a `Box`
/// and a `String` made on the way holds what was put in it, as they do, and when
/// it is freed the same again fits without moving the break.
fn use_heap() -> ! {
    let pattern: [u8; HEAP_PATTERN_LEN] = core::array::from_fn(|i| i as u8);
    let mut bytes = Vec::new();
    fill_heap_bytes(&mut bytes, &pattern, HEAP_BYTES / 2);
    let number = black_box(Box::new(0x5a5a_a5a5_u64));
    let mut word = String::from("he");
    fill_heap_bytes(&mut bytes, &pattern, HEAP_BYTES);
    word.push_str("ap");
    check_heap_bytes(&bytes, &pattern);
    let capacity = bytes.capacity();
    drop(bytes);
    let end = libr9::sbrk(0);
    let mut bytes = Vec::with_capacity(capacity);
    fill_heap_bytes(&mut bytes, &pattern, HEAP_BYTES);
    check_heap_bytes(&bytes, &pattern);
    if *black_box(number) != 0x5a5a_a5a5 || black_box(word) != "heap" {
        libr9::exits("the heap lost a Box or a String")
    }
    if end.is_none() || libr9::sbrk(0) != end {
        libr9::exits("the heap did not use freed memory")
    }
    libr9::exits("ok")
}

/// Push whole patterns onto `bytes` until it holds at least `len` bytes.
fn fill_heap_bytes(bytes: &mut Vec<u8>, pattern: &[u8], len: usize) {
    while bytes.len() < len {
        black_box(&mut *bytes).extend_from_slice(pattern);
    }
}

/// End the child unless `bytes` is whole patterns.
fn check_heap_bytes(bytes: &Vec<u8>, pattern: &[u8]) {
    if !black_box(bytes).chunks(pattern.len()).all(|chunk| chunk == pattern) {
        libr9::exits("the heap lost bytes of a Vec")
    }
}

/// The sleep and nsec checks: `nsec` reads a monotonic clock, and
/// `sleep(20)` returns with at least 20 ms elapsed by it.
fn check_sleep_and_nsec() {
    let start = libr9::nsec();
    libr9::sleep(20);
    let elapsed = libr9::nsec().wrapping_sub(start);
    if elapsed < 20 * NS_PER_MS {
        libr9::exits("selftest: sleep(20) returned early");
    }
}

/// The preemption check: a child for each CPU spins in user mode until their maker closes a
/// descriptor they share, and the maker closes it only after a `sleep`.
/// The children never give a processor up, so the maker wakes, and the check
/// ends, only if the tick preempts a child; without preemption selftest hangs
/// here.  The check rests on that order alone and measures no time.
fn check_preemption() {
    let Some(shared) = libr9::open("/dev/null", libr9::OREAD) else {
        libr9::exits("selftest: the open for the preemption check failed");
    };
    if libr9::seek(shared, 0, libr9::SEEK_CUR).is_none() {
        libr9::exits("selftest: the seek for the preemption check failed");
    }
    for _ in 0..SPINNERS {
        interrupt::child(0, || {
            while libr9::seek(shared, 0, libr9::SEEK_CUR).is_some() {
                for _ in 0..SPIN_TURNS {
                    core::hint::spin_loop();
                }
            }
            libr9::exits("spun")
        });
    }
    libr9::sleep(10);
    if !libr9::close(shared) {
        libr9::exits("selftest: the close for the preemption check failed");
    }
    (0..SPINNERS).for_each(|_| notes::collect("spun"));
}

/// Sleeps under system call load: two children each do 2,000 8 KiB `pread`s
/// from `/dev/zero` while a third sleeps 10 ms twenty times.  The maker waits
/// for the three and exits a message that says what it got unless both load
/// children exited `zero` and the sleeping child exited `tick`.  How long the
/// sleeps take is not checked: under an emulator a stall of the host looks
/// the same as a tick that did not run.
fn check_tick_under_load() {
    let a = match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => tick_pread_child(),
        Some(libr9::Forked::Parent(a)) => a,
        None => libr9::exits("selftest: tick load fork a failed"),
    };
    let b = match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => tick_pread_child(),
        Some(libr9::Forked::Parent(b)) => b,
        None => libr9::exits("selftest: tick load fork b failed"),
    };
    let c = match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => tick_sleeper_child(),
        Some(libr9::Forked::Parent(c)) => c,
        None => libr9::exits("selftest: tick load fork c failed"),
    };
    let mut bufs = [[0u8; AWAIT_BUF_LEN]; 3];
    let mut zeros = 0u8;
    let mut ticked = false;
    for buf in bufs.iter_mut() {
        let Some(msg) = libr9::await_child(buf) else {
            libr9::exits("selftest: tick await failed");
        };
        let (pid, text) = match msg.split_once(' ') {
            Some((p, t)) => (p.parse::<u64>().ok(), t),
            None => (None, ""),
        };
        match (pid, text) {
            (Some(p), "zero") if p == a || p == b => zeros += 1,
            (Some(p), "tick") if p == c => ticked = true,
            _ => libr9::exits("selftest: a tick load child did not exit as it should"),
        }
    }
    if zeros != 2 || !ticked {
        libr9::exits("selftest: the tick load children did not all report");
    }
}

/// A load child of the tick check: it does 2,000 8 KiB `pread`s of
/// `/dev/zero`, each at the file's own offset, and exits `zero` only if
/// every one returned the whole 8 KiB.
fn tick_pread_child() -> ! {
    let fd = match libr9::open("/dev/zero", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("tick: open of /dev/zero failed"),
    };
    let mut buf = [0u8; TICK_IO];
    for _ in 0..TICK_PREAD_COUNT {
        match libr9::pread(fd, &mut buf, -1) {
            Some(TICK_IO) => {}
            _ => libr9::exits("tick: pread of /dev/zero failed"),
        }
    }
    libr9::exits("zero")
}

/// The sleeping child of the tick check: it sleeps 10 ms twenty times and
/// exits `tick`.
fn tick_sleeper_child() -> ! {
    for _ in 0..TICK_SLEEP_COUNT {
        libr9::sleep(TICK_SLEEP_MS);
    }
    libr9::exits("tick")
}

/// The stat checks: the stat of a file names it and says whether it is a
/// directory, the directory reads list a directory's children in the
/// device's order, `chdir` and the relative opens and `fd2path` walk the
/// tree, a `chdir` to a file fails, and `dup` gives a descriptor that
/// prints and one that replaces what was open.
fn check_stat() {
    check_stat_names_cons();
    check_stat_dev_is_dir();
    check_dev_lists_its_files();
    check_root_lists_its_directories();
    check_chdir_opens_and_fd2path();
    check_chdir_to_a_file_fails();
    check_dup_prints();
    check_dup_replaces();
}

/// The stat of `/dev/cons` names `cons` and is not a directory: the
/// record carries the name the walk gave it and no directory bit in the
/// mode or the qid.
fn check_stat_names_cons() {
    let mut buf = [0u8; STAT_BUF_LEN];
    let n = match libr9::stat("/dev/cons", &mut buf) {
        Some(n) => n,
        None => libr9::exits("selftest: stat of /dev/cons failed"),
    };
    match libr9::Stat::decode(&buf[..n]) {
        Ok(st) if st.name == "cons" && st.mode & libr9::DMDIR == 0 && !st.qid.is_dir() => {}
        _ => libr9::exits("selftest: the stat of /dev/cons was wrong"),
    }
}

/// The stat of `/dev` is a directory: the record carries the name the
/// root gives it and the directory bit in the mode and the qid.
fn check_stat_dev_is_dir() {
    let mut buf = [0u8; STAT_BUF_LEN];
    let n = match libr9::stat("/dev", &mut buf) {
        Some(n) => n,
        None => libr9::exits("selftest: stat of /dev failed"),
    };
    match libr9::Stat::decode(&buf[..n]) {
        Ok(st) if st.name == "dev" && st.mode & libr9::DMDIR != 0 && st.qid.is_dir() => {}
        _ => libr9::exits("selftest: the stat of /dev was not a directory"),
    }
}

/// Reading `/dev` lists exactly [`dev_files`], in order: the directory read yields the
/// records of the directory's children until the end.
fn check_dev_lists_its_files() {
    let dev = match libr9::open("/dev", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: open of /dev for reading failed"),
    };
    let files = dev_files();
    let mut buf = [0u8; STAT_BUF_LEN];
    let mut got = 0;
    let mut wrong = false;
    if libr9::read_dir(dev, &mut buf, |st| {
        if files.get(got) != Some(&st.name) {
            wrong = true;
        }
        got += 1;
    })
    .is_none()
    {
        libr9::exits("selftest: reading /dev failed");
    }
    if got != files.len() || wrong {
        libr9::exits("selftest: /dev did not list exactly its files");
    }
    if !libr9::close(dev) {
        libr9::exits("selftest: close of /dev failed");
    }
}

/// Reading `/` lists the root's directories, in the root's order.
fn check_root_lists_its_directories() {
    let root = match libr9::open("/", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: open of / for reading failed"),
    };
    let mut buf = [0u8; STAT_BUF_LEN];
    let mut got = 0;
    let mut wrong = false;
    if libr9::read_dir(root, &mut buf, |st| {
        if got >= ROOT_DIRS.len() || st.name != ROOT_DIRS[got] {
            wrong = true;
        }
        got += 1;
    })
    .is_none()
    {
        libr9::exits("selftest: reading / failed");
    }
    if got != ROOT_DIRS.len() || wrong {
        libr9::exits("selftest: / did not list the root's directories");
    }
    if !libr9::close(root) {
        libr9::exits("selftest: close of / failed");
    }
}

/// After `chdir("/dev")`, the relative open of `null` and the climb back
/// out through `../dev/zero` work — the paths clean against the current
/// directory — and `fd2path` gives the zero its whole walked path.
fn check_chdir_opens_and_fd2path() {
    if !libr9::chdir("/dev") {
        libr9::exits("selftest: chdir to /dev failed");
    }
    let null = match libr9::open("null", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of null after the chdir failed"),
    };
    if !libr9::close(null) {
        libr9::exits("selftest: the close of null after the chdir failed");
    }
    let zero = match libr9::open("../dev/zero", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of ../dev/zero after the chdir failed"),
    };
    let mut path = [0u8; PATH_BUF_LEN];
    match libr9::fd2path(zero, &mut path) {
        Some(n) if &path[..n] == b"/dev/zero" => {}
        _ => libr9::exits("selftest: fd2path did not give /dev/zero"),
    }
    if !libr9::close(zero) {
        libr9::exits("selftest: the close of ../dev/zero failed");
    }
}

/// A `chdir` to a file fails: `/dev/cons` is a file, not a directory.
fn check_chdir_to_a_file_fails() {
    if libr9::chdir("/dev/cons") {
        libr9::exits("selftest: the chdir to a file did not fail");
    }
}

/// `dup(1, -1)` takes the lowest free descriptor, and the descriptor it
/// takes prints: the copy of the console writes what the dup gave it.
fn check_dup_prints() {
    let fd = match libr9::dup(1, -1) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the dup of descriptor 1 failed"),
    };
    if fd != 3 {
        libr9::exits("selftest: the dup did not take the lowest free descriptor");
    }
    if !libr9::write_all(fd, b"dup: ok\n") {
        libr9::exits("selftest: the duplicated descriptor did not print");
    }
    if !libr9::close(fd) {
        libr9::exits("selftest: the close of the duplicated descriptor failed");
    }
}

/// A `dup` onto an open descriptor closes what was there: the descriptor
/// that held `/dev/zero` now holds the console, and the zero is gone from
/// the slot.
fn check_dup_replaces() {
    let zero = match libr9::open("/dev/zero", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of /dev/zero failed"),
    };
    let mut path = [0u8; PATH_BUF_LEN];
    match libr9::fd2path(zero, &mut path) {
        Some(n) if &path[..n] == b"/dev/zero" => {}
        _ => libr9::exits("selftest: the descriptor did not name /dev/zero"),
    }
    match libr9::dup(1, zero as i64) {
        Some(fd) if fd == zero => {}
        _ => libr9::exits("selftest: the dup onto the open descriptor failed"),
    }
    match libr9::fd2path(zero, &mut path) {
        Some(n) if &path[..n] == b"/dev/cons" => {}
        _ => libr9::exits("selftest: the dup onto the open descriptor did not replace it"),
    }
    if !libr9::close(zero) {
        libr9::exits("selftest: the close after the replacing dup failed");
    }
}

/// The boot archive and exec checks: the stat of `/boot/bin/echo` gives
/// its length, reading `/boot/lib/motd` gives the line, the archive
/// refuses a write, the execs that cannot succeed fail and leave selftest
/// running, a child that execs `/boot/bin/echo` prints the line and exits
/// with an empty message, and several children exec at once.  The checks
/// print nothing of their own: only the one child's exec prints.
fn check_boot() {
    check_boot_stat();
    check_boot_motd();
    check_boot_failed_execs();
    check_boot_exec_echo();
    check_concurrent_execs();
}

/// The stat of `/boot/bin/echo` gives its length: the record names the
/// program, is not a directory, and carries its length.
fn check_boot_stat() {
    let mut buf = [0u8; STAT_BUF_LEN];
    let n = match libr9::stat("/boot/bin/echo", &mut buf) {
        Some(n) => n,
        None => libr9::exits("selftest: stat of /boot/bin/echo failed"),
    };
    match libr9::Stat::decode(&buf[..n]) {
        Ok(st) if st.name == "echo" && st.mode & libr9::DMDIR == 0 && st.length > 0 => {}
        _ => libr9::exits("selftest: the stat of /boot/bin/echo was wrong"),
    }
}

/// Reading `/boot/lib/motd` gives the line: the file holds one line of
/// text and the read returns it whole, ending at the newline; the open
/// for writing is refused, for the archive is read-only.
fn check_boot_motd() {
    let motd = match libr9::open("/boot/lib/motd", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: open of /boot/lib/motd failed"),
    };
    let mut buf = [0u8; 256];
    match libr9::read(motd, &mut buf) {
        Some(n) if n > 0 && buf[n - 1] == b'\n' => {}
        _ => libr9::exits("selftest: reading /boot/lib/motd did not give the line"),
    }
    if !libr9::close(motd) {
        libr9::exits("selftest: close of /boot/lib/motd failed");
    }
    if libr9::open("/boot/lib/motd", libr9::OWRITE).is_some() {
        libr9::exits("selftest: the open of /boot/lib/motd for writing did not fail");
    }
}

/// The execs that cannot succeed fail and leave selftest running: a missing
/// file, `/boot/lib/motd` — not an executable image — and the `/boot/bin`
/// directory each come back refused, with the error string set.
fn check_boot_failed_execs() {
    check_failed_exec("/boot/bin/no-such-program");
    check_failed_exec("/boot/lib/motd");
    check_failed_exec("/boot/bin");
}

/// One exec that must fail: the call comes back — a success replaces the
/// process and never returns — the error string the process carries is a
/// non-empty string, and selftest goes on.
fn check_failed_exec(path: &str) {
    libr9::exec(path, &[]);
    let mut err = [0u8; ERR_BUF_LEN];
    match libr9::errstr(&mut err) {
        Some(s) if !s.is_empty() => {}
        _ => libr9::exits("selftest: the errstr after a failed exec was empty"),
    }
}

/// A child that execs `/boot/bin/echo` with `hello`, `from`, `exec`:
/// echo prints the arguments after its name, space-separated, and exits
/// with an empty message; the maker waits for it, so the line goes out
/// before the checks that follow.
fn check_boot_exec_echo() {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            libr9::exec("/boot/bin/echo", &["hello", "from", "exec"]);
            libr9::exits("selftest: the exec of /boot/bin/echo failed")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "") => {}
                _ => libr9::exits("selftest: the exec child did not exit with an empty message"),
            }
        }
        None => libr9::exits("selftest: the exec fork failed"),
    }
}

/// Children that exec at the same time: in each round four children sleep
/// until one moment, make [`EXEC_FAILS`] and [`EXEC_LONG_FAILS`] execs that fail,
/// and then each exec `/boot/bin/echo` with `-n`, which prints nothing.  They
/// load side by side, each with a new address space beside its own, and each
/// must exit with an empty message.
fn check_concurrent_execs() {
    let long = "x".repeat(EXEC_LONG);
    for _ in 0..EXEC_ROUNDS {
        let start = libr9::nsec() + EXEC_START_MS * NS_PER_MS;
        for _ in 0..EXEC_CHILDREN {
            match libr9::rfork(libr9::RFPROC) {
                Some(libr9::Forked::Child) => {
                    let wait = (start - libr9::nsec()) / NS_PER_MS;
                    libr9::sleep(wait.max(0) as u64);
                    for _ in 0..EXEC_FAILS {
                        libr9::exec("/boot/lib/motd", &[]);
                    }
                    for _ in 0..EXEC_LONG_FAILS {
                        libr9::exec("/boot/bin/echo", &[long.as_str(); 3]);
                    }
                    libr9::exec("/boot/bin/echo", &["-n"]);
                    libr9::exits("concurrent exec failed")
                }
                Some(libr9::Forked::Parent(_)) => {}
                None => libr9::exits("selftest: a concurrent exec fork failed"),
            }
        }
        for _ in 0..EXEC_CHILDREN {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "") => {}
                _ => libr9::exits("selftest: a concurrent exec child did not exit clean"),
            }
        }
    }
}

/// The number of bytes the big-transfer check moves: many times the ring,
/// so both sides block.
const BIG_TRANSFER: usize = 64 * 1024;

/// The sizes of the big-transfer check's writes: small ones, and ones that
/// take the kernel several calls each.
const SMALL_WRITE: usize = 1024;
const LONG_WRITE: usize = 32 * 1024;

/// The period of the big-transfer check's pattern: a prime, so that bytes
/// from another lap of the ring do not match.
const PATTERN_PERIOD: usize = 251;

/// The number of bytes one read of the big-transfer check moves: the ring
/// a pipe's queue holds.
const BIG_READ: usize = 8 * 1024;

/// The length of one record of the untorn-records check.
const RECORD_LEN: usize = 100;

/// The number of children of the untorn-records check and the records each
/// writes: together about ten times the ring, whose length no number of
/// records fills, so writers block in the middle of a record.  All the
/// children are alive at once, blocked.
const RECORD_CHILDREN: usize = 7;
const RECORDS_PER_CHILD: usize = 120;

/// The number of pipes, and of copies of a descriptor, that fit in a group beside selftest's
/// own three, one descriptor staying free.  Pipes alone would, but other processes have some.
const PIPES_PER_GROUP: usize = 28;
const COPIES_PER_GROUP: usize = 4;

/// The number of pipes the parent holds in the check that uses them all;
/// its child makes the rest.
const PIPES_HELD: usize = 16;

/// The seed the parent of the untorn-records check stores before each
/// fork: the child fills its records with the seed it finds, so a record
/// that holds bytes of two children is torn and fails the check.
static RECORD_SEED: AtomicU64 = AtomicU64::new(0);

/// The pipe checks: a write then a read on the two ends of one pipe,
/// both directions over one pipe, a 64 KiB transfer that blocks both
/// sides and ends at the end of the file, the end of the file after the
/// writer exits without closing, a write to a pipe whose reader has
/// closed failing with the closed-pipe string, a pipeline of three
/// processes passing a line along two pipes, seven children writing
/// 100-byte records to one pipe with no record torn, and the pipes and
/// descriptors running out and coming back.  Each check closes
/// the descriptors it made, so selftest's own descriptors stay 0, 1 and 2,
/// and only the pipeline's last stage prints: the line it copies to
/// descriptor 1.
fn check_pipes() {
    let free = free_pipes();
    check_pipe_write_then_read();
    check_pipe_both_directions();
    check_pipe_big_transfer::<SMALL_WRITE>();
    check_pipe_big_transfer::<LONG_WRITE>();
    check_pipe_eof_after_writer_exits();
    check_pipe_write_after_reader_closed();
    check_pipe_pipeline();
    check_pipe_records_untorn();
    check_pipe_descriptors_run_out();
    check_pipe_table_runs_out(free);
}

/// A write then a read on the two ends of one pipe: what the write end
/// takes, the read end gives, in the order it went in.
fn check_pipe_write_then_read() {
    let (r, w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: pipe failed"),
    };
    if !libr9::write_all(w, b"pipe: one\n") {
        libr9::exits("selftest: the write to the pipe failed");
    }
    let mut buf = [0u8; 16];
    match libr9::read(r, &mut buf) {
        Some(n) if &buf[..n] == b"pipe: one\n" => {}
        _ => libr9::exits("selftest: the read from the pipe did not give what was written"),
    }
    if !libr9::close(r) || !libr9::close(w) {
        libr9::exits("selftest: the closes of the first pipe failed");
    }
}

/// Both directions over one pipe: the pipe holds two queues, one per
/// direction, so what is written to the read end the write end reads, and
/// what is written to the write end the read end reads.
fn check_pipe_both_directions() {
    let (r, w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: the pipe for the directions check failed"),
    };
    if !libr9::write_all(r, b"back\n") {
        libr9::exits("selftest: the write to the read end failed");
    }
    let mut buf = [0u8; 8];
    match libr9::read(w, &mut buf) {
        Some(n) if &buf[..n] == b"back\n" => {}
        _ => libr9::exits("selftest: the read from the write end did not give what was written"),
    }
    if !libr9::write_all(w, b"forth\n") {
        libr9::exits("selftest: the second write to the pipe failed");
    }
    match libr9::read(r, &mut buf) {
        Some(n) if &buf[..n] == b"forth\n" => {}
        _ => libr9::exits("selftest: the second read from the pipe did not give what was written"),
    }
    if !libr9::close(r) || !libr9::close(w) {
        libr9::exits("selftest: the closes of the directions pipe failed");
    }
}

/// A child that writes 64 KiB, `CHUNK` bytes at a time, while the parent
/// reads until the end of the file: the writer blocks while the ring is full
/// and the reader while it is empty, many times over, the parent counts
/// the bytes and checks their pattern, and the end of the file comes when
/// the child exits without closing its end.
fn check_pipe_big_transfer<const CHUNK: usize>() {
    let (r, w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: the pipe for the big transfer failed"),
    };
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            let mut chunk = [0u8; CHUNK];
            for at in (0..BIG_TRANSFER).step_by(CHUNK) {
                for (i, byte) in chunk.iter_mut().enumerate() {
                    *byte = ((at + i) % PATTERN_PERIOD) as u8;
                }
                if !libr9::write_all(w, &chunk) {
                    libr9::exits("selftest: the big transfer write failed");
                }
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            if !libr9::close(w) {
                libr9::exits("selftest: the close of the big transfer write end failed");
            }
            let mut buf = [0u8; BIG_READ];
            let mut filled = 0;
            let mut pattern = true;
            loop {
                let n = match libr9::read(r, &mut buf) {
                    Some(0) => break,
                    Some(n) => n,
                    None => libr9::exits("selftest: the big transfer read failed"),
                };
                for (i, &byte) in buf[..n].iter().enumerate() {
                    if byte != ((filled + i) % PATTERN_PERIOD) as u8 {
                        pattern = false;
                    }
                }
                filled += n;
            }
            if filled != BIG_TRANSFER || !pattern {
                libr9::exits("selftest: the big transfer did not give its bytes");
            }
            let mut await_buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut await_buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: the big transfer child did not exit ok"),
            }
            if !libr9::close(r) {
                libr9::exits("selftest: the close of the big transfer read end failed");
            }
        }
        None => libr9::exits("selftest: the big transfer fork failed"),
    }
}

/// The end of the file after the writer exits without closing explicitly:
/// a child that writes a line and exits, and the parent reads the line and
/// then the end of the file.
fn check_pipe_eof_after_writer_exits() {
    let (r, w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: the pipe for the end-of-file check failed"),
    };
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            if !libr9::write_all(w, b"bye\n") {
                libr9::exits("selftest: the end-of-file write failed");
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            if !libr9::close(w) {
                libr9::exits("selftest: the close for the end-of-file check failed");
            }
            let mut buf = [0u8; 8];
            let mut got = 0;
            while got < 4 {
                match libr9::read(r, &mut buf[got..]) {
                    Some(0) => libr9::exits("selftest: the end-of-file check hit the end early"),
                    Some(n) => got += n,
                    None => libr9::exits("selftest: the end-of-file read failed"),
                }
            }
            if &buf[..4] != b"bye\n" {
                libr9::exits("selftest: the end-of-file check did not get the line");
            }
            match libr9::read(r, &mut buf) {
                Some(0) => {}
                _ => libr9::exits("selftest: the pipe did not end at the end of the file"),
            }
            let mut await_buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut await_buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: the end-of-file child did not exit ok"),
            }
            if !libr9::close(r) {
                libr9::exits("selftest: the close after the end-of-file check failed");
            }
        }
        None => libr9::exits("selftest: the end-of-file fork failed"),
    }
}

/// A write to a pipe whose reader has closed fails with the closed-pipe
/// string: the parent closes the read end, the write fails, and the error
/// string the process carries is `write on closed pipe`.
fn check_pipe_write_after_reader_closed() {
    let (r, w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: the pipe for the closed-reader check failed"),
    };
    if !libr9::close(r) {
        libr9::exits("selftest: the close of the closed-reader check failed");
    }
    if libr9::write(w, b"x").is_some() {
        libr9::exits("selftest: the write to the closed pipe did not fail");
    }
    let mut err = [0u8; ERR_BUF_LEN];
    match libr9::errstr(&mut err) {
        Some("write on closed pipe") => {}
        _ => libr9::exits("selftest: the error string after the closed-pipe write was wrong"),
    }
    if !libr9::close(w) {
        libr9::exits("selftest: the close after the closed-reader check failed");
    }
}

/// The pipeline of three processes: the head execs `/boot/bin/echo`, whose
/// output the middle `cat` copies along the second pipe to the tail `cat`,
/// which writes the line to the console.  Each stage is a child with a copy
/// of the descriptor group that places a pipe end on descriptor 0 or 1 with
/// `dup`, closes the ends it does not use, and execs; the maker closes its
/// own two ends of each pipe — for a pipe ends at the end of the file only
/// when its last write end closes — and then waits for the three, so the
/// line reaches the console between the boot check's and the echo's.
fn check_pipe_pipeline() {
    let (p1r, p1w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: the pipeline's first pipe failed"),
    };
    let (p2r, p2w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: the pipeline's second pipe failed"),
    };
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            if libr9::dup(p1w, 1).is_none() {
                libr9::exits("selftest: the pipeline head's dup failed")
            }
            if !libr9::close(p1r) || !libr9::close(p2r) || !libr9::close(p2w) {
                libr9::exits("selftest: the pipeline head's closes failed")
            }
            libr9::exec("/boot/bin/echo", &["pipeline", "check"]);
            libr9::exits("selftest: the pipeline head's exec failed")
        }
        Some(libr9::Forked::Parent(_)) => match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                if libr9::dup(p1r, 0).is_none() || libr9::dup(p2w, 1).is_none() {
                    libr9::exits("selftest: the pipeline middle's dup failed")
                }
                if !libr9::close(p1w) || !libr9::close(p2r) {
                    libr9::exits("selftest: the pipeline middle's closes failed")
                }
                libr9::exec("/boot/bin/cat", &[]);
                libr9::exits("selftest: the pipeline middle's exec failed")
            }
            Some(libr9::Forked::Parent(_)) => match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
                Some(libr9::Forked::Child) => {
                    if libr9::dup(p2r, 0).is_none() {
                        libr9::exits("selftest: the pipeline tail's dup failed")
                    }
                    if !libr9::close(p1r) || !libr9::close(p1w) || !libr9::close(p2w) {
                        libr9::exits("selftest: the pipeline tail's closes failed")
                    }
                    libr9::exec("/boot/bin/cat", &[]);
                    libr9::exits("selftest: the pipeline tail's exec failed")
                }
                Some(libr9::Forked::Parent(_)) => {
                    if !libr9::close(p1r) || !libr9::close(p1w) {
                        libr9::exits("selftest: the pipeline's first pipe close failed")
                    }
                    if !libr9::close(p2r) || !libr9::close(p2w) {
                        libr9::exits("selftest: the pipeline's second pipe close failed")
                    }
                    let mut await_buf = [0u8; AWAIT_BUF_LEN];
                    for _ in 0..3 {
                        match libr9::await_child(&mut await_buf) {
                            Some(msg) if exited_with(msg, "") => {}
                            _ => libr9::exits("selftest: a pipeline stage did not exit clean"),
                        }
                    }
                }
                None => libr9::exits("selftest: the pipeline tail fork failed"),
            },
            None => libr9::exits("selftest: the pipeline middle fork failed"),
        },
        None => libr9::exits("selftest: the pipeline head fork failed"),
    }
}

/// Seven children writing 100-byte records to one pipe while the parent
/// reads until the end of the file: each child fills its records with the
/// seed the parent stored before the fork, so a record that holds bytes of
/// two children is torn, and none is.
fn check_pipe_records_untorn() {
    let (r, w) = match libr9::pipe() {
        Some(fds) => fds,
        None => libr9::exits("selftest: the pipe for the records check failed"),
    };
    for seed in 1..=RECORD_CHILDREN as u64 {
        RECORD_SEED.store(seed, Ordering::Relaxed);
        match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                let seed = RECORD_SEED.load(Ordering::Relaxed) as u8;
                let record = [seed; RECORD_LEN];
                for _ in 0..RECORDS_PER_CHILD {
                    if libr9::write(w, &record) != Some(RECORD_LEN) {
                        libr9::exits("selftest: a records write failed");
                    }
                }
                libr9::exits("ok")
            }
            Some(libr9::Forked::Parent(_)) => {}
            None => libr9::exits("selftest: the records fork failed"),
        }
    }
    if !libr9::close(w) {
        libr9::exits("selftest: the close of the records write end failed");
    }
    let mut records = 0;
    while let Some(record) = read_record(r) {
        if record.iter().any(|&byte| byte != record[0]) {
            libr9::exits("selftest: a record was torn");
        }
        records += 1;
    }
    if records != RECORD_CHILDREN * RECORDS_PER_CHILD {
        libr9::exits("selftest: the records did not all arrive");
    }
    for _ in 0..RECORD_CHILDREN {
        let mut await_buf = [0u8; AWAIT_BUF_LEN];
        match libr9::await_child(&mut await_buf) {
            Some(msg) if exited_with(msg, "ok") => {}
            _ => libr9::exits("selftest: a records child did not exit ok"),
        }
    }
    if !libr9::close(r) {
        libr9::exits("selftest: the close of the records read end failed");
    }
}

/// The next whole record from the pipe end `fd`, or `None` at the end of
/// the file.
fn read_record(fd: u64) -> Option<[u8; RECORD_LEN]> {
    let mut record = [0u8; RECORD_LEN];
    let mut filled = 0;
    while filled < RECORD_LEN {
        match libr9::read(fd, &mut record[filled..]) {
            Some(0) if filled == 0 => return None,
            Some(0) => libr9::exits("selftest: the records ended inside a record"),
            Some(n) => filled += n,
            None => libr9::exits("selftest: the records read failed"),
        }
    }
    Some(record)
}

/// Make pipes into `pipes` until it is full.
fn make_pipes(pipes: &mut [(u64, u64)]) {
    for pipe in pipes {
        *pipe = match libr9::pipe() {
            Some(fds) => fds,
            None => libr9::exits("selftest: a pipe that should fit failed"),
        };
    }
}

/// Close both ends of all of `pipes`.
fn close_pipes(pipes: &[(u64, u64)]) {
    for &(a, b) in pipes {
        if !libr9::close(a) || !libr9::close(b) {
            libr9::exits("selftest: the close of one of many pipes failed");
        }
    }
}

/// A pipe that must fail, with the error string `want`.
fn check_pipe_refused(want: &str) {
    if libr9::pipe().is_some() {
        libr9::exits("selftest: a pipe that should not fit was made");
    }
    let mut err = [0u8; ERR_BUF_LEN];
    if libr9::errstr(&mut err) != Some(want) {
        libr9::exits("selftest: the error string after a refused pipe was wrong");
    }
}

/// With one descriptor free a pipe fails and leaves that descriptor free.
/// The second round finds every pipe and descriptor of the first given back.
fn check_pipe_descriptors_run_out() {
    for _ in 0..2 {
        let mut pipes = [(0, 0); PIPES_PER_GROUP];
        make_pipes(&mut pipes);
        let copies = [(); COPIES_PER_GROUP].map(|()| match libr9::dup(0, -1) {
            Some(fd) => fd,
            None => libr9::exits("selftest: a copy that should fit failed"),
        });
        check_pipe_refused("bad file descriptor");
        match libr9::dup(0, -1) {
            Some(fd) if libr9::close(fd) => {}
            _ => libr9::exits("selftest: a refused pipe kept a descriptor"),
        }
        if !copies.into_iter().all(libr9::close) {
            libr9::exits("selftest: the close of a copy failed");
        }
        close_pipes(&pipes);
    }
}

/// The number of pipes the kernel has to give, as other processes have some.  This process
/// holds [`PIPES_HELD`] and a child, whose own descriptors for those are closed, makes the
/// rest, exits their number, and gives them back by that.  With every pipe in use one more
/// fails.
fn free_pipes() -> usize {
    let mut held = [(0, 0); PIPES_HELD];
    make_pipes(&mut held);
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            close_pipes(&held);
            let count = core::iter::from_fn(libr9::pipe).count();
            if !last_error_is("out of memory") {
                libr9::exits("a pipe was refused for another reason");
            }
            libr9::exits(&alloc::format!("{count}"))
        }
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("selftest: the fork to use up the pipes failed"),
    }
    let mut buf = [0u8; AWAIT_BUF_LEN];
    let msg = libr9::await_child(&mut buf).and_then(|msg| msg.split_once(' '));
    let Some(count) = msg.and_then(|(_, count)| count.parse::<usize>().ok()) else {
        libr9::exits("selftest: the child that used up the pipes did not count them")
    };
    close_pipes(&held);
    PIPES_HELD + count
}

/// All `free` pipes that there were before the other checks can be used up, twice.  The
/// count is relative, so a pipe that was lost before the checks is not missed.
fn check_pipe_table_runs_out(free: usize) {
    if [(); 2].map(|()| free_pipes()) != [free; 2] {
        libr9::exits("selftest: a pipe was not given back");
    }
}

/// The maker: it awaits all four children, in whatever order they finish, and,
/// having the four wait messages the children exit with, each from its own
/// pid, echoes the console lines back and exits [`ALL_WELL`];
/// else it exits a message that says what it got.  The server on `/tmp` ends
/// first.
fn collect_four(first: u64, second: u64, third: u64, fourth: u64) -> ! {
    let mut bufs = [[0u8; AWAIT_BUF_LEN]; 4];
    let mut matched = 0u8;
    let mut got = [0u8; EXITS_MSG_LEN];
    let prefix = b"selftest: got: ";
    got[..prefix.len()].copy_from_slice(prefix);
    let mut got_len = prefix.len();
    for buf in bufs.iter_mut() {
        let len = loop {
            match libr9::await_child(buf) {
                Some(msg) => break msg.len(),
                None if last_error_is("interrupted") => {}
                None => libr9::exits("selftest: await failed"),
            }
        };
        let msg = core::str::from_utf8(&buf[..len]).unwrap_or("");
        let (pid, text) = match msg.split_once(' ') {
            Some((p, t)) => (p.parse::<u64>().ok(), t),
            None => (None, ""),
        };
        let expected = match (pid, text) {
            (Some(p), "one") if p == first => 1,
            (Some(p), "two") if p == second => 2,
            (Some(p), "three") if p == third => 4,
            (Some(p), "four") if p == fourth => 8,
            _ => 0,
        };
        matched |= expected;
        let bytes = msg.as_bytes();
        let room = EXITS_MSG_LEN - got_len;
        let take = bytes.len().min(room);
        got[got_len..got_len + take].copy_from_slice(&bytes[..take]);
        got_len += take;
    }
    if matched != 0b1111 {
        libr9::exits(core::str::from_utf8(&got[..got_len]).unwrap_or("<invalid utf-8>"))
    }
    cons::check();
    echo_lines();
    ramfs::end();
    libr9::exits(ALL_WELL)
}

/// Read lines from descriptor 0 and write each back prefixed with
/// `echo: `, until the end of the file: `^D` at the start of a line ends
/// the file, and the read returns nothing.  The line `cons` runs the checks of the
/// console that ask for keys to be typed, so nobody has to who only looks at a machine.
fn echo_lines() {
    libr9::println!("selftest: echoes each line until ^D");
    let mut line = [0u8; LINE_BUF_LEN];
    loop {
        let n = match read_console(&mut line) {
            0 => return,
            n => n,
        };
        if line[..n] == *b"cons\n" {
            cons::check_typing();
            continue;
        }
        let mut out = [0u8; ECHO_PREFIX.len() + LINE_BUF_LEN];
        out[..ECHO_PREFIX.len()].copy_from_slice(ECHO_PREFIX);
        out[ECHO_PREFIX.len()..ECHO_PREFIX.len() + n].copy_from_slice(&line[..n]);
        if !libr9::write_all(1, &out[..ECHO_PREFIX.len() + n]) {
            libr9::exits("selftest: echo write failed");
        }
    }
}

/// Read descriptor 0 once into `buf`, whatever notes come meanwhile, and return how much
/// there was.
fn read_console(buf: &mut [u8]) -> usize {
    loop {
        match libr9::read(0, buf) {
            Some(len) => return len,
            None if last_error_is("interrupted") => {}
            None => libr9::exits("selftest: the read of the console failed"),
        }
    }
}

/// The most bytes of a value the environment checks read back.
const ENV_BUF_LEN: usize = 32;

/// The environment checks: the variables of `/env`, the groups `rfork` shares,
/// copies and empties, and `create` and `remove`.  They leave no variable
/// behind and print `env: ok`.
fn check_env() {
    check_putenv_and_getenv();
    check_env_groups();
    check_env_survives_exec();
    check_lists("/env", &["first", "second"]);
    check_create_through_a_bind();
    check_remove_on_close();
    for name in ["/env/first", "/env/second"] {
        if !libr9::remove(name) {
            libr9::exits("selftest: the remove of a variable failed");
        }
    }
    if libr9::remove("/env/first") || !last_error_is("file does not exist") {
        libr9::exits("selftest: a removed variable was removed again");
    }
    check_lists("/env", &[]);
    libr9::println!("env: ok");
}

/// `/dev/wdctl` says that the watchdog is enabled, or nothing on a machine
/// without one, and refuses a message it doesn't know.
fn check_watchdog() {
    let Some(wdctl) = libr9::open("/dev/wdctl", libr9::ORDWR) else {
        libr9::exits("selftest: the open of /dev/wdctl failed")
    };
    let mut buf = [0u8; 64];
    match libr9::pread(wdctl, &mut buf, 0).map(|n| &buf[..n]) {
        Some(b"") => {}
        Some(line) if line.starts_with(b"enabled ") && line.ends_with(b" restarts\n") => {}
        _ => libr9::exits("selftest: /dev/wdctl did not read as it should"),
    }
    if libr9::write(wdctl, b"nonsense").is_some() || !libr9::close(wdctl) {
        libr9::exits("selftest: /dev/wdctl took a message it doesn't know");
    }
}

/// The programs that draw work if the machine has a screen, and say so if it has
/// none.  While one Chan has `/dev/fb` open for writing, no other can.
/// `screentest` comes last, because `spike/screen-check.sh` looks at its picture.
fn check_screen() {
    let Ok(screen) = libr9::screen::screen() else {
        if libr9::open("/dev/fb", libr9::OREAD).is_some() {
            libr9::exits("selftest: /dev/fb opened without a screen");
        }
        run("/boot/bin/fbtext", &[], "no screen");
        run("/boot/bin/fbflip", &["30"], "no screen");
        run("/boot/bin/wsys", &[], "no screen");
        return run("/boot/bin/screentest", &[], "no screen");
    };
    let Some(fb) = libr9::open("/dev/fb", libr9::OWRITE) else {
        libr9::exits("selftest: the open of /dev/fb failed")
    };
    if libr9::open("/dev/fb", libr9::OWRITE).is_some() || !libr9::close(fb) {
        libr9::exits("selftest: /dev/fb was open for writing twice");
    }
    check_text(&screen);
    run("/boot/bin/fbflip", &["30"], "");
    check_flip();
    segments::check_screen(&screen);
    windows::check(&screen);
    run("/boot/bin/screentest", &[], "");
    let Some(fb) = libr9::open("/dev/fb", libr9::OWRITE) else {
        libr9::exits("selftest: /dev/fb stayed open after screentest")
    };
    let _ = libr9::close(fb);
}

/// After a flip `/dev/fb` is the buffer that was shown before, and after a close the
/// one that is shown.  The messages work only while `/dev/fb` is open for writing.
fn check_flip() {
    let Some(ctl) = libr9::open("/dev/fbctl", libr9::OWRITE) else {
        libr9::exits("selftest: the open of /dev/fbctl failed")
    };
    if libr9::write(ctl, b"double").is_some() || !last_error_is("fb is not open for writing") {
        libr9::exits("selftest: /dev/fbctl took a message with /dev/fb closed");
    }
    let Some(fb) = libr9::open("/dev/fb", libr9::ORDWR) else {
        libr9::exits("selftest: the open of /dev/fb failed")
    };
    if libr9::write(ctl, b"flip").is_some() || !last_error_is("no hidden buffer") {
        libr9::exits("selftest: /dev/fbctl flipped to no buffer");
    }
    let send = |message: &[u8]| libr9::write(ctl, message) == Some(message.len());
    let draw = |value| libr9::pwrite(fb, &[value; 64], 0) == Some(64);
    if !send(b"double\n") || !draw(1) || !send(b"flip") || !draw(2) || !send(b"flip\n") {
        libr9::exits("selftest: the screen did not flip");
    }
    if !fb_starts_with(fb, 1) {
        libr9::exits("selftest: the hidden buffer lost its picture");
    }
    let _ = libr9::close(fb);
    let Some(fb) = libr9::open("/dev/fb", libr9::OREAD) else {
        libr9::exits("selftest: the open of /dev/fb failed")
    };
    if !fb_starts_with(fb, 2) {
        libr9::exits("selftest: /dev/fb is not what was shown last");
    }
    let _ = libr9::close(fb);
    let _ = libr9::close(ctl);
    libr9::println!("flip: ok");
}

/// Whether `fb` starts with 64 bytes of `value`.
fn fb_starts_with(fb: u64, value: u8) -> bool {
    let mut buf = [0u8; 64];
    libr9::pread(fb, &mut buf, 0) == Some(buf.len()) && buf == [value; 64]
}

/// The pixels of `r9` in the font of `fbtext`.
#[rustfmt::skip]
const TEXT_PIXELS: [&str; 20] = [
    "....................",
    "....................",
    "....................",
    ".............####...",
    "............##..##..",
    "...........##....##.",
    "...........##....##.",
    "...........##....##.",
    ".##.####...##....##.",
    "..###..##...##..###.",
    "..##.........###.##.",
    "..##.............##.",
    "..##.............##.",
    "..##........#....##.",
    "..##........##..##..",
    "..##.........####...",
    "....................",
    "....................",
    "....................",
    "....................",
];

/// More lines than any screen has rows of text.
const TEXT_LINES: usize = 200;

/// `fbtext` scrolls, and shows the last line it was given at the bottom.
fn check_text(screen: &libr9::screen::Screen) {
    use libr9::screen::PIXEL_LEN;

    let Some((read, write)) = libr9::pipe() else { libr9::exits("selftest: the pipe failed") };
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            let _ = libr9::close(write);
            if libr9::dup(read, 0).is_none() || !libr9::close(read) {
                libr9::exits("the dup failed");
            }
            libr9::exec("/boot/bin/fbtext", &[]);
            libr9::exits("the exec failed")
        }
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("selftest: the fork for fbtext failed"),
    }
    let _ = libr9::close(read);
    let sent = (0..TEXT_LINES).all(|_| libr9::write_all(write, b"scrolls away\n"))
        && libr9::write_all(write, b"r9");
    let _ = libr9::close(write);
    let mut buf = [0u8; AWAIT_BUF_LEN];
    let ended = libr9::await_child(&mut buf).is_some_and(|msg| exited_with(msg, ""));
    if !sent || !ended {
        libr9::exits("selftest: fbtext did not take its text");
    }

    let Some(fb) = libr9::open("/dev/fb", libr9::OREAD) else {
        libr9::exits("selftest: the open of /dev/fb failed")
    };
    let top = (screen.height / TEXT_PIXELS.len() - 1) * TEXT_PIXELS.len();
    for (y, want) in TEXT_PIXELS.iter().enumerate() {
        let mut row = [[0u8; PIXEL_LEN]; 20];
        let got = libr9::pread(fb, row.as_flattened_mut(), screen.offset(0, top + y));
        let same = row.iter().zip(want.bytes()).all(|(pixel, want)| {
            *pixel == if want == b'#' { [0xff; PIXEL_LEN] } else { [0, 0, 0, 0xff] }
        });
        if got != Some(row.len() * PIXEL_LEN) || !same {
            libr9::exits("selftest: fbtext drew the wrong pixels");
        }
    }
    let _ = libr9::close(fb);
    libr9::println!("fbtext: ok");
}

/// Each function in `/dev/pci`, of which a machine may have none, has the same IDs
/// in its `ctl` file as in its `raw` file.
fn check_pci() {
    let Some(dir) = libr9::open("/dev/pci", libr9::OREAD) else {
        libr9::exits("selftest: the open of /dev/pci failed")
    };
    let mut buf = [0u8; STAT_BUF_LEN];
    let read = libr9::read_dir(dir, &mut buf, |st| {
        if let Some(function) = st.name.strip_suffix("ctl") {
            check_pci_function(function);
        }
    });
    if read.is_none() || !libr9::close(dir) {
        libr9::exits("selftest: the read of /dev/pci failed");
    }
}

/// Check the files of the function that `/dev/pci` names `function`.
fn check_pci_function(function: &str) {
    let (mut ctl, mut raw) = ([0u8; 256], [0u8; 4]);
    if !libr9::chdir("/dev/pci") {
        libr9::exits("selftest: the chdir to /dev/pci failed");
    }
    let mut name = [0u8; 16];
    let mut read = |kind: &str, buf: &mut [u8]| {
        let len = function.len() + kind.len();
        name[..function.len()].copy_from_slice(function.as_bytes());
        name[function.len()..len].copy_from_slice(kind.as_bytes());
        let fd = libr9::open(core::str::from_utf8(&name[..len]).ok()?, libr9::OREAD)?;
        let n = libr9::read(fd, buf);
        let _ = libr9::close(fd);
        n
    };
    let line = read("ctl", &mut ctl).and_then(|n| core::str::from_utf8(&ctl[..n]).ok());
    let ids = line.and_then(|line| line.split(' ').nth(1)?.split_once('/'));
    let ids = ids.and_then(|(vendor, device)| {
        Some((u16::from_str_radix(vendor, 16).ok()?, u16::from_str_radix(device, 16).ok()?))
    });
    let in_raw = read("raw", &mut raw)
        .filter(|&n| n == raw.len())
        .map(|_| (u16::from_le_bytes([raw[0], raw[1]]), u16::from_le_bytes([raw[2], raw[3]])));
    if ids.is_none() || ids != in_raw || !libr9::chdir("/") {
        libr9::exits("selftest: the ctl and raw files of a pci function differ");
    }
    libr9::print!("pci {function} {}", line.unwrap_or(""));
}

/// Whether the variable `name` holds `want`, or is not there for `None`.
fn env_is(name: &str, want: Option<&str>) -> bool {
    let mut buf = [0u8; ENV_BUF_LEN];
    libr9::getenv(name, &mut buf).ok() == want.map(str::as_bytes)
}

/// A variable holds what was last put there, whole, and one never put is not
/// there.
fn check_putenv_and_getenv() {
    if libr9::putenv("first", b"a long value").is_err() || !env_is("first", Some("a long value")) {
        libr9::exits("selftest: a variable did not hold its value");
    }
    if libr9::putenv("first", b"one").is_err() || !env_is("first", Some("one")) {
        libr9::exits("selftest: a variable did not take a shorter value");
    }
    if libr9::putenv("first", &[b'x'; libr9::ENV_VALUE_MAX + 1]).is_ok()
        || !env_is("first", Some("one"))
    {
        libr9::exits("selftest: a value too long took the old one's place");
    }
    if libr9::putenv("second", b"").is_err() || !env_is("second", Some("")) {
        libr9::exits("selftest: a variable did not hold an empty value");
    }
    if !env_is("third", None) || !last_error_is("file does not exist") {
        libr9::exits("selftest: a variable that was never put was there");
    }
}

/// A child with no flag changes the parent's variable.  One with `RFENVG` sees
/// it and changes a copy, and one with `RFCENVG` sees nothing and puts one of
/// its own.
fn check_env_groups() {
    for (flag, sees, then) in [
        (0, Some("one"), "child"),
        (libr9::RFENVG, Some("child"), "child"),
        (libr9::RFCENVG, None, "child"),
    ] {
        match libr9::rfork(libr9::RFPROC | flag) {
            Some(libr9::Forked::Child) => {
                if !env_is("first", sees) {
                    libr9::exits("the child saw the wrong variable");
                }
                let value = if flag == 0 { "child" } else { "private" };
                if libr9::putenv("first", value.as_bytes()).is_err()
                    || !env_is("first", Some(value))
                {
                    libr9::exits("the child did not change the variable");
                }
                libr9::exits("ok")
            }
            Some(libr9::Forked::Parent(_)) => {
                let mut buf = [0u8; AWAIT_BUF_LEN];
                match libr9::await_child(&mut buf) {
                    Some(msg) if exited_with(msg, "ok") => {}
                    _ => libr9::exits("selftest: an environment child did not exit ok"),
                }
            }
            None => libr9::exits("selftest: the fork of an environment child failed"),
        }
        if !env_is("first", Some(then)) {
            libr9::exits("selftest: a child left the wrong variable");
        }
    }
    if libr9::rfork(libr9::RFPROC | libr9::RFENVG | libr9::RFCENVG).is_some() {
        libr9::exits("selftest: an environment was both copied and empty");
    }
}

/// A child with a copy of the environment puts a variable of its own and execs
/// `cat` of its file, which writes the value to a pipe.
fn check_env_survives_exec() {
    let Some((r, w)) = libr9::pipe() else {
        libr9::exits("selftest: the pipe of the environment check failed")
    };
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG | libr9::RFENVG) {
        Some(libr9::Forked::Child) => {
            if libr9::putenv("kept", b"by exec").is_err() || libr9::dup(w, 1).is_none() {
                libr9::exits("the child did not get ready to exec");
            }
            libr9::exec("/boot/bin/cat", &["/env/kept"]);
            libr9::exits("the exec of cat failed")
        }
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("selftest: the fork for the environment's exec failed"),
    }
    if !libr9::close(w) {
        libr9::exits("selftest: the close of the environment's pipe failed");
    }
    let mut got = [0u8; ENV_BUF_LEN];
    let mut len = 0;
    loop {
        match libr9::read(r, &mut got[len..]) {
            Some(0) => break,
            Some(n) => len += n,
            None => libr9::exits("selftest: the read of the environment's pipe failed"),
        }
    }
    let mut buf = [0u8; AWAIT_BUF_LEN];
    let clean = libr9::await_child(&mut buf).is_some_and(|msg| exited_with(msg, ""));
    if !clean || &got[..len] != b"by exec" || !libr9::close(r) {
        libr9::exits("selftest: the variable did not survive the exec");
    }
}

/// A read of the directory `path` lists `names`, in order, and no others.
fn check_lists(path: &str, names: &[&str]) {
    let Some(dir) = libr9::open(path, libr9::OREAD) else {
        libr9::exits("selftest: the open of a directory to list failed")
    };
    let mut want = names.iter();
    let mut buf = [0u8; STAT_BUF_LEN];
    let read = libr9::read_dir(dir, &mut buf, |st| {
        if want.next() != Some(&st.name) {
            libr9::exits("selftest: a directory listed what is not there");
        }
    });
    if read != Some(names.len()) || !libr9::close(dir) {
        libr9::exits("selftest: a directory did not list what is there");
    }
}

/// A file created to be removed on close goes when the process that made it
/// ends, and when it execs if the descriptor is to be closed then: the `cat`
/// it execs does not find the file.
fn check_remove_on_close() {
    for (flag, want) in [(0, "ok"), (libr9::OCEXEC, "file does not exist")] {
        match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                let mode = libr9::OWRITE | libr9::ORCLOSE | flag;
                if libr9::create("/env/brief", mode, 0o666).is_none() || !env_is("brief", Some(""))
                {
                    libr9::exits("the create failed");
                }
                if flag != 0 {
                    libr9::exec("/boot/bin/cat", &["/env/brief"]);
                }
                libr9::exits("ok")
            }
            Some(libr9::Forked::Parent(_)) => {
                let mut buf = [0u8; AWAIT_BUF_LEN];
                match libr9::await_child(&mut buf) {
                    Some(msg) if exited_with(msg, want) => {}
                    _ => libr9::exits("selftest: a file was not removed on close"),
                }
            }
            None => libr9::exits("selftest: the fork for the remove on close failed"),
        }
        if !env_is("brief", None) {
            libr9::exits("selftest: a file outlived its last descriptor");
        }
    }
}

/// With `/env` bound after `/bin`, a create in `/bin` makes a variable when
/// the bind was made with `-c`, and is refused when it was not.
fn check_create_through_a_bind() {
    run("/boot/bin/bind", &["-a", "/env", "/bin"], "");
    if libr9::create("/bin/made", libr9::OWRITE, 0o666).is_some()
        || !last_error_is("mounted directory forbids creation")
        || !env_is("made", None)
    {
        libr9::exits("selftest: a create was made where none is allowed");
    }
    run("/boot/bin/unmount", &["/bin"], "");
    run("/boot/bin/bind", &["-ac", "/env", "/bin"], "");
    let made = libr9::create("/bin/made", libr9::OWRITE, 0o666);
    let Some(fd) = made else { libr9::exits("selftest: the create in /bin failed") };
    if !libr9::write_all(fd, b"here") || !libr9::close(fd) || !env_is("made", Some("here")) {
        libr9::exits("selftest: the create in /bin did not make a variable");
    }
    if !libr9::remove("/bin/made") || !env_is("made", None) {
        libr9::exits("selftest: the remove in /bin did not remove the variable");
    }
    run("/boot/bin/unmount", &["/bin"], "");
}

/// The most bytes of a line of an `nctl` file: the descriptor, the access and
/// the device's letter, each with a space after it, and a path and a newline.
const CTL_BUF_LEN: usize = "63 rw c ".len() + PATH_BUF_LEN + "\n".len();

/// What `/fd` lists while the check of it has a file and a pipe open: selftest's
/// three descriptors, those three, and the one `/fd` is read through.
const FD_FILES: [&str; 14] =
    ["0", "0ctl", "1", "1ctl", "2", "2ctl", "3", "3ctl", "4", "4ctl", "5", "5ctl", "6", "6ctl"];

/// The checks of `/fd`: `/fd/1` opens for writing and shares what descriptor 1
/// holds, a descriptor's `ctl` file describes it, a read lists the open
/// descriptors, and a closed one is not there.
fn check_fd() {
    let Some(out) = libr9::open("/fd/1", libr9::OWRITE) else {
        libr9::exits("selftest: the open of /fd/1 failed")
    };
    if !libr9::write_all(out, b"fd: ok\n") || !libr9::close(out) {
        libr9::exits("selftest: the write through /fd/1 failed");
    }
    let (Some(null), Some((r, w))) = (libr9::open("/dev/null", libr9::OWRITE), libr9::pipe())
    else {
        libr9::exits("selftest: the opens for the check of /fd failed")
    };
    check_fd_ctl(null, "w c /dev/null");
    check_fd_ctl(r, "rw | #|/data");
    check_lists("/fd", &FD_FILES);
    let mut path = [0u8; PATH_BUF_LEN];
    if libr9::open(fd_path(null, "", &mut path), libr9::OREAD).is_some()
        || !last_error_is("permission denied")
    {
        libr9::exits("selftest: /fd opened a file for more than it was open for");
    }
    for fd in [null, r, w] {
        if !libr9::close(fd) {
            libr9::exits("selftest: a close of the check of /fd failed");
        }
    }
    if libr9::open(fd_path(null, "ctl", &mut path), libr9::OREAD).is_some()
        || !last_error_is("file does not exist")
    {
        libr9::exits("selftest: /fd held a descriptor that was closed");
    }
}

/// The path in `/fd` of the descriptor `fd`, which is below 100, with `end`
/// after it.
fn fd_path<'a>(fd: u64, end: &str, buf: &'a mut [u8; PATH_BUF_LEN]) -> &'a str {
    let digits = [b'0' + (fd / 10) as u8, b'0' + (fd % 10) as u8];
    let digits = &digits[usize::from(fd < 10)..];
    let mut len = 0;
    for part in [b"/fd/", digits, end.as_bytes()] {
        buf[len..len + part.len()].copy_from_slice(part);
        len += part.len();
    }
    core::str::from_utf8(&buf[..len]).unwrap_or("")
}

/// The `ctl` file of the descriptor `fd` reads as the number and `want`.
fn check_fd_ctl(fd: u64, want: &str) {
    let mut path = [0u8; PATH_BUF_LEN];
    let Some(ctl) = libr9::open(fd_path(fd, "ctl", &mut path), libr9::OREAD) else {
        libr9::exits("selftest: the open of a ctl file failed")
    };
    let mut buf = [0u8; CTL_BUF_LEN];
    let n = libr9::read(ctl, &mut buf).unwrap_or(0);
    let line = core::str::from_utf8(&buf[..n]).ok().and_then(|line| line.strip_suffix('\n'));
    let fields = line.and_then(|line| line.split_once(' '));
    if !fields.is_some_and(|(number, rest)| number.parse() == Ok(fd) && rest == want) {
        libr9::exits("selftest: a ctl file did not describe its descriptor");
    }
    if libr9::read(ctl, &mut buf) != Some(0) || !libr9::close(ctl) {
        libr9::exits("selftest: a ctl file did not end after its line");
    }
}

/// The checks of `/srv`: a child posts one end of a pipe and ends, and the
/// file holds that end, which nobody else has open, until it is removed.
/// Whoever has opened it by then keeps it, and the pipe ends with the last.
/// A read lists the file while it is there.
fn check_srv() {
    check_echo_posts();
    let Some((held, writer)) = libr9::pipe() else {
        libr9::exits("selftest: the pipe of the check of /srv failed")
    };
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => post_and_exit(held),
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("selftest: the fork for the check of /srv failed"),
    }
    let mut buf = [0u8; AWAIT_BUF_LEN];
    if !libr9::close(held)
        || !libr9::await_child(&mut buf).is_some_and(|msg| exited_with(msg, "ok"))
    {
        libr9::exits("selftest: the child did not post its pipe");
    }
    check_lists("/srv", &["pipe"]);
    let Some(opened) = libr9::open("/srv/pipe", libr9::OREAD) else {
        libr9::exits("selftest: the open of the posted pipe failed")
    };
    if libr9::create("/srv/pipe", libr9::OWRITE, 0o666).is_some()
        || !last_error_is("file already exists")
    {
        libr9::exits("selftest: a posted file was made again");
    }
    if !libr9::remove("/srv/pipe")
        || libr9::open("/srv/pipe", libr9::OREAD).is_some()
        || !last_error_is("file does not exist")
    {
        libr9::exits("selftest: a removed post was still there");
    }
    check_lists("/srv", &[]);
    if !libr9::write_all(writer, b"srv: ok\n") {
        libr9::exits("selftest: the write to the posted pipe failed");
    }
    match libr9::read(opened, &mut buf) {
        Some(n) if &buf[..n] == b"srv: ok\n" && libr9::write_all(1, &buf[..n]) => {}
        _ => libr9::exits("selftest: the posted pipe gave the wrong bytes"),
    }
    if !libr9::close(opened) || libr9::read(writer, &mut buf) != Some(0) || !libr9::close(writer) {
        libr9::exits("selftest: the posted pipe outlived its last descriptor");
    }
}

/// `echo` writes its line in one write: two numbers are refused whole, though
/// the first alone would post, and one number posts.
fn check_echo_posts() {
    let (Some(null), Some(post)) = (
        libr9::open("/dev/null", libr9::OWRITE),
        libr9::create("/srv/echoed", libr9::OWRITE, 0o666),
    ) else {
        libr9::exits("selftest: the opens for the post by echo failed")
    };
    let mut path = [0u8; PATH_BUF_LEN];
    let number = fd_path(null, "", &mut path).trim_start_matches("/fd/");
    for (args, want) in [(&[number, number][..], "bad argument"), (&[number], "")] {
        match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                if libr9::dup(post, 1).is_none() || !libr9::close(2) {
                    libr9::exits("the child did not get ready to post");
                }
                libr9::exec("/boot/bin/echo", args);
                libr9::exits("the exec of echo failed")
            }
            Some(libr9::Forked::Parent(_)) => {}
            None => libr9::exits("selftest: the fork for the post by echo failed"),
        }
        let mut buf = [0u8; AWAIT_BUF_LEN];
        if !libr9::await_child(&mut buf).is_some_and(|msg| exited_with(msg, want)) {
            libr9::exits("selftest: echo did not write its line in one write");
        }
    }
    let Some(opened) = libr9::open("/srv/echoed", libr9::OWRITE) else {
        libr9::exits("selftest: echo did not post the descriptor")
    };
    if !libr9::remove("/srv/echoed") {
        libr9::exits("selftest: the remove of what echo posted failed");
    }
    for fd in [null, post, opened] {
        if !libr9::close(fd) {
            libr9::exits("selftest: a close after the post by echo failed");
        }
    }
}

/// The child of [`check_srv`]: post the descriptor `fd` as `/srv/pipe`, find
/// that a second post is refused, and end.
fn post_and_exit(fd: u64) -> ! {
    let Some(post) = libr9::create("/srv/pipe", libr9::OWRITE, 0o666) else {
        libr9::exits("the create in /srv failed")
    };
    libr9::print(post, format_args!("{fd}"));
    if libr9::write(post, b"0").is_some() || !last_error_is("already posted") {
        libr9::exits("a second post was taken");
    }
    libr9::exits("ok")
}

/// The most bytes a file of a process holds: its arguments.
const PROC_BUF_LEN: usize = 256;

/// A `cat` that a child execs on the read end of a new pipe, blocked there.
struct BlockedCat {
    r: u64,
    w: u64,
    pid: u64,
    parent: u64,
}

impl BlockedCat {
    /// Start the `cat` and wait until it sleeps under its new name.
    fn start() -> BlockedCat {
        let Some((r, w)) = libr9::pipe() else {
            libr9::exits("selftest: the pipe of a cat failed")
        };
        let pid = match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                if !libr9::close(w) {
                    libr9::exits("the child did not close the pipe");
                }
                libr9::exec("/boot/bin/cat", &[fd_path(r, "", &mut [0u8; PATH_BUF_LEN])]);
                libr9::exits("the exec of cat failed")
            }
            Some(libr9::Forked::Parent(pid)) => pid,
            None => libr9::exits("selftest: the fork for a cat failed"),
        };
        loop {
            match process(pid, &mut [0u8; PROC_BUF_LEN]) {
                Some(("cat", "Sleeping", parent)) => return BlockedCat { r, w, pid, parent },
                Some(("selftest" | "cat", ..)) => {
                    libr9::sleep(1);
                }
                _ => libr9::exits("selftest: the status of a child was wrong"),
            }
        }
    }

    /// Wake the `cat` with the end of its pipe, and check that it ends with
    /// `want`: nothing unless it was killed.
    fn end(self, want: &str) {
        if !libr9::close(self.w) || !libr9::close(self.r) {
            libr9::exits("selftest: the close of the pipe of a cat failed");
        }
        let mut msg = [0u8; AWAIT_BUF_LEN];
        if !libr9::await_child(&mut msg).is_some_and(|msg| exited_with(msg, want)) {
            libr9::exits("selftest: a cat did not end as it should");
        }
    }
}

/// The pid of the kernel's first process, which runs as long as the kernel.
const KERNEL_PID: u64 = 1;

/// The checks of `/proc`, which return selftest's own pid: a child execs `cat` on a
/// pipe, where it blocks, and is found under its new name with its arguments.
/// Its parent is `selftest`, whose own status says so, as does that of the parent of that,
/// which waits.  A kernel process cannot be killed.  Then the child is killed through its `ctl`.
/// The end of the pipe alone would make `cat` exit with nothing to say.  Last, a child kills itself.
fn check_proc() -> u64 {
    let cat = BlockedCat::start();
    let (child, own) = (cat.pid, cat.parent);
    let mut buf = [0u8; PROC_BUF_LEN];
    let Some(("selftest", "Running", parent)) = process(own, &mut buf) else {
        libr9::exits("selftest: its own status was wrong")
    };
    if !matches!(process(parent, &mut buf), Some(("selftest", "Sleeping", _))) {
        libr9::exits("selftest: its parent's status was wrong");
    }
    let mut path = [0u8; PATH_BUF_LEN];
    let want = [b"/boot/bin/cat ", fd_path(cat.r, "", &mut path).as_bytes()];
    let args = read_proc(child, "/args", &mut buf).unwrap_or("").as_bytes();
    if args.strip_prefix(want[0]) != Some(want[1]) {
        libr9::exits("selftest: the arguments of a child were wrong");
    }
    if !proc_lists(own) || !proc_lists(child) {
        libr9::exits("selftest: /proc did not list a process");
    }
    if write_ctl(child, b"halt") || !last_error_is("bad process control message") {
        libr9::exits("selftest: a ctl took a message it does not know");
    }
    if write_ctl(KERNEL_PID, b"kill") || !last_error_is("permission denied") {
        libr9::exits("selftest: a kernel process was killed");
    }
    if !write_ctl(child, b"kill") {
        libr9::exits("selftest: the kill of a child failed");
    }
    cat.end("killed");
    if read_proc(child, "/status", &mut buf).is_some()
        || !last_error_is("process does not exist")
        || proc_lists(child)
    {
        libr9::exits("selftest: /proc held a process that ended");
    }
    check_own_ctl();
    libr9::println!("proc: ok");
    own
}

/// A child that writes `kill` to its own `ctl` ends as `killed` and never
/// returns from the write.  It has its pid from its parent, through a pipe.
fn check_own_ctl() {
    let Some((r, w)) = libr9::pipe() else {
        libr9::exits("selftest: the pipe of the check of its own ctl failed")
    };
    let child = match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            let mut pid = [0u8; 8];
            if libr9::read(r, &mut pid) != Some(pid.len()) {
                libr9::exits("the child did not get its pid");
            }
            write_ctl(u64::from_le_bytes(pid), b"kill");
            libr9::exits("not killed")
        }
        Some(libr9::Forked::Parent(child)) => child,
        None => libr9::exits("selftest: the fork for the check of its own ctl failed"),
    };
    if !libr9::write_all(w, &child.to_le_bytes()) {
        libr9::exits("selftest: the write of a child's pid failed");
    }
    let mut msg = [0u8; AWAIT_BUF_LEN];
    if !libr9::await_child(&mut msg).is_some_and(|msg| exited_with(msg, "killed")) {
        libr9::exits("selftest: a child that killed itself did not end as killed");
    }
    if !libr9::close(r) || !libr9::close(w) {
        libr9::exits("selftest: the close of the pipe of a child failed");
    }
}

/// The path in `/proc` of the process `pid`, with `end` after it.
fn proc_path<'a>(pid: u64, end: &str, buf: &'a mut [u8; PATH_BUF_LEN]) -> &'a str {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    let mut left = pid;
    while left > 0 {
        at -= 1;
        digits[at] = b'0' + (left % 10) as u8;
        left /= 10;
    }
    let mut len = 0;
    for part in [b"/proc/", &digits[at..], end.as_bytes()] {
        buf[len..len + part.len()].copy_from_slice(part);
        len += part.len();
    }
    core::str::from_utf8(&buf[..len]).unwrap_or("")
}

/// What the file `file` of the process `pid` reads as.
fn read_proc<'a>(pid: u64, file: &str, buf: &'a mut [u8; PROC_BUF_LEN]) -> Option<&'a str> {
    let mut path = [0u8; PATH_BUF_LEN];
    let fd = libr9::open(proc_path(pid, file, &mut path), libr9::OREAD)?;
    let read = libr9::read(fd, buf);
    if !libr9::close(fd) {
        libr9::exits("selftest: the close of a file in /proc failed");
    }
    core::str::from_utf8(&buf[..read?]).ok()
}

/// The name, the state and the parent of the process `pid`, whose status must
/// say it is `pid`.
fn process(pid: u64, buf: &mut [u8; PROC_BUF_LEN]) -> Option<(&str, &str, u64)> {
    let line = read_proc(pid, "/status", buf)?.strip_suffix('\n')?;
    let mut pids = line.get(68..)?.split_whitespace().map(|field| field.parse().ok());
    if pids.next()? != Some(pid) {
        return None;
    }
    Some((line.get(..27)?.trim_end(), line.get(56..67)?.trim_end(), pids.next()??))
}

/// Write `message` to the `ctl` of the process `pid`, and return whether it was
/// taken.
fn write_ctl(pid: u64, message: &[u8]) -> bool {
    let mut path = [0u8; PATH_BUF_LEN];
    let Some(ctl) = libr9::open(proc_path(pid, "/ctl", &mut path), libr9::OWRITE) else {
        libr9::exits("selftest: the open of the ctl of a process failed")
    };
    let taken = libr9::write(ctl, message) == Some(message.len());
    if !libr9::close(ctl) {
        libr9::exits("selftest: the close of the ctl of a process failed");
    }
    taken
}

/// Whether a read of `/proc` lists the process `pid`.
fn proc_lists(pid: u64) -> bool {
    let Some(dir) = libr9::open("/proc", libr9::OREAD) else {
        libr9::exits("selftest: the open of /proc failed")
    };
    let mut found = false;
    let mut buf = [0u8; STAT_BUF_LEN];
    let read = libr9::read_dir(dir, &mut buf, |st| {
        found |= st.qid.is_dir() && st.name.parse() == Ok(pid);
    });
    if read.is_none() || !libr9::close(dir) {
        libr9::exits("selftest: the read of /proc failed");
    }
    found
}

/// The checks of `ps` and `kill`, for selftest whose pid is `own`.  None is timed.
fn check_ps_and_kill(own: u64) {
    check_ps_lists(own);
    check_kill_x_kills();
    check_kill_name_prints();
    run("/boot/bin/ps", &["x"], "usage");
    run("/boot/bin/kill", &[], "usage");
}

/// `ps` lists selftest, whose pid is `own`, and itself, running, each under its own
/// pid and with its fields in their columns, and every pid is higher than the
/// one before.
fn check_ps_lists(own: u64) {
    let ps = harness::capture("/boot/bin/ps", &[], b"");
    harness::expect(ps.errors.is_empty() && ps.status.is_empty(), "ps failed");
    let owner = libr9::process(own).ok().flatten().map(|own| own.owner).unwrap_or_default();
    let owner = alloc::format!("{owner:<10} ");
    let (mut last, mut saw_init, mut saw_ps) = (0, false, false);
    for line in ps.output.lines() {
        let line = line.strip_prefix(&*owner).unwrap_or("");
        let pid = line.get(..8).and_then(|pid| pid.trim_start().parse().ok());
        let (Some(pid), Some(state), Some(name)) = (pid, line.get(24..36), line.get(36..)) else {
            libr9::exits("selftest: ps printed a wrong line")
        };
        if pid <= last {
            libr9::exits("selftest: ps did not list by pid");
        }
        last = pid;
        saw_init |= pid == own && name == "selftest";
        saw_ps |= pid == ps.pid && name == "ps" && state == " Running    ";
    }
    if !saw_init || !saw_ps {
        libr9::exits("selftest: ps did not list the processes");
    }
}

/// `kill -x` ends a blocked `cat` as `killed`, with its pipe still open, and says of
/// its pid then that the process does not exist.  The `cat` may end before the
/// command does.  With an operand that is no pid it kills none.
fn check_kill_x_kills() {
    let mut digits = [0u8; 20];
    let cat = BlockedCat::start();
    run("/boot/bin/kill", &["-x", pid_digits(cat.pid, &mut digits), "x"], "usage");
    cat.end("");
    let cat = BlockedCat::start();
    let pid = pid_digits(cat.pid, &mut digits);
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            libr9::exec("/boot/bin/kill", &["-x", pid]);
            libr9::exits("the exec of kill failed")
        }
        Some(libr9::Forked::Parent(_)) => {}
        None => libr9::exits("selftest: the fork for kill failed"),
    }
    for _ in 0..2 {
        let mut buf = [0u8; AWAIT_BUF_LEN];
        let msg = libr9::await_child(&mut buf).unwrap_or("");
        let is_cat = msg.split_once(' ').is_some_and(|(ended, _)| ended == pid);
        if !exited_with(msg, if is_cat { "killed" } else { "" }) {
            libr9::exits("selftest: kill or the cat it killed did not end as it should");
        }
    }
    if !libr9::close(cat.w) || !libr9::close(cat.r) {
        libr9::exits("selftest: the close of the pipe of a cat failed");
    }
    run("/boot/bin/kill", &["-x", pid], "process does not exist");
    check_kill_x_carries_on();
}

/// `kill -x` goes on after a process it cannot kill, the kernel's first, and exits
/// with the last error, of a pid no process has.  A pid is a number however it is written.
fn check_kill_x_carries_on() {
    run("/boot/bin/kill", &["-x", "1", "+0099999999"], "process does not exist");
}

/// `kill cat` prints the one line for the only `cat`, which is blocked and
/// which that leaves alone, and `kill kill` prints none for itself.
fn check_kill_name_prints() {
    let cat = BlockedCat::start();
    let line = alloc::format!("@ echo kill >/proc/{}/ctl\n", cat.pid);
    harness::capture("/boot/bin/kill", &["cat"], b"").expect_ok(&line);
    cat.end("");
    harness::capture("/boot/bin/kill", &["kill"], b"").expect_ok("");
}

/// The decimal digits of `pid` in `buf`, as text: the most bytes a pid
/// takes.
fn pid_digits(pid: u64, buf: &mut [u8; 20]) -> &str {
    let mut at = buf.len();
    let mut left = pid;
    loop {
        at -= 1;
        buf[at] = b'0' + (left % 10) as u8;
        left /= 10;
        if left == 0 {
            break;
        }
    }
    core::str::from_utf8(&buf[at..]).unwrap_or("")
}

/// The name-space checks: `#` names, binds, unions and their order, and the
/// groups `rfork` shares, copies and replaces, and the `bind`, `unmount` and
/// `mount` commands.  They print nothing of their own but the one exec's line
/// and what the commands say when they are refused or used wrongly.
fn check_namespace() {
    check_hash_cons();
    check_opens_of_dev_are_apart();
    check_bind_bin();
    check_bind_union_before();
    check_chdir_under_a_bind();
    check_bind_order();
    check_bind_deep();
    check_bind_mismatch();
    check_rfnameg_binds_private();
    check_shared_bind();
    check_rfcnameg_sees_no_binds();
    check_bind_union_fills();
    check_stat_names_the_path();
    check_no_walk_through_a_file();
    check_bind_and_unmount_commands();
    check_mount_command();
}

/// The stat of a path carries the path's last element as the name:
/// `/boot/lib` is bound onto `/srv`, and the stat of `/srv` says `srv`.
fn check_stat_names_the_path() {
    let mut buf = [0u8; STAT_BUF_LEN];
    match libr9::stat("/srv", &mut buf).map(|n| libr9::Stat::decode(&buf[..n])) {
        Some(Ok(st)) if st.name == "srv" && st.qid.is_dir() => {}
        _ => libr9::exits("selftest: the stat of /srv did not name it"),
    }
}

/// Nothing is walked from a file: `/dev/cons/null` is not there.
fn check_no_walk_through_a_file() {
    if libr9::open("/dev/cons/null", libr9::OREAD).is_some() || !last_error_is("not a directory") {
        libr9::exits("selftest: a file was walked through");
    }
}

/// `/bin` through the commands: `bind` puts the archive's programs there and
/// then the files of `/dev` after them, and a read lists the one and then the
/// other.  An `unmount` with an empty name is refused and takes nothing,
/// `unmount /dev /bin` takes the first member of `/dev`, the console, away
/// again, those of `#w`, `#$`, `#f`, `#i`, `#A`, `#S` and `#u` the others, `bind -bc` puts all
/// first, `unmount /bin` empties it, and one more is refused.
fn check_bind_and_unmount_commands() {
    run("/boot/bin/bind", &["/boot/bin", "/bin"], "");
    run("/boot/bin/bind", &["-a", "/dev", "/bin"], "");
    check_bin_lists(&[&BOOT_PROGRAMS, &dev_files()]);
    check_two_readers_share_a_union();
    run("/bin/unmount", &["", "/bin"], "bad path");
    check_command_usage();
    check_bin_lists(&[&BOOT_PROGRAMS, &dev_files()]);
    run("/bin/unmount", &["/dev", "/bin"], "");
    run("/bin/unmount", &["#w", "/bin"], "");
    run("/bin/unmount", &["#$", "/bin"], "");
    run("/bin/unmount", &["#f", "/bin"], "");
    run("/bin/unmount", &["#i", "/bin"], "");
    run("/bin/unmount", &["#A", "/bin"], "");
    run("/bin/unmount", &["#S", "/bin"], "");
    run("/bin/unmount", &["#u", "/bin"], "");
    check_bin_lists(&[&BOOT_PROGRAMS]);
    if libr9::open("/bin/cons", libr9::OREAD).is_some() {
        libr9::exits("selftest: /bin/cons survived the unmount");
    }
    check_union_finds("/bin/echo");
    run("/bin/bind", &["-bc", "/dev", "/bin"], "");
    check_bin_lists(&[&dev_files(), &BOOT_PROGRAMS]);
    run("/bin/unmount", &["/bin"], "");
    check_bin_lists(&[]);
    run("/boot/bin/unmount", &["--", "/bin"], "not mounted");
}

/// The `mount` command's checks: with no operands, too many, or both `-a` and
/// `-b` it says how it is used and exits `usage`, and a file that cannot carry
/// 9P — `/dev/null` — is refused with the kernel's error for it, `cannot mount
/// that file`.
fn check_mount_command() {
    let wrong: [&[&str]; 3] =
        [&[], &["/dev/null", "/tmp", "spec", "more"], &["-a", "-b", "/dev/null", "/tmp"]];
    for args in wrong {
        run("/boot/bin/mount", args, "usage");
    }
    run("/boot/bin/mount", &["/dev/null", "/tmp"], "cannot mount that file");
}

/// `bind` and `unmount` with too few names or too many, with a flag they do
/// not have, or with flags that do not go together say how they are used and
/// exit `usage`.
fn check_command_usage() {
    let wrong: [&[&str]; 4] =
        [&["/dev"], &["/dev", "/bin", "/tmp"], &["-ax", "/dev", "/bin"], &["-ab", "/dev", "/bin"]];
    for args in wrong {
        run("/boot/bin/bind", args, "usage");
    }
    let wrong: [&[&str]; 3] = [&[], &["/dev", "/bin", "/tmp"], &["-a", "/bin"]];
    for args in wrong {
        run("/boot/bin/unmount", args, "usage");
    }
}

/// Two children that read `/bin` through one descriptor, a record at a time
/// and yielding between, get each record once between them.  Each exits with
/// a number in hexadecimal that has a bit for the place of each of its records in the listing.
/// A name may be there twice, as that of a program and of a device's file.
fn check_two_readers_share_a_union() {
    let Some(bin) = libr9::open("/bin", libr9::OREAD) else {
        libr9::exits("selftest: the open of the shared /bin failed")
    };
    for _ in 0..2 {
        match libr9::rfork(libr9::RFPROC) {
            Some(libr9::Forked::Child) => union_reader(bin),
            Some(libr9::Forked::Parent(_)) => {}
            None => libr9::exits("selftest: the fork of a union reader failed"),
        }
    }
    let readers = [(); 2].map(|()| {
        let mut buf = [0u8; AWAIT_BUF_LEN];
        let places = libr9::await_child(&mut buf).and_then(|msg| msg.split_once(' '));
        places.and_then(|(_, places)| u128::from_str_radix(places, 16).ok())
    });
    let [Some(first), Some(second)] = readers else {
        libr9::exits("selftest: a union reader failed")
    };
    let all = (1 << (BOOT_PROGRAMS.len() + dev_files().len())) - 1;
    if first & second != 0 || first | second != all {
        libr9::exits("selftest: two readers did not share the union");
    }
    if !libr9::close(bin) {
        libr9::exits("selftest: the close of the shared /bin failed");
    }
}

/// One child of [`check_two_readers_share_a_union`].
fn union_reader(bin: u64) -> ! {
    let dev_files = dev_files();
    let mut places = 0u128;
    for _ in 0..=UNION_RECORDS {
        let mut buf = [0u8; ONE_RECORD_LEN];
        let n = match libr9::read(bin, &mut buf) {
            Some(0) => libr9::exits(&alloc::format!("{places:x}")),
            Some(n) => n,
            None => libr9::exits("read failed"),
        };
        let place = libr9::Stat::decode(&buf[..n]).ok().and_then(|stat| {
            if stat.ty == u16::from(b'r') {
                BOOT_PROGRAMS.iter().position(|&known| known == stat.name)
            } else {
                let place = dev_files.iter().position(|&known| known == stat.name)?;
                Some(BOOT_PROGRAMS.len() + place)
            }
        });
        match place.map(|place| 1 << place) {
            Some(bit) if places & bit == 0 => places |= bit,
            _ => libr9::exits("wrong record"),
        }
        libr9::sleep(0);
    }
    libr9::exits("no end")
}

/// Run the program at `path` with `args` in a child that shares the name
/// space, and check that it exits with `want`.
/// The program has its own copy of the descriptors, so what it leaves open closes
/// with it.
fn run(path: &str, args: &[&str], want: &str) {
    match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => {
            libr9::exec(path, args);
            libr9::exits("the exec failed")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, want) => {}
                _ => libr9::exits("selftest: a command did not exit as it should"),
            }
        }
        None => libr9::exits("selftest: the fork for a command failed"),
    }
}

/// A read of `/bin` lists the names in `lists`, one list after another, and
/// lists them again after a seek to the start.
fn check_bin_lists(lists: &[&[&str]]) {
    let Some(bin) = libr9::open("/bin", libr9::OREAD) else {
        libr9::exits("selftest: the open of /bin failed")
    };
    for _ in 0..2 {
        let mut want = lists.iter().copied().flatten();
        let mut buf = [0u8; STAT_BUF_LEN];
        let read = libr9::read_dir(bin, &mut buf, |st| {
            if want.next() != Some(&st.name) {
                libr9::exits("selftest: /bin listed what is not bound there");
            }
        });
        if read.is_none() || want.next().is_some() {
            libr9::exits("selftest: /bin did not list what is bound there");
        }
        if libr9::seek(bin, 0, libr9::SEEK_SET) != Some(0) {
            libr9::exits("selftest: the rewind of /bin failed");
        }
    }
    if !libr9::close(bin) {
        libr9::exits("selftest: the close of /bin failed");
    }
}

/// `#c/cons` opens: the `#` name attaches to the console's root and walks
/// the file there.  After a `chdir` to `#c` a relative path is walked there
/// too, and a `..` stops at the device.
fn check_hash_cons() {
    let cons = match libr9::open("#c/cons", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: open of #c/cons failed"),
    };
    if !libr9::close(cons) {
        libr9::exits("selftest: close of #c/cons failed");
    }
    if !libr9::chdir("#c") {
        libr9::exits("selftest: the chdir to #c failed");
    }
    check_open_is_named("../null", "#c/null");
    if !libr9::chdir("/") {
        libr9::exits("selftest: the chdir back to / failed");
    }
}

/// `path` opens, and `fd2path` gives `name` for it.
fn check_open_is_named(path: &str, name: &str) {
    let fd = match libr9::open(path, libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of a named file failed"),
    };
    let mut buf = [0u8; PATH_BUF_LEN];
    match libr9::fd2path(fd, &mut buf) {
        Some(n) if &buf[..n] == name.as_bytes() => {}
        _ => libr9::exits("selftest: fd2path did not give the path walked"),
    }
    if !libr9::close(fd) {
        libr9::exits("selftest: the close of a named file failed");
    }
}

/// Two opens of `/dev`, a mount point, read apart: the second starts at
/// the beginning when the first is at the end.
fn check_opens_of_dev_are_apart() {
    let (first, second) =
        match (libr9::open("/dev", libr9::OREAD), libr9::open("/dev", libr9::OREAD)) {
            (Some(first), Some(second)) => (first, second),
            _ => libr9::exits("selftest: the two opens of /dev failed"),
        };
    for fd in [first, second] {
        let mut buf = [0u8; STAT_BUF_LEN];
        if libr9::read_dir(fd, &mut buf, |_| {}) != Some(dev_files().len()) {
            libr9::exits("selftest: an open of /dev did not read from the start");
        }
        if !libr9::close(fd) {
            libr9::exits("selftest: the close of /dev failed");
        }
    }
}

/// `bind /boot/bin /bin` makes the archive's `bin` directory the whole of
/// `/bin`: a child execs `/bin/echo` and prints its line, and the `fd2path`
/// of `/bin/echo` opened for reading gives the name the file was reached
/// by.
fn check_bind_bin() {
    if !libr9::bind("/boot/bin", "/bin", libr9::MREPL) {
        libr9::exits("selftest: the bind of /boot/bin onto /bin failed");
    }
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            libr9::exec("/bin/echo", &["hello", "from", "bind"]);
            libr9::exits("selftest: the exec of /bin/echo failed")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "") => {}
                _ => {
                    libr9::exits("selftest: the /bin/echo child did not exit with an empty message")
                }
            }
        }
        None => libr9::exits("selftest: the bind exec fork failed"),
    }
    let echo = match libr9::open("/bin/echo", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of /bin/echo under the bind failed"),
    };
    let mut path = [0u8; PATH_BUF_LEN];
    match libr9::fd2path(echo, &mut path) {
        Some(n) if &path[..n] == b"/bin/echo" => {}
        _ => libr9::exits("selftest: fd2path did not give /bin/echo"),
    }
    if !libr9::close(echo) {
        libr9::exits("selftest: the close of /bin/echo under the bind failed");
    }
}

/// `MBEFORE /dev /bin` puts the console before the archive in the union
/// mounted on `/bin`: `/bin/cons` opens and `/bin/echo` opens, the console
/// walking the one the archive the other.
fn check_bind_union_before() {
    if !libr9::bind("/dev", "/bin", libr9::MBEFORE) {
        libr9::exits("selftest: the before bind of /dev onto /bin failed");
    }
    check_union_finds("/bin/cons");
    check_union_finds("/bin/echo");
}

/// After `chdir("/bin")`, a mount point, a relative open walks the union
/// and is named under `/bin`.
fn check_chdir_under_a_bind() {
    if !libr9::chdir("/bin") {
        libr9::exits("selftest: the chdir to /bin failed");
    }
    check_open_is_named("cons", "/bin/cons");
    check_open_is_named("echo", "/bin/echo");
    if !libr9::chdir("/") {
        libr9::exits("selftest: the chdir back to / failed");
    }
}

/// `MAFTER / /boot` adds the root's directories to `/boot` behind its own:
/// `/boot/tmp` is there, and `/boot/bin` is still the archive's and not the
/// root's empty one.  `MBEFORE /boot/rc /boot` puts the scripts' `bin`, which has no `echo`,
/// first, and `/boot/rc` is still there behind it.  A child does this in a fresh group, where
/// nothing else is bound.
fn check_bind_order() {
    match libr9::rfork(libr9::RFPROC | libr9::RFCNAMEG) {
        Some(libr9::Forked::Child) => {
            if !libr9::bind("/", "/boot", libr9::MAFTER) {
                libr9::exits("selftest: the after bind of / onto /boot failed");
            }
            check_union_finds("/boot/tmp");
            check_union_finds("/boot/bin/echo");
            if !libr9::bind("/boot/rc", "/boot", libr9::MBEFORE) {
                libr9::exits("selftest: the before bind of /boot/rc onto /boot failed");
            }
            check_union_finds("/boot/bin/lc");
            check_union_finds("/boot/rc/bin/lc");
            if libr9::open("/boot/bin/echo", libr9::OREAD).is_some() {
                libr9::exits("selftest: the before bind did not come first");
            }
            if libr9::bind("/", "/boot", libr9::MBEFORE | libr9::MAFTER) {
                libr9::exits("selftest: a bind both before and after was made");
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: the bind order child did not exit ok"),
            }
        }
        None => libr9::exits("selftest: the bind order fork failed"),
    }
}

/// `bind /boot /env` serves the archive two directories down: a file of a
/// directory of the archive opens under `/env` and is named there.
fn check_bind_deep() {
    if !libr9::bind("/boot", "/env", libr9::MREPL) {
        libr9::exits("selftest: the bind of /boot onto /env failed");
    }
    check_open_is_named("/env/lib/motd", "/env/lib/motd");
    check_open_is_named("/env/bin/echo", "/env/bin/echo");
}

/// One file of a union opens: the walk asks the members in
/// order and the first whose device holds the file wins.
fn check_union_finds(path: &str) {
    let fd = match libr9::open(path, libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of the union file failed"),
    };
    if !libr9::close(fd) {
        libr9::exits("selftest: the close of the union file failed");
    }
}

/// A file binds only onto a file: the file onto `/bin` fails with
/// the mismatch string, and the union on `/bin` still serves its files.
fn check_bind_mismatch() {
    if libr9::bind("/boot/lib/motd", "/bin", libr9::MREPL) {
        libr9::exits("selftest: the file onto the directory was bound");
    }
    let mut err = [0u8; ERR_BUF_LEN];
    if libr9::errstr(&mut err) != Some("bind: file and directory mismatch") {
        libr9::exits("selftest: the error string after the mismatch was wrong");
    }
    check_union_finds("/bin/echo");
}

/// A child with `RFNAMEG` binds in a group of its own: it opens the file
/// under its bind, and the parent finds no bind of its own on `/tmp` and
/// keeps the one it made on `/srv`.
fn check_rfnameg_binds_private() {
    if !libr9::bind("/boot/lib", "/srv", libr9::MREPL) {
        libr9::exits("selftest: the bind of /boot/lib onto /srv failed");
    }
    match libr9::rfork(libr9::RFPROC | libr9::RFNAMEG) {
        Some(libr9::Forked::Child) => {
            if !libr9::bind("/boot/bin", "/tmp", libr9::MREPL) {
                libr9::exits("selftest: the child's bind of /boot/bin onto /tmp failed");
            }
            let echo = match libr9::open("/tmp/echo", libr9::OREAD) {
                Some(fd) => fd,
                None => libr9::exits("selftest: the child's open of /tmp/echo failed"),
            };
            if !libr9::close(echo) {
                libr9::exits("selftest: the child's close of /tmp/echo failed");
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: the RFNAMEG child did not exit ok"),
            }
        }
        None => libr9::exits("selftest: the RFNAMEG fork failed"),
    }
    let motd = match libr9::open("/srv/motd", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of /srv/motd failed"),
    };
    if !libr9::close(motd) {
        libr9::exits("selftest: the close of /srv/motd failed");
    }
    if libr9::open("/tmp/echo", libr9::OREAD).is_some() {
        libr9::exits("selftest: the parent saw the child's bind");
    }
}

/// A child without `RFNAMEG` binds in the shared group: the parent finds
/// the child's bind of `/boot/lib` onto `/mnt`.
fn check_shared_bind() {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            if !libr9::bind("/boot/lib", "/mnt", libr9::MREPL) {
                libr9::exits("selftest: the shared child's bind failed");
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: the shared child did not exit ok"),
            }
        }
        None => libr9::exits("selftest: the shared bind fork failed"),
    }
    let motd = match libr9::open("/mnt/motd", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("selftest: the open of /mnt/motd under the child's bind failed"),
    };
    if !libr9::close(motd) {
        libr9::exits("selftest: the close of /mnt/motd failed");
    }
}

/// A child with `RFCNAMEG` starts with a fresh boot group: it does not
/// see the parent's binds, and the boot group's own `/dev` still serves
/// the console.
fn check_rfcnameg_sees_no_binds() {
    match libr9::rfork(libr9::RFPROC | libr9::RFCNAMEG) {
        Some(libr9::Forked::Child) => {
            if libr9::open("/srv/motd", libr9::OREAD).is_some() {
                libr9::exits("selftest: the RFCNAMEG child saw the parent's bind");
            }
            let cons = match libr9::open("/dev/cons", libr9::OREAD) {
                Some(fd) => fd,
                None => libr9::exits("selftest: the RFCNAMEG child's open of /dev/cons failed"),
            };
            if !libr9::close(cons) {
                libr9::exits("selftest: the RFCNAMEG child's close failed");
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: the RFCNAMEG child did not exit ok"),
            }
        }
        None => libr9::exits("selftest: the RFCNAMEG fork failed"),
    }
}

/// Binding until the union is full fails cleanly: a child with `RFNAMEG`
/// fills the union on `/tmp` to its most members — the archive's `bin`, and
/// its `lib` and six more directories again and again — and the next bind fails with the
/// out-of-memory string while `/tmp` still serves the archive's files.
/// The child's group leaves the parent's untouched: the parent finds no
/// bind on `/tmp`.
fn check_bind_union_fills() {
    /// The most members of a union.
    const UNION_MAX: usize = 16;

    match libr9::rfork(libr9::RFPROC | libr9::RFNAMEG) {
        Some(libr9::Forked::Child) => {
            if !libr9::bind("/boot/bin", "/tmp", libr9::MREPL) {
                libr9::exits("selftest: the filling child's first bind failed");
            }
            let places = ["/boot/lib", "/boot", "/proc", "/fd", "/env", "/", "/srv"];
            for place in places.into_iter().cycle().take(UNION_MAX - 1) {
                if !libr9::bind(place, "/tmp", libr9::MBEFORE) {
                    libr9::exits("selftest: a bind of the filling child failed too early");
                }
            }
            if libr9::bind("/mnt", "/tmp", libr9::MBEFORE) {
                libr9::exits("selftest: the bind past the full union was made");
            }
            let mut err = [0u8; ERR_BUF_LEN];
            if libr9::errstr(&mut err) != Some("out of memory") {
                libr9::exits("selftest: the error string after the full union was wrong");
            }
            let echo = match libr9::open("/tmp/echo", libr9::OREAD) {
                Some(fd) => fd,
                None => libr9::exits("selftest: the full union no longer serves /tmp/echo"),
            };
            if !libr9::close(echo) {
                libr9::exits("selftest: the filling child's close failed");
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("selftest: the filling child did not exit ok"),
            }
        }
        None => libr9::exits("selftest: the filling fork failed"),
    }
    if libr9::open("/tmp/echo", libr9::OREAD).is_some() {
        libr9::exits("selftest: the parent saw the filling child's bind");
    }
}

/// The numbers of the calls, for those the runtime's functions cannot make.
#[allow(dead_code)]
mod number {
    include!("../../../lib/syscalls.rs");
}

/// A child is collected whatever it exits with: a status that is too long is cut at a whole
/// character, and what is no text in one is shown as `?`.
fn check_statuses() {
    let long = ["x".repeat(EXITS_MSG_LEN - 1).as_str(), "é"].concat();
    for (message, want) in
        [(long.as_bytes(), &long[..EXITS_MSG_LEN - 1]), (b"a\xffb\xc3", "a?b?"), (b"\xc3", "?")]
    {
        interrupt::child(0, || {
            // SAFETY: the call is the kernel's convention, with the message's address and
            // length, and ends the process.
            unsafe {
                core::arch::asm!(
                    "svc #0",
                    in("x8") number::EXITS,
                    in("x0") message.as_ptr(),
                    in("x1") message.len(),
                    options(nostack)
                );
            }
        });
        let ended = libr9::wait();
        if !ended.is_ok_and(|ended| ended.status == want) {
            libr9::exits("selftest: a status was lost");
        }
    }
    libr9::println!("statuses: ok");
}

/// The kernel refuses a null buffer, and a child that reads through a null
/// pointer dies of the fault: nothing is mapped at address 0.
fn check_null_pointer() {
    for number in [number::PWRITE, number::PREAD] {
        let Some(fd) = libr9::open("/dev/zero", libr9::ORDWR) else {
            libr9::exits("selftest: the open of /dev/zero failed")
        };
        let result: u64;
        // SAFETY: the call is the kernel's convention, with a buffer of one byte
        // at address 0, which the kernel must not touch.
        unsafe {
            core::arch::asm!(
                "svc #0",
                inlateout("x8") number => _,
                inlateout("x0") fd => result,
                in("x1") 0,
                in("x2") 1,
                in("x3") 0,
                options(nostack)
            );
        }
        if result != u64::MAX || !last_error_is("bad address") || !libr9::close(fd) {
            libr9::exits("selftest: a call with a null buffer was not refused");
        }
    }
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            // SAFETY: the load faults, which ends the process here.
            unsafe { core::arch::asm!("ldrb {0:w}, [{0}]", inout(reg) 0u64 => _) };
            libr9::exits("selftest: a null pointer was read")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            let died = libr9::await_child(&mut buf)
                .and_then(|msg| msg.split_once(' '))
                .is_some_and(|(_, reason)| reason.starts_with("fault: data abort at 0x0 "));
            if !died {
                libr9::exits("selftest: the null read did not end in a fault");
            }
        }
        None => libr9::exits("selftest: the null read's fork failed"),
    }
}
