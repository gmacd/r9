//! The first user program: the checks, the fork test, and the echo.  It
//! first prints `init: hello`, then runs the file-descriptor checks, then
//! the brk, sleep, nsec, preemption, tick, stat and boot archive checks — each leaving the
//! data segment where it found it — then forks four children — one exits `one`, one
//! `two`, one
//! first writes a value to a static, forks a grandchild that reads the
//! static, checks it sees the value the fork copied, changes its own copy
//! of it, and exits `ok`, so the third exits `three` only if its
//! grandchild exited `ok`, and a fourth that itself forks a child that
//! exits `x` and collects it, twice in each of a tight loop of twenty
//! iterations while the other children run, exiting `four` only if every
//! await returned `x` — then awaits all four, in whatever order they
//! finish, and, having collected exactly those four messages, reads lines
//! from descriptor 0 and writes each back prefixed with `echo: `, until
//! the end of the file, and exits `init: 4 children ok`; else it exits a
//! message that says what it got.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use core::sync::atomic::{AtomicU64, Ordering};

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
/// init exits with on a failed check is built to fit.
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
/// one fails: init's own descriptors are 0, 1 and 2, and the group holds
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

/// The turns the spinning child of the preemption check takes in user mode
/// between two looks at the descriptor it waits on, so that the tick mostly
/// finds it in user mode.
const SPIN_TURNS: u32 = 1_000_000;

/// The children of the concurrent exec check, and the rounds of them it runs.
const EXEC_CHILDREN: usize = 4;
const EXEC_ROUNDS: usize = 2;

/// The failing execs each child of the concurrent exec check makes before
/// the one that succeeds, and the empty arguments each carries.  One exec is
/// shorter than a tick; this many, with the most arguments the kernel takes,
/// make the children preempt each other inside the call.
const EXEC_FAILS: usize = 500;
const EXEC_FAIL_ARGS: usize = 63;

/// How long after the first fork the children of the concurrent exec check
/// all exec, in milliseconds: time enough to fork them all.
const EXEC_START_MS: i64 = 60;

/// The most bytes a stat record holds: the header's 41 bytes plus four
/// names of 256 bytes each with their terminators, the bound the kernel's
/// record cap holds.
const STAT_BUF_LEN: usize = 41 + 4 * (256 + 1);

/// The most bytes a path takes: the kernel's limit.
const PATH_BUF_LEN: usize = 256;

/// The files the console's `/dev` directory holds, in the order the
/// directory's read lists them.
const DEV_FILES: [&str; 3] = ["cons", "null", "zero"];

/// The directories the root holds, in the order the root's read lists
/// them.
const ROOT_DIRS: [&str; 9] = ["dev", "boot", "bin", "tmp", "env", "proc", "fd", "srv", "mnt"];

/// The prefix the echo writes before each line it reads from descriptor
/// 0.
const ECHO_PREFIX: &[u8] = b"echo: ";

/// The program's main: the runtime's `_start` calls it.  It prints
/// `init: hello`, runs the file-descriptor, brk, sleep, nsec, stat and
/// boot archive checks, then the fork test.  Each child of the fork test goes on from
/// the call that made it, so the call site is the child's role: the first
/// fork's child exits `one`, the second's `two`, the third's runs the
/// third child, the fourth's the fourth; the maker goes on to the next
/// fork and, having made all four, collects them.
#[unsafe(no_mangle)]
extern "C" fn main() {
    libr9::println!("init: hello");
    check_files();
    check_brk();
    check_sleep_and_nsec();
    check_preemption();
    check_tick_under_load();
    check_stat();
    check_boot();
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("one"),
        Some(libr9::Forked::Parent(first)) => fork_two(first),
        None => libr9::exits("init: first fork failed"),
    }
}

/// The file-descriptor checks: opening a missing file fails and the error
/// string says why, `/dev/null` reads the end of the file, `/dev/zero`
/// reads zeros, a `pread` on a descriptor that names no open file fails,
/// and a child made with [`RFFDG`] closing descriptor 1 leaves the
/// parent's open.
fn check_files() {
    check_missing_file_fails();
    check_null_reads_eof();
    check_zero_reads_zeros();
    check_bad_fd_pread_fails();
    check_rffdg_close_leaves_parent_open();
}

/// Opening a missing file fails, and the error string the process carries
/// is a non-empty string saying why.
fn check_missing_file_fails() {
    if libr9::open("/no/such/file", libr9::OREAD).is_some() {
        libr9::exits("init: open of a missing file did not fail");
    }
    let mut err = [0u8; ERR_BUF_LEN];
    match libr9::errstr(&mut err) {
        Some(s) if !s.is_empty() => {}
        _ => libr9::exits("init: errstr after the failed open was empty"),
    }
}

/// `/dev/null` reads the end of the file: the read returns nothing.
fn check_null_reads_eof() {
    let null = match libr9::open("/dev/null", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: open of /dev/null failed"),
    };
    let mut buf = [0u8; 8];
    match libr9::read(null, &mut buf) {
        Some(0) => {}
        _ => libr9::exits("init: /dev/null did not read the end of the file"),
    }
    if !libr9::close(null) {
        libr9::exits("init: close of /dev/null failed");
    }
}

/// `/dev/zero` reads zeros: the read fills the buffer with zero bytes.
fn check_zero_reads_zeros() {
    let zero = match libr9::open("/dev/zero", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: open of /dev/zero failed"),
    };
    let mut buf = [0xff; 16];
    match libr9::read(zero, &mut buf) {
        Some(16) if buf.iter().all(|&b| b == 0) => {}
        _ => libr9::exits("init: /dev/zero did not read zeros"),
    }
    if !libr9::close(zero) {
        libr9::exits("init: close of /dev/zero failed");
    }
}

/// A `pread` on a descriptor that names no open file fails.
fn check_bad_fd_pread_fails() {
    let mut buf = [0u8; 8];
    if libr9::pread(BAD_FD, &mut buf, -1).is_some() {
        libr9::exits("init: pread on a bad descriptor did not fail");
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
                _ => libr9::exits("init: rffdg child did not exit ok"),
            }
            if libr9::seek(1, 0, libr9::SEEK_CUR).is_none() {
                libr9::exits("init: the rffdg child closed the parent's descriptor 1");
            }
        }
        None => libr9::exits("init: rffdg fork failed"),
    }
}

/// The maker after the first fork: it makes the second child, which
/// exits `two`, and goes on to the third.
fn fork_two(first: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => libr9::exits("two"),
        Some(libr9::Forked::Parent(second)) => fork_third(first, second),
        None => libr9::exits("init: second fork failed"),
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
        None => libr9::exits("init: third fork failed"),
    }
}

/// The maker after the third fork: it makes the fourth child, which
/// forks and collects children in a tight loop while the other children
/// run; then it collects the four children.
fn fork_fourth(first: u64, second: u64, third: u64) -> ! {
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => fourth_child(),
        Some(libr9::Forked::Parent(fourth)) => init(first, second, third, fourth),
        None => libr9::exits("init: fourth fork failed"),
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
        None => libr9::exits("init: sbrk grow failed"),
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
                libr9::exits("init: grown memory not zero");
            }
        }
        for i in 0..3 * PAGE {
            bytes.add(i).write_volatile((i & 0xff) as u8);
        }
        for i in 0..3 * PAGE {
            if bytes.add(i).read_volatile() != (i & 0xff) as u8 {
                libr9::exits("init: grown memory lost a write");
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
            // SAFETY: the range is the three pages the fork copied into the
            // child, whole and readable.
            unsafe {
                for i in 0..3 * PAGE {
                    if bytes.add(i).read_volatile() != (i & 0xff) as u8 {
                        libr9::exits("init: child did not see the written values");
                    }
                }
            }
            libr9::exits("ok")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "ok") => {}
                _ => libr9::exits("init: fork-after-grow child did not exit ok"),
            }
        }
        None => libr9::exits("init: fork-after-grow fork failed"),
    }
}

/// Shrinking back and growing again gives zeroed memory: the pages the
/// shrink frees come back zeroed, not holding the pattern the maker wrote.
fn check_shrink_grow_zeroed(base: usize) {
    if !libr9::brk(base) {
        libr9::exits("init: shrink to the initial end failed");
    }
    let regrown = match libr9::sbrk(3 * PAGE as isize) {
        Some(base) => base,
        None => libr9::exits("init: sbrk regrow failed"),
    };
    // SAFETY: the range is the three pages the regrow mapped; it is whole
    // and readable.
    let bytes = regrown as *const u8;
    unsafe {
        for i in 0..3 * PAGE {
            if bytes.add(i).read_volatile() != 0 {
                libr9::exits("init: regrown memory not zeroed");
            }
        }
    }
    if !libr9::brk(base) {
        libr9::exits("init: final shrink failed");
    }
}

/// A brk into the stack fails: the kernel refuses an end that would meet
/// the stack segment, and the data segment does not move.  The address of
/// `probe` lies in the stack segment, so an end there meets the stack.
fn check_brk_into_stack_fails() {
    let probe = 0u8;
    let into_stack = core::ptr::addr_of!(probe) as usize;
    if libr9::brk(into_stack) {
        libr9::exits("init: brk into the stack did not fail");
    }
}

/// The sleep and nsec checks: `nsec` reads a monotonic clock, and
/// `sleep(20)` returns with at least 20 ms elapsed by it.
fn check_sleep_and_nsec() {
    let start = libr9::nsec();
    libr9::sleep(20);
    let elapsed = libr9::nsec().wrapping_sub(start);
    if elapsed < 20 * NS_PER_MS {
        libr9::exits("init: sleep(20) returned early");
    }
}

/// The preemption check: a child spins in user mode until its maker closes a
/// descriptor the two share, and the maker closes it only after a `sleep`.
/// The child never gives the processor up, so the maker wakes, and the check
/// ends, only if the tick preempts the child; without preemption init hangs
/// here.  The check rests on that order alone and measures no time.
fn check_preemption() {
    let Some(shared) = libr9::open("/dev/null", libr9::OREAD) else {
        libr9::exits("init: the open for the preemption check failed");
    };
    if libr9::seek(shared, 0, libr9::SEEK_CUR).is_none() {
        libr9::exits("init: the seek for the preemption check failed");
    }
    match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            while libr9::seek(shared, 0, libr9::SEEK_CUR).is_some() {
                for _ in 0..SPIN_TURNS {
                    core::hint::spin_loop();
                }
            }
            libr9::exits("spun")
        }
        Some(libr9::Forked::Parent(_)) => {
            libr9::sleep(10);
            if !libr9::close(shared) {
                libr9::exits("init: the close for the preemption check failed");
            }
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "spun") => {}
                _ => libr9::exits("init: preemption child did not exit spun"),
            }
        }
        None => libr9::exits("init: preemption fork failed"),
    }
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
        None => libr9::exits("init: tick load fork a failed"),
    };
    let b = match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
        Some(libr9::Forked::Child) => tick_pread_child(),
        Some(libr9::Forked::Parent(b)) => b,
        None => libr9::exits("init: tick load fork b failed"),
    };
    let c = match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => tick_sleeper_child(),
        Some(libr9::Forked::Parent(c)) => c,
        None => libr9::exits("init: tick load fork c failed"),
    };
    let mut bufs = [[0u8; AWAIT_BUF_LEN]; 3];
    let mut zeros = 0u8;
    let mut ticked = false;
    for buf in bufs.iter_mut() {
        let Some(msg) = libr9::await_child(buf) else {
            libr9::exits("init: tick await failed");
        };
        let (pid, text) = match msg.split_once(' ') {
            Some((p, t)) => (p.parse::<u64>().ok(), t),
            None => (None, ""),
        };
        match (pid, text) {
            (Some(p), "zero") if p == a || p == b => zeros += 1,
            (Some(p), "tick") if p == c => ticked = true,
            _ => libr9::exits("init: a tick load child did not exit as it should"),
        }
    }
    if zeros != 2 || !ticked {
        libr9::exits("init: the tick load children did not all report");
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
        None => libr9::exits("init: stat of /dev/cons failed"),
    };
    match libr9::Stat::decode(&buf[..n]) {
        Ok(st) if st.name == "cons" && st.mode & libr9::DMDIR == 0 && !st.qid.is_dir() => {}
        _ => libr9::exits("init: the stat of /dev/cons was wrong"),
    }
}

/// The stat of `/dev` is a directory: the record carries the name the
/// root gives it and the directory bit in the mode and the qid.
fn check_stat_dev_is_dir() {
    let mut buf = [0u8; STAT_BUF_LEN];
    let n = match libr9::stat("/dev", &mut buf) {
        Some(n) => n,
        None => libr9::exits("init: stat of /dev failed"),
    };
    match libr9::Stat::decode(&buf[..n]) {
        Ok(st) if st.name == "dev" && st.mode & libr9::DMDIR != 0 && st.qid.is_dir() => {}
        _ => libr9::exits("init: the stat of /dev was not a directory"),
    }
}

/// Reading `/dev` lists exactly `cons`, `null` and `zero`, in the
/// device's order: the directory read yields the records of the
/// directory's children until the end.
fn check_dev_lists_its_files() {
    let dev = match libr9::open("/dev", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: open of /dev for reading failed"),
    };
    let mut buf = [0u8; STAT_BUF_LEN];
    let mut got = 0;
    let mut wrong = false;
    if libr9::read_dir(dev, &mut buf, |st| {
        if got >= DEV_FILES.len() || st.name != DEV_FILES[got] {
            wrong = true;
        }
        got += 1;
    })
    .is_none()
    {
        libr9::exits("init: reading /dev failed");
    }
    if got != DEV_FILES.len() || wrong {
        libr9::exits("init: /dev did not list exactly cons, null and zero");
    }
    if !libr9::close(dev) {
        libr9::exits("init: close of /dev failed");
    }
}

/// Reading `/` lists the root's nine directories, in the root's order.
fn check_root_lists_its_directories() {
    let root = match libr9::open("/", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: open of / for reading failed"),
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
        libr9::exits("init: reading / failed");
    }
    if got != ROOT_DIRS.len() || wrong {
        libr9::exits("init: / did not list the root's directories");
    }
    if !libr9::close(root) {
        libr9::exits("init: close of / failed");
    }
}

/// After `chdir("/dev")`, the relative open of `null` and the climb back
/// out through `../dev/zero` work — the paths clean against the current
/// directory — and `fd2path` gives the zero its whole walked path.
fn check_chdir_opens_and_fd2path() {
    if !libr9::chdir("/dev") {
        libr9::exits("init: chdir to /dev failed");
    }
    let null = match libr9::open("null", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: the open of null after the chdir failed"),
    };
    if !libr9::close(null) {
        libr9::exits("init: the close of null after the chdir failed");
    }
    let zero = match libr9::open("../dev/zero", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: the open of ../dev/zero after the chdir failed"),
    };
    let mut path = [0u8; PATH_BUF_LEN];
    match libr9::fd2path(zero, &mut path) {
        Some(n) if &path[..n] == b"/dev/zero" => {}
        _ => libr9::exits("init: fd2path did not give /dev/zero"),
    }
    if !libr9::close(zero) {
        libr9::exits("init: the close of ../dev/zero failed");
    }
}

/// A `chdir` to a file fails: `/dev/cons` is a file, not a directory.
fn check_chdir_to_a_file_fails() {
    if libr9::chdir("/dev/cons") {
        libr9::exits("init: the chdir to a file did not fail");
    }
}

/// `dup(1, -1)` takes the lowest free descriptor, and the descriptor it
/// takes prints: the copy of the console writes what the dup gave it.
fn check_dup_prints() {
    let fd = match libr9::dup(1, -1) {
        Some(fd) => fd,
        None => libr9::exits("init: the dup of descriptor 1 failed"),
    };
    if fd != 3 {
        libr9::exits("init: the dup did not take the lowest free descriptor");
    }
    match libr9::write(fd, b"dup: ok\n") {
        Some(8) => {}
        _ => libr9::exits("init: the duplicated descriptor did not print"),
    }
    if !libr9::close(fd) {
        libr9::exits("init: the close of the duplicated descriptor failed");
    }
}

/// A `dup` onto an open descriptor closes what was there: the descriptor
/// that held `/dev/zero` now holds the console, and the zero is gone from
/// the slot.
fn check_dup_replaces() {
    let zero = match libr9::open("/dev/zero", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: the open of /dev/zero failed"),
    };
    let mut path = [0u8; PATH_BUF_LEN];
    match libr9::fd2path(zero, &mut path) {
        Some(n) if &path[..n] == b"/dev/zero" => {}
        _ => libr9::exits("init: the descriptor did not name /dev/zero"),
    }
    match libr9::dup(1, zero as i64) {
        Some(fd) if fd == zero => {}
        _ => libr9::exits("init: the dup onto the open descriptor failed"),
    }
    match libr9::fd2path(zero, &mut path) {
        Some(n) if &path[..n] == b"/dev/cons" => {}
        _ => libr9::exits("init: the dup onto the open descriptor did not replace it"),
    }
    if !libr9::close(zero) {
        libr9::exits("init: the close after the replacing dup failed");
    }
}

/// The boot archive and exec checks: the stat of `/boot/bin/echo` gives
/// its length, reading `/boot/lib/motd` gives the line, the archive
/// refuses a write, the execs that cannot succeed fail and leave init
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
        None => libr9::exits("init: stat of /boot/bin/echo failed"),
    };
    match libr9::Stat::decode(&buf[..n]) {
        Ok(st) if st.name == "echo" && st.mode & libr9::DMDIR == 0 && st.length > 0 => {}
        _ => libr9::exits("init: the stat of /boot/bin/echo was wrong"),
    }
}

/// Reading `/boot/lib/motd` gives the line: the file holds one line of
/// text and the read returns it whole, ending at the newline; the open
/// for writing is refused, for the archive is read-only.
fn check_boot_motd() {
    let motd = match libr9::open("/boot/lib/motd", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::exits("init: open of /boot/lib/motd failed"),
    };
    let mut buf = [0u8; 256];
    match libr9::read(motd, &mut buf) {
        Some(n) if n > 0 && buf[n - 1] == b'\n' => {}
        _ => libr9::exits("init: reading /boot/lib/motd did not give the line"),
    }
    if !libr9::close(motd) {
        libr9::exits("init: close of /boot/lib/motd failed");
    }
    if libr9::open("/boot/lib/motd", libr9::OWRITE).is_some() {
        libr9::exits("init: the open of /boot/lib/motd for writing did not fail");
    }
}

/// The execs that cannot succeed fail and leave init running: a missing
/// file, `/boot/lib/motd` — not an executable image — and the `/boot/bin`
/// directory each come back refused, with the error string set.
fn check_boot_failed_execs() {
    check_failed_exec("/boot/bin/no-such-program");
    check_failed_exec("/boot/lib/motd");
    check_failed_exec("/boot/bin");
}

/// One exec that must fail: the call comes back — a success replaces the
/// process and never returns — the error string the process carries is a
/// non-empty string, and init goes on.
fn check_failed_exec(path: &str) {
    libr9::exec(path, &[]);
    let mut err = [0u8; ERR_BUF_LEN];
    match libr9::errstr(&mut err) {
        Some(s) if !s.is_empty() => {}
        _ => libr9::exits("init: the errstr after a failed exec was empty"),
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
            libr9::exits("init: the exec of /boot/bin/echo failed")
        }
        Some(libr9::Forked::Parent(_)) => {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "") => {}
                _ => libr9::exits("init: the exec child did not exit with an empty message"),
            }
        }
        None => libr9::exits("init: the exec fork failed"),
    }
}

/// Children that exec at the same time: in each round four children sleep
/// until one moment, make [`EXEC_FAILS`] execs of a file that is no program,
/// and then each exec `/boot/bin/echo` with `-n`, which prints nothing.  They
/// queue for the kernel's one exec buffer and empty the queue many times
/// over, and each must exit with an empty message.
fn check_concurrent_execs() {
    for _ in 0..EXEC_ROUNDS {
        let start = libr9::nsec() + EXEC_START_MS * NS_PER_MS;
        for _ in 0..EXEC_CHILDREN {
            match libr9::rfork(libr9::RFPROC) {
                Some(libr9::Forked::Child) => {
                    let wait = (start - libr9::nsec()) / NS_PER_MS;
                    libr9::sleep(wait.max(0) as u64);
                    for _ in 0..EXEC_FAILS {
                        libr9::exec("/boot/lib/motd", &[""; EXEC_FAIL_ARGS]);
                    }
                    libr9::exec("/boot/bin/echo", &["-n"]);
                    libr9::exits("concurrent exec failed")
                }
                Some(libr9::Forked::Parent(_)) => {}
                None => libr9::exits("init: a concurrent exec fork failed"),
            }
        }
        for _ in 0..EXEC_CHILDREN {
            let mut buf = [0u8; AWAIT_BUF_LEN];
            match libr9::await_child(&mut buf) {
                Some(msg) if exited_with(msg, "") => {}
                _ => libr9::exits("init: a concurrent exec child did not exit clean"),
            }
        }
    }
}

/// init: it awaits all four children, in whatever order they finish, and,
/// having the four wait messages the children exit with, each from its own
/// pid, echoes the console lines back and exits `init: 4 children ok`;
/// else it exits a message that says what it got.
fn init(first: u64, second: u64, third: u64, fourth: u64) -> ! {
    let mut bufs = [[0u8; AWAIT_BUF_LEN]; 4];
    let mut matched = 0u8;
    let mut got = [0u8; EXITS_MSG_LEN];
    let prefix = b"init: got: ";
    got[..prefix.len()].copy_from_slice(prefix);
    let mut got_len = prefix.len();
    for buf in bufs.iter_mut() {
        let Some(msg) = libr9::await_child(buf) else {
            libr9::exits("init: await failed");
        };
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
    echo_lines();
    libr9::exits("init: 4 children ok")
}

/// Read lines from descriptor 0 and write each back prefixed with
/// `echo: `, until the end of the file: `^D` at the start of a line ends
/// the file, and the read returns nothing.
fn echo_lines() {
    let mut line = [0u8; LINE_BUF_LEN];
    loop {
        let n = match libr9::read(0, &mut line) {
            Some(0) => return,
            Some(n) => n,
            None => libr9::exits("init: echo read failed"),
        };
        let mut out = [0u8; ECHO_PREFIX.len() + LINE_BUF_LEN];
        out[..ECHO_PREFIX.len()].copy_from_slice(ECHO_PREFIX);
        out[ECHO_PREFIX.len()..ECHO_PREFIX.len() + n].copy_from_slice(&line[..n]);
        if libr9::write(1, &out[..ECHO_PREFIX.len() + n]).is_none() {
            libr9::exits("init: echo write failed");
        }
    }
}
