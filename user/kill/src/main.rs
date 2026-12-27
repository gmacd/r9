//! Plan 9's `kill`: `kill name ...` prints, for each live process whose name
//! is one of the names, the line `echo kill >/proc/<pid>/ctl`, in ascending
//! pid order, as Plan 9's does, and never its own process.  `kill -x pid ...`,
//! r9's own flag until there is a shell to run the printed lines, writes
//! `kill` to each `/proc/<pid>/ctl` itself.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

/// The most bytes the one read of `/proc`'s listing holds: whole stat
/// records, and 4 KiB of them is the kernel's exact snapshot of 64
/// processes.
const DIR_BUF_LEN: usize = 4096;

/// The most bytes a status line takes: the name and the state in their
/// fields and the five numbers, each right-aligned in 11.
const STATUS_BUF_LEN: usize = 128;

/// The most bytes a path takes: the kernel's limit.
const PATH_BUF_LEN: usize = 256;

/// The most bytes an error string takes: the kernel's limit.
const ERR_BUF_LEN: usize = 64;

/// The error string for a process that is not there any more.
const ERR_GONE: &str = "process does not exist";

/// The most operands there are: the arguments one exec takes.
const MAX_OPERANDS: usize = 64;

/// The most bytes a wait message takes: the pid in its digits, the space,
/// and the message the child leaves.
const AWAIT_BUF_LEN: usize = 24 + 1 + 64;

/// The program's main: the runtime's `_start` calls it.  The flag `-x`
/// takes pids to kill by pid; names alone print the lines to run; with no
/// operands, or with any other flag, it is a usage error.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let mut by_pid = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            'x' => by_pid = true,
            _ => usage(),
        }
    }
    let mut names = [""; MAX_OPERANDS];
    let mut count = 0;
    for (slot, name) in names.iter_mut().zip(flags.operands()) {
        *slot = name;
        count += 1;
    }
    match &names[..count] {
        [] => usage(),
        names if by_pid => kill_by_pid(names),
        names => print_lines(names),
    }
}

/// Write `kill` to the `ctl` of the process of each pid in `names`: a pid
/// that is not a number is a usage error, found before any process is
/// killed, and a write that fails is reported as `kill: <pid>: <error string>`
/// on descriptor 2, with the exit status set to the last such error.
fn kill_by_pid(names: &[&str]) {
    let mut pids = [0u64; MAX_OPERANDS];
    for (pid, name) in pids.iter_mut().zip(names) {
        *pid = name.parse().unwrap_or_else(|_| usage());
    }
    let mut last = [0u8; ERR_BUF_LEN];
    let mut last_len = 0;
    for &pid in &pids[..names.len()] {
        let mut path = [0u8; PATH_BUF_LEN];
        let mut err = [0u8; ERR_BUF_LEN];
        let written = match libr9::open(proc_path(pid, "/ctl", &mut path), libr9::OWRITE) {
            Some(ctl) => {
                let written = libr9::write(ctl, b"kill") == Some(4);
                if !libr9::close(ctl) {
                    libr9::fail("kill")
                }
                written
            }
            None => false,
        };
        if !written {
            let error = libr9::errstr(&mut err).unwrap_or("unknown error");
            libr9::eprintln!("kill: {pid}: {error}");
            last[..error.len()].copy_from_slice(error.as_bytes());
            last_len = error.len();
        }
    }
    if last_len > 0 {
        libr9::exits(core::str::from_utf8(&last[..last_len]).unwrap_or("kill failed"))
    }
}

/// This process's pid.  The kernel has no call that gives a process its own
/// pid, so the pid comes from the status of a helper: a child forked to
/// block reading an empty pipe, whose status names its parent, this
/// process.  The helper shares this process's descriptors, so the close of the
/// pipe's write end here ends it, and it is awaited before the caller takes a
/// listing it could be in.
fn own_pid() -> u64 {
    let Some((r, w)) = libr9::pipe() else { libr9::fail("kill") };
    let helper = match libr9::rfork(libr9::RFPROC) {
        Some(libr9::Forked::Child) => {
            libr9::read(r, &mut [0u8; 1]);
            libr9::exits("")
        }
        Some(libr9::Forked::Parent(pid)) => pid,
        None => libr9::fail("kill"),
    };
    let Some((_, own)) = status(helper, &mut [0u8; STATUS_BUF_LEN]) else { libr9::fail("kill") };
    if !libr9::close(w) {
        libr9::fail("kill")
    }
    let mut ended = None;
    while ended != Some(helper) {
        let mut msg = [0u8; AWAIT_BUF_LEN];
        let Some(msg) = libr9::await_child(&mut msg) else { libr9::fail("kill") };
        ended = msg.split(' ').next().and_then(|pid| pid.parse().ok());
    }
    if !libr9::close(r) {
        libr9::fail("kill")
    }
    own
}

/// The name and the parent of the process `pid`, or `None` when it is gone;
/// any other error ends the program.
fn status(pid: u64, buf: &mut [u8; STATUS_BUF_LEN]) -> Option<(&str, u64)> {
    let mut path = [0u8; PATH_BUF_LEN];
    let read = libr9::open(proc_path(pid, "/status", &mut path), libr9::OREAD).and_then(|fd| {
        let read = libr9::read(fd, buf);
        if !libr9::close(fd) {
            libr9::fail("kill")
        }
        read
    });
    let Some(len) = read else {
        if libr9::errstr(&mut [0u8; ERR_BUF_LEN]) == Some(ERR_GONE) {
            return None;
        }
        libr9::fail("kill")
    };
    let fields = status_fields(&buf[..len]);
    Some(fields.unwrap_or_else(|| libr9::exits("kill: bad status line")))
}

/// The name and the parent's pid of a status line: the name in the first 27
/// bytes, without the spaces that fill its field, and the parent's pid the
/// second of the numbers after the state.
fn status_fields(line: &[u8]) -> Option<(&str, u64)> {
    let line = core::str::from_utf8(line).ok()?;
    let parent = line.get(40..)?.split_whitespace().nth(1)?.parse().ok()?;
    Some((line.get(..27)?.trim_end_matches(' '), parent))
}

/// Print the `echo` line of every live process whose name is one of `names`,
/// in ascending pid order, and never this process's own line.  A name that
/// is no process prints nothing, and a process that is gone between the
/// listing and the read of its status is skipped.
fn print_lines(names: &[&str]) {
    let own = own_pid();
    let mut pids = [0u64; 64];
    let count = listing(&mut pids);
    pids[..count].sort_unstable();
    for &pid in pids[..count].iter().filter(|&&pid| pid != own) {
        if status(pid, &mut [0u8; STATUS_BUF_LEN]).is_some_and(|(name, _)| names.contains(&name)) {
            libr9::println!("echo kill >/proc/{pid}/ctl");
        }
    }
}

/// The pids of the live processes into `pids`, as one read of `/proc`'s
/// listing decodes, at most 64 of them.
fn listing(pids: &mut [u64; 64]) -> usize {
    let dir = match libr9::open("/proc", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::fail("kill"),
    };
    let mut buf = [0u8; DIR_BUF_LEN];
    let Some(bytes) = libr9::read(dir, &mut buf) else { libr9::fail("kill") };
    if !libr9::close(dir) {
        libr9::fail("kill")
    }
    let mut count = 0;
    let mut pos = 0;
    while pos < bytes && count < pids.len() {
        let Ok(stat) = libr9::Stat::decode(&buf[pos..bytes]) else {
            libr9::exits("kill: bad record in /proc")
        };
        let size = u16::from_le_bytes([buf[pos], buf[pos + 1]]) as usize;
        if stat.qid.is_dir()
            && let Ok(pid) = stat.name.parse()
        {
            pids[count] = pid;
            count += 1;
        }
        pos += size;
    }
    count
}

/// The path of the file `end` of the process `pid` in `buf`.
fn proc_path<'a>(pid: u64, end: &str, buf: &'a mut [u8; PATH_BUF_LEN]) -> &'a str {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    let mut left = pid;
    loop {
        at -= 1;
        digits[at] = b'0' + (left % 10) as u8;
        left /= 10;
        if left == 0 {
            break;
        }
    }
    let mut len = 0;
    for part in [b"/proc/".as_slice(), &digits[at..], end.as_bytes()] {
        buf[len..len + part.len()].copy_from_slice(part);
        len += part.len();
    }
    core::str::from_utf8(&buf[..len]).unwrap_or("")
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::eprintln!("usage: kill name ... | kill -x pid ...");
    libr9::exits("usage")
}
