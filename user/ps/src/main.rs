//! Plan 9's `ps`: one line per process, as `ps(1)` prints a subset of: the
//! pid right-aligned in 8 columns, a space, the state left-aligned in 10
//! columns, a space, and the name with its trailing spaces removed.  It
//! reads `/proc` for the processes there and each one's `status`, and takes
//! no arguments.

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

/// The program's main: the runtime's `_start` calls it.  Any argument is a
/// usage error.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() || flags.operands().next().is_some() {
        usage()
    }
    let mut pids = [0u64; 64];
    let count = listing(&mut pids);
    pids[..count].sort_unstable();
    for &pid in &pids[..count] {
        print_process(pid);
    }
}

/// The pids of the live processes into `pids`, as one read of `/proc`'s
/// listing decodes, at most 64 of them.
fn listing(pids: &mut [u64; 64]) -> usize {
    let dir = match libr9::open("/proc", libr9::OREAD) {
        Some(fd) => fd,
        None => libr9::fail("ps"),
    };
    let mut buf = [0u8; DIR_BUF_LEN];
    let Some(bytes) = libr9::read(dir, &mut buf) else { libr9::fail("ps") };
    if !libr9::close(dir) {
        libr9::fail("ps")
    }
    let mut count = 0;
    let mut pos = 0;
    while pos < bytes && count < pids.len() {
        let Ok(stat) = libr9::Stat::decode(&buf[pos..bytes]) else {
            libr9::exits("ps: bad record in /proc")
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

/// The line of the process `pid`: its pid right-aligned in 8 columns, a
/// space, its state left-aligned in 10, a space, and its name.  A process
/// that is gone between the listing and the read is skipped, and any other
/// error ends the program.
fn print_process(pid: u64) {
    let mut path = [0u8; PATH_BUF_LEN];
    let mut buf = [0u8; STATUS_BUF_LEN];
    let read = libr9::open(status_path(pid, &mut path), libr9::OREAD).and_then(|fd| {
        let read = libr9::read(fd, &mut buf);
        if !libr9::close(fd) {
            libr9::fail("ps")
        }
        read
    });
    let Some(len) = read else {
        if libr9::errstr(&mut [0u8; ERR_BUF_LEN]) == Some(ERR_GONE) {
            return;
        }
        libr9::fail("ps")
    };
    let Some((name, state)) = status_fields(&buf[..len]) else {
        libr9::exits("ps: bad status line")
    };
    libr9::println!("{:>8} {:<10} {}", pid, state, name);
}

/// The name and the state of a status line, each taken by its position and
/// trimmed of the spaces that fill its field: the name in the first 27 bytes
/// and the state in the 11 after the space that follows them.
fn status_fields(line: &[u8]) -> Option<(&str, &str)> {
    let name = core::str::from_utf8(line.get(..27)?).ok()?.trim_end_matches(' ');
    let state = core::str::from_utf8(line.get(28..39)?).ok()?.trim_end_matches(' ');
    Some((name, state))
}

/// The path of the process `pid`'s `status` in `buf`.
fn status_path(pid: u64, buf: &mut [u8; PATH_BUF_LEN]) -> &str {
    let mut digits = [0u8; 20];
    let mut at = digits.len();
    let mut left = pid;
    while left > 0 {
        at -= 1;
        digits[at] = b'0' + (left % 10) as u8;
        left /= 10;
    }
    let mut len = 0;
    for part in [b"/proc/".as_slice(), &digits[at..], b"/status"] {
        buf[len..len + part.len()].copy_from_slice(part);
        len += part.len();
    }
    core::str::from_utf8(&buf[..len]).unwrap_or("")
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::eprintln!("usage: ps");
    libr9::exits("usage")
}
