//! The checks of processes that are kept after a fault.

use core::hint::black_box;
use core::sync::atomic::{AtomicU64, Ordering};

use super::crashes::crash_now;
use super::harness::{capture, expect, read_file, try_write_file, write_file};
use super::inspect::{PC, SP, is_in, open, registers, segments};
use super::interrupt::{child, wait_asleep};
use super::notes::{collect, wait_status};
use super::*;

/// The file with the number that are kept at most, and that number after a boot.
pub(super) const LIMIT: &str = "/proc/broken";
pub(super) const KEPT: usize = 4;

/// What the status of a child that [`crash_now`] ends starts with.
const WHY: &str = "fault: data abort at 0x0 pc ";

/// More processes than there can be.
const TOO_MANY: usize = 200;

/// The processes in [`stress`] that have children which fault, how many each has, and those that
/// look at them.
const PARENTS: usize = 3;
const ROUNDS: u64 = 12;
const LOOKERS: usize = 3;

/// A word that a child changes before it faults.
static MARK: AtomicU64 = AtomicU64::new(1);

/// Run every check but the stress.
pub fn check() {
    write_file(LIMIT, b"0");
    write_file(LIMIT, alloc::format!("{KEPT}\n").as_bytes());
    check_one();
    check_the_oldest();
    check_a_full_table();
    check_broke();
    write_file(LIMIT, b"0\n");
    let pid = faulty();
    expect(find(pid).is_none(), "one was kept though none should be");
    for wrong in ["9", "-1", "\n", "four"] {
        expect(try_write_file(LIMIT, wrong.as_bytes()).is_err(), "a wrong limit was taken");
    }
    expect(read_file(LIMIT) == b"0\n", "another limit");
    write_file(LIMIT, alloc::format!("{KEPT}").as_bytes());
    libr9::println!("broken: ok");
}

/// The pid of a child that has faulted and was waited for.
fn faulty() -> u64 {
    let pid = child(libr9::RFFDG, || {
        MARK.store(libr9::own_pid().unwrap_or(0), Ordering::Relaxed);
        crash_now()
    });
    expect(wait_status().starts_with(WHY), "a child ended otherwise");
    pid
}

/// The process `pid`, or `None` when it is not even kept.
pub(super) fn find(pid: u64) -> Option<libr9::Process> {
    libr9::process(pid).unwrap_or_else(|err| libr9::fail("/proc", err))
}

fn is_kept(pid: u64) -> bool {
    let is_kept = find(pid).is_some_and(|process| process.is_broken());
    expect(libr9::has_ended(pid), "it still runs");
    is_kept
}

/// After its parent has waited for it, the memory and the registers of a process are there as they
/// were at the fault, and it has no file.
fn check_one() {
    let pid = faulty();
    expect(is_kept(pid), "a process was not kept");
    let mut word = [0; 8];
    let mark = &raw const MARK as u64;
    expect(libr9::pread(open(pid, "mem").fd(), &mut word, mark as i64) == Some(8), "no memory");
    expect(u64::from_le_bytes(word) == pid, "the memory of a fault");
    let (found, segments) = (registers(pid), segments(pid));
    let is_there = is_in(&segments, "Text", found[PC]) && is_in(&segments, "Stack", found[SP]);
    expect(is_there && found[0] == 0, "the registers of a fault");
    expect(read_file(&alloc::format!("/proc/{pid}/fd")).is_empty(), "it has a file");
    let ctl = read_file(&alloc::format!("/proc/{pid}/ctl"));
    expect(ctl.starts_with(alloc::format!("{pid} broken {WHY}").as_bytes()), "another reason");
    for (message, is_taken) in [("waitstop", true), ("stop", true), ("start", false)] {
        let sent = try_write_file(&alloc::format!("/proc/{pid}/ctl"), message.as_bytes());
        expect(sent.is_ok() == is_taken, "a message to it");
    }
    let note = try_write_file(&alloc::format!("/proc/{pid}/note"), b"x");
    expect(note.is_err() && is_kept(pid), "it took a note");
    write_file(&alloc::format!("/proc/{pid}/ctl"), b"kill");
    expect(find(pid).is_none(), "it was not gone after a kill");
}

/// The fifth ends the first.
fn check_the_oldest() {
    let pids = [(); KEPT + 1].map(|()| faulty());
    expect(!is_kept(pids[0]), "too many are kept");
    expect(pids[1..].iter().all(|&pid| is_kept(pid)), "too few are kept");
}

/// A fork that finds the table full ends all that are kept, and is made.
fn check_a_full_table() {
    let kept = [(); KEPT].map(|()| faulty());
    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    let mut made = 0;
    let mut were_kept = true;
    for _ in 0..TOO_MANY {
        match libr9::rfork(libr9::RFPROC | libr9::RFFDG) {
            Some(libr9::Forked::Child) => {
                let _ = libr9::close(w);
                let _ = libr9::read(r, &mut [0; 1]);
                libr9::exits("")
            }
            Some(libr9::Forked::Parent(_)) => made += 1,
            None => break,
        }
        let are_kept = kept.iter().all(|&pid| is_kept(pid));
        expect(are_kept || kept.iter().all(|&pid| !is_kept(pid)), "only some were ended");
        expect(were_kept || !are_kept, "one came back");
        were_kept = are_kept;
    }
    expect(made > KEPT && made < TOO_MANY && !were_kept, "a full table");
    expect(libr9::close(r) && libr9::close(w), "a close");
    (0..made).for_each(|_| collect(""));
}

/// `broke` prints what ends those that are kept, and nothing else.
fn check_broke() {
    let sleeper = child(0, || {
        libr9::sleep(u64::MAX >> 32);
    });
    wait_asleep(sleeper);
    let mut pids = [(); 2].map(|()| faulty());
    pids.sort_unstable();
    let run = |line: &str| {
        let line = alloc::format!("path=/boot/bin; {line}");
        capture("/boot/bin/rc", &["-c", &line], b"")
    };
    let ran = run(". /boot/rc/bin/broke");
    let lines = pids.map(|pid| alloc::format!("@ echo kill >/proc/{pid}/ctl\n"));
    ran.expect_ok(&lines.concat());
    run("{. /boot/rc/bin/broke} | rc").expect_ok("");
    expect(pids.iter().all(|&pid| find(pid).is_none()), "broke left one");
    write_file(&alloc::format!("/proc/{sleeper}/ctl"), b"kill");
    collect("killed");
}

/// Processes that fault while others read what is left of them, kill them and change how many are
/// kept.  In the end none is kept, as before, and the kernel looks whether all memory is back.
pub fn stress() {
    let before = read_file(LIMIT);
    let parents: [u64; PARENTS] = core::array::from_fn(|_| {
        child(0, || {
            (0..ROUNDS).for_each(|_| _ = faulty());
            libr9::exits("")
        })
    });
    for own in 0..LOOKERS {
        child(libr9::RFFDG, || {
            let mut turn = own as u64;
            while parents.iter().any(|&pid| find(pid).is_some()) {
                look(turn);
                turn += 1;
            }
            libr9::exits("")
        });
    }
    (0..PARENTS + LOOKERS).for_each(|_| collect(""));
    write_file(LIMIT, &before);
}

/// Change the limit, or read the memory and the registers of each that is kept, or kill it.
fn look(turn: u64) {
    write_file(LIMIT, alloc::format!("{}", 1 + turn % 5).as_bytes());
    let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
    for process in processes.iter().filter(|process| process.is_broken()) {
        let pid = process.pid;
        if (turn + pid).is_multiple_of(3) {
            _ = try_write_file(&alloc::format!("/proc/{pid}/ctl"), b"kill");
            continue;
        }
        let read = |file: &str, buf: &mut [u8], at: i64| {
            let fd = libr9::open(&alloc::format!("/proc/{pid}/{file}"), libr9::OREAD)?;
            let len = libr9::pread(fd, buf, at);
            _ = libr9::close(fd);
            len.filter(|&len| len == buf.len())
        };
        let mut word = [0; 8];
        if read("mem", &mut word, &raw const MARK as i64).is_some() {
            expect(u64::from_le_bytes(word) == pid, "the memory of another process");
        }
        _ = read("regs", &mut [0; 272], 0);
        _ = read("segment", &mut [0; 64], 0);
        black_box(&word);
    }
}
