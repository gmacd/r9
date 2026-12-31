//! Programs of many threads that end in several ways at the same moment, over and over.
//!
//! That takes too long for each boot, so it runs only when `selftest storm` asks for it.  Each round
//! is a program with a thread that sleeps, one that copies the program for ever, one that starts
//! others in some rounds, and two that read the disks if there are any.  Then an `exitsall`, a kill,
//! a fault, and in some rounds a note, come from a thread each, after delays by chance of up to a
//! few hundred microseconds.  Whichever is first, all must end with one of these reasons, and one
//! is kept only if that is the fault.

use core::arch::naked_asm;

use super::broken::LIMIT;
use super::harness::{expect, read_file, write_file};
use super::notes::wait_status;
use super::threads::{RFORK, SMALL, call, end, end_all_now, start};
use super::*;

/// The argument with which the program runs only [`check`].
pub const STORM: &str = "storm";

/// The rounds when no number is given.
const ROUNDS: u64 = 200;

const SLEEP: u64 = 4;
const NSEC: u64 = 5;
const PREAD: u64 = 8;
const PWRITE: u64 = 9;
const AWAIT: u64 = 2;

/// How long all have to come to where they wait for the moment, in nanoseconds.
const NOTICE: u64 = 20_000_000;

/// How much later the others come in some rounds with a note, since the one that gets it has to run
/// before that ends anything.
const HEAD_START: u64 = 100_000;

/// How long a program has to be gone after its parent has heard of the end, in milliseconds.
const PATIENCE: usize = 3000;

/// How much one read of a disk is, and which part of a disk is read.
const READ: usize = 32 << 10;
const DISK: usize = 8 << 20;

/// The ways to end, by the index of their delays and times.
const ALL: usize = 0;
const KILL: usize = 1;
const FAULT: usize = 2;
const NOTE: usize = 3;
const WAYS: usize = 4;

/// What the threads and the test share, though the test is another program.
#[derive(Default)]
struct Board {
    ready: AtomicU64,
    /// When the ends begin, or 0.
    go: AtomicU64,
    /// How long after that each comes, and when it did, or 0.
    delays: [AtomicU64; WAYS],
    times: [AtomicU64; WAYS],
    forks: AtomicU64,
    reads: AtomicU64,
    joins: AtomicU64,
    /// Whether a thread is in a fork, and in a read of each disk.
    is_forking: AtomicU64,
    is_reading: [AtomicU64; 2],
}

/// Where the board is attached, and the descriptors that the threads use.
static BOARD: AtomicU64 = AtomicU64::new(0);
static CONTROL: AtomicU64 = AtomicU64::new(0);
static NOTES: AtomicU64 = AtomicU64::new(0);
static DISKS: [AtomicU64; 2] = [const { AtomicU64::new(0) }; 2];

/// What the disks are read into, which nobody looks at.
#[repr(align(4096))]
struct Pages([AtomicU64; READ / 8]);
static PAGES: [Pages; 2] = [const { Pages([const { AtomicU64::new(0) }; READ / 8]) }; 2];

fn board() -> &'static Board {
    // SAFETY: the segment is there from before the first use to the end of the program, is a page
    // long, and is only used as this, whose fields are all atomic.
    unsafe { &*(BOARD.load(Ordering::Relaxed) as *const Board) }
}

fn now() -> u64 {
    call(NSEC, [0; 4]) as u64
}

/// Wait for the moment of the end `way`.
fn aim(way: usize) {
    let board = board();
    board.ready.fetch_add(1, Ordering::Release);
    while board.go.load(Ordering::Acquire) == 0 {
        call(SLEEP, [1, 0, 0, 0]);
    }
    let at = board.go.load(Ordering::Relaxed) + board.delays[way].load(Ordering::Relaxed);
    while now() < at {}
    board.times[way].store(now(), Ordering::Relaxed);
}

extern "C" fn end_all(_: usize) -> ! {
    aim(ALL);
    end_all_now()
}

/// Write to a file of a thread, and sleep.
fn write_to(file: &AtomicU64, text: &str) -> ! {
    let fd = file.load(Ordering::Relaxed) as usize;
    call(PWRITE, [fd, text.as_ptr() as usize, text.len(), usize::MAX]);
    sleep_on()
}

extern "C" fn kill(_: usize) -> ! {
    aim(KILL);
    write_to(&CONTROL, "kill")
}

extern "C" fn send_note(_: usize) -> ! {
    aim(NOTE);
    write_to(&NOTES, "a note")
}

extern "C" fn fault(_: usize) -> ! {
    aim(FAULT);
    write_nowhere()
}

/// Write to an address that no segment has.
#[unsafe(naked)]
extern "C" fn write_nowhere() -> ! {
    naked_asm!("mov x1, #8", "str x1, [x1]", "b .")
}

fn sleep_on() -> ! {
    loop {
        call(SLEEP, [600_000, 0, 0, 0]);
    }
}

extern "C" fn sleep(_: usize) -> ! {
    board().ready.fetch_add(1, Ordering::Release);
    sleep_on()
}

fn collect_one() {
    let mut message = [0u8; 256];
    call(AWAIT, [message.as_mut_ptr() as usize, message.len(), 0, 0]);
}

extern "C" fn fork_on(_: usize) -> ! {
    let board = board();
    board.ready.fetch_add(1, Ordering::Release);
    loop {
        board.is_forking.store(1, Ordering::Relaxed);
        if call(RFORK, [libr9::RFPROC as usize, 0, 0, 0]) == 0 {
            end("")
        }
        board.is_forking.store(0, Ordering::Relaxed);
        board.forks.fetch_add(1, Ordering::Relaxed);
        collect_one();
    }
}

extern "C" fn end_at_once(_: usize) -> ! {
    end("")
}

extern "C" fn start_on(_: usize) -> ! {
    let board = board();
    board.ready.fetch_add(1, Ordering::Release);
    let entry = end_at_once as extern "C" fn(usize) -> ! as usize;
    loop {
        call(RFORK, [(libr9::RFPROC | libr9::RFMEM) as usize, entry, SMALL, 0]);
        board.joins.fetch_add(1, Ordering::Relaxed);
        collect_one();
    }
}

extern "C" fn read_on(disk: usize) -> ! {
    let board = board();
    board.ready.fetch_add(1, Ordering::Release);
    let fd = DISKS[disk].load(Ordering::Relaxed) as usize;
    let to = PAGES[disk].0.as_ptr() as usize;
    for at in (0..DISK).step_by(READ).cycle() {
        board.is_reading[disk].store(1, Ordering::Relaxed);
        call(PREAD, [fd, to, READ, at]);
        board.is_reading[disk].store(0, Ordering::Relaxed);
        board.reads.fetch_add(1, Ordering::Relaxed);
    }
    end("")
}

/// What a round is made of.
struct Round {
    number: u64,
    /// The disks there are, as descriptors.
    disks: [Option<u64>; 2],
    /// Which thread is killed and gets the note.
    victim: usize,
}

impl Round {
    fn has_note(&self) -> bool {
        self.number.is_multiple_of(5)
    }

    /// The program: start all threads, give the moment, and wait for it.
    fn run(&self) -> ! {
        let more = [0, 1 << 20, 16 << 20][self.number as usize % 3];
        if more > 0 {
            let base = libr9::sbrk(more).unwrap_or_else(|| libr9::exits("selftest: no memory"));
            for at in (base..base + more as usize).step_by(4096) {
                // SAFETY: the memory was just given, and nobody else knows of it.
                unsafe { (at as *mut u8).write_volatile(1) };
            }
        }
        let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
        let pids = [own, start(sleep, SMALL, 0), start(fork_on, SMALL, 0)];
        let mut count = 5;
        for (number, disk) in self.disks.into_iter().enumerate() {
            if let Some(fd) = disk {
                DISKS[number].store(fd, Ordering::Relaxed);
                start(read_on, SMALL, number);
                count += 1;
            }
        }
        if self.number.is_multiple_of(2) {
            start(start_on, SMALL, 0);
            count += 1;
        }
        let open = |file: &str| {
            let path = alloc::format!("/proc/{}/{file}", pids[self.victim]);
            let fd = libr9::open(&path, libr9::OWRITE);
            fd.unwrap_or_else(|| libr9::exits("selftest: a thread has no file"))
        };
        CONTROL.store(open("ctl"), Ordering::Relaxed);
        NOTES.store(open("note"), Ordering::Relaxed);
        for entry in [end_all, kill, fault] {
            start(entry, SMALL, 0);
        }
        if self.has_note() {
            start(send_note, SMALL, 0);
            count += 1;
        }
        while board().ready.load(Ordering::Acquire) < count {
            libr9::sleep(1);
        }
        board().go.store(now() + NOTICE, Ordering::Release);
        sleep_on()
    }
}

/// Wait until none is left of the program that began with the process `first`, but one that is kept,
/// and give whether there is such a one, which ends here too.
fn is_one_kept(first: u64) -> bool {
    for _ in 0..PATIENCE {
        let all = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        let mut left = all.into_iter().filter(|process| process.pid >= first);
        match (left.next(), left.next()) {
            (None, _) => return false,
            (Some(one), None) if one.is_broken() => {
                notes::send(one.pid, "ctl", "kill");
                return true;
            }
            _ => _ = libr9::sleep(1),
        }
    }
    libr9::exits("selftest: a thread is left after the end of all")
}

/// Run `rounds` rounds, or [`ROUNDS`], and print what they met.
pub fn check(rounds: Option<&str>) {
    let rounds = rounds.map_or(ROUNDS, |rounds| {
        rounds.parse().unwrap_or_else(|_| libr9::usage("selftest storm [rounds]"))
    });
    let disks = ["#S/sd0/data", "#S/sd1/data"].map(|name| libr9::open(name, libr9::OREAD));
    let segment = segments::make(STORM, 4096);
    let at = segments::attach(STORM, libr9::ORDWR);
    let at = at.unwrap_or_else(|| libr9::exits("selftest: no segment"));
    BOARD.store(at as u64, Ordering::Relaxed);
    let kept_before = read_file(LIMIT);
    write_file(LIMIT, b"1");

    let mut seed = 1u64;
    let mut random = |below: u64| {
        seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1_442_695_040_888_963_407);
        (seed >> 33) % below
    };
    let mut reasons = [0; WAYS];
    let (mut in_fork, mut in_read, mut at_once) = (0, 0, 0);
    let (mut forks, mut reads, mut joins) = (0, 0, 0);
    for number in 0..rounds {
        // SAFETY: the page is the board's, and no thread is there between two rounds.
        unsafe { (at as *mut Board).write(Board::default()) };
        let most = [1, 3_000, 20_000, 300_000][number as usize % 4];
        board().delays.iter().for_each(|delay| delay.store(random(most), Ordering::Relaxed));
        if number.is_multiple_of(10) {
            let others = &board().delays[..NOTE];
            others.iter().for_each(|delay| _ = delay.fetch_add(HEAD_START, Ordering::Relaxed));
            board().delays[NOTE].store(0, Ordering::Relaxed);
        }
        let round = Round { number, disks, victim: random(3) as usize };
        let first = notes::child(libr9::RFFDG, || round.run());
        let status = wait_status();
        let way = match status.as_str() {
            "all" => ALL,
            "killed" => KILL,
            "a note" => NOTE,
            fault if fault.starts_with("fault: data abort at 0x8 ") => FAULT,
            other => {
                libr9::eprintln!("selftest: storm: round {number}: {other}");
                libr9::exits("selftest: a program ended with another reason")
            }
        };
        reasons[way] += 1;
        expect(is_one_kept(first) == (way == FAULT), "the kept one and the reason differ");

        let board = board();
        let is_set = |flag: &AtomicU64| flag.load(Ordering::Relaxed) > 0;
        expect(is_set(&board.times[way]), "a program ended before its reason");
        in_fork += u64::from(is_set(&board.is_forking));
        in_read += u64::from(board.is_reading.iter().any(is_set));
        at_once += u64::from(board.times.iter().filter(|&time| is_set(time)).count() > 1);
        forks += board.forks.load(Ordering::Relaxed);
        reads += board.reads.load(Ordering::Relaxed);
        joins += board.joins.load(Ordering::Relaxed);
    }
    write_file(LIMIT, b"0");
    write_file(LIMIT, &kept_before);
    expect(libr9::segdetach(at), "a detach failed");
    segments::shut(segment);
    disks.into_iter().flatten().for_each(segments::shut);

    let [all, killed, faulted, noted] = reasons;
    libr9::println!(
        "storm: ok, {rounds} rounds: {all} ended by exitsall, {killed} by a kill, {faulted} by a \
         fault, {noted} by a note; {at_once} with more than one begun, {in_fork} in a fork, \
         {in_read} in a read; {forks} forks, {joins} starts and {reads} reads were done"
    );
}
