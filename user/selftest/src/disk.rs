//! The checks of the disk, `/dev/sd0`, for a machine that has one: the image that
//! `spike/boot-check.sh` makes, whose first and last sectors begin with a line that says so.
//! They write between the two.

use alloc::{vec, vec::Vec};

use libr9::File;

use super::*;
use crate::harness::{capture, expect};
use crate::interrupt::child;

/// The files of the disk.
const DATA: &str = "/dev/sd0/data";
const CTL: &str = "/dev/sd0/ctl";

/// The image: its sectors, their bytes, and the lines in it.
const SECTORS: usize = 32768;
const SECTOR: usize = 512;
const FIRST: &[u8] = b"r9 disk: first sector\n";
const LAST: &[u8] = b"r9 disk: last sector\n";

/// The writers that work at once, the pieces each writes, and the bytes of a piece, which
/// no sector and no page is a multiple of.  The pieces of all take turns on the disk, so
/// most sectors have two writers.
const WRITERS: usize = 4;
const PIECES: usize = 12;
const PIECE: usize = 700;

/// Where the checks write.
const PATTERN_AT: usize = 3 * 4096 - 301;
const WRITERS_AT: usize = 64 * 1024 + 77;
const KILLED_AT: usize = 256 * 1024 + 9;

/// The processes killed at work on the disk, and those that read it at once afterwards,
/// each this many times.  The kernel has places for as many requests as there are readers.
const KILLED: usize = 12;
const READERS: usize = 10;
const READS: usize = 20;

/// Run every check, or say that there is no disk.
pub fn check() {
    if libr9::path_stat("#S/sd0").is_err() {
        return libr9::println!("disk: none");
    }
    check_files();
    check_markers();
    check_pattern();
    check_end();
    check_one_writer();
    check_partitions();
    check_writers();
    check_kill();
}

/// The open `data`.
fn open() -> File {
    File::open(DATA, libr9::ORDWR).unwrap_or_else(|err| libr9::fail(DATA, err))
}

/// `data` open for reading.
fn reader() -> File {
    File::open(DATA, libr9::OREAD).unwrap_or_else(|err| libr9::fail(DATA, err))
}

/// The `len` bytes at `at`, all of which must be there.
fn read(disk: &File, at: usize, len: usize) -> Vec<u8> {
    let mut bytes = vec![0; len];
    let mut got = 0;
    while got < len {
        match libr9::pread(disk.fd(), &mut bytes[got..], (at + got) as i64) {
            Some(n) if n > 0 => got += n,
            _ => libr9::fail(DATA, libr9::last_error()),
        }
    }
    bytes
}

fn write(disk: &File, at: usize, bytes: &[u8]) {
    disk.write_at(bytes, at as i64).unwrap_or_else(|err| libr9::fail(DATA, err));
}

/// `ctl` gives the geometry, and takes `flush` and nothing it doesn't know.
fn check_files() {
    let text = alloc::format!("geometry {SECTORS} {SECTOR}\npart data 0 {SECTORS}\n");
    expect(harness::read_file(CTL) == text.as_bytes(), "ctl does not say what the image is");
    let ctl = File::open(CTL, libr9::OWRITE).unwrap_or_else(|err| libr9::fail(CTL, err));
    expect(ctl.write(b"flush").is_ok(), "the disk was not flushed");
    expect(ctl.write(b"nonsense").is_err(), "ctl took a message it doesn't know");
    let stat = libr9::path_stat(DATA).unwrap_or_else(|err| libr9::fail(DATA, err));
    expect(stat.length == (SECTORS * SECTOR) as u64, "the length is not the image's");
    libr9::println!("disk: ctl ok");
}

fn check_markers() {
    let disk = open();
    expect(read(&disk, 0, FIRST.len()) == FIRST, "the first sector is not the image's");
    let last = read(&disk, (SECTORS - 1) * SECTOR, SECTOR);
    expect(last.starts_with(LAST), "the last sector is not the image's");
    libr9::println!("disk: markers ok");
}

/// Bytes that start and end inside a sector and cross pages come back, and those beside
/// them stay as they were.
fn check_pattern() {
    const BESIDE: usize = 600;
    let disk = open();
    for (at, len) in [(PATTERN_AT, 9001), (PATTERN_AT + 20_000, 3), (32768, 4096)] {
        let before = read(&disk, at - BESIDE, len + 2 * BESIDE);
        let bytes: Vec<u8> = (0..len).map(|n| !before[BESIDE + n] ^ (n / 251) as u8).collect();
        write(&disk, at, &bytes);
        let after = read(&disk, at - BESIDE, len + 2 * BESIDE);
        expect(after[BESIDE..BESIDE + len] == bytes, "what was written did not come back");
        expect(
            after[..BESIDE] == before[..BESIDE] && after[BESIDE + len..] == before[BESIDE + len..],
            "a write changed what is beside it",
        );
    }
    libr9::println!("disk: pattern ok");
}

/// A read that crosses the end is short, one after it gives nothing, and a write there
/// fails.
fn check_end() {
    let disk = open();
    let end = (SECTORS * SECTOR) as i64;
    let mut buf = [0; 64];
    expect(libr9::pread(disk.fd(), &mut buf, end - 10) == Some(10), "a read passed the end");
    expect(libr9::pread(disk.fd(), &mut buf, end) == Some(0), "there was something at the end");
    expect(
        libr9::pwrite(disk.fd(), &buf, end).is_none() && last_error_is("past the end of the disk"),
        "a write passed the end",
    );
    libr9::println!("disk: end ok");
}

/// `prep` writes a table and prints it for `ctl`, a partition is its part of the disk, and it
/// can't be written beside another that shares a sector with it.
fn check_partitions() {
    const PREP: &str = "/boot/bin/prep";
    const FS: &str = "/dev/sd0/fs";
    capture(PREP, &["-p", DATA], b"").expect_ok("");
    capture(PREP, &["-w", DATA, "one", "1M", "fs", "-"], b"").expect_ok("");
    let lines = alloc::format!("part one 8 2056\npart fs 2056 {SECTORS}\n");
    capture(PREP, &["-p", DATA], b"").expect_ok(&lines);
    let ctl = File::open(CTL, libr9::OWRITE).unwrap_or_else(|err| libr9::fail(CTL, err));
    let tell = alloc::format!("{PREP} -p {DATA} >{CTL}");
    capture("/boot/bin/rc", &["-c", &tell], b"").expect_ok("");
    expect(harness::read_file(CTL).ends_with(lines.as_bytes()), "ctl has not the partitions");
    capture(PREP, &["-p", FS], b"").expect_error(
        "",
        &alloc::format!("prep: {FS}: not a whole disk\n"),
        "not a whole disk",
    );

    let part = File::open(FS, libr9::ORDWR).unwrap_or_else(|err| libr9::fail(FS, err));
    let is_in_use = |file| File::open(file, libr9::OWRITE).is_err_and(|err| err == "file in use");
    expect(is_in_use(DATA) && !is_in_use("/dev/sd0/one"), "the wrong partitions are in use");
    expect(ctl.write(b"delpart fs").is_err(), "an open partition was deleted");
    write(&part, 5000, b"in a partition");
    drop(part);
    let disk = open();
    expect(read(&disk, 2056 * SECTOR + 5000, 14) == b"in a partition", "a partition is elsewhere");
    write(&disk, SECTOR, &[0; SECTOR]);
    for name in ["one", "fs"] {
        let message = alloc::format!("delpart {name}");
        ctl.write(message.as_bytes()).unwrap_or_else(|err| libr9::fail(CTL, err));
    }
    expect(libr9::path_stat(FS).is_err(), "a deleted partition is still there");
    libr9::println!("disk: partitions ok");
}

/// The disk is open for writing once, by whatever process, and any number of times for
/// reading.
fn check_one_writer() {
    let disk = open();
    child(libr9::RFFDG, || {
        for mode in [libr9::OWRITE, libr9::ORDWR] {
            let is_refused = File::open(DATA, mode).is_err_and(|err| err == "file in use");
            expect(is_refused, "the disk was opened for writing twice");
        }
        read(&reader(), 0, SECTOR);
        libr9::exits("refused");
    });
    collect("refused");
    drop(disk);
    drop(open());
    libr9::println!("disk: one writer ok");
}

/// Processes that write at once, to sectors they share, each find what they wrote, and so
/// does their maker when all are done.
fn check_writers() {
    let piece_at = |writer, n| WRITERS_AT + (n * WRITERS + writer) * PIECE;
    let piece = |writer: usize, n: usize| -> [u8; PIECE] {
        core::array::from_fn(|i| (writer * 61 + n * 7 + i) as u8 | 1)
    };
    let find_all = |disk: &File, writer| {
        for n in 0..PIECES {
            let is_whole = read(disk, piece_at(writer, n), PIECE) == piece(writer, n);
            expect(is_whole, "what a writer wrote is not there");
        }
    };
    let disk = open();
    for writer in 0..WRITERS {
        child(libr9::RFFDG, || {
            for n in 0..PIECES {
                write(&disk, piece_at(writer, n), &piece(writer, n));
            }
            find_all(&disk, writer);
            libr9::exits("found");
        });
    }
    (0..WRITERS).for_each(|_| collect("found"));
    (0..WRITERS).for_each(|writer| find_all(&disk, writer));
    libr9::println!("disk: writers ok");
}

/// Collect a child, which must exit with `want`.
fn collect(want: &str) {
    let mut buf = [0; AWAIT_BUF_LEN];
    let msg = libr9::await_child(&mut buf);
    expect(msg.is_some_and(|msg| exited_with(msg, want)), "a child did not end as it should");
}

/// Processes killed while they read or write the disk end, and it goes on.  Each says when
/// it is at work and is killed at a later tick, wherever it is then.  A disk may be too fast
/// for its process to be seen asleep.
///
/// Then many read at once, which ends if the kills left any place for a request.  It does
/// not show that they left every one: a reader waits for a place, so fewer only make it
/// slower.
fn check_kill() {
    for round in 0..KILLED {
        let pipe = File::pipe();
        let (reader, writer) = pipe.unwrap_or_else(|err| libr9::fail("pipe", err));
        let pid = child(libr9::RFFDG, || {
            let disk = open();
            read(&disk, KILLED_AT, 5000);
            expect(writer.write(b"x").is_ok(), "a pipe was not written");
            loop {
                if round % 2 == 0 {
                    write(&disk, KILLED_AT, &[round as u8; 5000]);
                } else {
                    read(&disk, KILLED_AT, 5000);
                }
            }
        });
        drop(writer);
        expect(reader.read(&mut [0]) == Ok(1), "a child did not get to work");
        libr9::sleep(1);
        expect(write_ctl(pid, b"kill"), "a kill failed");
        collect("killed");
        let disk = open();
        write(&disk, KILLED_AT, &[0xaa; 1000]);
        expect(read(&disk, KILLED_AT, 1000) == [0xaa; 1000], "the disk did not go on");
    }
    for _ in 0..READERS {
        child(libr9::RFFDG, || {
            let disk = reader();
            for _ in 0..READS {
                let is_whole = read(&disk, KILLED_AT, 1000) == [0xaa; 1000];
                expect(is_whole, "a reader after the kills found something else");
            }
            libr9::exits("found");
        });
    }
    (0..READERS).for_each(|_| collect("found"));
    libr9::println!("disk: kill ok");
}
