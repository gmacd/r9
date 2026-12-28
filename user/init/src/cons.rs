//! The checks of the console as a terminal, and of the other files of its device.  In
//! those of what is typed, each line `cons: type ...` is what the boot check waits for
//! before it types, so that the echo comes after the line and not in it.

use alloc::string::String;

use super::harness::{expect, read_file};
use super::interrupt::wait_asleep;
use super::notes::{child, collect};
use super::*;
use libr9::File;

/// A second that is easy to tell from one since boot.
const A_SECOND: i64 = 1_700_000_000;

/// Run the checks that need nobody to type.
pub fn check() {
    check_pid();
    check_time();
}

/// Run the checks of what is typed.
pub fn check_typing() {
    check_line();
    check_end_of_file();
    check_raw();
    check_interrupt_key();
}

fn open(path: &str, mode: u64) -> File {
    File::open(path, mode).unwrap_or_else(|err| libr9::fail(path, err))
}

/// Write `message` to `file`, which must take it.
fn write(file: &File, message: &str) {
    file.write(message.as_bytes()).unwrap_or_else(|err| libr9::fail(message, err));
}

/// Expect one read of the console to give `want`.
#[track_caller]
fn reads(want: &[u8]) {
    let mut buf = [0; LINE_BUF_LEN];
    let len = read_console(&mut buf);
    if buf[..len] != *want {
        libr9::eprintln!("read {:?}", String::from_utf8_lossy(&buf[..len]));
    }
    expect(buf[..len] == *want, "the console gave something else");
}

/// A line is edited before it is read, and a carriage return ends it.
fn check_line() {
    libr9::println!("cons: type wrong, ^U, pg, backspace, ing and return");
    reads(b"ping\n");
    libr9::println!("cons: line ok");
}

/// `^D` ends a line without a newline, and with no line ends the file for one read.
fn check_end_of_file() {
    libr9::println!("cons: type ab, ^D, ^D, end and return");
    for want in [&b"ab"[..], b"", b"end\n"] {
        reads(want);
    }
    libr9::println!("cons: end of file ok");
}

/// The keys of the discipline are bytes as any in raw mode, which ends with the last
/// process that has the file that asked for it.
fn check_raw() {
    child(libr9::RFFDG, || {
        write(&open("/dev/consctl", libr9::OWRITE), "rawon");
        let consctl = open("/dev/consctl", libr9::OWRITE);
        write(&consctl, "rawon");
        libr9::println!("cons: type ^C, ^U, ^D, x, backspace and return in raw mode");
        let want = b"\x03\x15\x04x\x08\r";
        let mut buf = [0; 6];
        let mut len = 0;
        while len < want.len() {
            len += read_console(&mut buf[len..]);
        }
        expect(buf == *want, "raw mode changed what was typed");
        libr9::exits("raw")
    });
    collect("raw");
    libr9::println!("cons: type xy, backspace and return");
    reads(b"x\n");
    let consctl = File::open("/dev/consctl", libr9::OWRITE);
    let refused = consctl.and_then(|file| file.write(b"holdon"));
    let is_right = refused.is_err_and(|err| err == "bad console control message");
    expect(is_right, "consctl took a message it does not know");
    libr9::println!("cons: raw mode ok");
}

/// The interrupt key ends a process of the group that asked for it, though nobody reads
/// the console, and none of another group.
fn check_interrupt_key() {
    let (r, _w) = File::pipe().unwrap_or_else(|err| libr9::fail("pipe", err));
    let block = || {
        let _ = r.read(&mut [0; 1]);
    };
    let inside = child(libr9::RFNOTEG, || {
        write(&open("/dev/consctl", libr9::OWRITE), "notegroup");
        block()
    });
    let outside = child(libr9::RFNOTEG, block);
    wait_asleep(inside);
    wait_asleep(outside);
    libr9::println!("cons: type gone and ^C");
    collect("interrupt");
    wait_asleep(outside);
    write(&open(&alloc::format!("/proc/{outside}/ctl"), libr9::OWRITE), "kill");
    collect("killed");
    libr9::println!("cons: interrupt ok");
}

/// `pid` and `ppid` are of the process that reads them.
fn check_pid() {
    let own = read_file("/dev/pid");
    let (r, w) = File::pipe().unwrap_or_else(|err| libr9::fail("pipe", err));
    let pid = child(0, || {
        write(&w, core::str::from_utf8(&read_file("#c/pid")).unwrap_or(""));
        expect(read_file("#c/ppid") == own, "ppid is not the parent");
        libr9::exits("read")
    });
    collect("read");
    let mut buf = [0; 32];
    let len = r.read(&mut buf).unwrap_or(0);
    expect(buf[..len] == *alloc::format!("{pid}").as_bytes(), "pid is not the child's");
    libr9::println!("cons: pid ok");
}

/// The numbers `time` reads as, whose widths are fixed.
fn time() -> [i64; 4] {
    let text = read_file("/dev/time");
    let mut at = 0;
    [12, 22, 22, 22].map(|width| {
        let field = text.get(at..at + width).and_then(|field| core::str::from_utf8(field).ok());
        at += width;
        let number = field.and_then(|field| field.strip_suffix(' ')?.trim_start().parse().ok());
        number.unwrap_or_else(|| libr9::exits("init: /dev/time is not four numbers"))
    })
}

/// `time` goes on from what is written to it, and refuses what is no time.
fn check_time() {
    let [before, ..] = time();
    let start = libr9::nsec();
    let file = open("/dev/time", libr9::OWRITE);
    write(&file, &alloc::format!("{A_SECOND}"));
    let [seconds, nanoseconds, ticks, frequency] = time();
    let elapsed = libr9::nsec() - start;
    expect(frequency == 1_000_000_000, "the clock has another frequency");
    expect((start..=start + elapsed).contains(&ticks), "the ticks are not the clock's");
    let since = nanoseconds - A_SECOND * frequency;
    expect((0..=elapsed).contains(&since), "the time does not go on from what was set");
    expect(seconds == nanoseconds / frequency, "the seconds are not the nanoseconds");
    for bad in ["-1", "soon", "9223372037"] {
        expect(file.write(bad.as_bytes()).is_err(), "a bad time was set");
    }
    write(&file, &alloc::format!("{}", before + elapsed / frequency));
    libr9::println!("cons: time ok");
}
