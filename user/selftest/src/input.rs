//! The checks of the input device: what is written to the files of the drivers comes out
//! of `/dev/mouse` and `/dev/kbd`, or of the console.

use alloc::{format, string::String, vec::Vec};

use super::harness::expect;
use super::interrupt::wait_asleep;
use super::notes::{child, collect};
use super::{read_console, write_ctl};
use libr9::File;

/// The length of a message of the mouse.
const MOUSE_LEN: usize = 49;

/// What the boot check types while keys come from `kbdin`.
const DIGITS: &[u8] = b"0123456789\r";

/// Run the checks that need nobody to type.
pub fn check() {
    check_mouse();
    check_keyboard();
    libr9::println!("input: ok");
}

/// Run the checks of a keyboard and a UART that type at the console together.
pub fn check_typing() {
    check_one_line();
    check_both_at_once();
    check_interrupt_key();
    libr9::println!("input: typing ok");
}

fn open(path: &str, mode: u64) -> File {
    File::open(path, mode).unwrap_or_else(|err| libr9::fail(path, err))
}

/// Write `message` to `file`, which must take it.
fn write(file: &File, message: &str) {
    file.write(message.as_bytes()).unwrap_or_else(|err| libr9::fail(message, err));
}

/// Expect a read of `mouse` to give this position and these buttons.
#[track_caller]
fn points(mouse: &File, x: i64, y: i64, buttons: u32) {
    let mut buf = [0; 64];
    let len = mouse.read(&mut buf).unwrap_or_else(|err| libr9::fail("/dev/mouse", err));
    let want = format!("m{x:>11} {y:>11} {buttons:>11} ");
    let is_right = len == MOUSE_LEN && buf.starts_with(want.as_bytes());
    if !is_right {
        libr9::eprintln!("read {:?}", String::from_utf8_lossy(&buf[..len]));
    }
    expect(is_right, "the mouse is somewhere else");
}

/// Moves add up, each change of the buttons is told, the position stays inside the
/// screen, there is one opener at a time, and a reader that waits is woken by a change
/// and by a kill.
fn check_mouse() {
    let mouse = open("/dev/mouse", libr9::OREAD);
    let mousein = open("/dev/mousein", libr9::OWRITE);
    let say = |message: &str| write(&mousein, message);
    say("A 5 6 0");
    say("m 2 3 1");
    say("m 1 1 1");
    say("m 1 -1 1\n");
    say("m 0 0 8");
    points(&mouse, 7, 9, 1);
    points(&mouse, 9, 9, 8);
    points(&mouse, 9, 9, 0);
    for bad in ["m 1 1", "m 1 1 32", "x 1 1 1", "m 1 1 1 1"] {
        let is_refused = mousein.write(bad.as_bytes()).is_err_and(|err| err == "bad input message");
        expect(is_refused, "mousein took a message that is wrong");
    }
    if let Ok(screen) = libr9::screen::screen() {
        say("A 1000000 1000000 0");
        points(&mouse, screen.width as i64 - 1, screen.height as i64 - 1, 0);
    }
    let second = File::open("/dev/mouse", libr9::OREAD);
    expect(second.is_err_and(|err| err == "file is in use"), "mouse was opened twice");
    let read = || points(&mouse, 1, 1, 0);
    while_asleep(read, "killed", |pid| expect(write_ctl(pid, b"kill"), "a kill failed"));
    while_asleep(read, "woken", |_| say("A 1 1 0"));
}

/// Do `act`, which gets the pid, while a child sleeps in `read`, and expect the child to
/// end with `status`, which is `woken` once it has read.
fn while_asleep(read: impl FnOnce(), status: &str, act: impl FnOnce(u64)) {
    let pid = child(0, || {
        read();
        libr9::exits("woken")
    });
    wait_asleep(pid);
    act(pid);
    collect(status);
}

/// Messages come out as they went in, to one opener at a time, and the next is told which
/// keys are down.  A reader that waits is woken by a driver's write and by its close.
fn check_keyboard() {
    let kbdin = open("/dev/kbdin", libr9::OWRITE);
    let gives = |kbd: &File, want: &str| {
        let mut buf = [0; 64];
        let len = kbd.read(&mut buf).unwrap_or_else(|err| libr9::fail("/dev/kbd", err));
        expect(buf[..len] == *want.as_bytes(), "kbd gave something else");
    };
    let kbd = open("/dev/kbd", libr9::OREAD);
    let second = File::open("/dev/kbd", libr9::OREAD);
    expect(second.is_err_and(|err| err == "file is in use"), "kbd was opened twice");
    let messages = "ka\0ca\0kab\0cé\0Kb\0";
    write(&kbdin, messages);
    gives(&kbd, messages);
    write(&kbdin, "cx\0");
    drop(kbd);
    expect(kbdin.write(b"K\0cxy\0").is_err(), "kbdin took a message that is wrong");
    let kbd = open("/dev/kbd", libr9::OREAD);
    gives(&kbd, "Kb\0");
    while_asleep(|| gives(&kbd, "kab\0"), "woken", |_| write(&kbdin, "kab\0"));
    while_asleep(|| gives(&kbd, "K\0"), "woken", |_| drop(kbdin));
}

/// A line typed half at a keyboard and half at the UART is one.
fn check_one_line() {
    let kbdin = open("/dev/kbdin", libr9::OWRITE);
    "typed ".chars().for_each(|c| write(&kbdin, &format!("k{c}\0c{c}\0K\0")));
    libr9::println!("\ncons: type half and return");
    let mut buf = [0; 32];
    let len = read_console(&mut buf);
    expect(buf[..len] == *b"typed half\n", "the halves are not one line");
}

/// While the UART is typed at, a keyboard types too.  Nothing of either is lost, and what
/// the UART sent is in order.
fn check_both_at_once() {
    let consctl = open("/dev/consctl", libr9::OWRITE);
    write(&consctl, "rawon");
    let kbdin = open("/dev/kbdin", libr9::OWRITE);
    libr9::println!("cons: type the digits and return in raw mode");
    let (mut written, mut read) = (0, 0);
    let mut digits = Vec::new();
    while !digits.ends_with(b"\r") || read < written {
        if !digits.ends_with(b"\r") {
            write(&kbdin, "ck\0");
            written += 1;
        }
        let mut buf = [0; 64];
        let len = read_console(&mut buf);
        for &b in &buf[..len] {
            match b {
                b'k' => read += 1,
                b => digits.push(b),
            }
        }
    }
    expect(digits == DIGITS && read == written, "two that type at once lost something");
}

/// The interrupt key of a keyboard is the console's.
fn check_interrupt_key() {
    let kbdin = open("/dev/kbdin", libr9::OWRITE);
    let pid = child(libr9::RFNOTEG, || {
        write(&open("/dev/consctl", libr9::OWRITE), "notegroup");
        libr9::sleep(u64::from(u32::MAX));
    });
    wait_asleep(pid);
    write(&kbdin, "c\u{3}\0");
    collect("interrupt");
}
