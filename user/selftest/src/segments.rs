//! The checks of shared memory: segments of `#g`, attached by the program and its children.

use super::interrupt::{child, wait_asleep};
use super::*;
use alloc::format;

/// The size of the segment most checks use, and of the one that is made over and over.
const SIZE: usize = 5 * 4096;
const BIG: usize = 16 * 1024 * 1024;

/// The most a process can attach.
const MOST: usize = 40;

/// How often the big one is made.
const TIMES: usize = 4;

/// Run every check.
pub fn check() {
    check_shared();
    check_apart();
    check_ends();
    check_many();
    check_freed();
    libr9::println!("segments: ok");
}

/// End the program, saying that `what` went wrong, unless `is_right`.
fn expect(is_right: bool, what: &str) {
    if !is_right {
        libr9::eprintln!("selftest: segments: {what}: {}", libr9::last_error());
        libr9::exits("selftest: a check of segments failed");
    }
}

/// Make the segment `name` with `size` bytes, and return the descriptor whose close
/// removes it.
pub(super) fn make(name: &str, size: usize) -> u64 {
    let dir = format!("#g/{name}");
    let made = libr9::create(&dir, libr9::OREAD | libr9::ORCLOSE, libr9::DMDIR | 0o700);
    let ctl = libr9::open(&format!("{dir}/ctl"), libr9::OWRITE);
    let (Some(made), Some(ctl)) = (made, ctl) else {
        libr9::exits("selftest: no segment was made")
    };
    expect(libr9::write_all(ctl, format!("size {size}").as_bytes()), "no size");
    expect(libr9::write(ctl, b"size 1").is_none(), "a second size");
    shut(ctl);
    made
}

/// Attach the segment `name`, opened with `mode`.
pub(super) fn attach(name: &str, mode: u64) -> Option<*mut u8> {
    let fd = libr9::open(&format!("#g/{name}/data"), mode)?;
    let at = libr9::segattach(fd);
    shut(fd);
    at
}

/// Close `fd`, which is open.
pub(super) fn shut(fd: u64) {
    expect(libr9::close(fd), "a close failed");
}

fn load(at: *mut u8, offset: usize) -> u8 {
    // SAFETY: the callers give attached memory, and the load is one byte.
    unsafe { at.add(offset).read_volatile() }
}

fn store(at: *mut u8, offset: usize, value: u8) {
    // SAFETY: as in `load`.
    unsafe { at.add(offset).write_volatile(value) }
}

/// Wait for a child, whose status must start with `status`.
fn collect(status: &str) {
    let mut buf = [0; AWAIT_BUF_LEN];
    let msg = libr9::await_child(&mut buf).and_then(|msg| msg.split_once(' '));
    let is_right = msg.is_some_and(|(_, reason)| reason.starts_with(status));
    expect(is_right && (!status.is_empty() || msg.is_some_and(|m| m.1.is_empty())), "a status");
}

/// A child writes where its parent reads, and the kernel copies to and from there.
fn check_shared() {
    let named = make("test", SIZE);
    let Some(at) = attach("test", libr9::ORDWR) else { libr9::exits("selftest: no attach") };
    expect((0..SIZE).all(|offset| load(at, offset) == 0), "the memory is not zero");
    store(at, 0, 1);
    child(0, || {
        if load(at, 0) != 1 {
            libr9::exits("the child sees other memory");
        }
        (0..SIZE).for_each(|offset| store(at, offset, offset as u8 ^ 0x5a));
        libr9::exits("")
    });
    collect("");
    let is_written = |offset| load(at, offset) == offset as u8 ^ 0x5a;
    expect((0..SIZE).all(is_written), "the parent sees other memory");

    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    // SAFETY: nothing else has the memory now, and the two slices are apart.
    let (from, to) = unsafe {
        (core::slice::from_raw_parts(at, 64), core::slice::from_raw_parts_mut(at.add(4096), 64))
    };
    let is_copied = libr9::write_all(w, from) && libr9::read(r, to) == Some(64) && from == to;
    expect(is_copied, "the kernel did not copy");
    shut(r);
    shut(w);
    expect(libr9::segdetach(at) && !libr9::segdetach(at), "a detach");
    shut(named);
    expect(attach("test", libr9::ORDWR).is_none(), "the name stayed");
}

/// A process that finds the segment by its name sees the same memory, and only reads it
/// when it asked for no more.
fn check_apart() {
    let named = make("test", SIZE);
    let Some(at) = attach("test", libr9::ORDWR) else { libr9::exits("selftest: no attach") };
    store(at, 5, 55);
    child(0, || {
        let (true, Some(own)) = (libr9::segdetach(at), attach("test", libr9::OREAD)) else {
            libr9::exits("no attach")
        };
        if load(own, 5) != 55 {
            libr9::exits("the child sees other memory");
        }
        let Some(zero) = libr9::open("/dev/zero", libr9::OREAD) else { libr9::exits("no zero") };
        // SAFETY: the kernel refuses the call, so it writes nothing.
        let buf = unsafe { core::slice::from_raw_parts_mut(own, 1) };
        if libr9::pread(zero, buf, 0).is_some() || !last_error_is("bad address") {
            libr9::exits("the kernel wrote");
        }
        store(own, 5, 0);
        libr9::exits("the child wrote")
    });
    collect("fault: data abort");
    expect(load(at, 5) == 55, "a child changed what it may read");
    child(0, || {
        let _ = libr9::segdetach(at);
        load(at, 5);
    });
    collect("fault: data abort");
    shut(named);
    expect(load(at, 5) == 55 && libr9::segdetach(at), "the memory went with its name");
}

/// An exec and a kill let go of the memory, and those who still have it don't notice.
fn check_ends() {
    let named = make("test", SIZE);
    let Some(at) = attach("test", libr9::ORDWR) else { libr9::exits("selftest: no attach") };
    store(at, 9, 99);
    run("/boot/bin/echo", &["-n"], "");
    let pid = child(0, || {
        libr9::sleep(60 * 60 * 1000);
    });
    wait_asleep(pid);
    expect(write_ctl(pid, b"kill"), "a kill failed");
    collect("killed");
    expect(load(at, 9) == 99 && libr9::segdetach(at), "the memory went with a child");
    shut(named);
}

/// The attached memory of the screen is what `/dev/fb` reads as, in the hidden buffer
/// too.  Whoever attached it is the one that writes until it is detached, in a child too.
pub fn check_screen(screen: &libr9::screen::Screen) {
    let Some(fb) = libr9::open("/dev/fb", libr9::ORDWR) else {
        libr9::exits("selftest: no /dev/fb")
    };
    let Some(at) = libr9::segattach(fb) else { libr9::exits("selftest: no attach of /dev/fb") };
    let Some(ctl) = libr9::open("/dev/fbctl", libr9::ORDWR) else {
        libr9::exits("selftest: no fbctl")
    };
    let hidden = || -> usize {
        let mut buf = [0; 120];
        let line =
            libr9::pread(ctl, &mut buf, 0).and_then(|n| core::str::from_utf8(&buf[..n]).ok());
        let start = line.and_then(|line| line.split_ascii_whitespace().last()?.parse().ok());
        start.unwrap_or_else(|| libr9::exits("selftest: /dev/fbctl did not read as it should"))
    };
    let last = screen.pitch * screen.height - 1;
    let reads = |value| {
        let mut byte = [0];
        libr9::pread(fb, &mut byte, last as i64) == Some(1) && byte[0] == value
    };
    let send = |message: &[u8]| libr9::write(ctl, message) == Some(message.len());
    expect(hidden() == 0 || hidden() > last, "fbctl gives a wrong place");
    expect(send(b"double"), "no hidden buffer");
    for value in [0x11, 0x22, 0x33] {
        store(at, hidden() + last, value);
        expect(reads(value), "/dev/fb is other memory");
        expect(send(b"flip"), "no flip");
    }
    expect(reads(0x22), "the hidden buffer lost its picture");

    let is_in_use =
        || libr9::open("/dev/fb", libr9::OWRITE).is_none() && last_error_is("file in use");
    shut(fb);
    expect(is_in_use(), "a second program could write");
    let pid = child(0, || {
        libr9::sleep(60 * 60 * 1000);
    });
    wait_asleep(pid);
    expect(libr9::segdetach(at), "a detach");
    expect(is_in_use(), "the child does not count");
    expect(write_ctl(pid, b"kill"), "a kill failed");
    collect("killed");
    expect(!send(b"flip"), "a flip without a writer");
    shut(ctl);
    libr9::println!("attached screen: ok");
}

/// A process attaches as many as there may be, and all are the same memory here.  One
/// more is refused, until one is gone.
fn check_many() {
    let made = make("many", SIZE);
    let all: Vec<_> = (0..MOST).map_while(|_| attach("many", libr9::ORDWR)).collect();
    expect(all.len() == MOST, "not all were attached");
    expect(attach("many", libr9::ORDWR).is_none(), "one too many was attached");
    store(all[0], SIZE - 1, 77);
    expect(all.iter().all(|&at| load(at, SIZE - 1) == 77), "they are not the same memory");
    expect(libr9::segdetach(all[7]), "a detach failed");
    expect(attach("many", libr9::OREAD) == Some(all[7]), "a detach left no room");
    expect(all.iter().all(|&at| libr9::segdetach(at)), "a detach failed");
    shut(made);
}

/// A big segment is made again and again.  The kernel checks when all has ended that
/// every page came back.
fn check_freed() {
    for time in 0..TIMES {
        let named = make("big", BIG);
        let Some(at) = attach("big", libr9::ORDWR) else { libr9::exits("selftest: no attach") };
        shut(named);
        expect(load(at, BIG - 1) == 0, "the memory is not zero");
        store(at, BIG - 1, 1);
        if time % 2 == 0 {
            child(0, || libr9::exits(if load(at, BIG - 1) == 1 { "" } else { "other memory" }));
            collect("");
        }
        expect(libr9::segdetach(at), "a detach");
    }
}
