//! The checks of what `/proc` tells a debugger of a process: its registers, its memory, its
//! segments, its descriptors and its program.

use core::arch::asm;

use super::harness::{expect, read_file, remove_all, write_program};
use super::interrupt::{child, wait_asleep};
use super::notes::collect;
use super::*;
use libr9::File;

/// The registers that a check gives a value, and the words of a page.
pub(super) const FIRST: usize = 9;
const GIVEN: usize = 7;
const PAGE: usize = 4096;
const WORDS: usize = PAGE / size_of::<u64>();

/// Where the stack pointer, the program counter and the state are among the registers.
pub(super) const SP: usize = 31;
pub(super) const PC: usize = 32;
const STATE: usize = 33;

/// The number of the system call `pread`.
const PREAD: u64 = 8;

/// The instruction of a system call.
const SVC: u32 = 0xd400_0001;

/// Why a read may fail while the process does as it likes.
const REFUSED: [&str; 5] = [
    "process is running",
    "process does not exist",
    "process has no registers",
    "process has no text",
    "bad address",
];

/// The processes that read others in [`stress`], those that are read, and how many children each
/// of those has, one after the other.
const READERS: usize = 3;
const TARGETS: usize = 2;
const ROUNDS: u64 = 8;

/// A page whose words are all the same at any time that its process is asleep.
#[repr(align(4096))]
struct Page([u64; WORDS]);

/// Run every check but the stress.
pub fn check() {
    check_a_child();
    check_a_program();
    check_the_running();
    check_a_removed_program();
    libr9::println!("inspect: ok");
}

/// Open the file `name` of the process `pid`.
pub(super) fn open(pid: u64, name: &str) -> File {
    let path = alloc::format!("/proc/{pid}/{name}");
    File::open(&path, libr9::OREAD).unwrap_or_else(|err| libr9::fail(&path, err))
}

/// Fill `buf` from `file` at `offset`, or give `false`.  The process is asleep, but the processor
/// it ran on may not have let go of it yet, and that is waited for.
fn read_whole(file: &File, buf: &mut [u8], offset: usize) -> bool {
    loop {
        match libr9::pread(file.fd(), buf, offset as i64) {
            Some(len) => return len == buf.len(),
            None if last_error_is(REFUSED[0]) => _ = libr9::sleep(1),
            None => return false,
        }
    }
}

/// The registers of the process `pid`, which is asleep.
#[track_caller]
pub(super) fn registers(pid: u64) -> [u64; 34] {
    let mut bytes = [0; 34 * 8];
    expect(read_whole(&open(pid, "regs"), &mut bytes, 0), "the registers can't be read");
    core::array::from_fn(|i| u64::from_le_bytes(core::array::from_fn(|byte| bytes[i * 8 + byte])))
}

/// The segments of the process `pid`: the type, the start, the end, and the holders.
pub(super) fn segments(pid: u64) -> Vec<(String, usize, usize, usize)> {
    let text = String::from_utf8(read_file(&alloc::format!("/proc/{pid}/segment")));
    let text = text.unwrap_or_else(|_| libr9::exits("selftest: the segments are no text"));
    let parse = |line: &str| {
        let mut words = line.split_whitespace().filter(|&word| word != "R");
        let kind = words.next()?.into();
        let mut hex = || usize::from_str_radix(words.next()?, 16).ok();
        Some((kind, hex()?, hex()?, words.next()?.parse().ok()?))
    };
    let parsed: Option<Vec<_>> = text.lines().map(parse).collect();
    parsed.unwrap_or_else(|| libr9::exits("selftest: a line of a segment is wrong"))
}

/// Whether `addr` is in a segment of the type `kind` in `segments`.
pub(super) fn is_in(segments: &[(String, usize, usize, usize)], kind: &str, addr: u64) -> bool {
    segments
        .iter()
        .any(|(name, base, top, _)| name == kind && (*base..*top).contains(&(addr as usize)))
}

/// Read a byte from `fd`, at its own offset, with the registers from x9 on at `own`, `own + 1`
/// and so on.
fn read_with_registers(fd: u64, own: u64) {
    let mut byte = 0u8;
    // SAFETY: the call writes one byte, to `byte`, and the kernel leaves the registers as they are.
    unsafe {
        asm!(
            "svc #0",
            inlateout("x0") fd => _,
            in("x1") &raw mut byte,
            in("x2") 1,
            in("x3") -1i64,
            in("x8") PREAD,
            in("x9") own,
            in("x10") own + 1,
            in("x11") own + 2,
            in("x12") own + 3,
            in("x13") own + 4,
            in("x14") own + 5,
            in("x15") own + 6,
        )
    };
}

/// Two children that are no more than forks: each is read while it is asleep in a call that it
/// made with registers of its own, first in its first call and then in its next.  Its memory is
/// what it wrote, and not what its parent has at the same address.
fn check_a_child() {
    let mut page = Box::new(Page([1; WORDS]));
    let at = &raw const *page as usize;
    for own in [0x1111_2222_3333_0000, 0xffff_0000_ffff_0000] {
        let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
        let pid = child(0, || {
            read_with_registers(r, own);
            page.0.fill(own);
            read_with_registers(r, own + 100);
            libr9::exits("")
        });
        let mem = open(pid, "mem");
        let mut found = Page([0; WORDS]);
        for (own, word) in [(own, 1), (own + 100, own)] {
            loop {
                wait_asleep(pid);
                if registers(pid)[FIRST] == own {
                    break;
                }
                libr9::sleep(1);
            }
            let registers = registers(pid);
            let is_given = (0..GIVEN).all(|i| registers[FIRST + i] == own + i as u64);
            let is_call = (registers[8], registers[0]) == (PREAD, r);
            expect(is_given && is_call, "a child has other registers");
            let segments = segments(pid);
            let is_right = is_in(&segments, "Text", registers[PC])
                && is_in(&segments, "Stack", registers[SP])
                && registers[STATE] & 0xf == 0;
            expect(is_right, "a child is somewhere else");
            let mut code = [0; 4];
            let is_read = read_whole(&mem, &mut code, registers[PC] as usize - 4);
            expect(is_read && u32::from_le_bytes(code) == SVC, "it made no call there");
            expect(read_whole(&mem, bytes_of(&mut found), at), "its memory can't be read");
            expect(found.0.iter().all(|&found| found == word), "it has other memory");
            expect(libr9::write_all(w, b"x"), "a pipe was not written");
        }
        collect("");
        expect(libr9::close(r) && libr9::close(w), "a pipe was not closed");
    }
    expect(page.0.iter().all(|&word| word == 1), "a child changed its parent");
}

/// The bytes of `page`.
fn bytes_of(page: &mut Page) -> &mut [u8] {
    // SAFETY: the words are bytes too, any of which is one, and the slice borrows the page.
    unsafe { core::slice::from_raw_parts_mut(page.0.as_mut_ptr().cast(), PAGE) }
}

/// Two `cat`s that sleep at the end of a pipe: the first call of a program that was
/// executed, where its text is from, that both share it, and the pipe among the descriptors.
fn check_a_program() {
    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    let pids = [(); 2].map(|_| {
        child(libr9::RFFDG, || {
            let is_ready = libr9::dup(r, 0).is_some() && libr9::close(r) && libr9::close(w);
            expect(is_ready, "a cat has no pipe");
            libr9::exec("/boot/bin/cat", &[]);
            libr9::exits("no exec")
        })
    });
    for pid in pids {
        while !matches!(libr9::process(pid), Ok(Some(found)) if found.name == "cat") {
            libr9::sleep(1);
        }
        wait_asleep(pid);
    }
    let program = read_file("/boot/bin/cat");
    for pid in pids {
        let (registers, segments) = (registers(pid), segments(pid));
        let is_call = (registers[8], registers[0]) == (PREAD, 0);
        expect(is_call && is_in(&segments, "Text", registers[PC]), "a cat is somewhere else");
        let holders = segments.iter().find(|(kind, ..)| kind == "Text").map(|found| found.3);
        expect(holders == Some(2), "two cats don't share their text");
        expect(
            read_file(&alloc::format!("/proc/{pid}/text")) == program,
            "a cat runs another file",
        );
        let files = String::from_utf8(read_file(&alloc::format!("/proc/{pid}/fd")));
        let files = files.unwrap_or_else(|_| libr9::exits("selftest: the descriptors are no text"));
        let mut lines = files.lines();
        let is_dir = lines.next().is_some_and(|dir| dir.starts_with('/') || dir.starts_with('#'));
        let is_pipe = lines.next().is_some_and(|line| line.starts_with("  0 rw | "));
        expect(is_dir && is_pipe, "a cat has other descriptors");
    }
    expect(libr9::close(r) && libr9::close(w), "a pipe was not closed");
    pids.iter().for_each(|_| collect(""));
}

/// A process that runs, as the one that asks does, shows neither registers nor memory.
fn check_the_running() {
    let own = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    let at = &raw const own as i64;
    for (name, offset) in [("regs", 0), ("mem", at)] {
        let is_read = libr9::pread(open(own, name).fd(), &mut [0; 8], offset).is_some();
        expect(!is_read && last_error_is("process is running"), "a running process was read");
    }
}

/// The file of a program is there for as long as it runs, whatever became of its name.
fn check_a_removed_program() {
    let (path, other) = ("/tmp/gone", "/boot/bin/echo");
    let program = read_file("/boot/bin/cat");
    write_program(path, &program);
    let Some((r, w)) = libr9::pipe() else { libr9::exits("selftest: a pipe was not made") };
    let pid = child(libr9::RFFDG, || {
        let is_ready = libr9::dup(r, 0).is_some() && libr9::close(r) && libr9::close(w);
        expect(is_ready, "a cat has no pipe");
        libr9::exec(path, &[]);
        libr9::exits("no exec")
    });
    while !matches!(libr9::process(pid), Ok(Some(found)) if found.name == "gone") {
        libr9::sleep(1);
    }
    remove_all(&[path]);
    write_program(path, &read_file(other));
    let text = read_file(&alloc::format!("/proc/{pid}/text"));
    expect(text == program, "a program has another file");
    remove_all(&[path]);
    expect(libr9::close(r) && libr9::close(w), "a pipe was not closed");
    collect("");
}

/// Processes that read all that `/proc` has of all others, again and again, while those they read
/// fork, exec and end.  What is read of a page while its process is asleep is what one process
/// wrote, all of it, and a read fails only for a reason there is.  The targets start only once
/// every reader has found them asleep.
pub fn stress() {
    let mut page = Box::new(Page([0; WORDS]));
    let at = &raw const *page as usize;
    let (Some((ready, readies)), Some((looked, looks))) = (libr9::pipe(), libr9::pipe()) else {
        libr9::exits("selftest: a pipe was not made")
    };
    let targets: [u64; TARGETS] = core::array::from_fn(|target| {
        child(0, || {
            page.0.fill(target as u64 + 1);
            expect(libr9::read(ready, &mut [0; 1]) == Some(1), "a target was not started");
            (0..ROUNDS).for_each(|round| live(&mut page, (target as u64 + 1) * 1000 + round));
            libr9::exits("")
        })
    });
    for _ in 0..READERS {
        child(0, || {
            read_until_gone(&targets, at, || {
                expect(libr9::write_all(looks, b"x"), "a reader did not tell that it has looked");
            });
            libr9::exits("")
        });
    }
    for _ in 0..READERS {
        expect(libr9::read(looked, &mut [0; 1]) == Some(1), "a reader has not looked");
    }
    expect(libr9::write_all(readies, &[0; TARGETS]), "the targets were not told");
    (0..READERS + TARGETS).for_each(|_| collect(""));
    let is_closed = [ready, readies, looked, looks].map(libr9::close);
    expect(is_closed == [true; 4], "a pipe was not closed");
}

/// Have a child that writes the page, sleeps, and goes on as another program.
fn live(page: &mut Page, own: u64) {
    child(libr9::RFFDG, || {
        page.0.fill(own);
        libr9::sleep(own % 3);
        libr9::exec("/boot/bin/test", &["a", "=", "a"]);
        libr9::exits("no exec")
    });
    libr9::sleep(own % 2);
    collect("");
}

/// Read every process until `targets` have ended, and call `when_read` once the page at `at` of
/// each of them has been read.
fn read_until_gone(targets: &[u64], at: usize, when_read: impl FnOnce()) {
    for &pid in targets {
        wait_asleep(pid);
        let mut page = Page([0; WORDS]);
        let is_read = read_whole(&open(pid, "mem"), bytes_of(&mut page), at);
        expect(is_read && page.0[0] != 0 && is_uniform(&page), "a target can't be read");
    }
    when_read();
    let mut is_live = true;
    while is_live {
        let processes = libr9::processes().unwrap_or_else(|err| libr9::fail("/proc", err));
        is_live = processes.iter().any(|process| targets.contains(&process.pid));
        for process in processes {
            read_all(process.pid, process.parent, targets, at);
        }
    }
}

fn is_uniform(page: &Page) -> bool {
    page.0.iter().all(|&word| word == page.0[0])
}

/// Read a part of each file of the process `pid`.
fn read_all(pid: u64, parent: u64, targets: &[u64], at: usize) {
    for name in ["regs", "segment", "fd", "text", "mem"] {
        let Some(fd) = libr9::open(&alloc::format!("/proc/{pid}/{name}"), libr9::OREAD) else {
            expect_refused();
            continue;
        };
        let mut page = Page([0; WORDS]);
        let offset = if name == "mem" { at as i64 } else { 0 };
        match libr9::pread(fd, bytes_of(&mut page), offset) {
            Some(PAGE)
                if name == "mem" && (targets.contains(&pid) || targets.contains(&parent)) =>
            {
                expect(is_uniform(&page), "a page is of two processes");
            }
            Some(_) => {}
            None => expect_refused(),
        }
        expect(libr9::close(fd), "a file of a process was not closed");
    }
}

/// Expect that the last call failed as it may when a process goes on.
#[track_caller]
fn expect_refused() {
    let mut err = [0; ERR_BUF_LEN];
    let err = libr9::errstr(&mut err).unwrap_or("");
    if !REFUSED.contains(&err) {
        libr9::eprintln!("selftest: inspect: {err}");
        expect(false, "a read failed");
    }
}
