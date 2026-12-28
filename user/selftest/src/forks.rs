//! The checks of memory after a fork: a process, its children and theirs have the same
//! pages until one of them writes, and none sees what another wrote.

use core::arch::asm;

use super::harness::expect;
use super::interrupt::{child, wait_asleep};
use super::notes::collect;
use super::*;

/// The system call number of `pwrite`, for code that moves its stack.
const PWRITE: u64 = 9;

/// What the memory of a check holds before a fork.
const OLD: u8 = 0x5a;

/// The pages below the stack pointer where a note finds the stack that a child has not
/// touched since the fork.
const UNTOUCHED: usize = 16;

/// Where the stack of the note handler was, and 0 until it has run.
static HANDLER_STACK: AtomicU64 = AtomicU64::new(0);

/// Run every check.
pub fn check() {
    check_apart();
    check_grandchild();
    check_read();
    check_killed();
    check_note();
    check_text();
    libr9::println!("forks: ok");
}

/// Four pages of [`OLD`], from the start of the first.
struct Memory(Vec<u8>, usize);

impl Memory {
    fn new() -> Memory {
        let bytes = alloc::vec![OLD; 5 * PAGE];
        let start = bytes.as_ptr().align_offset(PAGE);
        Memory(bytes, start)
    }

    fn bytes(&mut self) -> &mut [u8] {
        black_box(&mut self.0[self.1..][..4 * PAGE])
    }

    /// Whether every byte is [`OLD`] but those from `at` up, which are `new`.
    fn is(&mut self, at: usize, new: &[u8]) -> bool {
        let end = at + new.len();
        let bytes = self.bytes();
        bytes[at..end] == *new && bytes[..at].iter().chain(&bytes[end..]).all(|&byte| byte == OLD)
    }
}

/// Two pipes, each the way that one of two processes tells the other to go on.
struct Turns([(u64, u64); 2]);

impl Turns {
    fn new() -> Turns {
        let pipe = || libr9::pipe().unwrap_or_else(|| libr9::exits("selftest: no pipe"));
        Turns([pipe(), pipe()])
    }

    fn tell(&self, which: usize) {
        expect(libr9::write_all(self.0[which].1, b"t"), "a process was not told");
    }

    fn wait(&self, which: usize) {
        expect(libr9::read(self.0[which].0, &mut [0]) == Some(1), "a process did not tell");
    }

    fn close(self) {
        for (r, w) in self.0 {
            expect(libr9::close(r) && libr9::close(w), "a close failed");
        }
    }
}

/// A parent and its child write the same page, the child first, and each has its own.
fn check_apart() {
    let mut memory = Memory::new();
    let turns = Turns::new();
    child(0, || {
        memory.bytes()[PAGE] = 2;
        turns.tell(0);
        turns.wait(1);
        libr9::exits(if memory.is(PAGE, &[2]) { "apart" } else { "the child sees a write" })
    });
    turns.wait(0);
    expect(memory.is(PAGE, &[]), "a parent sees what its child wrote");
    memory.bytes()[PAGE..PAGE + 2].fill(3);
    turns.tell(1);
    collect("apart");
    expect(memory.is(PAGE, &[3, 3]), "a parent lost what it wrote");
    turns.close();
}

/// Three processes have a page, and the youngest writes it first.
fn check_grandchild() {
    let mut memory = Memory::new();
    child(0, || {
        child(0, || {
            memory.bytes()[0] = 3;
            libr9::exits(if memory.is(0, &[3]) { "third" } else { "a third write went wrong" })
        });
        collect("third");
        expect(memory.is(0, &[]), "a child sees what its own child wrote");
        memory.bytes()[0] = 2;
        libr9::exits(if memory.is(0, &[2]) { "second" } else { "a second write went wrong" })
    });
    collect("second");
    expect(memory.is(0, &[]), "a process sees what its child wrote");
    memory.bytes()[0] = 1;
    expect(memory.is(0, &[1]), "a first write went wrong");
}

/// The kernel writes across the edge of two pages that a parent and its child share, for
/// the child and then for the parent.
fn check_read() {
    const AT: usize = 2 * PAGE - 4;
    let mut memory = Memory::new();
    let (data, turns) = (Turns::new(), Turns::new());
    let fill = |memory: &mut Memory, bytes: &[u8; 8]| {
        let to = &mut memory.bytes()[AT..AT + 8];
        libr9::write_all(data.0[0].1, bytes) && libr9::read(data.0[0].0, to) == Some(8)
    };
    child(0, || {
        turns.wait(0);
        expect(memory.is(AT, &[]), "a child sees what the kernel wrote for its parent");
        expect(fill(&mut memory, b"for them"), "a child did not read");
        libr9::exits(if memory.is(AT, b"for them") { "filled" } else { "a read went wrong" })
    });
    expect(fill(&mut memory, b"for this"), "a parent did not read");
    turns.tell(0);
    collect("filled");
    expect(memory.is(AT, b"for this"), "a parent sees what the kernel wrote for its child");

    child(0, || {
        expect(fill(&mut memory, b"for them"), "a child did not read");
        libr9::exits(if memory.is(AT, b"for them") { "filled" } else { "a read went wrong" })
    });
    collect("filled");
    expect(memory.is(AT, b"for this"), "a parent sees what the kernel wrote for its child");
    data.close();
    turns.close();
}

/// A child is killed while it shares pages.  Those it shared are the parent's to write, before
/// and after.
fn check_killed() {
    let mut memory = Memory::new();
    let pid = child(0, || {
        memory.bytes()[3 * PAGE] = 9;
        libr9::sleep(60 * 60 * 1000);
    });
    wait_asleep(pid);
    memory.bytes()[0] = 1;
    expect(write_ctl(pid, b"kill"), "a kill failed");
    collect("killed");
    expect(memory.is(0, &[1]), "a killed child took a page");
    memory.bytes().fill(OLD);
    expect(memory.is(0, &[]), "a page of a killed child is not written");
}

/// Handle the note `forks` by noting where the stack is.
fn note_stack(note: &str) -> bool {
    let here = 0u8;
    if note == "forks" {
        HANDLER_STACK.store(black_box(&raw const here) as u64, Ordering::Relaxed);
    }
    note == "forks"
}

/// A note comes to a child whose stack pointer is at a page that it still shares.  The
/// kernel puts the note there, and the handler runs there.
fn check_note() {
    let turns = Turns::new();
    let pid = child(libr9::RFFDG, || {
        expect(libr9::on_note(note_stack), "a child did not start");
        let stack: u64;
        // SAFETY: the stack is far larger than what is left out below its pointer, and
        // the pointer is as it was when the code ends.  The call writes one byte from memory
        // that lives, and changes no register but its result.
        unsafe {
            asm!(
                "mov {old}, sp",
                "sub {stack}, {old}, {below}",
                "and {stack}, {stack}, #-4096",
                "mov sp, {stack}",
                "svc #0",
                "2: ldr {seen}, [{flag}]",
                "cbz {seen}, 2b",
                "mov sp, {old}",
                old = out(reg) _,
                stack = out(reg) stack,
                below = in(reg) UNTOUCHED * PAGE,
                seen = out(reg) _,
                flag = in(reg) HANDLER_STACK.as_ptr(),
                in("x8") PWRITE,
                inlateout("x0") turns.0[0].1 => _,
                in("x1") b"t".as_ptr(),
                in("x2") 1,
                in("x3") u64::MAX,
            );
        }
        let is_there = HANDLER_STACK.load(Ordering::Relaxed) < stack;
        libr9::exits(if is_there { "noted" } else { "the handler ran elsewhere" })
    });
    turns.wait(0);
    let note = libr9::File::open(&alloc::format!("/proc/{pid}/note"), libr9::OWRITE);
    expect(note.and_then(|note| note.write(b"forks")).is_ok(), "a note was not sent");
    collect("noted");
    turns.close();
}

/// Text that a parent and its child share can be written by neither.
fn check_text() {
    child(0, || {
        let text = check_text as fn() as *mut u8;
        // SAFETY: the kernel ends the program here, so nothing is written.
        unsafe { text.write_volatile(0) };
    });
    let ended = libr9::wait();
    let is_fault = ended.is_ok_and(|ended| ended.status.starts_with("fault: data abort"));
    expect(is_fault, "a child wrote its text");
}
