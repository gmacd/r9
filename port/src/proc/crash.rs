//! The records of the last programs that a fault ended, which `/proc/crash` shows.
//!
//! The process that dies makes its record itself, before it gives anything up: it runs with
//! its own address space loaded, holds no lock, and reads its stack by the checked copies of
//! [`crate::umem`].  The table and the record it makes have fixed sizes, so nothing is
//! allocated.
//!
//! A stack is a chain of frame records, each the address of the one before it and a return
//! address.  The program can have put anything there, so each step is checked: a record is
//! wholly in the stack segment, at a multiple of 8, and above the last one.  The walk ends
//! at the first that is not, at a zero, and after [`NFRAME`] records.
//!
//! The lock of the table is a leaf, held for a copy.

use alloc::vec::Vec;
use core::fmt;

use super::*;
use crate::arch::Links;
use crate::dev::ERR_NOMEM;
use crate::lock::IrqLock;
use crate::segment::Segment;

/// The number of crashes that are kept.
pub const NCRASH: usize = 8;

/// The most return addresses in a record.
pub const NFRAME: usize = 32;

/// The bytes of a frame record.
const RECORD_LEN: usize = 2 * size_of::<usize>();

/// What a frame record is at a multiple of.
const RECORD_ALIGN: usize = align_of::<usize>();

/// A program that a fault ended.
///
/// It is written as lines: `crash`, the pid and the name; `why` and the status; `text` and the
/// path of the program, unless no exec started it; `file` and the [`Edition`](super::text::Edition)
/// that the exec read there, unless the device can't tell that; `pc`; `lr`, the link register; and `at` for
/// each return address, the newest first.  If it was in a note handler, `in note` follows, and
/// then `pc`, `lr` and `at` of what the note interrupted.  An empty line ends it.  A control
/// character in the name or the path is written as `?`.
#[derive(Clone, Copy)]
pub struct Crash {
    pid: Pid,
    /// Whom it is for besides the host's owner.
    owner: Option<Maker>,
    name: [u8; NAME_LEN],
    reason: DeathReason,
    program: ProgramFile,
    pc: usize,
    lr: usize,
    /// The program counter and the link register of what a note interrupted.
    interrupted: Option<(usize, usize)>,
    /// The return addresses, those of what a note interrupted after the others.
    frames: [usize; NFRAME],
    /// How many there are, and how many of them come first.
    count: usize,
    own_count: usize,
}

impl Crash {
    const fn new() -> Crash {
        Crash {
            pid: 0,
            owner: None,
            name: [0; NAME_LEN],
            reason: DeathReason::new(),
            program: ProgramFile::new(),
            pc: 0,
            lr: 0,
            interrupted: None,
            frames: [0; NFRAME],
            count: 0,
            own_count: 0,
        }
    }

    /// Add the return addresses on `stack` from the record at `fp` on.
    fn walk(&mut self, stack: &Segment, mut fp: usize) {
        let mut above = stack.base;
        while self.count < NFRAME
            && fp.is_multiple_of(RECORD_ALIGN)
            && fp >= above
            && fp <= stack.top - RECORD_LEN
        {
            let mut record = [0; RECORD_LEN];
            if crate::umem::copy_in(fp, &mut record).is_err() {
                break;
            }
            let (next, at) = record.split_at(RECORD_LEN / 2);
            let [next, at] = [next, at]
                .map(|word| usize::from_ne_bytes(word.try_into().expect("half of a record")));
            if at == 0 {
                break;
            }
            self.frames[self.count] = at;
            self.count += 1;
            above = fp + 1;
            fp = next;
        }
    }
}

/// Bytes that a program chose, as text on one line.
struct Line<'a>(&'a [u8]);

impl fmt::Display for Line<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        use fmt::Write as _;
        for chunk in self.0.utf8_chunks() {
            for c in chunk.valid().chars() {
                f.write_char(if c.is_control() { '?' } else { c })?;
            }
            if !chunk.invalid().is_empty() {
                f.write_char(char::REPLACEMENT_CHARACTER)?;
            }
        }
        Ok(())
    }
}

/// Write the lines of one chain.
fn write_chain(f: &mut fmt::Formatter<'_>, pc: usize, lr: usize, frames: &[usize]) -> fmt::Result {
    write!(f, "pc {pc:#x}\nlr {lr:#x}\n")?;
    frames.iter().try_for_each(|at| writeln!(f, "at {at:#x}"))
}

impl fmt::Display for Crash {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        let name = self.name.split(|&byte| byte == 0).next().unwrap_or_default();
        writeln!(f, "crash {} {}", self.pid, Line(name))?;
        writeln!(f, "why {}", self.reason)?;
        if !self.program.path().is_empty() {
            writeln!(f, "text {}", Line(self.program.path()))?;
        }
        if let Some(edition) = self.program.edition() {
            writeln!(f, "file {edition}")?;
        }
        let (own, others) = self.frames[..self.count].split_at(self.own_count);
        write_chain(f, self.pc, self.lr, own)?;
        if let Some((pc, lr)) = self.interrupted {
            writeln!(f, "in note")?;
            write_chain(f, pc, lr, others)?;
        }
        writeln!(f)
    }
}

/// The last crashes, the newest at the place before `next`.
struct Crashes {
    slots: [Crash; NCRASH],
    next: usize,
    len: usize,
}

static CRASHES: IrqLock<Crashes> =
    IrqLock::new("crashes", Crashes { slots: [const { Crash::new() }; NCRASH], next: 0, len: 0 });

/// Record that the running process, which is at `links`, ends with `reason`.
#[inline(never)]
pub(super) fn record(reason: DeathReason, links: Links) {
    let me = up().expect("crash: no process runs");
    let mut crash = Crash::new();
    (crash.pid, crash.reason, crash.pc, crash.lr) = (me, reason, links.pc, links.lr);
    let (own, interrupted, others) = with_table(|table| {
        let idx = table.slot_of(me).expect("crash: process has no slot");
        crash.owner = Maker::who_controls(table, idx);
        let proc = &table.procs[idx];
        crash.name = proc.name;
        crash.program = proc.program;
        let interrupted = proc.notes.as_ref().and_then(|notes| notes.interrupted());
        let stack_at = |fp| proc.with_layout(|layout| layout.stack_at(fp).copied());
        let others = interrupted.as_ref().and_then(|links| stack_at(links.fp));
        (stack_at(links.fp), interrupted, others)
    });
    if let Some(stack) = &own {
        crash.walk(stack, links.fp);
    }
    crash.own_count = crash.count;
    if let Some(links) = interrupted {
        crash.interrupted = Some((links.pc, links.lr));
        if let Some(stack) = &others {
            crash.walk(stack, links.fp);
        }
    }
    CRASHES.with_leaf(|crashes| {
        crashes.slots[crashes.next] = crash;
        crashes.next = (crashes.next + 1) % NCRASH;
        crashes.len = (crashes.len + 1).min(NCRASH);
    });
}

/// The crashes that are kept, the oldest first, and but for the host's owner only those of one's own
/// processes.
pub fn all() -> crate::Result<Vec<Crash>> {
    let mut all = Vec::new();
    all.try_reserve_exact(NCRASH).map_err(|_| ERR_NOMEM)?;
    CRASHES.with_leaf(|crashes| {
        let first = crashes.next + NCRASH - crashes.len;
        all.extend((first..first + crashes.len).map(|at| &crashes.slots[at % NCRASH]));
    });
    if !is_host_owner() {
        all.retain(|crash: &Crash| crash.owner.is_some_and(|owner| owner.is_caller()));
    }
    Ok(all)
}

/// Forget all crashes.
pub fn clear() {
    CRASHES.with_leaf(|crashes| crashes.len = 0);
}

/// Do what a fault in the machine's `frame` does before the process ends.
#[cfg(test)]
pub(crate) fn record_for_test(reason: DeathReason, frame: usize) {
    record(reason, crate::arch::user_links(frame));
}
