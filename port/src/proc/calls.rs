//! The system calls of a process that is traced.
//!
//! [`trace`] has a stopped process go on to the entry of its next call, before anything of that is
//! done, and from there to the end of the call.  Each time the process stops, and what is known of
//! the call can be [read](traced).  A process that forks while it is traced has a child that stops
//! at the entry of its own first call.  As the mark is used up by each stop, a process that is
//! started in another way is not traced any more.
//!
//! At the entry the process stops inside of the kernel, but it holds nothing yet, and the registers
//! of its program are where they are at any stop.  The call goes on with the arguments that it came
//! with, whatever a debugger writes to them.  A process that is killed there does not do it.
//!
//! Each way to user mode leaves in the [`Mach`](crate::mach::Mach) whether the program that runs
//! next is to stop at a call.  So a call that is not traced takes no lock for it.

use super::note::with_me;
use super::stop::{Trace, Why, go_on, wait_after};
use super::*;
use crate::arch::monotonic_ns;

/// A call of a traced process.  Its times are those of the machine's monotonic clock.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Call {
    pub number: u64,
    pub args: [u64; 6],
    /// Where the program goes on after it.
    pub pc: u64,
    /// When it began, or 0 before that.
    pub started: u64,
    /// What it returned, and when, once it has.
    pub ended: Option<(u64, u64)>,
}

impl Call {
    pub fn new(number: u64, args: [u64; 6], pc: u64) -> Call {
        Call { number, args, pc, started: 0, ended: None }
    }
}

/// The call that a process is in or has just done, with whose it is and its last error.
pub struct Traced {
    pub call: Call,
    pub error: ErrStr,
    pub info: Info,
}

/// Do a system call of the running process, which `run` does and gives the result of.  One that is
/// traced stops first, and only for that `call` tells which it is.  The machine calls this with
/// interrupts masked, and they are so when `run` begins and is to have them so when it returns.  The caller goes to user mode by
/// [`before_user`](note::before_user), which does the stop at the end.
#[inline]
pub fn call(call: impl FnOnce() -> Call, run: impl FnOnce() -> u64) -> u64 {
    if mach().traces.load(Ordering::Relaxed) { call_traced(call(), run) } else { run() }
}

/// Do what [`call`] says for a process that is traced.
#[cold]
fn call_traced(call: Call, run: impl FnOnce() -> u64) -> u64 {
    if with_me(|proc| stop::is_to_stop_at(proc, call)) {
        sched();
    }
    let is_done = with_me(|proc| {
        if let Some(call) = &mut proc.stops.call {
            call.started = monotonic_ns();
        }
        !proc.is_dying()
    });
    if !is_done {
        return u64::MAX;
    }
    let result = run();
    with_me(|proc| {
        if let Some(call) = &mut proc.stops.call {
            call.ended = Some((result, monotonic_ns()));
        }
    });
    result
}

/// Have the process `pid`, which must be stopped, go on to the entry of its next system call, or,
/// when that is where it is, to the end of the call, and wait until it is still again.  A note does
/// not stop it on the way, unless it is held with all others that share its memory.  When the wait
/// is interrupted the process is asked to stop.
pub fn trace(pid: Pid) -> crate::Result<()> {
    wait_after(pid, true, |table, idx| {
        go_on(table, idx)?;
        let stops = &mut table.procs[idx].stops;
        stops.trace = if stops.why == Why::Entry { Trace::ToEnd } else { Trace::ToEntry };
        Ok(())
    })
}

/// The call that the live process `pid` is in or was stopped after, if it was traced.
pub fn traced(pid: Pid) -> crate::Result<Option<Traced>> {
    let info = info(pid)?;
    info::with_live(pid, |proc| {
        Ok(proc.stops.call.map(|call| Traced { call, error: proc.errstr, info }))
    })
}
