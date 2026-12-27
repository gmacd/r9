//! Kernel processes and the scheduler: the process table, the run queue,
//! and the loop that runs ready processes on each CPU.
//!
//! A fixed table of [`NPROC`] [`Proc`]s and one FIFO run queue sit behind a
//! single interrupt-masking [`IrqLock`], so finding a free slot, queueing a
//! process and picking the next one are atomic against interrupts.
//!
//! Lock rule: the table lock is never held across a context switch, and
//! interrupts are masked across one.  [`kproc`] and [`yield_now`] arrange
//! the process under the lock, drop it, and only then switch; [`sched`]
//! masks interrupts for the whole switch and restores the state it found on
//! whichever side the switch lands.  A context pointer taken from a slot
//! under the lock may still be switched to after the lock is dropped: the
//! table is static memory whose slot states change only under the lock, a
//! slot is freed only after the process that last ran on it has switched
//! away from it, and interrupts are masked across the switch, so no other
//! CPU or interrupt handler can free or reuse the slot while a switch to it
//! is in flight.
//!
//! A process runs with interrupts enabled: the scheduler switches to it
//! with them masked, and [`proc_start`] unmasks them on the process's first
//! run, while [`sched`] restores the enabled state on each switch back.
//! The scheduler idles with interrupts masked: the wait ends when an
//! interrupt becomes pending, and the scheduler unmasks after it returns so
//! the pending handler runs before the next pick.
//!
//! Preemption: the machine's timer tick marks a reschedule due in the
//! CPU's [`Mach`](crate::mach::Mach), and the machine's IRQ return path
//! calls [`preempt_check`] once the interrupt handlers have run and the
//! interrupt is ended at the controller.  Preemption happens only when
//! the interrupt arrived with a process running, from a context with
//! interrupts enabled, and outside any [`IrqLock`], and each of those
//! holds on the IRQ return path: [`up`] says whether a process runs, and
//! with none the check does nothing; an interrupt is taken only with
//! interrupts enabled, since exception entry masks them and the state it
//! masks from is what the exception return restores; and an [`IrqLock`]
//! masks interrupts for as long as it is held, so no interrupt can arrive
//! inside one.  A hold count is not needed: the masking makes the third
//! condition follow from the first two.
//!
//! A user process differs from a kernel process in two ways: it owns an
//! address space, and the segments that are its fixed view of the user
//! memory, and its first run enters the machine's user mode: at the entry
//! address and stack pointer its maker gave, with interrupts enabled there
//! and every general register cleared, or — for a child of [`rfork`] —
//! from the parent's saved register state with the call's return value
//! zeroed.  An exception from user mode that is not an interrupt ends the
//! process with a short [`DeathReason`] the machine formats from the trap
//! frame.
//!
//! Every process records the pid of its maker, its parent, and a process
//! that dies leaves its slot in the table as a zombie holding its reason
//! until its parent collects it with [`wait`], as in Plan 9: a process with
//! no parent is freed at once, a process that dies frees its zombie
//! children and gives its live children to the table to free when they
//! die, and the parent sleeps on a rendez in its own slot until a child
//! dies.  [`kill`] marks a process to die at its next return to user mode:
//! the machine's trap path checks the mark on the way back from an
//! interrupt taken from user mode, and the scheduler checks it when it
//! picks the process, so a marked process never runs user code again.
//!
//! The saved-context type, context creation and switching, kernel stacks
//! and idle come from [`crate::arch`]; that module's comment says why the
//! machine interface is `extern "Rust"` functions rather than a trait.

use alloc::sync::Arc;

use core::fmt;
use core::sync::atomic::Ordering;

use crate::arch::{
    AddrSpace, ArchContext, IntrStatus, KStackHandle, aspace_copy, aspace_copy_in,
    aspace_fill_text, aspace_free, aspace_kernel, aspace_make, aspace_map, aspace_switch,
    fork_state, fork_state_free, kstack_alloc, kstack_release, splhi, splx,
};
use crate::chan::Chan;
use crate::dev;
use crate::devroot;
use crate::elf::{self, Executable, MACHINE, PF_X};
use crate::fd::FdGroup;
use crate::mach::{NO_PROCESS, mach};
use crate::mcslock::IrqLock;
use crate::mem::PAGE_SIZE_4K;
use crate::segment::{Kind, Perms, Segment, Segments, USTACK_SIZE, USTKTOP};

include!("../../lib/syscalls.rs");

/// The number of process table slots.
pub const NPROC: usize = 64;

/// The time slice in ticks: the machine's timer tick counts the ticks the
/// process then running has used in the CPU's
/// [`Mach`](crate::mach::Mach) and marks a reschedule due once the count
/// reaches this many, and the IRQ return path then preempts the process
/// then running.  One tick for now, so every tick marks.
pub const SLICE_TICKS: u64 = 1;

/// The process name, in bytes, held in a fixed array.
const NAME_LEN: usize = 28;

/// A process identifier: never reused while the kernel runs.
pub type Pid = usize;

/// The length of a [`DeathReason`]'s buffer.
pub const DEATH_REASON_LEN: usize = 96;

/// The reason a process died: a short string in a fixed buffer, formatted
/// by the machine from the trap frame when an exception from user mode
/// that is not an interrupt ends the process.  A process with a parent
/// keeps its reason in its slot as a zombie until its parent collects it
/// with [`wait`], and the reason is a `Copy` value, so the parent reads
/// it out of the slot before freeing it.
#[derive(Clone, Copy, PartialEq, Eq)]
pub struct DeathReason {
    bytes: [u8; DEATH_REASON_LEN],
    len: usize,
}

impl DeathReason {
    /// An empty reason.
    const fn new() -> DeathReason {
        DeathReason { bytes: [0; DEATH_REASON_LEN], len: 0 }
    }

    /// A reason from `bytes`, truncated to [`DEATH_REASON_LEN`].
    pub fn from_bytes(bytes: &[u8]) -> DeathReason {
        let mut reason = DeathReason::new();
        let len = bytes.len().min(DEATH_REASON_LEN);
        reason.bytes[..len].copy_from_slice(&bytes[..len]);
        reason.len = len;
        reason
    }

    /// The reason's bytes, truncated to [`DEATH_REASON_LEN`].
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// The reason as a string, when its bytes are valid UTF-8.
    pub fn as_str(&self) -> &str {
        core::str::from_utf8(self.as_bytes()).unwrap_or("<invalid utf-8>")
    }
}

impl Default for DeathReason {
    fn default() -> Self {
        Self::new()
    }
}

impl fmt::Debug for DeathReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_tuple("DeathReason").field(&self.as_str()).finish()
    }
}

impl fmt::Display for DeathReason {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.as_str())
    }
}

/// The length of a process's error string buffer.
pub const ERRSTR_LEN: usize = 64;

/// The last error a call set for a process: a short string in a fixed
/// buffer, set by every failing call and copied out by the `errstr` call.
#[derive(Clone, Copy)]
pub struct ErrStr {
    bytes: [u8; ERRSTR_LEN],
    len: usize,
}

impl ErrStr {
    /// An empty error string.
    const fn new() -> ErrStr {
        ErrStr { bytes: [0; ERRSTR_LEN], len: 0 }
    }

    /// Set the error string to `msg`, truncated to [`ERRSTR_LEN`].
    pub fn set(&mut self, msg: &str) {
        let len = msg.len().min(ERRSTR_LEN);
        self.bytes[..len].copy_from_slice(&msg.as_bytes()[..len]);
        self.len = len;
    }

    /// The error string's bytes.
    pub fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }
}

impl Default for ErrStr {
    fn default() -> Self {
        Self::new()
    }
}

/// What a process is doing.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum State {
    /// The slot is free for [`kproc`].
    Free,
    /// Queued on the run queue, waiting to run.
    Ready,
    /// Running on its CPU.
    Running,
    /// Asleep on a [`Rendez`](crate::sleep::Rendez) or in a timed sleep,
    /// until a wakeup or a timeout makes it ready again.
    Sleeping,
    /// Returned from its function.  The scheduler frees its stack and slot
    /// after switching away from it, never while running on it.
    Dead,
    /// Ended with a reason, and its parent has not collected it yet: the
    /// slot holds the process's [`DeathReason`] until [`wait`] frees it.
    /// The scheduler frees the process's stack and address space after
    /// switching away from it, as it does for a [`Dead`](State::Dead)
    /// process, and keeps the slot.
    Zombie,
}

/// One process table slot: the process, its saved context, and its kernel
/// stack.
pub(crate) struct Proc {
    pub(crate) pid: Pid,
    name: [u8; NAME_LEN],
    pub(crate) state: State,
    /// The pid of the process that made this one, its parent, or 0 for a
    /// process made at boot or given to the table when its parent died.
    /// A process with a parent leaves its slot as a
    /// [`Zombie`](State::Zombie) when it dies, and the parent collects it
    /// with [`wait`]; a process with no parent is freed at once.
    pub(crate) parent: Pid,
    /// The function the process runs and its argument, kept until the
    /// process first runs.  A kernel process holds one; a user process
    /// holds none.
    entry: Option<(fn(usize), usize)>,
    /// The user address and stack pointer a user process enters user mode
    /// at, kept until the process first runs.  A kernel process holds none.
    user_entry: Option<(usize, usize)>,
    /// The argument count and the address of the argument array a user
    /// process's entry takes in x0 and x1, kept until the process first
    /// runs: the process the boot starts through [`load_image`] carries its
    /// one argument this way.  A process made otherwise holds none and
    /// enters with both registers zero, as [`crate::arch::enter_user`] does.
    user_args: Option<(usize, usize)>,
    /// The machine's saved user state a child of [`rfork`] enters user
    /// mode from: the parent's register state with the call's return
    /// value zeroed, kept until the process first runs, which frees it.
    /// A process made otherwise holds none.
    user_state: Option<usize>,
    /// Set by [`kill`] on a process marked to die at its next return to
    /// user mode: the machine's trap path checks the mark on the way back
    /// from an interrupt taken from user mode, and the scheduler checks it
    /// when it picks the process, so a marked process never runs user code
    /// again.
    dying: bool,
    /// The reason this process died, held in its slot while it is a
    /// [`Zombie`](State::Zombie) until its parent collects it with
    /// [`wait`].
    reason: DeathReason,
    /// The sleep point this process sleeps on in [`wait`] until a child of
    /// it dies: the scheduler's reap of the child wakes this rendez, in one
    /// hold of the table lock, once the child's slot is a zombie the wait
    /// can collect.
    wait_rendez: crate::sleep::Rendez,
    /// The process's pending timed sleep, set while it sleeps with a
    /// deadline and cleared when the sleep ends or the hook wakes it.
    pub(crate) timeout: Option<Timeout>,
    /// The next waiter behind this process in a
    /// [`QLock`](crate::qlock::QLock) queue, or 0 when this process is the
    /// last waiter or waits on no qlock.
    pub(crate) qnext: Pid,
    ctx: ArchContext,
    stack: Option<KStackHandle>,
    /// The process's user segments: the fixed view of its user memory.
    /// A kernel process holds none.
    segments: Segments,
    /// The process's user address space, or `None` for a kernel process:
    /// kernel addresses translate through the one shared kernel table on
    /// every machine, so only a process that runs a user program has one.
    aspace: Option<AddrSpace>,
    /// The group of open files the process's descriptors name, shared by
    /// reference count with the children a fork gives it to: a fork
    /// without `RFFDG` shares the group itself, and one with it copies
    /// the table.  A process that ends drops its group; a kernel process
    /// holds none.
    pub(crate) fdg: Option<Arc<FdGroup>>,
    /// The directory the process's relative paths walk from: the Chan of
    /// the directory, which `chdir` changes and a fork shares by
    /// reference, like Plan 9's dot.  A process [`uproc`] makes starts at
    /// `/`; a kernel process holds none.  The process that ends takes the
    /// Chan out of its slot and drops it with no lock held, as it does
    /// its [`fdg`](Proc::fdg).
    cwd: Option<Arc<Chan>>,
    /// The last error the process's calls set, copied out by `errstr`.
    errstr: ErrStr,
}

impl Proc {
    const fn new() -> Proc {
        Proc {
            pid: 0,
            name: [0; NAME_LEN],
            state: State::Free,
            parent: 0,
            entry: None,
            user_entry: None,
            user_args: None,
            user_state: None,
            dying: false,
            reason: DeathReason::new(),
            wait_rendez: crate::sleep::Rendez::new(),
            timeout: None,
            qnext: 0,
            ctx: ArchContext::empty(),
            stack: None,
            segments: Segments::new(),
            aspace: None,
            fdg: None,
            cwd: None,
            errstr: ErrStr::new(),
        }
    }
}

/// The FIFO run queue of ready processes: a ring of pids, the oldest at
/// `head`.  It never holds more than `NPROC` pids, since a process is on
/// the queue only while its slot exists.
pub(crate) struct RunQueue {
    procs: [Pid; NPROC],
    head: usize,
    len: usize,
}

impl RunQueue {
    const fn new() -> RunQueue {
        RunQueue { procs: [0; NPROC], head: 0, len: 0 }
    }

    pub(crate) fn push(&mut self, pid: Pid) {
        debug_assert!(self.len < NPROC);
        self.procs[(self.head + self.len) % NPROC] = pid;
        self.len += 1;
    }

    fn pop(&mut self) -> Option<Pid> {
        if self.len == 0 {
            return None;
        }
        let pid = self.procs[self.head];
        self.head = (self.head + 1) % NPROC;
        self.len -= 1;
        Some(pid)
    }
}

/// One pending timed sleep: the deadline on the machine's monotonic clock,
/// and the sleep point the process sleeps on when it sleeps on one.  A
/// process has at most one timed sleep, held in its slot under the table
/// lock, so the fields are plain.
#[derive(Clone, Copy)]
pub(crate) struct Timeout {
    pub(crate) deadline: u64,
    pub(crate) rendez: Option<SleepPoint>,
}

/// A sleep point a timed process sleeps on, held as a raw pointer for as
/// long as the process is blocked in the sleep.  The sleep point outlives
/// the sleep: a sleep point on the sleeper's own kernel stack is freed only
/// when the process exits and its slot is freed, and a static sleep point
/// lives as long as the kernel.  The pointer is dereferenced only under the
/// table lock, by [`crate::sleep::timer_tick`] as it wakes the sleeper.
#[derive(Clone, Copy)]
pub(crate) struct SleepPoint(*const crate::sleep::Rendez);

// SAFETY: the pointer names a sleep point that stays valid while a process
// sleeps on it, and the table is only ever touched under its lock, so the
// pointer crosses threads with the table and never races a sleep or a
// wakeup.
unsafe impl Send for SleepPoint {}

impl SleepPoint {
    pub(crate) fn new(rendez: &crate::sleep::Rendez) -> Self {
        SleepPoint(rendez as *const crate::sleep::Rendez)
    }

    /// The sleep point this stands for.
    pub(crate) const fn get(&self) -> *const crate::sleep::Rendez {
        self.0
    }
}

/// The process table and run queue, behind one interrupt-masking lock.
pub(crate) struct Table {
    next_pid: Pid,
    pub(crate) procs: [Proc; NPROC],
    pub(crate) runq: RunQueue,
}

impl Table {
    const fn new() -> Table {
        Table { next_pid: 1, procs: [const { Proc::new() }; NPROC], runq: RunQueue::new() }
    }

    /// The slot of the first free process, or `None` when the table is
    /// full.
    fn free_slot(&self) -> Option<usize> {
        self.procs.iter().position(|proc| proc.state == State::Free)
    }

    /// The slot holding `pid`, or `None` when no live process holds it.
    pub(crate) fn slot_of(&self, pid: Pid) -> Option<usize> {
        self.procs.iter().position(|proc| proc.pid == pid)
    }
}

static TABLE: IrqLock<Table> = IrqLock::new("procs", Table::new());

/// Run `f` with the process table, under its lock and with interrupts
/// masked.  The sleeping operations in [`crate::sleep`] arrange a process's
/// state and their own wait records in one hold of this lock, so a wakeup
/// cannot run between the condition test and the process going to sleep.
/// Callers must not switch context or block inside `f`.
pub(crate) fn with_table<R>(f: impl FnOnce(&mut Table) -> R) -> R {
    TABLE.with(f)
}

/// Make a kernel process running `entry(arg)`: a free slot, a kernel stack
/// and a context that starts [`proc_start`] on the stack.  The process is
/// ready to run as soon as this returns.  Panics when the table or the
/// kernel stacks are exhausted.
pub fn kproc(name: &str, entry: fn(usize), arg: usize) -> Pid {
    TABLE.with(|table| {
        let idx = table.free_slot().expect("kproc: out of processes");
        let stack = kstack_alloc().expect("kproc: out of kernel stacks");
        let pid = table.next_pid;
        table.next_pid += 1;

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        let bytes = name.as_bytes();
        let len = bytes.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&bytes[..len]);
        proc.state = State::Ready;
        proc.parent = up().unwrap_or(0);
        proc.entry = Some((entry, arg));
        proc.user_entry = None;
        proc.user_args = None;
        proc.user_state = None;
        proc.dying = false;
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.segments = Segments::new();
        proc.aspace = None;
        proc.fdg = None;
        proc.cwd = None;
        proc.errstr = ErrStr::new();
        crate::arch::context_new(&mut proc.ctx, stack, proc_start);

        table.runq.push(pid);
        pid
    })
}

/// Make a user process running at the user address `entry` with the user
/// stack pointer `sp`, in the address space `aspace` with the segments
/// `segments` and the file-descriptor group `fdg`, entering user mode with
/// no arguments: the entry takes a count of zero in x0 and a null
/// pointer in x1.  The group is set before the process is queued, so it
/// holds its descriptors when it first runs; a process made without one
/// holds none.  The process starts at `/` as its current directory.  The
/// process is ready to run as soon as this returns.
/// Panics when the table or the kernel stacks are exhausted.
pub fn uproc(
    name: &str,
    aspace: AddrSpace,
    segments: Segments,
    entry: usize,
    sp: usize,
    fdg: Option<Arc<FdGroup>>,
) -> Pid {
    uproc_args(name, aspace, segments, entry, sp, fdg, None)
}

/// Make a user process running at the user address `entry` with the user
/// stack pointer `sp`, in the address space `aspace` with the segments
/// `segments` and the file-descriptor group `fdg`, whose first run enters
/// the machine's user mode through [`crate::arch::enter_user_args`] with
/// `args`, the argument count and the address of the argument array the
/// entry takes in x0 and x1, or with no arguments when `args` is `None`.
/// The rest is as [`uproc`] says.
/// Panics when the table or the kernel stacks are exhausted.
pub fn uproc_args(
    name: &str,
    aspace: AddrSpace,
    segments: Segments,
    entry: usize,
    sp: usize,
    fdg: Option<Arc<FdGroup>>,
    args: Option<(usize, usize)>,
) -> Pid {
    TABLE.with(|table| {
        let idx = table.free_slot().expect("uproc: out of processes");
        let stack = kstack_alloc().expect("uproc: out of kernel stacks");
        let pid = table.next_pid;
        table.next_pid += 1;

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        let bytes = name.as_bytes();
        let len = bytes.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&bytes[..len]);
        proc.state = State::Ready;
        proc.parent = up().unwrap_or(0);
        proc.entry = None;
        proc.user_entry = Some((entry, sp));
        proc.user_args = args;
        proc.user_state = None;
        proc.dying = false;
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.segments = segments;
        proc.aspace = Some(aspace);
        proc.fdg = fdg;
        proc.cwd = Some(Chan::new(dev::ROOT, devroot::root_qid(), b"/", 0));
        proc.errstr = ErrStr::new();
        crate::arch::context_new(&mut proc.ctx, stack, proc_start);

        table.runq.push(pid);
        pid
    })
}

/// Make a child of the running process that is a copy of it: a copy of
/// its address space with every mapped page copied, the same segments,
/// and the caller's register state with the call's return value zeroed,
/// so the child returns from the call with 0 and the caller gets the
/// child's pid.  `frame` is the machine's opaque handle to the trap frame
/// of the call that made the fork, which the machine builds the child's
/// saved state from.  `flags` has passed the checks the system call
/// dispatch makes: [`RFPROC`] is set, [`RFNOWAIT`] makes the child
/// parentless so nobody collects it, [`RFFDG`] gives the child a copy of
/// the caller's file-descriptor table, and [`RFCFDG`] gives it none.
/// Without either flag the child shares the caller's table itself.  The
/// child shares the caller's current directory, like Plan 9's dot: a
/// `chdir` in either process changes only its own.  On failure everything
/// made so far is freed and the error returned.  Panics when called with
/// no process running.
pub fn rfork(flags: u64, frame: usize) -> crate::Result<Pid> {
    let me = up().expect("rfork: no process to fork from");
    let (parent_aspace, parent_segments, parent_fdg, parent_cwd) = with_table(|table| {
        let idx = table.slot_of(me).expect("rfork: process has no slot");
        (
            table.procs[idx].aspace,
            table.procs[idx].segments,
            table.procs[idx].fdg.clone(),
            table.procs[idx].cwd.clone(),
        )
    });
    let Some(parent_aspace) = parent_aspace else {
        return Err("rfork: the caller has no address space");
    };
    let child_aspace = aspace_copy(parent_aspace).ok_or("rfork: cannot copy the address space")?;
    let child_state = match fork_state(frame) {
        Some(state) => state,
        None => {
            aspace_free(child_aspace);
            return Err("rfork: cannot make the child's saved state");
        }
    };
    let child = TABLE.with(|table| {
        let Some(idx) = table.free_slot() else {
            return Err("rfork: out of processes");
        };
        let stack = match kstack_alloc() {
            Some(stack) => stack,
            None => return Err("rfork: out of kernel stacks"),
        };
        let pid = table.next_pid;
        table.next_pid += 1;

        let proc = &mut table.procs[idx];
        proc.pid = pid;
        proc.name = [0; NAME_LEN];
        proc.state = State::Ready;
        proc.parent = if flags & RFNOWAIT != 0 { 0 } else { me };
        proc.entry = None;
        proc.user_entry = None;
        proc.user_args = None;
        proc.user_state = Some(child_state);
        proc.dying = false;
        proc.reason = DeathReason::new();
        proc.wait_rendez = crate::sleep::Rendez::new();
        proc.timeout = None;
        proc.qnext = 0;
        proc.stack = Some(stack);
        proc.segments = parent_segments;
        proc.aspace = Some(child_aspace);
        proc.fdg = if flags & RFCFDG != 0 {
            Some(Arc::new(FdGroup::new()))
        } else if flags & RFFDG != 0 {
            Some(match parent_fdg {
                Some(group) => Arc::new(FdGroup::copy(&group)),
                None => Arc::new(FdGroup::new()),
            })
        } else {
            parent_fdg
        };
        proc.cwd = parent_cwd;
        proc.errstr = ErrStr::new();
        crate::arch::context_new(&mut proc.ctx, stack, proc_start);

        table.runq.push(pid);
        Ok(pid)
    });
    match child {
        Ok(pid) => Ok(pid),
        Err(err) => {
            fork_state_free(child_state);
            aspace_free(child_aspace);
            Err(err)
        }
    }
}

/// The most arguments a process's entry takes: the `exec` call's limit,
/// and the most the argument array placed at the top of a new stack holds.
pub const MAX_ARGS: usize = 64;

/// A user image loaded into a fresh address space: the space itself and
/// the segments it holds, the address the program enters at, the stack
/// pointer it enters with, and the argument count and argument array
/// address its entry takes in x0 and x1.
pub struct Loaded {
    pub aspace: AddrSpace,
    pub segments: Segments,
    pub entry: usize,
    pub sp: usize,
    pub argc: usize,
    pub argv: usize,
}

/// Load a static ELF64 image into a fresh address space: parse the image,
/// build an address space from its `PT_LOAD` segments and the user stack,
/// copy the file bytes in, and place `args` at the top of the new stack as
/// an array of (pointer, length) pairs followed by the bytes themselves,
/// the array below them and the stack pointer 16-byte aligned below both.
/// A segment that executes becomes a text segment, mapped read-execute and
/// never writable, and filled through the text path; every other segment
/// becomes a data segment, mapped read-write and never executable, and the
/// tail of one whose memory size exceeds its file size is left zeroed by
/// the mapping.  On any failure the address space built so far is freed and
/// the error returned.
pub fn load_image(image: &[u8], args: &[&[u8]]) -> crate::Result<Loaded> {
    let exec = Executable::parse(image, MACHINE)?;
    let aspace = aspace_make().ok_or("load: cannot make the address space")?;

    let stack = Segment::new(Kind::Stack, USTKTOP - USTACK_SIZE, USTKTOP, Perms::of(Kind::Stack));
    let result = build_address_space(aspace, &exec).and_then(|mut segments| {
        push_bss(&mut segments)?;
        segments.push(stack).map_err(|_| "load: no segment slot left for the stack")?;
        if !aspace_map(aspace, stack.base, stack.size(), stack.perms) {
            return Err("load: cannot map the stack");
        }
        Ok(segments)
    });

    let segments = match result {
        Ok(segments) => segments,
        Err(err) => {
            aspace_free(aspace);
            return Err(err);
        }
    };

    let (sp, argc, argv) = match place_args(aspace, stack, args) {
        Ok(placed) => placed,
        Err(err) => {
            aspace_free(aspace);
            return Err(err);
        }
    };

    Ok(Loaded { aspace, segments, entry: exec.entry(), sp, argc, argv })
}

/// Place `args` at the top of the new stack: each argument's bytes copied
/// down from the stack top, then the array of (pointer, length) pairs
/// below them, 16-byte aligned, and return the stack pointer — the array's
/// address, 16-byte aligned — with the argument count and the array
/// address.  An image with no arguments enters at the stack top, masked to
/// a whole number of 16, which the stack top already is, with a count of
/// zero.  The placement stays inside the stack segment, and one that would
/// run off its bottom fails.
fn place_args(
    aspace: AddrSpace,
    stack: Segment,
    args: &[&[u8]],
) -> crate::Result<(usize, usize, usize)> {
    if args.is_empty() {
        let sp = stack.top & !0xf;
        return Ok((sp, 0, sp));
    }
    if args.len() > MAX_ARGS {
        return Err("load: too many arguments");
    }

    let mut pos = stack.top;
    let mut ptrs = [0usize; MAX_ARGS];
    for (i, arg) in args.iter().enumerate() {
        pos = pos
            .checked_sub(arg.len())
            .filter(|&pos| pos >= stack.base)
            .ok_or("load: the arguments do not fit the stack")?;
        if !arg.is_empty() && !aspace_copy_in(aspace, pos, arg) {
            return Err("load: cannot copy the arguments");
        }
        ptrs[i] = pos;
    }

    let arr = pos
        .checked_sub(args.len() * 2 * core::mem::size_of::<u64>())
        .map(|arr| arr & !0xf)
        .filter(|&arr| arr >= stack.base)
        .ok_or("load: the arguments do not fit the stack")?;

    let mut pairs = [0u8; MAX_ARGS * 2 * core::mem::size_of::<u64>()];
    for (i, arg) in args.iter().enumerate() {
        let pair = &mut pairs[i * 2 * core::mem::size_of::<u64>()..];
        pair[..core::mem::size_of::<u64>()].copy_from_slice(&ptrs[i].to_le_bytes());
        pair[core::mem::size_of::<u64>()..2 * core::mem::size_of::<u64>()]
            .copy_from_slice(&(arg.len() as u64).to_le_bytes());
    }
    if !aspace_copy_in(aspace, arr, &pairs[..args.len() * 2 * core::mem::size_of::<u64>()]) {
        return Err("load: cannot copy the argument array");
    }

    Ok((arr, args.len(), arr))
}

/// Give the running process a new image, as an exec does: the process keeps
/// its identity, its descriptors and its parent, but takes `loaded`'s
/// address space and segments and the name `name`.  The address space the
/// process ran before comes back for the caller to free, and the caller must
/// switch the machine to `loaded.aspace` before it enters the new image,
/// since until then the machine still translates user addresses through the
/// space the process ran before.  Panics when no process runs.
pub fn replace_image(loaded: Loaded, name: &[u8]) -> AddrSpace {
    let me = up().expect("replace_image: no process to replace");
    with_table(|table| {
        let idx = table.slot_of(me).expect("replace_image: process has no slot");
        let proc = &mut table.procs[idx];
        let old = proc
            .aspace
            .replace(loaded.aspace)
            .expect("replace_image: process has no address space");
        proc.segments = loaded.segments;
        let len = name.len().min(NAME_LEN);
        proc.name = [0; NAME_LEN];
        proc.name[..len].copy_from_slice(&name[..len]);
        old
    })
}

/// Build the address space of a parsed image: map and fill one segment per
/// `PT_LOAD`, and return the segments built.  The caller frees the address
/// space on any error.
fn build_address_space(aspace: AddrSpace, exec: &Executable) -> crate::Result<Segments> {
    let mut segments = Segments::new();
    for i in 0..exec.nloads() {
        let load = exec.load(i).expect("the load index is below the load count");
        let kind = if load.flags & PF_X != 0 { Kind::Text } else { Kind::Data };
        let perms = Perms::of(kind);
        let len = load.mem_size.next_multiple_of(PAGE_SIZE_4K);
        if !aspace_map(aspace, load.vaddr, len, perms) {
            return Err("load: cannot map the segment");
        }
        let filled = if kind == Kind::Text {
            fill_text(aspace, load)
        } else {
            aspace_copy_in(aspace, load.vaddr, load.bytes)
        };
        if !filled {
            return Err("load: cannot fill the segment");
        }
        segments
            .push(Segment::new(kind, load.vaddr, load.vaddr + len, perms))
            .map_err(|_| "load: the segments do not fit")?;
    }
    Ok(segments)
}

/// Push the empty data segment — the room a `brk` moves — at the top of
/// the highest data segment: every data segment's top is rounded to a
/// whole number of pages, so the segment starts empty there, at the `end`
/// symbol of the image's linker script, and grows up from it.  An image
/// with no data segment gets none: `brk` has no room to move.
fn push_bss(segments: &mut Segments) -> crate::Result<()> {
    let Some(data_top) =
        segments.iter().filter(|seg| seg.kind == Kind::Data).map(|seg| seg.top).max()
    else {
        return Ok(());
    };
    segments
        .push(Segment::new(Kind::Bss, data_top, data_top, Perms::of(Kind::Bss)))
        .map_err(|_| "load: no segment slot left for the data segment")
}

/// Fill the text of a load into the address space, one page at a time: the
/// machine's text fill writes the bytes that fit in the page from the
/// address on, so a load spanning several pages is filled page by page.
/// Interrupts are masked across the fills, as the machine's text fill
/// requires: it walks the loaded user table without masking them itself.
fn fill_text(aspace: AddrSpace, load: elf::Load) -> bool {
    let status = splhi();
    let mut filled = true;
    let mut offset = 0;
    while filled && offset < load.bytes.len() {
        let addr = load.vaddr + offset;
        let page_top = (addr | (PAGE_SIZE_4K - 1)) + 1;
        let chunk = (page_top - addr).min(load.bytes.len() - offset);
        filled = aspace_fill_text(aspace, addr, &load.bytes[offset..offset + chunk]);
        offset += chunk;
    }
    splx(status);
    filled
}

/// The process running on this CPU, or `None` when the scheduler itself is
/// running.
pub fn up() -> Option<Pid> {
    let current = mach().current.load(Ordering::Relaxed);
    if current == NO_PROCESS { None } else { Some(current) }
}

/// Whether the process `pid` has exited: true once it is dead or a zombie
/// waiting to be collected, and once the slot has been freed.  A pid that
/// was never live also reports dead.
pub fn is_dead(pid: Pid) -> bool {
    TABLE.with(|table| match table.slot_of(pid) {
        None => true,
        Some(idx) => matches!(table.procs[idx].state, State::Dead | State::Zombie),
    })
}

/// Put the caller back on the run queue and let the scheduler pick the next
/// process, which may be the caller again.
pub fn yield_now() {
    let pid = up().expect("yield_now: no process to yield");
    TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("yield_now: unknown process");
        let proc = &mut table.procs[idx];
        debug_assert!(proc.state == State::Running);
        proc.state = State::Ready;
        table.runq.push(pid);
    });
    sched();
}

/// Preempt the running process when the timer tick has marked a reschedule
/// due: requeue the process and switch to this CPU's scheduler.  The
/// machine calls this from the IRQ return path, after the interrupt
/// handlers have run and the interrupt is ended at the controller; the
/// module comment says why preemption happens only with a process
/// running, from a context with interrupts enabled, and outside any
/// [`IrqLock`].
///
/// The requeue happens under the table lock and reads the process's state,
/// so the two windows a wakeup can open are covered.  Only a
/// [`Running`](State::Running) process is requeued, as [`Ready`](State::Ready)
/// behind whatever is already queued, and only a requeued process is switched
/// out here.  A process that has marked itself [`Sleeping`](State::Sleeping)
/// but has not yet switched is not requeued: it switches out on its own, and
/// its wakeup requeues it.  A process a wakeup has already made
/// [`Ready`](State::Ready) in that window is not queued twice and likewise
/// switches out on its own, so neither is left running and off the queue.
///
/// The switch saves the process's context where the interrupt caught it,
/// on its kernel stack with the trap frame above it; the scheduler picks
/// the process again and the switch lands back here, and the process
/// returns through the normal exception return to the code the interrupt
/// cut into.
pub fn preempt_check() {
    let Some(pid) = up() else {
        return;
    };
    if !mach().preempt_due.load(Ordering::Relaxed) {
        return;
    }
    let requeued = with_table(|table| {
        let idx = table.slot_of(pid).expect("preempt: unknown process");
        let proc = &mut table.procs[idx];
        if proc.state == State::Running {
            proc.state = State::Ready;
            table.runq.push(pid);
            true
        } else {
            false
        }
    });
    if requeued {
        sched();
    }
}

/// End the running process with `reason`: mark it dead or a zombie, and
/// switch to the scheduler.  This never returns.  The machine calls this
/// from the trap path when an exception from user mode that is not an
/// interrupt ends the process, and from the IRQ return path when [`kill`]
/// has marked the process to die.
pub fn user_died(reason: DeathReason) -> ! {
    let pid = up().expect("user_died: no process to end");
    let (fdg, cwd) = with_table(|table| die(table, pid, reason));
    drop(fdg);
    drop(cwd);
    sched();
    unreachable!("user_died: a dead process was scheduled again");
}

/// Mark the process `pid` dead with `reason`, in one hold of the table
/// lock: the slot keeps the reason, and the process's fate follows its
/// parent.  A process with a parent becomes a [`Zombie`](State::Zombie):
/// its slot stays in the table until the parent collects it with [`wait`],
/// and the scheduler frees its stack and address space after switching
/// away from it, as it does for a [`Dead`](State::Dead) process.  A
/// process with no parent becomes [`Dead`](State::Dead) and the scheduler
/// frees its slot at once.  Either way the process frees its reaped zombie
/// children, whose parents will not collect them, and gives its live
/// children to the table by making their parent 0, so they are freed when
/// they die.  The process takes its file-descriptor group and its current
/// directory's Chan out of the slot and returns them, so its descriptors
/// close and its directory reference goes with it: the caller drops them
/// after releasing the table lock, because a group's drop closes the files
/// and a Chan's drop closes its device, and either may sleep.
fn die(
    table: &mut Table,
    pid: Pid,
    reason: DeathReason,
) -> (Option<Arc<FdGroup>>, Option<Arc<Chan>>) {
    let idx = table.slot_of(pid).expect("die: process has no slot");
    table.procs[idx].reason = reason;
    let fdg = table.procs[idx].fdg.take();
    let cwd = table.procs[idx].cwd.take();
    free_children(table, pid);
    let has_parent = table.procs[idx].parent != 0;
    table.procs[idx].state = if has_parent { State::Zombie } else { State::Dead };
    (fdg, cwd)
}

/// Free the reaped zombie children of the process `pid` that is dying,
/// whose parents will not collect them, and give its live children to the
/// table by making their parent 0, so they are freed when they die.  A
/// zombie child the scheduler has not reaped yet keeps its slot, because
/// the process has not switched away from it and its slot is freed only
/// after that; its own reap finds its parent dead or gone and frees the
/// slot then.  Called in the one hold of the table lock in which `pid` is
/// marked dead.
fn free_children(table: &mut Table, pid: Pid) {
    let mut idx = 0;
    while idx < table.procs.len() {
        if table.procs[idx].parent == pid {
            if table.procs[idx].state == State::Zombie && table.procs[idx].stack.is_none() {
                table.procs[idx].pid = 0;
                table.procs[idx].parent = 0;
                table.procs[idx].reason = DeathReason::new();
                table.procs[idx].state = State::Free;
            } else {
                table.procs[idx].parent = 0;
            }
        }
        idx += 1;
    }
}

/// Mark the process `pid` to die at its next return to user mode: the
/// machine's trap path checks the mark on the way back from an interrupt
/// taken from user mode, and the scheduler checks it when it picks the
/// process, ending a marked process with a short reason instead of running
/// it.  A process that is already dead keeps no mark; a process that never
/// returns to user mode keeps the mark with no effect.
pub fn kill(pid: Pid) {
    with_table(|table| {
        let Some(idx) = table.slot_of(pid) else {
            return;
        };
        let proc = &mut table.procs[idx];
        if !matches!(proc.state, State::Dead | State::Zombie) {
            proc.dying = true;
        }
    });
}

/// Whether the process running on this CPU is marked to die at its next
/// return to user mode, or no process runs: the machine's trap path checks
/// this on the way back from an interrupt taken from user mode, and the
/// scheduler checks it when it picks the process, ending a marked process
/// with a short reason instead of running it.
pub fn dying() -> bool {
    let Some(pid) = up() else {
        return false;
    };
    with_table(|table| {
        let idx = table.slot_of(pid).expect("dying: unknown process");
        table.procs[idx].dying
    })
}

/// Wait for the process `pid` to die and return its [`DeathReason`], or
/// wait for any child of the caller when `pid` is 0 and return the pid
/// and reason of the child that died.  Each pass takes one hold of the
/// table lock: the hold collects a zombie child the scheduler has reaped
/// and that matches `pid`, and when there is none it checks whether the
/// caller has a child at all: a caller with none returns an error instead
/// of sleeping, and a caller with one puts itself to sleep on the rendez
/// in its own slot, so a child reaped after the hold finds the sleeper and
/// wakes it.  A child that died before the call is collected at once.  A
/// pid that is not a child of the caller is never collected, so waiting
/// for it waits while the caller has any other child.  Panics when called
/// with no process running.
pub fn wait(pid: Pid) -> crate::Result<(Pid, DeathReason)> {
    let me = up().expect("wait: no process to wait");
    loop {
        let outcome = with_table(|table| {
            if let Some(collected) = collect_zombie(table, me, pid) {
                return Wait::Collected(collected);
            }
            if !has_child(table, me) {
                return Wait::NoChildren;
            }
            crate::sleep::sleep_process(table, me);
            let idx = table.slot_of(me).expect("wait: process has no slot");
            if table.procs[idx].wait_rendez.swap_sleeper(me) != 0 {
                panic!("wait: second sleeper");
            }
            Wait::Asleep
        });
        match outcome {
            Wait::Collected((child, reason)) => return Ok((child, reason)),
            Wait::NoChildren => return Err("wait: no children"),
            Wait::Asleep => sched(),
        }
    }
}

/// What one hold of the table lock in [`wait`] decided.
enum Wait {
    /// A zombie child was collected: its pid and reason.
    Collected((Pid, DeathReason)),
    /// The caller has no child to wait for.
    NoChildren,
    /// The caller went to sleep on its own [`wait_rendez`](Proc::wait_rendez).
    Asleep,
}

/// Whether the process `pid` has a child in the table, live or a zombie
/// the scheduler has not reaped yet: a process a child is waiting for.
/// Called in one hold of the table lock.
fn has_child(table: &Table, pid: Pid) -> bool {
    table.procs.iter().any(|proc| proc.parent == pid)
}

/// The segments of the process running on this CPU, a copy taken under
/// the table lock: the fixed view of its user memory, which the checked
/// user memory access in [`crate::umem`] validates ranges against.  A
/// kernel process holds none, so an empty set comes back.  Panics when no
/// process runs.
pub fn current_segments() -> Segments {
    let me = up().expect("current_segments: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_segments: process has no slot");
        table.procs[idx].segments
    })
}

/// The address space of the process running on this CPU, a copy taken under
/// the table lock: the space the `brk` call maps and unmaps pages in.  A
/// kernel process holds none, so `None` comes back for it.  Panics when no
/// process runs.
pub fn current_aspace() -> Option<AddrSpace> {
    let me = up().expect("current_aspace: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_aspace: process has no slot");
        table.procs[idx].aspace
    })
}

/// The file-descriptor group of the process running on this CPU, a copy of
/// the `Arc` taken under the table lock: the group the open calls add to
/// and the read, write and seek calls take their descriptors from.  A
/// kernel process holds none, so `None` comes back for it.  Panics when no
/// process runs.
pub fn current_fds() -> Option<Arc<FdGroup>> {
    let me = up().expect("current_fds: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_fds: process has no slot");
        table.procs[idx].fdg.clone()
    })
}

/// The current directory of the process running on this CPU, a copy of
/// the `Arc` taken under the table lock: the directory the path calls
/// walk a relative path from and [`set_cwd`] changes.  A kernel process
/// holds none, so `None` comes back for it.  Panics when no process runs.
pub fn current_cwd() -> Option<Arc<Chan>> {
    let me = up().expect("current_cwd: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_cwd: process has no slot");
        table.procs[idx].cwd.clone()
    })
}

/// Set the current directory of the process running on this CPU to `cwd`,
/// in one hold of the table lock: the `chdir` call does this once the new
/// directory's Chan is made.  The directory the process left goes with
/// the slot's old reference out and drops after the lock is released, as
/// [`die`] does, because a Chan's drop closes its device and may sleep.
/// Panics when no process runs.
pub fn set_cwd(cwd: Arc<Chan>) {
    let me = up().expect("set_cwd: no process to update");
    let left = with_table(|table| {
        let idx = table.slot_of(me).expect("set_cwd: process has no slot");
        table.procs[idx].cwd.replace(cwd)
    });
    drop(left);
}

/// Set the last error string of the process running on this CPU, which
/// every failing call does before it returns its error.  Panics when no
/// process runs.
pub fn set_errstr(msg: &str) {
    let me = up().expect("set_errstr: no process to update");
    with_table(|table| {
        let idx = table.slot_of(me).expect("set_errstr: process has no slot");
        table.procs[idx].errstr.set(msg);
    })
}

/// The last error string of the process running on this CPU, a copy taken
/// under the table lock: the string the `errstr` call copies out.  Panics
/// when no process runs.
pub fn current_errstr() -> ErrStr {
    let me = up().expect("current_errstr: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_errstr: process has no slot");
        table.procs[idx].errstr
    })
}

/// Set the end of the running process's data segment to `top`, in one hold
/// of the table lock: the `brk` call does this once the pages the move maps
/// or unmaps are in place, so the segment's recorded end always matches the
/// pages the address space holds.  A process with no data segment holds
/// none to set, so nothing changes.  Panics when no process runs.
pub fn set_bss_top(top: usize) {
    let me = up().expect("set_bss_top: no process to update");
    with_table(|table| {
        let idx = table.slot_of(me).expect("set_bss_top: process has no slot");
        if let Some(bss) = table.procs[idx].segments.find_kind_mut(Kind::Bss) {
            bss.top = top;
        }
    })
}

/// Free the slot of a zombie child of the process `me` that the scheduler
/// has reaped and that matches `pid`, or `None` when no such child is in
/// the table: `pid` 0 matches any child, and a zombie the scheduler has
/// not reaped yet is not collectible, because its process has not switched
/// away from its slot.  In one hold of the table lock, this clears the
/// slot for reuse.
fn collect_zombie(table: &mut Table, me: Pid, pid: Pid) -> Option<(Pid, DeathReason)> {
    let mut idx = 0;
    while idx < table.procs.len() {
        let proc = &table.procs[idx];
        if proc.parent == me
            && proc.state == State::Zombie
            && proc.stack.is_none()
            && (pid == 0 || proc.pid == pid)
        {
            break;
        }
        idx += 1;
    }
    if idx == table.procs.len() {
        return None;
    }
    let proc = &mut table.procs[idx];
    let child = proc.pid;
    let reason = proc.reason;
    proc.pid = 0;
    proc.parent = 0;
    proc.reason = DeathReason::new();
    proc.state = State::Free;
    Some((child, reason))
}

/// Switch from the running process to this CPU's scheduler context.  The
/// process clears this CPU's current-process field before the switch, so
/// the scheduler and everything it runs see no current process until
/// [`pick_next`] sets the next one.  The switch runs with interrupts
/// masked; the state found before masking is restored on whichever side the
/// switch lands, so each side of the switch sees the interrupt state it had.
pub fn sched() {
    let status = crate::arch::splhi();
    let pid = up().expect("sched: no process to switch from");
    let ctx = TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("sched: unknown process");
        &raw mut table.procs[idx].ctx
    });
    mach().current.store(NO_PROCESS, Ordering::Relaxed);
    // SAFETY: `ctx` is the running process's context, which stays valid
    // until the switch completes; the scheduler's context is this CPU's own,
    // untouched by any other CPU or interrupt handler with interrupts masked
    // across the switch.
    unsafe { crate::arch::switch(ctx, mach().sched_ctx.get()) };
    crate::arch::splx(status);
}

/// The entry every process starts on: a kernel process runs its function
/// and then exits, and a user process enters the machine's user mode at
/// its entry address, or from the saved user state a child of [`rfork`]
/// holds.  The scheduler has set this CPU's current process before
/// switching here, so the process's entry is found through [`up`].  The
/// scheduler loads the process's address space before the switch, so the
/// user entry and stack pointer — and the saved state, the parent's, from
/// the same address space this process's copy was made from — name
/// addresses mapped in it.  The run that enters a saved user state frees
/// it, so the slot holds none from here on: a later reap of this process
/// finds no state to free a second time.  The scheduler switches here
/// with interrupts masked; a process runs with them enabled, and [`sched`]
/// restores the enabled state on each switch back to the scheduler.
extern "C" fn proc_start() -> ! {
    crate::arch::splx(IntrStatus::Enabled);

    let pid = up().expect("proc_start: no current process");
    let start = TABLE.with(|table| {
        let idx = table.slot_of(pid).expect("proc_start: unknown process");
        let proc = &mut table.procs[idx];
        let start = match (proc.entry, proc.user_entry, proc.user_state, proc.user_args) {
            (Some((entry, arg)), None, None, None) => Start::Kernel(entry, arg),
            (None, Some((entry, sp)), None, args) => Start::User(entry, sp, args),
            (None, None, Some(state), None) => Start::UserState(state),
            _ => panic!("proc_start: process without an entry"),
        };
        proc.user_state = None;
        start
    });
    match start {
        Start::Kernel(entry, arg) => {
            entry(arg);
            exit(pid);
        }
        Start::User(entry, sp, args) => {
            // The scheduler loaded the process's address space before the
            // switch here, so `entry` and `sp` name addresses mapped in it,
            // and the process runs with interrupts enabled: user mode starts
            // with them enabled and every general register cleared, except
            // that a process carrying arguments takes the count in x0 and the
            // pair array's address in x1.
            // SAFETY: as `crate::arch::enter_user`'s and
            // `crate::arch::enter_user_args`'s safety comments say.
            unsafe {
                match args {
                    None => crate::arch::enter_user(entry, sp),
                    Some((argc, argv)) => crate::arch::enter_user_args(entry, sp, argc, argv),
                }
            };
            unreachable!("enter_user returned to the kernel");
        }
        Start::UserState(state) => {
            // SAFETY: as `crate::arch::enter_user_state`'s safety comment
            // says.
            unsafe { crate::arch::enter_user_state(state) };
            unreachable!("enter_user_state returned to the kernel");
        }
    }
}

/// What a process's first run does: run a kernel function with an
/// argument, enter user mode at an address and stack pointer — carrying the
/// argument count and the address of the argument array in x0 and x1 when
/// it holds them — or enter user mode from a saved state.
enum Start {
    Kernel(fn(usize), usize),
    User(usize, usize, Option<(usize, usize)>),
    UserState(usize),
}

/// Exit the running process: mark it dead or a zombie with an empty
/// reason, drop its file-descriptor group and its current directory
/// outside the table lock, and switch to the scheduler.  This never
/// returns.
fn exit(pid: Pid) -> ! {
    let (fdg, cwd) = with_table(|table| die(table, pid, DeathReason::new()));
    drop(fdg);
    drop(cwd);
    sched();
    unreachable!("exit: a dead process was scheduled again");
}

/// Pop the oldest ready process, mark it running and the current process
/// of this CPU, and return its pid, or `None` when the run queue is empty.
/// A reschedule marked due is cleared here, with the tick count the mark
/// was built from: a mark left standing names no running process's slice,
/// and the process just picked runs its own slice of [`SLICE_TICKS`] ticks
/// before the next tick marks one due.
///
/// A picked process [`kill`] has marked to die is never run: it is ended
/// with a short "killed" reason and reaped here, its descriptor group,
/// current directory, stack and address space dropped outside the table
/// lock, and the next process picked.  A process is on the run queue only once it has
/// switched away or never ran, so its slot is safe to free here, and no
/// process runs while this happens.
fn pick_next() -> Option<Pid> {
    loop {
        let (picked, fdg, cwd) = TABLE.with(|table| {
            let Some(pid) = table.runq.pop() else {
                return (Picked::Empty, None, None);
            };
            let idx = table.slot_of(pid).expect("scheduler: queued process missing");
            if table.procs[idx].dying {
                let (fdg, cwd) = die(table, pid, DeathReason::from_bytes(b"killed"));
                return (Picked::Killed(pid), fdg, cwd);
            }
            let proc = &mut table.procs[idx];
            debug_assert!(proc.state == State::Ready);
            proc.state = State::Running;
            mach().current.store(pid, Ordering::Relaxed);
            mach().preempt_due.store(false, Ordering::Relaxed);
            mach().slice_ticks.store(0, Ordering::Relaxed);
            (Picked::Running(pid), None, None)
        });
        match picked {
            Picked::Empty => return None,
            Picked::Killed(pid) => {
                drop(fdg);
                drop(cwd);
                if let Some((stack, aspace, state)) = reap(pid) {
                    if let Some(aspace) = aspace {
                        aspace_free(aspace);
                    }
                    if let Some(stack) = stack {
                        kstack_release(stack);
                    }
                    if let Some(state) = state {
                        fork_state_free(state);
                    }
                }
            }
            Picked::Running(pid) => return Some(pid),
        }
    }
}

/// What one pick of [`pick_next`] decided.
enum Picked {
    /// The run queue was empty.
    Empty,
    /// A process marked to die was picked and ended as killed; the
    /// scheduler reaps it and picks again.
    Killed(Pid),
    /// A process was picked, marked running and the current process of
    /// this CPU.
    Running(Pid),
}

/// Free a dead process's stack, address space and saved user state after
/// the scheduler has switched away from it, and return what the caller
/// must release outside the table lock.  A [`Dead`](State::Dead) process
/// has its slot freed at once.  A [`Zombie`](State::Zombie) process keeps
/// its slot, which holds its reason until the parent collects it with
/// [`wait`]: when a parent that can still collect it lives, this hold
/// wakes the sleeper of the parent's [`wait_rendez`](Proc::wait_rendez);
/// a zombie whose parent is gone or cannot collect it has its slot freed
/// here, as no one will collect it.  A process that is neither keeps its
/// slot and returns `None`.  A process holds a saved user state only
/// until its first run, which frees it, so a state comes back only for a
/// process killed before it ran.
fn reap(pid: Pid) -> Option<(Option<KStackHandle>, Option<AddrSpace>, Option<usize>)> {
    TABLE.with(|table| {
        let idx = table.slot_of(pid)?;
        match table.procs[idx].state {
            State::Dead => {
                let proc = &mut table.procs[idx];
                let stack = proc.stack.take();
                let aspace = proc.aspace.take();
                let state = proc.user_state.take();
                proc.pid = 0;
                proc.state = State::Free;
                Some((stack, aspace, state))
            }
            State::Zombie => {
                let parent = table.procs[idx].parent;
                let parent_idx = if parent == 0 { None } else { table.slot_of(parent) };
                let keep = parent_idx.is_some_and(|pidx| {
                    matches!(
                        table.procs[pidx].state,
                        State::Running | State::Ready | State::Sleeping
                    )
                });
                if keep {
                    let pidx = parent_idx.expect("zombie with a live parent has a slot");
                    let sleeper = table.procs[pidx].wait_rendez.take_sleeper();
                    if sleeper != 0 {
                        crate::sleep::wake_process(table, sleeper);
                    }
                } else {
                    let proc = &mut table.procs[idx];
                    proc.pid = 0;
                    proc.parent = 0;
                    proc.reason = DeathReason::new();
                    proc.state = State::Free;
                }
                let proc = &mut table.procs[idx];
                let stack = proc.stack.take();
                let aspace = proc.aspace.take();
                let state = proc.user_state.take();
                Some((stack, aspace, state))
            }
            _ => None,
        }
    })
}

/// Run the scheduler loop for this CPU: pick the next ready process, or
/// idle when there is none.  The idle runs with interrupts masked, as its
/// contract in [`crate::arch::idle`] says: the wait ends when an interrupt
/// becomes pending, and the scheduler unmasks after it returns so the
/// pending handler runs before the next pick, and no wakeup is lost.  The
/// address space follows the process: switching to one that has a user
/// address space loads it, and switching to one that has none disables
/// the machine's user-address walks rather than leaving the last process's
/// table loaded, so a kernel process that touches a low user address
/// faults at the access instead of silently reading or writing the
/// previous process's user pages, and every kernel process runs in the
/// address-space state the kernel boots in.  The idle establishes that state
/// too, before waiting, so it never runs under the last process's table.
/// After a switch back from a process, free it first when it exited: the
/// process is no longer running on its stack, so it can be freed then, with
/// its stack and address space released outside the table lock.  Never
/// returns.
pub fn scheduler() -> ! {
    let mach = mach();
    loop {
        let status = crate::arch::splhi();
        let Some(pid) = pick_next() else {
            aspace_kernel();
            crate::arch::idle();
            crate::arch::splx(status);
            continue;
        };

        let (ctx, aspace) = TABLE.with(|table| {
            let idx = table.slot_of(pid).expect("scheduler: process missing");
            (&raw mut table.procs[idx].ctx, table.procs[idx].aspace)
        });
        match aspace {
            Some(aspace) => aspace_switch(aspace),
            None => aspace_kernel(),
        }
        // SAFETY: the scheduler's context is this CPU's own, and `ctx` is
        // the picked process's context, valid until the switch completes.
        // Interrupts are masked across the switch.
        unsafe { crate::arch::switch(mach.sched_ctx.get(), ctx) };

        if let Some((stack, aspace, state)) = reap(pid) {
            if let Some(aspace) = aspace {
                aspace_free(aspace);
            }
            if let Some(stack) = stack {
                kstack_release(stack);
            }
            if let Some(state) = state {
                fork_state_free(state);
            }
        }
        crate::arch::splx(status);
    }
}

/// The lock the tests of this crate's process table take, so the tests
/// that share the one static table and this CPU's [`Mach`] run one at a
/// time.  The tests in [`crate::sleep`], [`crate::qlock`], [`crate::cons`],
/// [`crate::chan`] and [`crate::fd`] take it too.
#[cfg(test)]
pub(crate) static TEST_LOCK: std::sync::Mutex<()> = std::sync::Mutex::new(());

/// Take [`TEST_LOCK`], recovering a guard even when an earlier test
/// panicked while holding it.
#[cfg(test)]
pub(crate) fn lock_for_test() -> std::sync::MutexGuard<'static, ()> {
    match TEST_LOCK.lock() {
        Ok(guard) => guard,
        Err(poisoned) => poisoned.into_inner(),
    }
}

/// Put the table back to its boot state: every slot free, an empty run
/// queue, pids starting again at one, this CPU with no current
/// process, no reschedule marked due, and no ticks counted.
#[cfg(test)]
pub(crate) fn reset_for_test() {
    TABLE.with(|table| {
        *table = Table::new();
    });
    mach().current.store(NO_PROCESS, Ordering::Relaxed);
    mach().preempt_due.store(false, Ordering::Relaxed);
    mach().slice_ticks.store(0, Ordering::Relaxed);
}

#[cfg(test)]
mod tests {
    use super::*;

    fn noop(_arg: usize) {}

    /// `kproc` gives each process a new pid, a free slot in the ready state
    /// and the name it was given.
    #[test]
    fn kproc_allocates_slots_and_names() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let b = kproc("b", noop, 0);
        assert_eq!(a, 1);
        assert_eq!(b, 2);

        TABLE.with(|table| {
            assert_eq!(table.runq.len, 2);
            for (idx, proc) in table.procs.iter().enumerate() {
                match proc.pid {
                    0 => assert_eq!(proc.state, State::Free),
                    pid if pid == a || pid == b => {
                        assert_eq!(proc.state, State::Ready);
                        assert_eq!(idx, if pid == a { 0 } else { 1 });
                    }
                    other => panic!("unexpected pid {other}"),
                }
            }
            assert_eq!(&table.procs[0].name[..1], b"a");
            assert_eq!(&table.procs[1].name[..1], b"b");
        });

        reset_for_test();
    }

    /// A name longer than [`NAME_LEN`] is truncated, not rejected.
    #[test]
    fn kproc_truncates_long_names() {
        let _guard = lock_for_test();
        reset_for_test();

        let long = "x".repeat(NAME_LEN + 10);
        let pid = kproc(&long, noop, 0);
        TABLE.with(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(&table.procs[idx].name[..], &long.as_bytes()[..NAME_LEN]);
        });

        reset_for_test();
    }

    /// The table holds [`NPROC`] processes; the next `kproc` panics.
    #[test]
    #[should_panic(expected = "kproc: out of processes")]
    fn kproc_panics_when_the_table_is_full() {
        let _guard = lock_for_test();
        reset_for_test();

        for _ in 0..NPROC {
            kproc("p", noop, 0);
        }
        kproc("overflow", noop, 0);
    }

    /// The run queue hands processes out oldest first, and the pick marks
    /// the process running and current.
    #[test]
    fn run_queue_is_fifo() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let b = kproc("b", noop, 0);
        let c = kproc("c", noop, 0);

        assert_eq!(pick_next(), Some(a));
        assert_eq!(pick_next(), Some(b));
        assert_eq!(pick_next(), Some(c));
        assert_eq!(pick_next(), None);
        assert_eq!(up(), Some(c));

        TABLE.with(|table| {
            assert_eq!(table.runq.len, 0);
            assert_eq!(table.procs[0].state, State::Running);
        });

        reset_for_test();
    }

    /// `yield_now` puts the caller back on the run queue behind the
    /// processes already there.  The test build's context switch does
    /// nothing, so the caller simply carries on after yielding.
    #[test]
    fn yield_now_requeues_the_caller() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let b = kproc("b", noop, 0);

        assert_eq!(pick_next(), Some(a));
        yield_now();
        assert_eq!(pick_next(), Some(b));
        yield_now();
        assert_eq!(pick_next(), Some(a));
        assert_eq!(pick_next(), Some(b));
        assert_eq!(pick_next(), None);

        reset_for_test();
    }

    /// A process running when the reschedule is marked due is requeued
    /// ready, behind whatever is already queued, and switched to the
    /// scheduler.  The test build's switch does nothing, so the caller
    /// carries on after the check.
    #[test]
    fn preempt_requeues_a_running_process() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let b = kproc("b", noop, 0);
        assert_eq!(pick_next(), Some(a));
        mach().preempt_due.store(true, Ordering::Relaxed);

        preempt_check();

        assert_eq!(up(), None);
        with_table(|table| {
            let idx = table.slot_of(a).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert_eq!(table.runq.len, 2);
        });
        assert_eq!(pick_next(), Some(b));
        assert_eq!(pick_next(), Some(a));
        assert_eq!(pick_next(), None);

        reset_for_test();
    }

    /// A process that has marked itself asleep but has not yet switched
    /// is not requeued by preemption, and the check does not switch it
    /// out: the process keeps running to its own `sched`, and its wakeup
    /// requeues it.
    #[test]
    fn preempt_does_not_requeue_a_sleeping_process() {
        let _guard = lock_for_test();
        reset_for_test();

        let pid = kproc("sleeper", noop, 0);
        assert_eq!(pick_next(), Some(pid));
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            table.procs[idx].state = State::Sleeping;
        });
        mach().preempt_due.store(true, Ordering::Relaxed);

        preempt_check();

        assert_eq!(up(), Some(pid));
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
            assert_eq!(table.runq.len, 0);
        });

        reset_for_test();
    }

    /// A process the check left to switch out on its own is woken and
    /// picked again, and a later tick preempts it once: it is requeued and
    /// switched out exactly once, never left running and off the run
    /// queue, so it is not lost.
    #[test]
    fn a_sleeping_process_switches_out_once_after_being_woken() {
        let _guard = lock_for_test();
        reset_for_test();

        let pid = kproc("sleeper", noop, 0);
        assert_eq!(pick_next(), Some(pid));
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            table.procs[idx].state = State::Sleeping;
        });
        mach().preempt_due.store(true, Ordering::Relaxed);

        preempt_check();

        assert_eq!(up(), Some(pid));
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
            assert_eq!(table.runq.len, 0);
        });

        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            table.procs[idx].state = State::Ready;
            table.runq.push(pid);
        });
        assert_eq!(pick_next(), Some(pid));
        assert_eq!(up(), Some(pid));

        mach().preempt_due.store(true, Ordering::Relaxed);
        preempt_check();

        assert_eq!(up(), None);
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert_eq!(table.runq.len, 1);
        });
        assert_eq!(pick_next(), Some(pid));
        assert_eq!(pick_next(), None);

        reset_for_test();
    }

    /// A process already made ready by a wakeup in the window between
    /// marking itself asleep and switching is not queued twice: it is
    /// already on the run queue, and the check neither requeues nor
    /// switches it, leaving it to switch out on its own.
    #[test]
    fn preempt_does_not_queue_a_ready_process_twice() {
        let _guard = lock_for_test();
        reset_for_test();

        let pid = kproc("woken", noop, 0);
        assert_eq!(pick_next(), Some(pid));
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            table.procs[idx].state = State::Ready;
            table.runq.push(pid);
        });
        mach().preempt_due.store(true, Ordering::Relaxed);

        preempt_check();

        assert_eq!(up(), Some(pid));
        with_table(|table| {
            let idx = table.slot_of(pid).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert_eq!(table.runq.len, 1);
        });
        assert_eq!(pick_next(), Some(pid));
        assert_eq!(pick_next(), None);

        reset_for_test();
    }

    /// With no process running the scheduler's own context is not
    /// preempted, and with no reschedule marked due a running process is
    /// left alone: the check does nothing in either case.
    #[test]
    fn preempt_does_nothing_without_a_process_or_a_mark() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        mach().preempt_due.store(true, Ordering::Relaxed);
        preempt_check();
        TABLE.with(|table| {
            let idx = table.slot_of(a).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert_eq!(table.runq.len, 1);
        });

        assert_eq!(pick_next(), Some(a));
        preempt_check();
        TABLE.with(|table| {
            let idx = table.slot_of(a).expect("process has a slot");
            assert_eq!(table.procs[idx].state, State::Running);
            assert_eq!(table.runq.len, 0);
        });

        reset_for_test();
    }

    /// A process switching to the scheduler leaves this CPU with no current
    /// process: on the scheduler side [`up`] reports `None` until the
    /// scheduler picks the next process.
    #[test]
    fn sched_clears_the_current_process() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        assert_eq!(pick_next(), Some(a));
        assert_eq!(up(), Some(a));

        sched();
        assert_eq!(up(), None);

        reset_for_test();
    }

    /// A process that exits becomes dead, the reap frees its slot and
    /// returns its stack, and the next `kproc` reuses the slot.
    #[test]
    fn slot_is_reused_after_exit() {
        let _guard = lock_for_test();
        reset_for_test();

        let a = kproc("a", noop, 0);
        let stack = TABLE.with(|table| table.procs[0].stack.expect("process has a stack"));
        assert_eq!(pick_next(), Some(a));

        with_table(|table| die(table, a, DeathReason::new()));
        assert_eq!(reap(a), Some((Some(stack), None, None)));

        TABLE.with(|table| {
            assert_eq!(table.procs[0].state, State::Free);
            assert_eq!(table.procs[0].pid, 0);
        });

        let b = kproc("b", noop, 0);
        assert_ne!(b, a);
        TABLE.with(|table| {
            assert_eq!(table.procs[0].pid, b);
            assert_eq!(table.procs[0].state, State::Ready);
        });

        reset_for_test();
    }

    /// A parent that waits collects a zombie child that died before the
    /// call: `wait` frees the child's slot and returns the child's pid and
    /// the reason it held.
    #[test]
    fn wait_collects_a_zombie_child() {
        let _guard = lock_for_test();
        reset_for_test();

        let parent = kproc("parent", noop, 0);
        assert_eq!(pick_next(), Some(parent));
        let child = kproc("child", noop, 0);
        assert_eq!(child, 2);

        with_table(|table| die(table, child, DeathReason::from_bytes(b"child reason")));
        reap(child);

        with_table(|table| {
            let idx = table.slot_of(child).expect("zombie child has a slot");
            assert_eq!(table.procs[idx].state, State::Zombie);
        });

        assert_eq!(wait(child), Ok((child, DeathReason::from_bytes(b"child reason"))));

        with_table(|table| {
            assert!(table.slot_of(child).is_none());
            let idx = table.slot_of(parent).expect("parent has a slot");
            assert_eq!(table.procs[idx].state, State::Running);
        });

        reset_for_test();
    }

    /// A parent that waits for a child that has not died yet sleeps on the
    /// rendez in its own slot, and the reap of the child wakes it: the test
    /// drives the hold of [`wait`] stepwise, because the test build's switch
    /// does nothing and a `wait` with no zombie would loop forever.
    #[test]
    fn wait_sleeps_until_a_child_is_reaped() {
        let _guard = lock_for_test();
        reset_for_test();

        let parent = kproc("parent", noop, 0);
        assert_eq!(pick_next(), Some(parent));
        let child = kproc("child", noop, 0);

        let slept = with_table(|table| {
            assert!(collect_zombie(table, parent, 0).is_none());
            crate::sleep::sleep_process(table, parent);
            let idx = table.slot_of(parent).expect("parent has a slot");
            table.procs[idx].wait_rendez.swap_sleeper(parent) == 0
        });
        assert!(slept);
        with_table(|table| {
            let idx = table.slot_of(parent).expect("parent has a slot");
            assert_eq!(table.procs[idx].state, State::Sleeping);
            assert!(table.procs[idx].wait_rendez.is_sleeping());
        });

        with_table(|table| die(table, child, DeathReason::new()));
        reap(child);

        with_table(|table| {
            let idx = table.slot_of(parent).expect("parent has a slot");
            assert_eq!(table.procs[idx].state, State::Ready);
            assert!(!table.procs[idx].wait_rendez.is_sleeping());
        });

        assert_eq!(wait(0), Ok((child, DeathReason::new())));

        reset_for_test();
    }

    /// A process that waits with no children gets an error value instead
    /// of sleeping forever, whether it waits for any child or for a pid
    /// that is not its own.
    #[test]
    fn wait_with_no_children_returns_an_error() {
        let _guard = lock_for_test();
        reset_for_test();

        let solo = kproc("solo", noop, 0);
        assert_eq!(pick_next(), Some(solo));

        assert_eq!(wait(0), Err("wait: no children"));
        assert_eq!(wait(solo), Err("wait: no children"));

        reset_for_test();
    }

    /// A child whose parent died is given to the table with parent 0, and
    /// when it dies its slot is freed at once: no one is left to collect a
    /// zombie, so it never becomes one.
    #[test]
    fn an_orphan_child_is_freed_at_once_when_it_dies() {
        let _guard = lock_for_test();
        reset_for_test();

        let parent = kproc("parent", noop, 0);
        assert_eq!(pick_next(), Some(parent));
        let child = kproc("child", noop, 0);

        with_table(|table| die(table, parent, DeathReason::new()));
        reap(parent);

        with_table(|table| {
            let idx = table.slot_of(child).expect("child has a slot");
            assert_eq!(table.procs[idx].parent, 0);
        });

        with_table(|table| die(table, child, DeathReason::new()));
        with_table(|table| {
            let idx = table.slot_of(child).expect("child has a slot");
            assert_eq!(table.procs[idx].state, State::Dead);
        });
        reap(child);

        with_table(|table| {
            assert!(table.slot_of(child).is_none());
        });

        reset_for_test();
    }

    /// A parent that dies frees a zombie child it has left behind: the
    /// child's slot was reaped and waits for a parent that will never
    /// collect it, so the parent's death frees the slot instead.  A child
    /// the scheduler has not reaped yet keeps its slot until its own reap
    /// finds its parent gone.
    #[test]
    fn a_dying_parent_frees_its_zombie_children() {
        let _guard = lock_for_test();
        reset_for_test();

        let parent = kproc("parent", noop, 0);
        assert_eq!(pick_next(), Some(parent));
        let reaped = kproc("reaped", noop, 0);
        let un_reaped = kproc("unreaped", noop, 0);

        with_table(|table| die(table, reaped, DeathReason::new()));
        reap(reaped);
        with_table(|table| {
            let idx = table.slot_of(reaped).expect("zombie child has a slot");
            assert_eq!(table.procs[idx].state, State::Zombie);
        });

        with_table(|table| die(table, un_reaped, DeathReason::new()));
        with_table(|table| die(table, parent, DeathReason::new()));

        with_table(|table| {
            assert!(table.slot_of(reaped).is_none());
            let idx = table.slot_of(un_reaped).expect("un-reaped child has a slot");
            assert_eq!(table.procs[idx].state, State::Zombie);
            assert_eq!(table.procs[idx].parent, 0);
        });

        reap(un_reaped);
        with_table(|table| {
            assert!(table.slot_of(un_reaped).is_none());
        });

        reset_for_test();
    }
}
