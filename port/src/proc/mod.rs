//! Kernel processes and the scheduler: the process table, the run queue,
//! and the loop that runs ready processes on each CPU.
//!
//! A fixed table of [`NPROC`] [`Proc`]s and one run queue sit behind a
//! single interrupt-masking [`IrqLock`], so finding a free slot, queueing a
//! process and picking the next one are atomic against interrupts.
//!
//! Lock rule: the table lock is never held across a context switch, and
//! interrupts are masked across one.  [`kproc`] and [`yield_now`] arrange
//! the process under the lock, drop it, and only then switch; [`sched`]
//! masks interrupts for the whole switch and restores the state it found on
//! whichever side the switch lands.
//!
//! So a process is ready, asleep or dead for all to see while its CPU is still on its stack
//! and its context is not saved.  Its slot says so, from the pick on, and as long as it does
//! no other CPU runs the process or frees anything of it.  A process that is woken or yields
//! meanwhile is ready but not on the run queue.  Once the switch away is complete and its
//! address space is not loaded any more, the scheduler of its CPU ends that in one hold of the
//! lock, and puts a ready process on the queue in the same hold.  Whoever picks it takes the
//! lock after that release, and so finds all that was saved before it.  Nobody waits for the
//! switch of another CPU.
//!
//! A process may go on at another CPU after every switch, and with interrupts enabled one can
//! come at any instruction.  So what is found through [`mach`] is used only with interrupts
//! masked, as in every hold of an [`IrqLock`], and by the scheduler, which stays on its CPU.
//!
//! A process runs with interrupts enabled: the scheduler switches to it with
//! them masked, and [`proc_start`](sched::proc_start) unmasks them on a
//! kernel process's first run, and the entry to user mode on a user
//! process's, while [`sched`] restores the enabled state on each switch
//! back.  [`scheduler`] says how a CPU idles, and how it is called when a process comes.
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
//! condition follow from the first two.  When no CPU is idle, a process that is woken also
//! marks a reschedule due on one whose process has used up a slice before, as
//! [`RunQueue`](sched::RunQueue) says, and interrupts that CPU.
//!
//! A user process differs from a kernel process in two ways: it owns an
//! address space, and the segments that are its fixed view of the user
//! memory, and its first run enters the machine's user mode: at the entry
//! address and stack pointer its maker gave, with interrupts enabled there
//! and every general register cleared, or — for a child of [`rfork`] —
//! from the parent's saved register state with the call's return value
//! zeroed.  An exception from user mode that is not an interrupt ends the
//! process with a short [`DeathReason`] the machine formats from the trap
//! frame, and leaves a record in [`crash`].  A few such processes are kept with their memory
//! for a debugger, as [`broken`] says.
//!
//! Every process records the pid of its maker, its parent, and a process
//! that dies leaves its slot in the table as a zombie holding its reason
//! until its parent collects it with [`wait`], as in Plan 9.  It is a zombie, and the
//! parent is told, only when all else it had has been given back: a process with
//! no parent is freed at once, a process that dies frees its zombie
//! children and gives its live children to the table to free when they
//! die, and the parent sleeps on a rendez in its own slot until a child
//! dies.  [`kill`] marks a process to die at its next return to user mode, and
//! ends the sleep it is in, when that can be interrupted.
//! Every path to user mode calls [`note::before_user`] with interrupts masked:
//! the return from an interrupt taken from user mode, once the preemption
//! check is done, the return from a system call, which is how an exec enters
//! its new program too, and a process's first run.  A marked process therefore
//! finishes the system call it is in, releasing the locks and memory the
//! call holds, and never runs user code again.  From the mark on, each sleep of
//! the call that can be interrupted fails, as [`crate::sleep`] says, so the call
//! unwinds.  A kernel process never returns to
//! user mode, so [`kill`] refuses to mark one.  Notes, which a process can handle, are
//! delivered at the same places, as [`note`] says.
//!
//! The saved-context type, context creation and switching, kernel stacks
//! and idle come from [`crate::arch`]; that module's comment says why the
//! machine interface is `extern "Rust"` functions rather than a trait.

use alloc::boxed::Box;
use alloc::sync::Arc;
use alloc::vec::Vec;

use core::fmt;
use core::sync::atomic::Ordering;

use crate::arch::{AddrSpace, FpState, KStackHandle};
use crate::chan::Chan;
use crate::devenv::EnvGroup;
use crate::fd::FdGroup;
use crate::lock::IrqLock;
use crate::mach::{MAX_CPUS, NO_PROCESS, mach};
use crate::segment::{Kind, Segments};
use crate::sleep::Wait;
use space::Membership;

mod attach;
mod broken;
mod calls;
pub mod crash;
mod exec;
mod exit;
mod fork;
mod info;
mod inspect;
pub mod note;
mod sched;
mod space;
mod stacks;
mod stop;
pub mod text;
mod times;
mod user;
mod words;

pub use attach::{ERR_ATTACHED, Layout, MAX_ATTACHED, attach, detach};
pub use broken::{BROKEN_DEFAULT, BROKEN_MAX, broken_limit, own_page, set_broken_limit, with_room};
pub use calls::{Call, Traced, call, trace, traced};
pub use exec::{
    ARGS_MAX, Arguments, ERR_CHANGED, ERR_CUT_SHORT, ERR_MANYARGS, Image, Loaded, PAIR_LEN,
    load_image, load_program, replace_image,
};
pub use exit::{
    Ended, check_interrupted, kill, user_died, user_exited, user_faulted, wait, wait_ended,
};
pub use fork::{Thread, kproc, regroup, rfork, rfork_thread, uproc_loaded};
pub(crate) use info::cut;
pub use info::{ARGS_LEN, Args, ERR_GONE, Info, ProgramFile, args, info, pids};
pub use inspect::{
    ERR_NO_REGISTERS, ERR_NO_TEXT, ERR_REPLACED, ERR_RUNNING, Files, Surroundings, files,
    fp_registers, read_memory, registers, segments, set_fp_registers, set_registers, surroundings,
    text_file, write_memory,
};
pub use sched::{preempt_check, sched, scheduler, yield_now};
pub use space::{Replaced, Space, SpaceId, current_space, discard_aspace, free_replaced, space_of};
pub use stacks::MAX_STACKS;
pub use stop::{
    ERR_IN_USE, ERR_NOT_STOPPED, Reason, members, set_hang, start, start_all, start_all_and_wait,
    start_and_wait, step, stop, stop_after_step, stop_all, stop_at_breakpoint, stop_reason,
    wait_stopped,
};
pub(crate) use times::Clock;
pub use times::{Spent, Times, enter_kernel};
pub use user::{
    ERR_BADUSER, ERR_SHARED, Maker, NOBODY, USER_LEN, User, become_user, group_to_interrupt,
    host_owner, is_host_owner, owner_of, places, set_host_owner, user,
};
pub use words::{Waited, wait_word, wake_word};

include!("../../../lib/syscalls.rs");

/// The number of process table slots.
pub const NPROC: usize = 128;

/// How many of them only the host's owner can use.
const NPROC_KEPT: usize = 6;

/// The time slice in ticks: the machine's timer tick counts the ticks the
/// process then running has used in the CPU's
/// [`Mach`](crate::mach::Mach) and marks a reschedule due once the count
/// reaches this many, and the IRQ return path then preempts the process
/// then running.  The first tick may come right after the process starts to run, so with
/// two it has a whole tick at least.
pub const SLICE_TICKS: u64 = 2;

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

    /// A reason from `bytes`, cut at a whole character to [`DEATH_REASON_LEN`].
    pub fn from_bytes(bytes: &[u8]) -> DeathReason {
        let mut reason = DeathReason::new();
        let bytes = cut(bytes, DEATH_REASON_LEN);
        reason.bytes[..bytes.len()].copy_from_slice(bytes);
        reason.len = bytes.len();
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
    /// Waiting to run: on the run queue, or about to go there while a CPU is still on its stack.
    Ready,
    /// Running on its CPU.
    Running,
    /// Asleep on a [`Rendez`](crate::sleep::Rendez) or in a timed sleep,
    /// until a wakeup or a timeout makes it ready again.
    Sleeping,
    /// Kept out of its program for a debugger, as [`stop`](mod@stop) says, until it is started or
    /// killed.
    Stopped,
    /// Ended by a fault, with a reason in its slot, and kept with its memory for a debugger, as
    /// [`broken`] says.  It never runs again.
    Broken,
    /// Ended, with a reason in its slot.  The scheduler frees its stack and address space
    /// after switching away from it, never while running on it, and then frees the slot, or
    /// makes it a [`Zombie`](State::Zombie) when the process has a parent.
    Dead,
    /// Ended, with nothing left but the slot, which holds the process's [`DeathReason`]
    /// until its parent collects it with [`wait`].
    Zombie,
}

/// How a program starts: the address it enters at, its stack pointer, and the argument
/// count and the address of the argument array, which its entry takes.
#[derive(Clone, Copy)]
struct UserEntry {
    entry: usize,
    sp: usize,
    argc: usize,
    argv: usize,
    /// The thread pointer.
    thread: usize,
}

/// One process table slot: the process and its kernel stack.  Its saved context is apart, in
/// [`sched::context`].
pub(crate) struct Proc {
    pub(crate) pid: Pid,
    /// What the process runs: the last element of the path its last exec
    /// named, or what its maker called it.  A fork's child has its parent's.
    name: [u8; NAME_LEN],
    /// The arguments of that exec.
    args: Args,
    /// The file of the program that exec loaded, which for a script is its interpreter.
    program: ProgramFile,
    pub(crate) state: State,
    /// The CPU that is on its stack, or still has its context to save or its address space
    /// loaded.  The scheduler sets this as it picks the process and clears it after the
    /// switch back.
    cpu: Option<usize>,
    /// Where on the run queue it goes, when it is ready while a CPU has it.
    place: sched::Place,
    /// The pid of the process that made this one, its parent, or 0 for a
    /// process made at boot or given to the table when its parent died.
    /// A process with a parent leaves its slot as a
    /// [`Zombie`](State::Zombie) when it dies, and the parent collects it
    /// with [`wait`]; the slot of one with no parent is free once all it had is given back.
    pub(crate) parent: Pid,
    /// The function the process runs and its argument, kept until the
    /// process first runs.  A kernel process holds one; a user process
    /// holds none.
    entry: Option<(fn(usize), usize)>,
    /// How a process that [`uproc_loaded`] made enters user mode, kept until it first
    /// runs.  A kernel process and a child of [`rfork`] hold none.
    user_entry: Option<UserEntry>,
    /// Whether it has used up a slice, or yielded, and not slept since.
    is_spent: bool,
    /// How long it has run in its turn among those, in nanoseconds.
    turn: u64,
    /// How long it has run, as [`times`] says, but for `real`, which is 0 until it has ended.
    times: Times,
    /// When it was made, by the machine's counter.
    made_at: u64,
    /// The machine's saved user state a child of [`rfork`] enters user
    /// mode from: the parent's register state with the call's return
    /// value zeroed, kept until the process first runs, which frees it.
    /// A process made otherwise holds none.
    user_state: Option<usize>,
    /// Set by [`kill`] on a process marked to die at its next return to
    /// user mode, where [`note::before_user`] checks the mark.
    dying: bool,
    /// Its number among those that have become [`Broken`](State::Broken), from 1 on, or 0.
    broken_number: usize,
    /// What debuggers want of it, and what it waits for as one.
    stops: stop::Stops,
    /// What a user process has for notes, until it ends.  A kernel process has none.
    pub(crate) notes: Option<Box<note::Notes>>,
    /// The number of the group of processes that get a note together, or 0 for a
    /// kernel process.
    note_group: usize,
    /// Whom it belongs to.
    user: User,
    /// Whether it, or the process that it was forked from, has changed its user since the last exec.
    /// Its memory is the host's owner's until the next, as it may hold what that user gave it.
    is_closed: bool,
    /// The reason this process died, held in its slot from then on until its parent collects
    /// it with [`wait`].
    reason: DeathReason,
    /// The sleep point this process sleeps on in [`wait`] until a child of
    /// it dies: the scheduler wakes this rendez in the hold of the table lock that
    /// makes the child a zombie, which the wait can collect.
    pub(crate) wait_rendez: crate::sleep::Rendez,
    /// The deadline of the process's pending timed sleep on the machine's
    /// monotonic clock, set while it sleeps with one and cleared when the sleep
    /// ends or the hook wakes it.
    pub(crate) timeout: Option<u64>,
    /// Whether the sleep the process is in can be interrupted.  This and
    /// `sleep_point` mean nothing while it is not asleep.
    pub(crate) wait: Wait,
    /// The sleep point the process is asleep on, when it sleeps on one that is
    /// not its own `wait_rendez`.
    pub(crate) sleep_point: Option<SleepPoint>,
    /// Whether [`wake_word`] ended its last wait for a word.
    is_word_woken: bool,
    /// The next waiter behind this process in a
    /// [`QLock`](crate::qlock::QLock) queue, or 0 when this process is the
    /// last waiter or waits on no qlock.
    pub(crate) qnext: Pid,
    /// The floating-point and vector registers of a user process while another runs.
    fp: FpState,
    stack: Option<KStackHandle>,
    /// Whether the registers of the program are at the top of `stack` while the process sleeps
    /// or is stopped: it has been in the program it runs now.
    has_registers: bool,
    /// The process's user memory, or `None` for a kernel process:
    /// kernel addresses translate through the one shared kernel table on
    /// every machine, so only a process that runs a user program has one.
    space: Option<Arc<Space>>,
    /// What it may still do there.
    membership: Membership,
    /// Where its own [stack](stacks) is, if it has joined the space of another or is the child of
    /// one that has.
    thread_stack: Option<usize>,
    /// The file that program was loaded from, open since the exec, or `None` for a program that
    /// was loaded from memory.  It goes as `cwd` does.
    file: Option<Arc<Chan>>,
    /// The group of open files the process's descriptors name, shared by
    /// reference count with the children a fork gives it to: a fork
    /// without `RFFDG` shares the group itself, and one with it copies
    /// the table.  A process that ends drops its group; a kernel process
    /// holds none.
    pub(crate) fdg: Option<Arc<FdGroup>>,
    /// The directory the process's relative paths walk from: the Chan of
    /// the directory, which `chdir` changes and a fork shares by
    /// reference, like Plan 9's dot.  A process [`uproc_loaded`] makes starts at
    /// `/`; a kernel process holds none.  The process that ends takes the
    /// Chan out of its slot and drops it with interrupts enabled and no
    /// lock held, as it does its [`fdg`](Proc::fdg).
    cwd: Option<Arc<Chan>>,
    /// The name-space group the process's paths look through and `bind`
    /// changes, shared by reference count with the children a fork gives
    /// it to: a fork without `RFNAMEG` shares the group itself, one with
    /// it copies the table, and one with `RFCNAMEG` takes a fresh boot
    /// group.  A user process [`uproc_loaded`] makes starts with the boot
    /// group; a kernel process holds none.
    ns: Option<Arc<crate::namespace::Nspace>>,
    /// The group of environment variables the process sees under `/env`,
    /// shared by reference count with the children a fork gives it to: a fork
    /// without `RFENVG` shares the group itself, one with it copies the
    /// variables, and one with `RFCENVG` starts an empty group.  A user
    /// process [`uproc_loaded`] makes starts with an empty group; a kernel
    /// process holds none.
    env: Option<Arc<EnvGroup>>,
    /// The last error the process's calls set, copied out by `errstr`.
    errstr: ErrStr,
}

impl Proc {
    const fn new() -> Proc {
        Proc {
            pid: 0,
            name: [0; NAME_LEN],
            args: Args::new(),
            program: ProgramFile::new(),
            state: State::Free,
            cpu: None,
            place: sched::Place::Fresh,
            parent: 0,
            entry: None,
            user_entry: None,
            is_spent: false,
            turn: 0,
            times: Times { own: Spent::NONE, children: Spent::NONE },
            made_at: 0,
            user_state: None,
            dying: false,
            broken_number: 0,
            stops: stop::Stops::NONE,
            notes: None,
            note_group: 0,
            user: User::FIRST,
            is_closed: false,
            reason: DeathReason::new(),
            wait_rendez: crate::sleep::Rendez::new(),
            timeout: None,
            wait: Wait::Uninterrupted,
            sleep_point: None,
            is_word_woken: false,
            qnext: 0,
            fp: FpState::new(),
            stack: None,
            has_registers: false,
            space: None,
            membership: Membership::Full,
            thread_stack: None,
            file: None,
            fdg: None,
            cwd: None,
            ns: None,
            env: None,
            errstr: ErrStr::new(),
        }
    }

    /// Run `f` with the layout of its user memory, which is empty for a kernel process.  `f` takes
    /// no lock.
    fn with_layout<R>(&self, f: impl FnOnce(Layout) -> R) -> R {
        match &self.space {
            Some(space) => space.with_layout(f),
            None => f(Layout::empty()),
        }
    }

    /// Whether the process has a reason not to stay asleep.  Whoever makes this
    /// true calls [`interrupt`](crate::sleep::interrupt) in the same hold of the
    /// table lock.
    pub(crate) fn must_wake(&self) -> bool {
        self.is_dying() || self.notes.as_ref().is_some_and(|notes| notes.is_due())
    }

    /// Whether the process ends at its next way to user mode: it is marked to die, or
    /// its note handler caused it a note.
    pub(crate) fn is_dying(&self) -> bool {
        self.dying || self.notes.as_ref().is_some_and(|notes| notes.is_fatal())
    }

    /// Whether the slot holds a process that has not ended, or one that is kept after a fault.
    fn is_live(&self) -> bool {
        !matches!(self.state, State::Free | State::Dead | State::Zombie)
    }

    /// Be asleep after having been in the program, with no CPU.
    #[cfg(test)]
    pub(crate) fn be_still_for_test(&mut self) {
        (self.state, self.cpu, self.has_registers) = (State::Sleeping, None, true);
    }

    /// Make the slot of a process that has ended, and given back what it had, free.
    fn vacate(&mut self) {
        self.pid = 0;
        self.parent = 0;
        self.reason = DeathReason::new();
        self.has_registers = false;
        self.membership = Membership::Full;
        self.thread_stack = None;
        self.broken_number = 0;
        self.stops = stop::Stops::NONE;
        self.state = State::Free;
    }
}

/// What a process sleeps on.
#[derive(Clone, Copy)]
pub(crate) enum SleepPoint {
    Rendez(RendezPoint),
    Word(words::Waiter),
}

impl SleepPoint {
    pub(crate) fn new(rendez: &crate::sleep::Rendez) -> Self {
        SleepPoint::Rendez(RendezPoint(rendez))
    }
}

/// A sleep point a process sleeps on, held as a raw pointer for as
/// long as the process is blocked in the sleep.  The sleep point outlives
/// the sleep: the sleeper reached it through a reference that it holds until the
/// sleep returns.  The pointer is dereferenced only under the
/// table lock, by [`crate::sleep::wake_process`] as it wakes the sleeper.
#[derive(Clone, Copy)]
pub(crate) struct RendezPoint(*const crate::sleep::Rendez);

// SAFETY: the pointer names a sleep point that stays valid while a process
// sleeps on it, and the table is only ever touched under its lock, so the
// pointer crosses threads with the table and never races a sleep or a
// wakeup.
unsafe impl Send for RendezPoint {}

impl RendezPoint {
    /// The sleep point this stands for.
    pub(crate) const fn get(&self) -> *const crate::sleep::Rendez {
        self.0
    }
}

/// The process table and run queue, behind one interrupt-masking lock.
pub(crate) struct Table {
    next_pid: Pid,
    next_note_group: usize,
    /// The host's owner, and whether [`set_host_owner`] has named them.
    owner: User,
    has_owner: bool,
    pub(crate) procs: [Proc; NPROC],
    pub(crate) runq: sched::RunQueue,
    /// Whether each CPU found the run queue empty when it last looked, and has not been called
    /// since.  One that does not run the scheduler is never marked.
    is_idle: [bool; MAX_CPUS],
    /// The slot of the process that each CPU picked last, which it may have let go of since.
    picked: [usize; MAX_CPUS],
    /// How many [`Broken`](State::Broken) processes are kept at most: none until
    /// [`set_broken_limit`] says so.
    broken_limit: usize,
    /// The number of the next.
    next_broken: usize,
    /// How many that were kept have been freed.
    freed_broken: usize,
}

impl Table {
    const fn new() -> Table {
        Table {
            next_pid: 1,
            next_note_group: 1,
            owner: User::FIRST,
            has_owner: false,
            procs: [const { Proc::new() }; NPROC],
            runq: sched::RunQueue::new(),
            is_idle: [false; MAX_CPUS],
            picked: [0; MAX_CPUS],
            broken_limit: 0,
            next_broken: 1,
            freed_broken: 0,
        }
    }

    /// The number of a note group no process has been in.
    fn new_note_group(&mut self) -> usize {
        let group = self.next_note_group;
        self.next_note_group += 1;
        group
    }

    /// The slot of the first free process, or `None` when the table is
    /// full.
    fn free_slot(&self) -> Option<usize> {
        self.free_slot_in(NPROC)
    }

    /// The slot of the first free process among the first `places`.
    fn free_slot_in(&self, places: usize) -> Option<usize> {
        self.procs[..places].iter().position(|proc| proc.state == State::Free)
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

/// The process running on this CPU, or `None` when the scheduler itself is
/// running.  For a process this is itself, wherever it goes on: interrupts are masked, so
/// that it is not moved to another CPU after it has found the state of this one.
pub fn up() -> Option<Pid> {
    let status = crate::arch::splhi();
    let current = mach().current.load(Ordering::Relaxed);
    crate::arch::splx(status);
    if current == NO_PROCESS { None } else { Some(current) }
}

/// Whether the process `pid` has exited and given back what it had: true once it is a zombie
/// waiting to be collected, and once the slot has been freed.  A pid that
/// was never live also reports dead.
pub fn is_dead(pid: Pid) -> bool {
    TABLE.with(|table| match table.slot_of(pid) {
        None => true,
        Some(idx) => table.procs[idx].state == State::Zombie,
    })
}

/// Whether a process that has ended still has memory to give back, for a check that
/// none is lost.  [`pids`] leaves it out.
pub fn is_any_ending() -> bool {
    TABLE.with(|table| table.procs.iter().any(|proc| proc.state == State::Dead))
}

/// Whether a CPU runs a process or looks for one, for a check that none does before it may.
pub fn is_any_scheduling() -> bool {
    TABLE.with(|table| {
        table.is_idle.contains(&true) || table.procs.iter().any(|proc| proc.cpu.is_some())
    })
}

/// Whether the process `pid` is asleep, for a self-test that waits until
/// another process has blocked.
pub fn is_asleep(pid: Pid) -> bool {
    TABLE.with(|table| {
        table.slot_of(pid).is_some_and(|idx| table.procs[idx].state == State::Sleeping)
    })
}

/// Run `f` with the layout of the user memory of the process running on this CPU, under
/// the table lock: what the checked user memory access in [`crate::umem`] validates
/// ranges against.  That of a kernel process is empty.  Panics when no process runs.
pub fn with_layout<R>(f: impl FnOnce(Layout) -> R) -> R {
    let me = up().expect("with_layout: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("with_layout: process has no slot");
        table.procs[idx].with_layout(f)
    })
}

/// The address space of the process running on this CPU, a copy taken under
/// the table lock.  A kernel process holds none, so `None` comes back for it.  Panics when no
/// process runs.
pub fn current_aspace() -> Option<AddrSpace> {
    let me = up().expect("current_aspace: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_aspace: process has no slot");
        table.procs[idx].space.as_ref().map(|space| space.aspace())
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

/// The name-space group of the process running on this CPU, a copy of the
/// `Arc` taken under the table lock.  Panics when no process runs, or when
/// the one that does is a kernel process, which has no group: every user
/// process holds one until it ends.
pub fn current_ns() -> Arc<crate::namespace::Nspace> {
    let me = up().expect("current_ns: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_ns: process has no slot");
        table.procs[idx].ns.clone()
    })
    .expect("current_ns: process has no name-space group")
}

/// The environment group of the process running on this CPU, a copy of the
/// `Arc` taken under the table lock.  Panics when no process runs, or when the
/// one that does is a kernel process, which has no group.
pub fn current_env() -> Arc<EnvGroup> {
    let me = up().expect("current_env: no process to read");
    with_table(|table| {
        let idx = table.slot_of(me).expect("current_env: process has no slot");
        table.procs[idx].env.clone()
    })
    .expect("current_env: process has no environment group")
}

/// Set the current directory of the process running on this CPU to `cwd`,
/// in one hold of the table lock: the `chdir` call does this once the new
/// directory's Chan is made.  The directory the process left goes with
/// the slot's old reference out and drops after the lock is released, as
/// [`close_files`](exit::close_files) does, because a Chan's drop closes
/// its device and may sleep.  Panics when no process runs.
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
/// queue, pids starting again at one, and each CPU with no current
/// process, no reschedule marked due, and no ticks counted.  What the processes
/// left held drops after the hold.
#[cfg(test)]
pub(crate) fn reset_for_test() {
    let mut left = TABLE.with(|table| core::mem::replace(table, Table::new()));
    crate::mach::reset_for_test();
    crate::arch::forget_test_interrupts();
    tests::forget_picks();
    left.procs.iter_mut().filter_map(|proc| proc.space.take()).for_each(space::forget_for_test);
    drop(left);
}

/// Make a user process with an empty descriptor group and make it this CPU's
/// running one, returning the group.
#[cfg(test)]
pub(crate) fn run_for_test(name: &str) -> Arc<FdGroup> {
    let group = FdGroup::shared().expect("there is memory");
    let aspace = crate::arch::aspace_make().expect("a space");
    let pid = uproc(name, aspace, Segments::new(), 0, 0, Some(Arc::clone(&group)));
    mach().current.store(pid, Ordering::Relaxed);
    group
}

/// Have `call` be the one that the live process `pid` was stopped at.
#[cfg(test)]
pub(crate) fn set_call_for_test(pid: Pid, call: Call) {
    info::with_live(pid, |proc| {
        proc.stops.call = Some(call);
        Ok(())
    })
    .expect("it lives");
}

/// Give the running process `segments`.
#[cfg(test)]
pub(crate) fn set_segments_for_test(segments: Segments) {
    let me = up().expect("a process");
    set_segments_of_for_test(me, segments);
}

/// Give the process `pid` the segments `segments`.
#[cfg(test)]
pub(crate) fn set_segments_of_for_test(pid: Pid, segments: Segments) {
    let set = |proc: &mut Proc| {
        let space = proc.space.as_ref().expect("a space");
        space.layout.with_leaf(|contents| contents.segments = segments);
        Ok(())
    };
    info::with_live(pid, set).expect("it lives");
}

/// Have the CPU `cpu`, or none, have the process `pid`.
#[cfg(test)]
pub(crate) fn set_cpu_for_test(pid: Pid, cpu: Option<usize>) {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("it has a slot");
        table.procs[idx].cpu = cpu;
        if let Some(cpu) = cpu {
            table.picked[cpu] = idx;
        }
    });
}

/// Have the process `pid` run the program in `file`.
#[cfg(test)]
pub(crate) fn set_file_for_test(pid: Pid, file: Arc<Chan>) {
    let before = with_table(|table| {
        let idx = table.slot_of(pid).expect("it has a slot");
        table.procs[idx].file.replace(file)
    });
    drop(before);
}

/// A space with nothing in it.
#[cfg(test)]
pub(crate) fn new_space_for_test() -> Arc<Space> {
    let aspace = crate::arch::aspace_make().expect("a space");
    Space::new(aspace, Segments::new(), None).expect("there is memory")
}

/// Make a user process that enters at `entry` with the stack pointer `sp`, without text or
/// arguments, as [`uproc_loaded`] does.
#[cfg(test)]
pub(crate) fn uproc(
    name: &str,
    aspace: AddrSpace,
    segments: Segments,
    entry: usize,
    sp: usize,
    fdg: Option<Arc<FdGroup>>,
) -> Pid {
    let args = Args::new();
    let space = Space::new(aspace, segments, None).expect("there is memory");
    let loaded = Loaded { space, file: None, entry, sp, argc: 0, argv: 0, args };
    uproc_loaded(name, loaded, fdg)
}

/// Have the running process run the program `path`, which held `edition`, and be called `name`.
#[cfg(test)]
pub(crate) fn set_program_for_test(path: &[u8], edition: Option<text::Edition>, name: &[u8]) {
    let set = |proc: &mut Proc| {
        proc.program.set(path, edition);
        proc.name = [0; NAME_LEN];
        proc.name[..name.len()].copy_from_slice(name);
        Ok(())
    };
    info::with_live(up().expect("a process"), set).expect("it lives");
}

/// The program that the process `pid` runs.
#[cfg(test)]
pub(crate) fn path_for_test(pid: Pid) -> std::vec::Vec<u8> {
    info::with_live(pid, |proc| Ok(proc.program.path().to_vec())).expect("it lives")
}

/// What the file of that program held, as a record of a crash has it.
#[cfg(test)]
pub(crate) fn edition_for_test(pid: Pid) -> Option<std::string::String> {
    let edition = info::with_live(pid, |proc| Ok(proc.program.edition())).expect("it lives");
    edition.map(|edition| std::string::ToString::to_string(&edition))
}

/// The segments of the running process.
#[cfg(test)]
pub(crate) fn segments_for_test() -> Segments {
    current_space().expect("a space").with_layout(|layout| *layout.own())
}

/// Give the running process a hold on `text`, which its space maps.
#[cfg(test)]
pub(crate) fn set_text_for_test(text: text::Hold) {
    let space = current_space().expect("a space");
    let old = space.layout.with_leaf(|contents| contents.text.replace(text));
    drop(old);
}

/// Unmap the text of the running process, and let go of it and of its file.
#[cfg(test)]
pub(crate) fn end_program_for_test() {
    let me = up().expect("a process");
    let file = info::with_live(me, |proc| Ok(proc.file.take())).expect("it lives");
    current_space().expect("a space").drop_text();
    drop(file);
}

/// End the process `pid`, which need not run, and do what the scheduler does then: a
/// child of a live process waits to be collected after that.
#[cfg(test)]
pub(crate) fn end_for_test(pid: Pid) {
    exit::close_files(pid);
    with_table(|table| exit::die(table, pid, DeathReason::new()));
    sched::after_switch(pid, crate::arch::splhi());
    if let Some(own) = up().filter(|&me| me != pid).and_then(|_| current_aspace()) {
        crate::arch::aspace_switch(own);
    }
}

/// Mark the live process `pid` to die as [`kill`] does, a kernel process too, for
/// a test whose processes have no user memory.
#[cfg(test)]
pub(crate) fn kill_for_test(pid: Pid) {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("the process lives");
        exit::mark_to_die(table, idx, DeathReason::from_bytes(b"killed"));
    })
}

/// Have the process `pid` stop, which must have a reason to, after an exec if `is_new`, and no
/// CPU have it.
#[cfg(test)]
pub(crate) fn stop_for_test(pid: Pid, is_new: bool) {
    let stops = |proc: &mut Proc| {
        proc.has_registers = !is_new;
        assert!(stop::is_to_stop(proc), "it goes on");
        Ok(())
    };
    info::with_live(pid, stops).expect("it lives");
}

/// Have the running process count as one that waits for the process `pid`.
#[cfg(test)]
pub(crate) fn wait_for_test(pid: Pid) {
    let me = up().expect("a process");
    info::with_live(pid, |proc| {
        proc.stops.waiter = me;
        Ok(())
    })
    .expect("it lives");
}

/// Take back a [`kill_for_test`], for a test that goes on as the same process.
#[cfg(test)]
pub(crate) fn revive_for_test(pid: Pid) {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("the process lives");
        table.procs[idx].dying = false;
    })
}

/// Whether a sleep of the running process that is as `wait` says must end.
#[cfg(test)]
pub(crate) fn is_over_for_test(wait: Wait) -> bool {
    with_table(|table| wait.is_over(table, up().expect("a process")))
}

/// What the process `pid` ended with, or `None` while it lives.
#[cfg(test)]
pub(crate) fn status_for_test(pid: Pid) -> Option<std::string::String> {
    with_table(|table| {
        let proc = &table.procs[table.slot_of(pid).expect("it has a slot")];
        (!proc.is_live()).then(|| proc.reason.as_str().into())
    })
}

/// Have the process `pid` give up its files and notes, as one that ends does first.
#[cfg(test)]
pub(crate) fn close_files_for_test(pid: Pid) {
    exit::close_files(pid);
}

/// Whether a note waits for the live process `pid`.
#[cfg(test)]
pub(crate) fn has_note_for_test(pid: Pid) -> bool {
    let is_due = |proc: &mut Proc| Ok(proc.notes.as_ref().is_some_and(|notes| notes.is_due()));
    info::with_live(pid, is_due).expect("the process lives")
}

/// Forget the notes that wait for the live process `pid`.
#[cfg(test)]
pub(crate) fn take_notes_for_test(pid: Pid) {
    let new = note::Notes::new().expect("there is memory");
    let old = info::with_live(pid, |proc| Ok(proc.notes.replace(new))).expect("it lives");
    drop(old);
}

/// Whether [`kill`] has marked the live process `pid` to die.
#[cfg(test)]
pub(crate) fn is_killed_for_test(pid: Pid) -> bool {
    info::with_live(pid, |proc| Ok(proc.dying)).expect("the process lives")
}

#[cfg(test)]
pub(crate) mod tests;
