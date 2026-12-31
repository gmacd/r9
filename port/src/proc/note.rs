//! Notes, after Plan 9's `notify(2)`: short strings sent to a process, which
//! handles them or dies of them, and the alarm clock that sends one.
//!
//! What a process has for notes is one [`Notes`], in the heap and made with the
//! process, so sending a note allocates nothing.  Everything here is read and
//! changed in holds of the process table lock, which masks interrupts and is the
//! only lock taken, so a note can be sent from an interrupt handler, as the clock
//! tick does with `alarm`.
//!
//! # Sending
//!
//! [`post`] and its like queue the note and call [`interrupt`](crate::sleep::interrupt)
//! in one hold.  A note is due when it is queued and no handler runs.  That is a
//! reason not to stay asleep, as [`Proc::must_wake`] says, and only the process
//! itself ends it, on its way to user mode, so the whole call unwinds.  A note for a
//! kernel process is refused with [`ERR_PERM`], and one for a process that has ended,
//! is ending, or is marked to die with [`ERR_GONE`].  A process that ends gives its
//! [`Notes`] up first, and its alarm with them.
//!
//! An alarm that finds the queue full stays set, so the next tick tries again.
//!
//! A note that the process itself causes, by a write to a closed pipe, is sent with
//! [`post_own`].  While a handler runs that note cannot wait: the handler would be
//! called for it again and again, each time causing the next.  It is kept as the end of
//! the process instead, which counts as a mark to die from then on and is carried out
//! at the next way to user mode, with the note as the status.
//!
//! # Delivery
//!
//! A note is delivered by the process it is for, never by the sender, in
//! [`before_user`].  Every way to user mode goes through that with interrupts masked
//! until user mode is entered.  A process that is in user mode when the note comes
//! gets it at its next system call or interrupt.  The next clock tick of the CPU it runs on
//! bounds the delay.  A process that has not run yet is the same, but one with no handler ends
//! there.
//!
//! With no handler the process ends, with the note as its status.  With one, the
//! machine keeps the whole user context in [`Notes`] and has the return
//! go to the handler, on the user stack, with the address and length of the text,
//! which is put below the stack pointer.  Then:
//!
//! - The kept context is the frame the return would have restored.  A call has put
//!   its result there by then, so the program finds the `interrupted` error of its
//!   call after the handler, and its error string, which is kept too.
//! - The floating-point and vector registers are kept and put back with it.
//! - [`noted`] restores that copy.  The handler is given no address of it, and
//!   nothing in it is read from user memory, so a program cannot give itself a
//!   processor state.  The handler starts with the state every program starts with.
//! - The text is copied out with the checks of [`crate::umem`].  A stack that is no
//!   memory of the process ends it, and so does a handler at a bad address, by
//!   the fault it takes in user mode.
//!
//! While the handler runs, notes are queued and are not due, so they do not end its
//! sleeps, and a kill does.  Those that wait are delivered when it is done, one at a
//! time, on the way out of [`noted`].  A fault in the handler ends the process as any
//! does.
//!
//! A child of a fork has the handler and no notes.  When the fork was made in a
//! handler, the child is in it too, with a copy of what it interrupted.  An exec drops
//! the handler, one that is running too, and keeps the notes and the alarm.

use alloc::boxed::Box;

use super::stop::Trace;
use super::*;
use crate::arch::{self, FpState, UserContext};
use crate::dev::{ERR_BADARG, ERR_NOMEM, ERR_PERM};

/// The number of notes that wait for a process at most.
pub const NNOTE: usize = 5;

/// The error string for a note to a process that has [`NNOTE`] waiting.
pub const ERR_FULL: &str = "note queue full";

/// The most bytes a note is made of.  A longer write would come in several, each of
/// them a note.
const SOURCE_LEN: usize = 4 * NOTE_LEN;

/// The error string for a note that is empty, far too long, or not text.
pub const ERR_BADNOTE: &str = "bad note";

/// The error string for a [`noted`] with no handler running.
pub const ERR_NOT_HANDLING: &str = "no note is being handled";

/// What a stack pointer is a multiple of.
const STACK_ALIGN: usize = 16;

/// A number of nanoseconds.
const MILLISECOND: u64 = 1_000_000;

/// The note a write on a pipe nobody reads sends the writer.
pub const CLOSED_PIPE: Note = Note::of(NOTE_CLOSED_PIPE);

/// The note the interrupt key of the console sends.
pub const INTERRUPT: Note = Note::of("interrupt");

/// The note the alarm clock sends.
const ALARM_NOTE: Note = Note::of("alarm");

/// The text of a note, of 1 to [`NOTE_LEN`] bytes.
#[derive(Clone, Copy)]
pub struct Note {
    bytes: [u8; NOTE_LEN],
    len: u8,
}

impl Note {
    const EMPTY: Note = Note { bytes: [0; NOTE_LEN], len: 0 };

    /// The note `text`, which must fit.
    const fn of(text: &str) -> Note {
        let mut note = Note::EMPTY;
        let (head, _) = note.bytes.split_at_mut(text.len());
        head.copy_from_slice(text.as_bytes());
        note.len = text.len() as u8;
        note
    }

    /// The note in `bytes`, which ends at a NUL or with them, and is cut to
    /// [`NOTE_LEN`] bytes, at a whole character.  More than [`SOURCE_LEN`] bytes are no
    /// note.
    pub fn new(bytes: &[u8]) -> crate::Result<Note> {
        let end = bytes.iter().position(|&byte| byte == 0).unwrap_or(bytes.len());
        match core::str::from_utf8(&bytes[..end]) {
            Ok(text) if !text.is_empty() && bytes.len() <= SOURCE_LEN => {
                Ok(Note::of(&text[..text.floor_char_boundary(NOTE_LEN)]))
            }
            _ => Err(ERR_BADNOTE),
        }
    }

    /// The text up to its first newline.
    pub fn first_line(&self) -> &str {
        let text = core::str::from_utf8(self.as_bytes()).unwrap_or("");
        text.lines().next().unwrap_or("")
    }

    fn as_bytes(&self) -> &[u8] {
        &self.bytes[..self.len as usize]
    }

    /// The status of a process that dies of the note, cut at a whole character when
    /// the note is longer than a status.
    fn reason(&self) -> DeathReason {
        DeathReason::from_bytes(self.as_bytes())
    }
}

/// What a user process has for notes: the address of its handler or 0, the notes that
/// wait, the oldest first, and the time its alarm goes off.  While the handler runs
/// there are also the note it was given, and the user context and the error string to
/// go back to, and the note it caused itself, which ends the process.
pub(crate) struct Notes {
    handler: usize,
    waiting: [Note; NNOTE],
    count: usize,
    alarm: Option<u64>,
    is_handling: bool,
    current: Note,
    context: UserContext,
    fp: FpState,
    errstr: ErrStr,
    fatal: Option<Note>,
}

impl Notes {
    /// No handler, no notes and no alarm.
    #[inline(never)]
    pub(super) fn new() -> crate::Result<Box<Notes>> {
        let mut new = Box::try_new_uninit().map_err(|_| ERR_NOMEM)?;
        new.write(Notes {
            handler: 0,
            waiting: [Note::EMPTY; NNOTE],
            count: 0,
            alarm: None,
            is_handling: false,
            current: Note::EMPTY,
            context: UserContext::empty(),
            fp: FpState::new(),
            errstr: ErrStr::new(),
            fatal: None,
        });
        // SAFETY: the whole of it has just been written.
        Ok(unsafe { new.assume_init() })
    }

    /// Take over the handler of a process that this one joins, but none that runs.
    pub(super) fn inherit_handler(&mut self, parent: &Notes) {
        self.handler = parent.handler;
    }

    /// Take over from the process that forks what its child has too.
    pub(super) fn inherit(&mut self, parent: &Notes) {
        self.handler = parent.handler;
        self.is_handling = parent.is_handling;
        self.current = parent.current;
        self.context = parent.context;
        self.fp = parent.fp;
        self.errstr = parent.errstr;
    }

    /// Be in the handler at `at`.
    #[cfg(test)]
    pub(super) fn handle_for_test(&mut self, at: usize) {
        (self.handler, self.is_handling) = (at, true);
    }

    /// The handler, and whether it runs.
    #[cfg(test)]
    pub(super) fn handler_for_test(&self) -> (usize, bool) {
        (self.handler, self.is_handling)
    }

    /// Forget the handler, for an exec.
    pub(super) fn forget_handler(&mut self) {
        self.handler = 0;
        self.is_handling = false;
    }

    /// Whether a note is to be delivered.
    pub(super) fn is_due(&self) -> bool {
        self.count > 0 && !self.is_handling
    }

    /// The oldest of the notes that wait.
    pub(super) fn oldest(&self) -> Option<Note> {
        self.waiting[..self.count].first().copied()
    }

    /// Where the program was that a handler has interrupted, or `None` when none runs.
    pub(super) fn interrupted(&self) -> Option<arch::Links> {
        self.is_handling.then(|| arch::kept_links(&self.context))
    }

    /// Whether the process caused itself a note that ends it.
    pub(super) fn is_fatal(&self) -> bool {
        self.fatal.is_some()
    }

    /// Put `note` after those that wait.
    fn push(&mut self, note: &Note) -> crate::Result<()> {
        *self.waiting.get_mut(self.count).ok_or(ERR_FULL)? = *note;
        self.count += 1;
        Ok(())
    }

    /// Take the oldest of the notes that wait, of which there must be one.
    fn take(&mut self) -> Note {
        let note = self.waiting[0];
        self.waiting.copy_within(1..self.count, 0);
        self.count -= 1;
        note
    }
}

/// Run `f` with the running process.  This holds the table lock.
pub(super) fn with_me<R>(f: impl FnOnce(&mut Proc) -> R) -> R {
    let me = up().expect("note: no process runs");
    with_table(|table| {
        let idx = table.slot_of(me).expect("note: process has no slot");
        f(&mut table.procs[idx])
    })
}

/// Send `note` to the process in the slot `idx`, and end its sleep.
fn post_in(table: &mut Table, idx: usize, note: &Note) -> crate::Result<()> {
    let proc = &mut table.procs[idx];
    if !proc.is_live() || proc.is_dying() {
        return Err(ERR_GONE);
    }
    if proc.space.is_none() {
        return Err(ERR_PERM);
    }
    proc.notes.as_mut().ok_or(ERR_GONE)?.push(note)?;
    crate::sleep::interrupt(table, idx);
    Ok(())
}

/// The slot of the live process `pid`.
fn live_slot(table: &Table, pid: Pid) -> crate::Result<usize> {
    table.procs.iter().position(|proc| proc.is_live() && proc.pid == pid).ok_or(ERR_GONE)
}

/// Send `note` to the process `pid`.
pub fn post(pid: Pid, note: &Note) -> crate::Result<()> {
    with_table(|table| {
        let idx = live_slot(table, pid)?;
        post_in(table, idx, note)
    })
}

/// Send the running process `note`, which it caused itself.  When its handler runs, the
/// process ends with the note at its next way to user mode.  One whose queue is full
/// does without the note, and so does a kernel process.
pub fn post_own(note: &Note) {
    let Some(me) = up() else {
        return;
    };
    with_table(|table| {
        let idx = table.slot_of(me).expect("note: process has no slot");
        match table.procs[idx].notes.as_mut().filter(|notes| notes.is_handling) {
            Some(notes) => notes.fatal = Some(*note),
            None => drop(post_in(table, idx, note)),
        }
    })
}

/// Send `note` to every process in the note group of the process `pid` but the
/// running one, and but those that this one may not send a note to.  One whose queue is full does
/// not keep the others from it, and is what the error says then.
pub fn post_group(pid: Pid, note: &Note) -> crate::Result<()> {
    with_table(|table| {
        let sender = up().and_then(|me| table.slot_of(me));
        let group = table.procs[live_slot(table, pid)?].note_group;
        if group == 0 {
            return Err(ERR_PERM);
        }
        post_to_all(table, group, sender, note)
    })
}

/// Send `note` to every process in the note group `group`, of which there may be none,
/// for a key typed at the console.  The caller is an interrupt handler or a process that
/// types for a keyboard.  Neither counts as the sender, so a caller that is in the group
/// gets the note too.  One whose queue is full does without it.
pub fn post_to_group(group: usize, note: &Note) {
    if group != 0 {
        with_table(|table| {
            let _ = post_to_all(table, group, None, note);
        });
    }
}

/// Send `note` to every process in the note group `group`, or with the slot of a `sender` to those
/// others that it may send one to.
fn post_to_all(
    table: &mut Table,
    group: usize,
    sender: Option<usize>,
    note: &Note,
) -> crate::Result<()> {
    let mut result = Ok(());
    for idx in 0..table.procs.len() {
        let proc = &table.procs[idx];
        if proc.is_live()
            && proc.note_group == group
            && sender.is_none_or(|sender| sender != idx && user::may_control(table, sender, idx))
            && post_in(table, idx, note) == Err(ERR_FULL)
        {
            result = Err(ERR_FULL);
        }
    }
    result
}

/// The number of the note group of the live process `pid`, or 0 for a kernel process,
/// which is in none.
pub fn group(pid: Pid) -> crate::Result<usize> {
    info::with_live(pid, |proc| Ok(proc.note_group))
}

/// Have the notes of the running process go to the user address `handler`, or do
/// what they do without one when that is 0.
pub fn set_handler(handler: usize) {
    with_me(|proc| {
        if let Some(notes) = &mut proc.notes {
            notes.handler = handler;
        }
    })
}

/// Have `alarm` sent to the running process in `ms` milliseconds, or not at all when
/// that is 0, whatever was set before, and return how long that had to go, rounded up.
/// One that is overdue, since the queue is full or no tick has come, had 1 to go.
pub fn set_alarm(ms: u64) -> u64 {
    with_me(|proc| {
        let Some(notes) = &mut proc.notes else {
            return 0;
        };
        let now = arch::monotonic_ns();
        let at = now.saturating_add(ms.saturating_mul(MILLISECOND));
        let before = core::mem::replace(&mut notes.alarm, (ms > 0).then_some(at));
        before.map_or(0, |at| at.saturating_sub(now).div_ceil(MILLISECOND).max(1))
    })
}

/// Send `alarm` to the process in the slot `idx` when its alarm goes off by `now`.  One
/// that finds the queue full stays set.  The clock tick calls this.
pub(crate) fn ring(table: &mut Table, idx: usize, now: u64) {
    let alarm = table.procs[idx].notes.as_ref().and_then(|notes| notes.alarm);
    if alarm.is_some_and(|at| at <= now)
        && post_in(table, idx, &ALARM_NOTE) != Err(ERR_FULL)
        && let Some(notes) = &mut table.procs[idx].notes
    {
        notes.alarm = None;
    }
}

/// What a process on its way to user mode does.
enum Next {
    Go,
    Stop,
    End(DeathReason),
    Handle(usize, Note),
}

/// End the running process when it is marked to die, by a [`kill`] or as others in its memory end,
/// with the reason of that, or when its handler caused a note or it has one and no handler, with that;
/// and have a handler called for the oldest note, by changing `frame`, the machine's
/// handle to what the return to user mode restores.  Every way to user mode calls this
/// with interrupts masked, and keeps them masked until user mode is entered.  One that
/// restores no frame gives `None`, and the handler is called at the next that does.
/// Before a note is delivered the process stops, if a debugger wants that, as
/// [`stop`](super::stop) says, which needs the frame too, and goes on here when it is started.
/// One that is to go on for one instruction has its return trap after that, and for one that is
/// traced this CPU keeps that its next call is to [stop](super::calls).
/// One that is to stop before its first instruction has no frame to stop with yet, so an interrupt
/// awaits it there.
/// From here on, time is the program's, and what is at the top of the kernel stack when the
/// process next sleeps is its registers.
/// The caller holds no lock, and nothing on its stack that must be released, as
/// [`user_died`] says.
pub fn before_user(frame: Option<usize>) {
    if up().is_none() {
        return;
    }
    let (next, steps, traces, is_to_stop) = loop {
        match with_me(|proc| {
            let next = next_step(proc, frame.is_some());
            (next, proc.stops.steps, proc.stops.trace == Trace::ToEntry, proc.stops.is_asked)
        }) {
            (Next::Stop, ..) => sched(),
            next => break next,
        }
    };
    match (next, frame) {
        (Next::End(reason), _) => user_died(reason),
        (Next::Handle(handler, note), Some(frame)) => enter_handler(frame, handler, &note),
        _ => {}
    }
    if frame.is_none() && is_to_stop {
        arch::interrupt_cpu(mach().cpu);
    }
    mach().traces.store(traces, Ordering::Relaxed);
    times::leave_kernel();
    if steps {
        arch::step_user();
    }
}

/// What the running process `proc` does on its way to user mode, for which it has a frame or
/// not.  To stop, it is marked as stopped already.
fn next_step(proc: &mut Proc, has_frame: bool) -> Next {
    if proc.dying {
        return Next::End(proc.reason);
    }
    if let Some(note) = proc.notes.as_mut().and_then(|notes| notes.fatal.take()) {
        return Next::End(note.reason());
    }
    if has_frame && stop::is_to_stop(proc) {
        return Next::Stop;
    }
    proc.has_registers = true;
    (proc.stops.passes_note, proc.stops.call) = (false, None);
    match proc.notes.as_mut().filter(|notes| notes.is_due()) {
        Some(notes) if notes.handler == 0 => Next::End(notes.take().reason()),
        Some(notes) if has_frame => Next::Handle(notes.handler, notes.take()),
        _ => Next::Go,
    }
}

/// Have the return to user mode that restores `frame` go to `handler` with `note`.
fn enter_handler(frame: usize, handler: usize, note: &Note) {
    let sp = arch::user_sp(frame);
    if !sp.is_multiple_of(STACK_ALIGN) {
        user_died(DeathReason::from_bytes(b"sys: odd stack"));
    }
    let text = note.as_bytes();
    let at = sp.wrapping_sub(text.len()) & !(STACK_ALIGN - 1);
    match crate::umem::copy_out(at, text) {
        Ok(()) => {}
        Err(crate::dev::ERR_NOMEM) => user_died(DeathReason::from_bytes(b"sys: out of memory")),
        Err(_) => user_died(DeathReason::from_bytes(b"sys: bad address")),
    }
    with_me(|proc| {
        let notes = proc.notes.as_mut().expect("note: a running process has its notes");
        notes.is_handling = true;
        notes.current = *note;
        notes.errstr = proc.errstr;
        arch::note_enter(frame, &mut notes.context, handler, at, text.len());
        arch::fp_save(&mut notes.fp);
        arch::fp_clear();
    });
}

/// End the handler of the running process as `how` says: with [`NCONT`], by putting
/// back what it interrupted into `frame`, the machine's handle to the frame of this
/// call, and returning the value the call must leave as its result; with [`NDFLT`], by
/// ending the process with the note.
pub fn noted(how: u64, frame: usize) -> crate::Result<u64> {
    let ended = with_me(|proc| {
        let notes = proc.notes.as_mut().filter(|notes| notes.is_handling);
        let notes = notes.ok_or(ERR_NOT_HANDLING)?;
        match how {
            NCONT => {
                notes.is_handling = false;
                proc.errstr = notes.errstr;
                arch::fp_load(&notes.fp);
                Ok(Ok(arch::note_leave(frame, &notes.context)))
            }
            NDFLT => Ok(Err(notes.current.reason())),
            _ => Err(ERR_BADARG),
        }
    })?;
    ended.or_else(|reason| user_died(reason))
}
