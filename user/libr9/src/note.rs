//! Notes: short strings that are sent to a process, which handles them or ends.
//!
//! With no handler a note ends the program, with the note as its status and what is
//! buffered lost.  [`on_note`] adds a handler.  The kernel runs it on the program's
//! own stack in the middle of whatever the program does, so for the program it is as
//! if a call to it were put between any two instructions:
//!
//! - It may set and read atomics, make system calls, send the program another
//!   [`alarm`](crate::alarm), and end the program with [`exits`](crate::exits).
//!   What is buffered is written then, unless the program was changing that.
//! - It must not allocate or free memory, print, call [`exec`](crate::exec), or use [`Output`](crate::Output),
//!   [`report`](crate::report) or [`fork`](crate::fork), whose state may be half
//!   changed.  Doing so ends the program, with a line on descriptor 2 that says so.
//! - It may use floating point and vectors: the kernel keeps what the program has in
//!   those registers, and the handler starts with them zero.
//! - Notes that come while it runs wait until it is done, but one that it causes itself,
//!   by a write to a closed pipe, ends the program.
//!
//! A system call that a note interrupts fails with `interrupted`, and the program goes
//! on from there.  A write of [`Output`](crate::Output), [`print`](crate::print()) or
//! [`File::write`](crate::File::write) is tried again then, and loses and repeats
//! nothing.  A read of [`File`](crate::File) or [`Input`](crate::Input) is not: it gives
//! the error, so that a shell can give up its line for an `interrupt`.  An exec forgets
//! the handlers, and a fork keeps them.

use core::sync::atomic::{AtomicBool, AtomicPtr, Ordering};

use crate::error::Line;
use crate::{Error, NCONT, NDFLT, print_now, syscall};

/// The most handlers a program has.
const NHANDLER: usize = 8;

/// What handles notes: given the text, it returns whether it dealt with the note.
pub type Handler = fn(&str) -> bool;

/// The handlers, each a [`Handler`], and null where there is none.
static HANDLERS: [AtomicPtr<()>; NHANDLER] =
    [const { AtomicPtr::new(core::ptr::null_mut()) }; NHANDLER];

/// Whether the handlers run now.
static IS_HANDLING: AtomicBool = AtomicBool::new(false);

/// Have `handler` given each note from now on.  Every handler gets every note, in the
/// order they were added, and when none has dealt with it the program ends as if there
/// were no handlers.  Returns false when there are 8 already.
#[must_use]
pub fn on_note(handler: Handler) -> bool {
    let Some(slot) = HANDLERS.iter().find(|slot| slot.load(Ordering::Relaxed).is_null()) else {
        return false;
    };
    slot.store(handler as *mut (), Ordering::Relaxed);
    syscall::notify(Some(enter));
    true
}

/// Where the kernel enters with the address of a note and its length.  The text is on
/// the stack above this function's frame, and stays there until the end.
extern "C" fn enter(text: *const u8, len: usize) -> ! {
    IS_HANDLING.store(true, Ordering::Relaxed);
    // SAFETY: the kernel put the text there, for the handler alone.
    let text = unsafe { core::slice::from_raw_parts(text, len) };
    let text = core::str::from_utf8(text).unwrap_or("");
    let mut is_done = false;
    for slot in &HANDLERS {
        let handler = slot.load(Ordering::Relaxed);
        if !handler.is_null() {
            // SAFETY: only `on_note` writes the list, and it writes a `Handler`.
            let handler = unsafe { core::mem::transmute::<*mut (), Handler>(handler) };
            is_done |= handler(text);
        }
    }
    IS_HANDLING.store(false, Ordering::Relaxed);
    syscall::noted(if is_done { NCONT } else { NDFLT });
    syscall::exits("noted failed")
}

/// How long the last words of a program that aborts may take, and how long each write that is
/// left may after that, in milliseconds.
const LAST_WORDS_MS: u64 = 1000;
const OVERDUE_MS: u64 = 100;

/// Whether the last words have taken too long.
static IS_OVERDUE: AtomicBool = AtomicBool::new(false);

/// Have no note end the program or its handlers run from now on, and have writes that wait
/// fail after a while, for a program that aborts.  In a note handler this does nothing: the
/// kernel holds notes back until that is done, and it never is.
pub(crate) fn begin_last_words() {
    syscall::notify(Some(enter_in_last_words));
    syscall::alarm(LAST_WORDS_MS);
}

/// Whether a write that a note interrupted, or one not begun, is to be given up.
pub(crate) fn is_overdue() -> bool {
    IS_OVERDUE.load(Ordering::Relaxed)
}

/// Where the kernel enters with a note while the program aborts.  The alarm is set again each
/// time, since it can come just before a write that then waits.
extern "C" fn enter_in_last_words(text: *const u8, len: usize) -> ! {
    // SAFETY: the kernel put the text there, for the handler alone.
    if unsafe { core::slice::from_raw_parts(text, len) } == b"alarm" {
        IS_OVERDUE.store(true, Ordering::Relaxed);
        syscall::alarm(OVERDUE_MS);
    }
    syscall::noted(NCONT);
    syscall::trap_panic()
}

/// End the program, saying that a note handler did what it `cannot`, when one runs.
pub(crate) fn refuse_in_handler(cannot: &'static str) {
    if IS_HANDLING.load(Ordering::Relaxed) {
        let _ = print_now(2, format_args!("{}\n", Line("note handler", Error::from(cannot))));
        syscall::exits(cannot)
    }
}
