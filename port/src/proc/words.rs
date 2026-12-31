//! Waiting for a word of memory: [`wait_word`] and [`wake_word`], on which a program builds its
//! locks.
//!
//! A word is known by its memory and not by its address alone.  In shared memory that is the memory
//! and the place in it, so programs that have it at different addresses meet.  In all other it is
//! the space and the address, so those that share a space meet, and a parent and its child after a
//! copy don't.  The physical page is no part of it, since a write after a fork gives the word
//! another.
//!
//! No wakeup is lost:
//!
//! - The one that waits reads the word and falls asleep in one hold of the table lock.  Who wakes
//!   has changed the word before, and takes the same lock.  So either the change is seen, or the
//!   sleeper is found.
//! - The word is read under the lock, where nothing can be waited for.  When its page isn't there,
//!   which is so for a moment while a neighbour's write moves it, the lock is let go, the page
//!   is waited for, and all begins again.
//! - A sleeper's [`Waiter`] is in its table slot, and [`wake_process`] takes it out in the hold
//!   that makes the process ready, whatever ends the sleep.  A note, a kill and the deadline do
//!   that in the hold in which they come.  So a wakeup never goes to one that is dying or has given
//!   up, and nothing stays of one that ended.
//! - One that a wakeup took off its sleep says so, though a note or the deadline has come since.

use super::*;
use crate::arch::{is_user_page, monotonic_ns};
use crate::dev::{ERR_BADADDR, ERR_INTERRUPTED};
use crate::shared::SharedId;
use crate::sleep::{has_passed, sleep_process, wake_process};
use crate::umem;
use core::sync::atomic::AtomicU64;

/// How a wait for a word ended.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Waited {
    /// By a wakeup, or for no reason.
    Woken,
    /// The word was another before it began.
    Changed,
    TimedOut,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Memory {
    Space(SpaceId),
    Shared(SharedId),
}

/// A word in some memory, and where it is there.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Word {
    memory: Memory,
    at: usize,
}

/// One that waits for a word.  The one with the lowest turn came first.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Waiter {
    word: Word,
    turn: u64,
}

static NEXT_TURN: AtomicU64 = AtomicU64::new(0);

/// What one hold of the table lock did for a wait.
enum Begun {
    Asleep,
    Over(crate::Result<Waited>),
    /// The word could not be read, because of a fault at this address.
    Fault(usize),
}

/// The word at `addr` in the running process.
fn word_at(addr: usize) -> crate::Result<Word> {
    let space = current_space().ok_or(ERR_BADADDR)?;
    Ok(match space.with_layout(|layout| layout.memory_at(addr))? {
        Some((shared, at)) => Word { memory: Memory::Shared(shared), at },
        None => Word { memory: Memory::Space(space.number()), at: addr },
    })
}

fn check_aligned(addr: usize) -> crate::Result<()> {
    if addr.is_multiple_of(size_of::<u32>()) { Ok(()) } else { Err(ERR_BADADDR) }
}

/// Sleep while the word at `addr` is `old`, until a [`wake_word`] or, unless that is [`u64::MAX`],
/// the time `deadline` of the monotonic clock.  A deadline that has passed only tests the word.  A
/// wait can also end for no reason, so the caller looks again.  Fails with [`ERR_BADADDR`] for an
/// address that isn't a multiple of 4, that nothing is mapped at or that is a device's, and with
/// [`ERR_INTERRUPTED`].
pub fn wait_word(addr: usize, old: u32, deadline: u64) -> crate::Result<Waited> {
    wait_while(addr, deadline, || umem::read_word(addr).map(|word| word == old))
}

/// [`wait_word`], where `is_old` reads the word, or gives the address of a fault.
pub(super) fn wait_while(
    addr: usize,
    deadline: u64,
    is_old: impl Fn() -> Result<bool, usize>,
) -> crate::Result<Waited> {
    check_aligned(addr)?;
    let pid = up().expect("wait_word: no process to wait");
    let deadline = Some(deadline).filter(|&deadline| deadline <= u64::MAX / 2);
    let is_late = || deadline.is_some_and(|deadline| has_passed(deadline, monotonic_ns()));
    loop {
        let word = word_at(addr)?;
        let begun = with_table(|table| {
            match is_old() {
                Ok(true) => {}
                Ok(false) => return Begun::Over(Ok(Waited::Changed)),
                Err(fault) => return Begun::Fault(fault),
            }
            if is_late() {
                return Begun::Over(Ok(Waited::TimedOut));
            }
            if Wait::Interruptible.is_over(table, pid) {
                return Begun::Over(Err(ERR_INTERRUPTED));
            }
            let turn = NEXT_TURN.fetch_add(1, Ordering::Relaxed);
            let point = SleepPoint::Word(Waiter { word, turn });
            sleep_process(table, pid, Wait::Interruptible, Some(point));
            let proc = running(table, pid);
            (proc.is_word_woken, proc.timeout) = (false, deadline);
            Begun::Asleep
        });
        match begun {
            Begun::Asleep => break,
            Begun::Over(ended) => return ended,
            Begun::Fault(fault) if is_user_page(fault) => {}
            Begun::Fault(_) => return Err(ERR_BADADDR),
        }
    }
    sched();
    with_table(|table| {
        if core::mem::take(&mut running(table, pid).is_word_woken) {
            Ok(Waited::Woken)
        } else if is_late() {
            Ok(Waited::TimedOut)
        } else if Wait::Interruptible.is_over(table, pid) {
            Err(ERR_INTERRUPTED)
        } else {
            Ok(Waited::Woken)
        }
    })
}

fn running(table: &mut Table, pid: Pid) -> &mut Proc {
    let idx = table.slot_of(pid).expect("wait_word: process has no slot");
    &mut table.procs[idx]
}

/// Wake those that wait for the word at `addr`, up to `count` and the first to come first, and
/// return how many.  This doesn't read the word.  An address that no memory is at wakes nobody, as
/// the memory may be gone by the last wakeup.  One that isn't a multiple of 4 fails with
/// [`ERR_BADADDR`].
pub fn wake_word(addr: usize, count: usize) -> crate::Result<usize> {
    check_aligned(addr)?;
    let Ok(word) = word_at(addr) else { return Ok(0) };
    Ok(with_table(|table| {
        let turn_of = |table: &Table, idx: usize| match &table.procs[idx] {
            Proc {
                state: State::Sleeping, sleep_point: Some(SleepPoint::Word(waiter)), ..
            } => (waiter.word == word).then_some(waiter.turn),
            _ => None,
        };
        let mut waiting = [0; NPROC];
        let mut len = 0;
        for idx in (0..NPROC).filter(|&idx| turn_of(table, idx).is_some()) {
            waiting[len] = idx as u16;
            len += 1;
        }
        let waiting = &mut waiting[..len];
        waiting.sort_unstable_by_key(|&idx| turn_of(table, idx.into()));
        let woken = &waiting[..count.min(len)];
        for &idx in woken {
            let proc = &mut table.procs[usize::from(idx)];
            (proc.is_word_woken, proc.timeout) = (true, None);
            let pid = proc.pid;
            wake_process(table, pid);
        }
        woken.len()
    }))
}
