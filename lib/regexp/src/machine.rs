//! Running a program over a text.
//!
//! A thread is one way to have matched the text so far: the instruction that is to
//! take the next character, and the slots.  All threads are kept side by side, in the
//! order they are preferred: by where they started, and then as the forks say.  When
//! two come to one instruction at one offset the first is kept, since whatever
//! follows is the same for both.  So there are never more threads than instructions.
//!
//! A program that is backward is run from the end of the text to its start.  It takes the
//! character before the offset, and is made so that it comes to the end of each part first.

use alloc::vec::Vec;
use core::ops::Range;

use crate::compile::{Op, Program};
use crate::rune::{Cased, decode, decode_last};
use crate::scout::Scout;
use crate::{Error, Match, SLOTS, UNSET};

/// The work that following one instruction is, or having one thread at a character, with a
/// character that the scout passes over as the unit.
const VISIT: u64 = 4;

type Slots = [usize; SLOTS];

/// What a search works in.  It is as large as any search with the program needs.
pub struct Machine {
    now: Threads,
    next: Threads,
    reached: Reached,
    scout: Option<Scout>,
}

/// The threads at one offset.
struct Threads {
    at: Vec<u32>,
    /// The slots of each thread, one after another.
    slots: Vec<usize>,
}

/// Which instructions a thread has come to at the offset in hand.
struct Reached {
    /// The step each instruction was last reached in.
    steps: Vec<u64>,
    step: u64,
    /// What is still to be followed.
    todo: Vec<Todo>,
    /// The instructions that were followed since the work was counted.
    visits: u64,
    /// Whether the text goes on in its last line after the end that is given.
    is_cut: bool,
}

#[derive(Clone, Copy)]
enum Todo {
    /// Go on at an instruction.
    Follow(u32),
    /// Put back what was in a slot before it was set.
    Restore(u8, usize),
}

impl Machine {
    /// A machine for `program`.
    pub fn new(program: &Program) -> Result<Machine, Error> {
        let len = program.code.len();
        let takers = program.code.iter().filter(|instruction| {
            !matches!(instruction.op, Op::Start | Op::End | Op::Save(_) | Op::Fork(_) | Op::Join)
        });
        let threads = takers.count();
        let mut steps = with_room(len)?;
        steps.resize(len, 0);
        Ok(Machine {
            now: Threads::new(threads, program.slots)?,
            next: Threads::new(threads, program.slots)?,
            reached: Reached {
                steps,
                step: 0,
                todo: with_room(len + 1)?,
                visits: 0,
                is_cut: false,
            },
            scout: Scout::new(program)?,
        })
    }

    /// The match of `program` in `text` that starts at `start` or after it, or for a backward
    /// program ends there or before it.  It fails when that is more than `work`, which it takes
    /// from there.
    pub fn search(
        &mut self,
        program: &Program,
        text: &[u8],
        start: usize,
        work: &mut u64,
    ) -> Result<Option<Match>, Error> {
        self.search_in(program, text, start..text.len(), work)
    }

    /// Do as [`search`](Machine::search) for a program that isn't backward and a match that is all
    /// in `range`.  Lines start and end where they do in all of the text.
    pub fn search_in(
        &mut self,
        program: &Program,
        text: &[u8],
        range: Range<usize>,
        work: &mut u64,
    ) -> Result<Option<Match>, Error> {
        let Range { start, end } = range;
        if start > end || end > text.len() {
            return Ok(None);
        }
        let is_cut = !ends_line(program, text, end);
        let text = &text[..end];
        self.reached.is_cut = is_cut;
        let start = match &mut self.scout {
            Some(scout) => scout.find(program, text, start, is_cut, work)?,
            None => Some(start),
        };
        start.map_or(Ok(None), |start| self.run(program, text, start, work))
    }

    /// Do as [`search`](Machine::search), one character after another from `start` on.
    pub fn run(
        &mut self,
        program: &Program,
        text: &[u8],
        start: usize,
        work: &mut u64,
    ) -> Result<Option<Match>, Error> {
        let Machine { now, next, reached, .. } = self;
        let mut best: Option<Slots> = None;
        let mut offset = start;
        let is_later =
            |at: usize, than: usize| if program.is_backward { at < than } else { at > than };
        now.clear();
        reached.step += 1;
        loop {
            if best.is_none() {
                let mut slots = [UNSET; SLOTS];
                slots[0] = offset;
                reached.follow(program, program.start, text, offset, &mut slots, now);
            }
            let rune = next_rune(program, text, offset);
            let cased = rune.map(|(rune, _)| Cased::new(rune, program.fold));
            let len = rune.map_or(0, |(_, len)| len);
            let after = if program.is_backward { offset - len } else { offset + len };
            next.clear();
            reached.step += 1;
            spend(work, (reached.visits + now.at.len() as u64) * VISIT)?;
            reached.visits = 0;
            for (&at, kept) in now.at.iter().zip(now.slots.chunks_exact(program.slots)) {
                if best.is_some_and(|best| is_later(kept[0], best[0])) {
                    break;
                }
                let instruction = program.code[at as usize];
                let mut slots = [UNSET; SLOTS];
                slots[..program.slots].copy_from_slice(kept);
                if let Op::Match = instruction.op {
                    slots[1] = offset;
                    best = Some(slots);
                } else if cased.as_ref().is_some_and(|rune| takes(program, instruction.op, rune)) {
                    reached.follow(program, instruction.next, text, after, &mut slots, next);
                }
            }
            if rune.is_none() || next.at.is_empty() && best.is_some() {
                break;
            }
            core::mem::swap(now, next);
            offset = after;
        }
        Ok(best.map(|mut slots| {
            if program.is_backward {
                slots.swap(0, 1);
            }
            Match { slots }
        }))
    }
}

impl Threads {
    fn new(threads: usize, slots: usize) -> Result<Threads, Error> {
        Ok(Threads { at: with_room(threads)?, slots: with_room(threads * slots)? })
    }

    fn clear(&mut self) {
        self.at.clear();
        self.slots.clear();
    }
}

impl Reached {
    /// Go on from the instruction `at`, at `offset` in `text`, to each that
    /// takes a character, and add a thread there to `threads`, the preferred first.
    /// `slots` is left as it was.
    fn follow(
        &mut self,
        program: &Program,
        at: u32,
        text: &[u8],
        offset: usize,
        slots: &mut Slots,
        threads: &mut Threads,
    ) {
        self.todo.push(Todo::Follow(at));
        while let Some(todo) = self.todo.pop() {
            let mut at = match todo {
                Todo::Follow(at) => at,
                Todo::Restore(slot, value) => {
                    slots[usize::from(slot)] = value;
                    continue;
                }
            };
            while self.steps[at as usize] != self.step {
                self.steps[at as usize] = self.step;
                self.visits += 1;
                let instruction = program.code[at as usize];
                match instruction.op {
                    Op::Start if !starts_line(program, text, offset) => break,
                    Op::End if !ends_line(program, text, offset) => break,
                    Op::End if self.is_cut && offset == text.len() => break,
                    Op::Start | Op::End | Op::Join => at = instruction.next,
                    Op::Save(slot) => {
                        let value = core::mem::replace(&mut slots[usize::from(slot)], offset);
                        self.todo.push(Todo::Restore(slot, value));
                        at = instruction.next;
                    }
                    Op::Fork(first) => {
                        self.todo.push(Todo::Follow(instruction.next));
                        at = first;
                    }
                    Op::Rune(_) | Op::Any { .. } | Op::Class { .. } | Op::Match => {
                        threads.at.push(at);
                        threads.slots.extend_from_slice(&slots[..program.slots]);
                    }
                }
            }
        }
    }
}

/// Take `cost` from the work that may still be done.
pub fn spend(work: &mut u64, cost: u64) -> Result<(), Error> {
    *work = work.checked_sub(cost).ok_or(Error::TooSlow)?;
    Ok(())
}

/// The character that `program` takes at `offset`, and its length.
pub fn next_rune(program: &Program, text: &[u8], offset: usize) -> Option<(u32, usize)> {
    if program.is_backward { decode_last(&text[..offset]) } else { decode(&text[offset..]) }
}

/// Whether a line ends at `offset`, for one who comes from where the program does.
pub fn is_edge(program: &Program, text: &[u8], offset: usize) -> bool {
    if program.is_backward {
        ends_line(program, text, offset)
    } else {
        starts_line(program, text, offset)
    }
}

/// Whether `offset` is where a line of `text` starts.
fn starts_line(program: &Program, text: &[u8], offset: usize) -> bool {
    offset == 0 || !program.is_one_line && text.get(offset - 1) == Some(&b'\n')
}

/// Whether `offset` is where a line of `text` ends, before its newline if it has one.
fn ends_line(program: &Program, text: &[u8], offset: usize) -> bool {
    text.get(offset).is_none_or(|&byte| byte == b'\n' && !program.is_one_line)
}

/// Whether the instruction `op` takes `rune`.
pub fn takes(program: &Program, op: Op, rune: &Cased) -> bool {
    let is_newline = rune.rune == u32::from(b'\n');
    match op {
        Op::Rune(wanted) => wanted == rune.lower,
        Op::Any { newline } => newline || !is_newline,
        Op::Class { from, to, negated } => {
            let is_in = program.ranges[from as usize..to as usize].iter().any(|&(low, high)| {
                [rune.rune, rune.lower, rune.upper].iter().any(|c| (low..=high).contains(c))
            });
            if negated { !is_in && (!is_newline || program.is_one_line) } else { is_in }
        }
        _ => false,
    }
}

/// An empty vector that `len` items fit in.
pub fn with_room<T>(len: usize) -> Result<Vec<T>, Error> {
    let mut items = Vec::new();
    items.try_reserve_exact(len).map_err(|_| Error::NoMemory)?;
    Ok(items)
}
