//! Running a program over a text.
//!
//! A thread is one way to have matched the text so far: the instruction that is to
//! take the next character, and the slots.  All threads are kept side by side, in the
//! order they are preferred: by where they started, and then as the forks say.  When
//! two come to one instruction at one offset the first is kept, since whatever
//! follows is the same for both.  So there are never more threads than instructions.

use alloc::vec::Vec;

use crate::compile::{Op, Program};
use crate::rune::{Cased, decode};
use crate::{Error, Match, SLOTS, UNSET};

type Slots = [usize; SLOTS];

/// What a search works in.  It is as large as any search with the program needs.
pub struct Machine {
    now: Threads,
    next: Threads,
    reached: Reached,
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
            reached: Reached { steps, step: 0, todo: with_room(len + 1)? },
        })
    }

    /// The match of `program` in `text` that starts at `start` or after it.
    pub fn search(&mut self, program: &Program, text: &[u8], start: usize) -> Option<Match> {
        let Machine { now, next, reached } = self;
        let mut best: Option<Slots> = None;
        let mut offset = start;
        let mut rest = text.get(start..)?;
        now.clear();
        reached.step += 1;
        loop {
            if best.is_none() {
                let mut slots = [UNSET; SLOTS];
                slots[0] = offset;
                reached.follow(program, program.start, text, offset, &mut slots, now);
            }
            let rune = decode(rest);
            let cased = rune.map(|(rune, _)| Cased::new(rune, program.fold));
            let after = offset + rune.map_or(0, |(_, len)| len);
            next.clear();
            reached.step += 1;
            for (&at, kept) in now.at.iter().zip(now.slots.chunks_exact(program.slots)) {
                if best.is_some_and(|best| best[0] < kept[0]) {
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
            let Some((_, len)) = rune else { break };
            if next.at.is_empty() && best.is_some() {
                break;
            }
            core::mem::swap(now, next);
            offset = after;
            rest = &rest[len..];
        }
        best.map(|slots| Match { slots })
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
                let instruction = program.code[at as usize];
                match instruction.op {
                    Op::Start if !starts_line(text, offset) => break,
                    Op::End if !ends_line(text, offset) => break,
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

/// Whether `offset` is where a line of `text` starts.
fn starts_line(text: &[u8], offset: usize) -> bool {
    offset == 0 || text.get(offset - 1) == Some(&b'\n')
}

/// Whether `offset` is where a line of `text` ends, before its newline if it has one.
fn ends_line(text: &[u8], offset: usize) -> bool {
    text.get(offset).is_none_or(|&byte| byte == b'\n')
}

/// Whether the instruction `op` takes `rune`.
fn takes(program: &Program, op: Op, rune: &Cased) -> bool {
    let is_newline = rune.rune == u32::from(b'\n');
    match op {
        Op::Rune(wanted) => wanted == rune.lower,
        Op::Any { newline } => newline || !is_newline,
        Op::Class { from, to, negated } => {
            let is_in = program.ranges[from as usize..to as usize].iter().any(|&(low, high)| {
                [rune.rune, rune.lower, rune.upper].iter().any(|c| (low..=high).contains(c))
            });
            if negated { !is_in && !is_newline } else { is_in }
        }
        _ => false,
    }
}

/// An empty vector that `len` items fit in.
fn with_room<T>(len: usize) -> Result<Vec<T>, Error> {
    let mut items = Vec::new();
    items.try_reserve_exact(len).map_err(|_| Error::NoMemory)?;
    Ok(items)
}
