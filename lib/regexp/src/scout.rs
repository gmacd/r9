//! Finding out fast where a match may start.
//!
//! The machine carries where each thread started, and that takes time for each character.
//! What is here only knows at which instructions there are threads, which is a [`State`].  Most
//! searches come to few, and what follows each for each kind of character is kept in a
//! table, so nearly all of the text costs one look in there.  It says whether there is
//! a match, and the last place before its end where no thread was left: the leftmost starts
//! there or after it, and the machine finds it from there.
//!
//! When the table is full it is emptied and begun again.

use alloc::vec::Vec;

use crate::Error;
use crate::compile::{Op, Program};
use crate::machine::{is_edge, next_rune, spend, takes, with_room};
use crate::rune::Cased;

/// The most instructions in a program that this is done for.
const LENGTH_MAX: usize = 256;

/// The most kinds of characters that a program may tell apart.
const KINDS_MAX: usize = 128;

/// The states that the table has room for.
const STATES: usize = 64;

/// What the table has where no state follows: it isn't known yet, there is a match, or the text
/// has ended without one.
const UNKNOWN: u8 = 255;
const FOUND: u8 = 254;
const ENDED: u8 = 253;

/// The work that following one instruction is, with a look in the table as the unit.
const VISIT: u64 = 4;

const NEWLINE: u32 = b'\n' as u32;

/// Instructions by their numbers, a bit for each.
type Set = [u64; LENGTH_MAX / 64];

/// The instructions that threads have come to at one offset.
#[derive(Clone, Copy, PartialEq, Eq)]
struct State {
    reached: Set,
    /// Whether a line ends, in the direction of the search, just before the offset.
    is_edge: bool,
    /// Whether all threads have started here.
    is_fresh: bool,
}

pub struct Scout {
    /// The lowest character of each kind but the first.  Two of one kind are the same to all
    /// instructions.
    bounds: Vec<u32>,
    /// The kinds of the characters that are one byte.
    of_bytes: [u8; 128],
    states: Vec<State>,
    /// What follows each state for each kind of character, and in the end for the end of the text.
    steps: Vec<u8>,
    /// The states that a search begins in, at the end of a line and elsewhere, if they are known.
    first: [Option<u8>; 2],
    /// What is still to be followed.
    todo: Vec<u32>,
    /// The instructions that were followed since the work was counted.
    visits: u64,
}

impl Scout {
    /// A scout for `program`, unless that is too large or folds case, or matches everywhere, so
    /// that there is nothing to pass over.
    pub fn new(program: &Program) -> Result<Option<Scout>, Error> {
        if program.fold || program.code.len() > LENGTH_MAX {
            return Ok(None);
        }
        let mut bounds = with_room(2 * (program.code.len() + program.ranges.len() + 1))?;
        let mut add = |low: u32, high: u32| bounds.extend([low, high.saturating_add(1)]);
        add(NEWLINE, NEWLINE);
        for instruction in &program.code {
            if let Op::Rune(rune) = instruction.op {
                add(rune, rune);
            }
        }
        program.ranges.iter().for_each(|&(low, high)| add(low, high));
        bounds.sort_unstable();
        bounds.dedup();
        if bounds.len() >= KINDS_MAX {
            return Ok(None);
        }
        let of_bytes = core::array::from_fn(|byte| kind(&bounds, byte as u32) as u8);
        let mut steps = with_room(STATES * (bounds.len() + 2))?;
        steps.resize(steps.capacity(), UNKNOWN);
        let todo = with_room(2 * program.code.len() + 1)?;
        let states = with_room(STATES)?;
        let mut scout =
            Scout { bounds, of_bytes, states, steps, first: [None; 2], todo, visits: 0 };
        let mut reached = Set::default();
        scout.follow(program, program.start, [false; 2], &mut reached);
        let is_match = |at: usize| matches!(program.code[at].op, Op::Match);
        Ok((!numbers(reached).any(is_match)).then_some(scout))
    }

    /// Where to look for the match of `program` in `text` from `start` on, or `None` when there
    /// is none.  It fails when that is more than `work`, which it takes from there.  `is_cut` says
    /// whether the last line goes on after the end of `text`.
    pub fn find(
        &mut self,
        program: &Program,
        text: &[u8],
        start: usize,
        is_cut: bool,
        work: &mut u64,
    ) -> Result<Option<usize>, Error> {
        let width = self.bounds.len() + 2;
        let mut offset = start;
        let mut fresh = start;
        let mut counted = start;
        let mut state = self.first(program, is_edge(program, text, offset));
        loop {
            if self.states[usize::from(state)].is_fresh {
                fresh = offset;
            }
            let before = offset.wrapping_sub(usize::from(program.is_backward));
            let (kind, len) = match text.get(before) {
                Some(&byte @ 0..=0x7f) => (usize::from(self.of_bytes[usize::from(byte)]), 1),
                _ => next_rune(program, text, offset)
                    .map_or((width - 1, 0), |(rune, len)| (kind(&self.bounds, rune), len)),
            };
            let known = self.steps[usize::from(state) * width + kind];
            state = if is_cut && kind == width - 1 {
                self.last(program, state)
            } else if known == UNKNOWN {
                let next = self.step(program, state, kind);
                spend(work, offset.abs_diff(counted) as u64 + self.visits * VISIT)?;
                (counted, self.visits) = (offset, 0);
                next
            } else {
                known
            };
            match state {
                FOUND | ENDED => {
                    spend(work, offset.abs_diff(counted) as u64 + self.visits * VISIT)?;
                    self.visits = 0;
                    return Ok((state == FOUND).then_some(fresh));
                }
                _ if program.is_backward => offset -= len,
                _ => offset += len,
            }
        }
    }

    /// What the state `from` comes to where the text ends within a line.
    fn last(&self, program: &Program, from: u8) -> u8 {
        let is_match = |at: usize| matches!(program.code[at].op, Op::Match);
        let State { reached, .. } = self.states[usize::from(from)];
        if numbers(reached).any(is_match) { FOUND } else { ENDED }
    }

    /// The state that a search begins in.
    fn first(&mut self, program: &Program, is_edge: bool) -> u8 {
        if let Some(state) = self.first[usize::from(is_edge)] {
            return state;
        }
        let mut reached = Set::default();
        self.follow(program, program.start, [is_edge, false], &mut reached);
        let (state, _) = self.number(State { reached, is_edge, is_fresh: true });
        self.first[usize::from(is_edge)] = Some(state);
        state
    }

    /// Find what follows the state `from` for a character of this kind, and put it in the table.
    fn step(&mut self, program: &Program, from: u8, kind: usize) -> u8 {
        let State { mut reached, is_edge, .. } = self.states[usize::from(from)];
        let is_end = kind > self.bounds.len();
        let rune = kind.checked_sub(1).map_or(0, |at| self.bounds.get(at).copied().unwrap_or(0));
        let is_newline = !is_end && rune == NEWLINE && !program.is_one_line;
        if is_end || is_newline {
            for at in numbers(reached) {
                let instruction = program.code[at];
                if program.is_ahead(instruction.op) {
                    self.follow(program, instruction.next, [is_edge, true], &mut reached);
                }
            }
        }
        let is_match = |at: usize| matches!(program.code[at].op, Op::Match);
        let (next, is_kept) = if numbers(reached).any(is_match) {
            (FOUND, true)
        } else if is_end {
            (ENDED, true)
        } else {
            let mut after = Set::default();
            let rune = Cased::new(rune, false);
            for at in numbers(reached) {
                let instruction = program.code[at];
                if takes(program, instruction.op, &rune) {
                    self.follow(program, instruction.next, [is_newline, false], &mut after);
                }
            }
            let is_fresh = after == Set::default();
            self.follow(program, program.start, [is_newline, false], &mut after);
            self.number(State { reached: after, is_edge: is_newline, is_fresh })
        };
        if is_kept {
            self.steps[usize::from(from) * (self.bounds.len() + 2) + kind] = next;
        }
        next
    }

    /// The number of a state, and whether those of all others are as before.
    fn number(&mut self, state: State) -> (u8, bool) {
        if let Some(at) = self.states.iter().position(|held| *held == state) {
            return (at as u8, true);
        }
        let is_room = self.states.len() < STATES;
        if !is_room {
            self.states.clear();
            self.steps.fill(UNKNOWN);
            self.first = [None; 2];
        }
        self.states.push(state);
        (self.states.len() as u8 - 1, is_room)
    }

    /// Add to `reached` the instruction `at` and all that a thread comes to from there without
    /// taking a character.  `passes` says whether it goes on where the program asks for an
    /// end of a line behind it, and ahead of it.
    fn follow(&mut self, program: &Program, at: u32, passes: [bool; 2], reached: &mut Set) {
        self.todo.push(at);
        while let Some(at) = self.todo.pop() {
            let (word, bit) = (at as usize / 64, 1 << (at % 64));
            if reached[word] & bit != 0 {
                continue;
            }
            reached[word] |= bit;
            self.visits += 1;
            let instruction = program.code[at as usize];
            match instruction.op {
                Op::Start | Op::End if !passes[usize::from(program.is_ahead(instruction.op))] => (),
                Op::Start | Op::End | Op::Join | Op::Save(_) => self.todo.push(instruction.next),
                Op::Fork(first) => self.todo.extend([first, instruction.next]),
                Op::Rune(_) | Op::Any { .. } | Op::Class { .. } | Op::Match => (),
            }
        }
    }
}

/// The kind of a character.
fn kind(bounds: &[u32], rune: u32) -> usize {
    bounds.partition_point(|&bound| bound <= rune)
}

/// The numbers in a set.
fn numbers(set: Set) -> impl Iterator<Item = usize> {
    set.into_iter().enumerate().flat_map(|(word, mut bits)| {
        core::iter::from_fn(move || {
            let bit = (bits != 0).then(|| bits.trailing_zeros() as usize)?;
            bits &= bits - 1;
            Some(64 * word + bit)
        })
    })
}
