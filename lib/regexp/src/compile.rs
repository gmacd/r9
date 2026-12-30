//! From a pattern to a program.
//!
//! The pattern is read once from left to right.  Each part of it that is read whole
//! is a [`Part`] of the program with one way in and one way out, and joining two is
//! setting the `next` of an instruction.  The parentheses open are on a stack of
//! their own, so nothing recurs.

use alloc::vec::Vec;

use crate::machine::Machine;
use crate::rune::{decode, lower};
use crate::{Error, MAX_DEPTH, MAX_GROUPS, MAX_INSTRUCTIONS, MAX_PATTERN, Options, Regexp, push};
use core::cell::RefCell;

const NEWLINE: u32 = b'\n' as u32;

/// What an instruction does before the machine goes on to the next.
#[derive(Clone, Copy)]
pub enum Op {
    /// Take this character.
    Rune(u32),
    /// Take any character, or any but newline.
    Any { newline: bool },
    /// Take a character that is in the ranges `from..to` of the program, or one that
    /// is not and is no newline, unless the text is one line.
    Class { from: u32, to: u32, negated: bool },
    /// Go on only at the start of a line.
    Start,
    /// Go on only at the end of a line.
    End,
    /// Put the offset in a slot of the match.
    Save(u8),
    /// Go on at this instruction, and in second place at the next.
    Fork(u32),
    /// Go on.
    Join,
    /// The pattern has matched.
    Match,
}

/// An instruction, and the one after it.
#[derive(Clone, Copy)]
pub struct Instruction {
    pub op: Op,
    pub next: u32,
}

/// What the machine runs.
pub struct Program {
    pub code: Vec<Instruction>,
    pub ranges: Vec<(u32, u32)>,
    pub start: u32,
    /// The slots of a match in use.
    pub slots: usize,
    pub fold: bool,
    /// Whether a newline ends no line.
    pub is_one_line: bool,
    /// Whether it goes from the end of the text to the start.
    pub is_backward: bool,
}

impl Program {
    /// Whether `op` asks for an end of a line on the side where the search goes.
    pub fn is_ahead(&self, op: Op) -> bool {
        if self.is_backward { matches!(op, Op::Start) } else { matches!(op, Op::End) }
    }
}

/// Compiles several patterns to one [`Regexp`] that matches what any of them does.
/// They are alternatives, in the order they are added, and their subexpressions are
/// numbered through.
pub struct Builder {
    options: Options,
    /// What comes later in a pattern is matched first.
    is_backward: bool,
    code: Vec<Instruction>,
    ranges: Vec<(u32, u32)>,
    patterns: Alternatives,
    len: usize,
    groups: usize,
}

/// A piece of the program: where it is entered, and the instruction it is left by,
/// whose `next` is still to be set.
#[derive(Clone, Copy)]
struct Part {
    start: u32,
    end: u32,
}

/// The alternatives read so far, but for the last: a chain of forks, and the
/// instruction every alternative ends at.
#[derive(Clone, Copy, Default)]
struct Alternatives(Option<Forks>);

#[derive(Clone, Copy)]
struct Forks {
    first: u32,
    last: u32,
    join: u32,
}

/// What has been read since a left parenthesis, or since the start.
#[derive(Default)]
struct Level {
    alternatives: Alternatives,
    /// The alternative being read, but for its last operand.
    sequence: Option<Part>,
    /// The operand a repetition would apply to.
    operand: Option<Part>,
    group: usize,
}

impl Builder {
    pub fn new(options: Options) -> Builder {
        Builder {
            options,
            is_backward: false,
            code: Vec::new(),
            ranges: Vec::new(),
            patterns: Alternatives::default(),
            len: 0,
            groups: 0,
        }
    }

    /// One whose programs go from the end of the text to the start.
    pub(crate) fn backward(options: Options) -> Builder {
        Builder { is_backward: true, ..Builder::new(options) }
    }

    /// Add `pattern`.  A wrong one adds nothing, but its parentheses are still counted.
    pub fn add(&mut self, pattern: impl AsRef<[u8]>) -> Result<(), Error> {
        let mut rest = self.count(pattern.as_ref())?;
        let mut outer = Vec::new();
        let mut level = Level::default();
        while let Some(rune) = take(&mut rest) {
            let op = match char::from_u32(rune) {
                Some(rep @ ('*' | '+' | '?')) => {
                    let operand = level.operand.ok_or(Error::MissingOperand)?;
                    level.operand = Some(self.repeat(operand, rep)?);
                    continue;
                }
                Some('|') => {
                    let part = self.alternative(&mut level, Error::EmptyAlternative)?;
                    self.fork(&mut level.alternatives, part)?;
                    continue;
                }
                Some('(') => {
                    if outer.len() == MAX_DEPTH {
                        return Err(Error::TooDeep);
                    }
                    self.groups += 1;
                    let inner = Level { group: self.groups, ..Level::default() };
                    push(&mut outer, core::mem::replace(&mut level, inner))?;
                    continue;
                }
                Some(')') => {
                    let around = outer.pop().ok_or(Error::UnmatchedClose)?;
                    let mut inner = core::mem::replace(&mut level, around);
                    let last = self.alternative(&mut inner, Error::EmptyAlternative)?;
                    let part = self.join(inner.alternatives, last);
                    let part = self.save(part, inner.group)?;
                    self.operand(&mut level, part);
                    continue;
                }
                Some('[') => self.class(&mut rest)?,
                Some(']') => return Err(Error::UnmatchedCloseBracket),
                Some('.') => Op::Any { newline: self.options.dot_newline || self.options.one_line },
                Some('^') => Op::Start,
                Some('$') => Op::End,
                Some('\\') => self.rune(escaped(&mut rest)?),
                _ => self.rune(rune),
            };
            let part = self.emit(op)?;
            self.operand(&mut level, part);
        }
        if !outer.is_empty() {
            return Err(Error::UnmatchedOpen);
        }
        let empty = if level.alternatives.0.is_some() {
            Error::EmptyAlternative
        } else {
            Error::EmptyPattern
        };
        let last = self.alternative(&mut level, empty)?;
        let part = self.join(level.alternatives, last);
        self.pattern(part)
    }

    /// Add `pattern` with every character in it literal.
    pub fn add_literal(&mut self, pattern: impl AsRef<[u8]>) -> Result<(), Error> {
        let mut rest = self.count(pattern.as_ref())?;
        let mut level = Level::default();
        while let Some(rune) = take(&mut rest) {
            let op = self.rune(rune);
            let part = self.emit(op)?;
            self.operand(&mut level, part);
        }
        let part = self.close(&mut level).ok_or(Error::EmptyPattern)?;
        self.pattern(part)
    }

    /// The program for the patterns added.
    pub fn build(mut self) -> Result<Regexp, Error> {
        let forks = self.patterns.0.ok_or(Error::EmptyPattern)?;
        let end = self.emit(Op::Match)?;
        self.link(forks.join, end.start);
        if let Op::Fork(only) = self.code[forks.last as usize].op {
            self.code[forks.last as usize] = Instruction { op: Op::Join, next: only };
        }
        let program = Program {
            code: self.code,
            ranges: self.ranges,
            start: forks.first,
            slots: 2 * (self.groups.min(MAX_GROUPS) + 1),
            fold: self.options.fold_case,
            is_one_line: self.options.one_line,
            is_backward: self.is_backward,
        };
        let machine = Machine::new(&program)?;
        Ok(Regexp { program, machine: RefCell::new(machine) })
    }

    /// Count the length of `pattern`, and return it.
    fn count<'a>(&mut self, pattern: &'a [u8]) -> Result<&'a [u8], Error> {
        if pattern.len() > MAX_PATTERN - self.len {
            return Err(Error::PatternTooLong);
        }
        self.len += pattern.len();
        Ok(pattern)
    }

    /// Have `part` be one more pattern.
    fn pattern(&mut self, part: Part) -> Result<(), Error> {
        let mut patterns = self.patterns;
        self.fork(&mut patterns, part)?;
        self.patterns = patterns;
        Ok(())
    }

    /// The program for `op` alone.
    fn emit(&mut self, op: Op) -> Result<Part, Error> {
        if self.code.len() == MAX_INSTRUCTIONS {
            return Err(Error::ProgramTooLarge);
        }
        let at = self.code.len() as u32;
        push(&mut self.code, Instruction { op, next: 0 })?;
        Ok(Part { start: at, end: at })
    }

    /// Have the instruction `from` go on at `to`.
    fn link(&mut self, from: u32, to: u32) {
        self.code[from as usize].next = to;
    }

    /// Have `part` be the operand, after the one there was.
    fn operand(&mut self, level: &mut Level, part: Part) {
        self.settle(level);
        level.operand = Some(part);
    }

    /// Put the operand, which no repetition follows, at the end of the sequence, or at the start
    /// if that is matched last to first.
    fn settle(&mut self, level: &mut Level) {
        if let Some(operand) = level.operand.take() {
            level.sequence = Some(level.sequence.map_or(operand, |before| {
                let (first, then) =
                    if self.is_backward { (operand, before) } else { (before, operand) };
                self.link(first.end, then.start);
                Part { start: first.start, end: then.end }
            }));
        }
    }

    /// End the alternative being read, and return it unless it is empty.
    fn close(&mut self, level: &mut Level) -> Option<Part> {
        self.settle(level);
        level.sequence.take()
    }

    /// End the alternative that `level` has.  One with nothing in it is the error `empty`, unless
    /// the options allow it.
    fn alternative(&mut self, level: &mut Level, empty: Error) -> Result<Part, Error> {
        match self.close(level) {
            Some(part) => Ok(part),
            None if self.options.may_be_empty => self.emit(Op::Join),
            None => Err(empty),
        }
    }

    /// Repeat `operand` as `rep` says, another round before going on.
    fn repeat(&mut self, operand: Part, rep: char) -> Result<Part, Error> {
        let fork = self.emit(Op::Fork(operand.start))?.start;
        if rep == '?' {
            let join = self.emit(Op::Join)?.start;
            self.link(fork, join);
            self.link(operand.end, join);
            return Ok(Part { start: fork, end: join });
        }
        self.link(operand.end, fork);
        Ok(Part { start: if rep == '+' { operand.start } else { fork }, end: fork })
    }

    /// Add `part` to `alternatives`, with another to follow.
    fn fork(&mut self, alternatives: &mut Alternatives, part: Part) -> Result<(), Error> {
        let fork = self.emit(Op::Fork(part.start))?.start;
        let forks = match alternatives.0 {
            Some(forks) => {
                self.link(forks.last, fork);
                Forks { last: fork, ..forks }
            }
            None => Forks { first: fork, last: fork, join: self.emit(Op::Join)?.start },
        };
        self.link(part.end, forks.join);
        alternatives.0 = Some(forks);
        Ok(())
    }

    /// The program for `alternatives` and then `last`.
    fn join(&mut self, alternatives: Alternatives, last: Part) -> Part {
        let Some(forks) = alternatives.0 else { return last };
        self.link(forks.last, last.start);
        self.link(last.end, forks.join);
        Part { start: forks.first, end: forks.join }
    }

    /// The program for `part` that keeps where it matched as the subexpression
    /// `group`, if there is room for that.
    fn save(&mut self, part: Part, group: usize) -> Result<Part, Error> {
        if group > MAX_GROUPS {
            return Ok(part);
        }
        let first = 2 * group as u8 + u8::from(self.is_backward);
        let before = self.emit(Op::Save(first))?.start;
        let after = self.emit(Op::Save(first ^ 1))?.start;
        self.link(before, part.start);
        self.link(part.end, after);
        Ok(Part { start: before, end: after })
    }

    /// The instruction that takes `rune`.
    fn rune(&self, rune: u32) -> Op {
        Op::Rune(self.fold(rune))
    }

    fn fold(&self, rune: u32) -> u32 {
        if self.options.fold_case { lower(rune) } else { rune }
    }

    /// Take a class off `rest`, which begins after its bracket.
    fn class(&mut self, rest: &mut &[u8]) -> Result<Op, Error> {
        let from = self.ranges.len() as u32;
        let negated = rest.first() == Some(&b'^');
        if negated {
            *rest = &rest[1..];
        }
        while rest.first() != Some(&b']') {
            let low = class_rune(rest)?;
            let range = if rest.first() == Some(&b'-') {
                *rest = &rest[1..];
                (low, class_rune(rest)?)
            } else {
                (self.fold(low), self.fold(low))
            };
            if range.0 > range.1 {
                return Err(Error::DescendingRange);
            }
            push(&mut self.ranges, range)?;
        }
        *rest = &rest[1..];
        let to = self.ranges.len() as u32;
        if from == to { Err(Error::EmptyClass) } else { Ok(Op::Class { from, to, negated }) }
    }
}

/// Take the first character off `rest`.
fn take(rest: &mut &[u8]) -> Option<u32> {
    let (rune, len) = decode(rest)?;
    *rest = &rest[len..];
    Some(rune)
}

/// Take the character off `rest` that a backslash before it makes literal.
fn escaped(rest: &mut &[u8]) -> Result<u32, Error> {
    let rune = take(rest).ok_or(Error::TrailingBackslash)?;
    Ok(if rune == u32::from(b'n') { NEWLINE } else { rune })
}

/// Take a character of a class, or an end of a range, off `rest`.
fn class_rune(rest: &mut &[u8]) -> Result<u32, Error> {
    let rune = take(rest).ok_or(Error::UnmatchedOpenBracket)?;
    match char::from_u32(rune) {
        Some('\\') => escaped(rest),
        Some('-' | ']') => Err(Error::MisplacedDash),
        _ => Ok(rune),
    }
}
