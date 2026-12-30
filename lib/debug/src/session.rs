//! A debugger's work on one process, by commands of a line each.
//!
//! The process is a [`Process`], which a program has as the files of `/proc`.  Breakpoints are in
//! its memory only while it runs: they go in when it goes on, and out when it stops.  So it and the
//! debugger see the real instructions, and a debugger that ends at its prompt leaves none behind.
//! One that is asleep in a call can't be written, so its breakpoints stay until the call is done,
//! and what is read of the memory has the real instructions in their place.

use core::fmt::{self, Write};

use crate::exclusive::{self, ENDS_MAX, REACH};
use crate::stack::{Clean, Place};
use crate::{Lines, Names, is_call};

/// The registers x0 to x30, the stack pointer, the program counter and the processor's state.
pub type Registers = [u64; 34];

const FP: usize = 29;
const LR: usize = 30;
const SP: usize = 31;
const PC: usize = 32;
const STATE: usize = 33;

/// The room for why a process is stopped.
pub const REASON_LEN: usize = 256;

/// The most breakpoints.
const BREAKS_MAX: usize = 16;

/// The most functions of a stack.
const FRAMES_MAX: usize = 64;

/// How many words of memory are printed when no number is given, the most, and how many a line has.
const WORDS: usize = 4;
const WORDS_MAX: usize = 1024;
const WORDS_LINE: usize = 2;

/// The instruction of a breakpoint, a `brk` with a number that no program of r9 has.
const BREAK: u32 = 0xd420_0000 | 0xdb << 5;

/// The commands, for one who asks for another.
const COMMANDS: &str = "stack, regs, mem address [words], break [address], delete [address], \
                        step [count], cont, kill, quit";

/// A process that is debugged, as `proc(3)` has it.
pub trait Process {
    type Error;

    /// The registers of its program.
    fn registers(&mut self) -> Result<Registers, Self::Error>;

    /// Read its memory at `at` into the start of `buf`, and give how much that was.
    fn read(&mut self, at: u64, buf: &mut [u8]) -> Result<usize, Self::Error>;

    /// Write all of `bytes` to its memory at `at`.
    fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), Self::Error>;

    /// Send it a message for its `ctl`.
    fn send(&mut self, message: &str) -> Result<(), Self::Error>;

    /// What its `ctl` reads as behind the pid, without space around it.
    fn reason<'a>(&mut self, buf: &'a mut [u8; REASON_LEN]) -> Result<&'a str, Self::Error>;

    /// Let some time pass, and fail when the user interrupts that.
    fn pause(&mut self) -> Result<(), Self::Error>;
}

/// Why a command was not done.
#[derive(Debug, PartialEq, Eq)]
pub enum Failure<E> {
    /// The process or its files say so.
    Process(E),
    /// The command is wrong.
    Command(&'static str),
    /// The output takes no more.
    Output,
}

impl<E> From<fmt::Error> for Failure<E> {
    fn from(_: fmt::Error) -> Self {
        Failure::Output
    }
}

/// What comes after a command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Next {
    /// Another command.
    Command,
    /// The end: the process goes on, or was killed.
    Quit,
}

/// What the process does.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// It is stopped, and may be written.
    Stopped,
    /// It is to stop once its call is done.
    Asleep,
    Running,
}

/// An instruction that a breakpoint takes the place of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Break {
    at: u64,
    whole: u32,
}

/// A few breakpoints.
#[derive(Clone, Copy, Debug)]
struct Breaks {
    list: [Break; BREAKS_MAX],
    len: usize,
}

const _: () = assert!(ENDS_MAX <= BREAKS_MAX);

impl Breaks {
    const NONE: Breaks = Breaks { list: [Break { at: 0, whole: 0 }; BREAKS_MAX], len: 0 };

    fn all(&self) -> &[Break] {
        &self.list[..self.len]
    }

    fn position(&self, at: u64) -> Option<usize> {
        self.all().iter().position(|found| found.at == at)
    }

    /// Add `new`, or say that there is no room.
    fn push(&mut self, new: Break) -> bool {
        let Some(slot) = self.list.get_mut(self.len) else { return false };
        *slot = new;
        self.len += 1;
        true
    }

    fn remove(&mut self, index: usize) {
        self.list[..self.len].copy_within(index + 1.., index);
        self.len -= 1;
    }
}

/// What a command gives, or why it was not done.
type Done<T, P> = Result<T, Failure<<P as Process>::Error>>;

/// The work on a process.
pub struct Session<'a, P> {
    process: P,
    names: Option<&'a Names<'a>>,
    /// The breakpoints that are wanted, and those that are in the memory.
    wanted: Breaks,
    placed: Breaks,
}

impl<'a, P: Process> Session<'a, P> {
    /// Work on `process`, whose program has these names, or none that are known.
    pub fn new(process: P, names: Option<&'a Names<'a>>) -> Self {
        Session { process, names, wanted: Breaks::NONE, placed: Breaks::NONE }
    }

    /// Stop the process, and say where it is.
    pub fn stop(&mut self, out: &mut dyn Write) -> Done<(), P> {
        self.process.send("stop").map_err(Failure::Process)?;
        self.tell(out)
    }

    /// Do the command `line`, and write what it gives to `out`.
    pub fn command(&mut self, line: &str, out: &mut dyn Write) -> Done<Next, P> {
        let line = line.trim();
        let (command, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let rest = rest.trim();
        match command {
            "" => {}
            "stack" if rest.is_empty() => self.stack(out)?,
            "regs" if rest.is_empty() => self.registers(out)?,
            "mem" => self.memory(rest, out)?,
            "break" if rest.is_empty() => self.list(out)?,
            "break" => self.set_break(rest, out)?,
            "delete" if rest.is_empty() => self.wanted = Breaks::NONE,
            "delete" => self.delete(rest)?,
            "step" => self.step(rest, out)?,
            "cont" if rest.is_empty() => self.go_on(out)?,
            "kill" if rest.is_empty() => {
                self.process.send("kill").map_err(Failure::Process)?;
                return Ok(Next::Quit);
            }
            "quit" if rest.is_empty() => {
                self.leave()?;
                return Ok(Next::Quit);
            }
            _ => {
                writeln!(out, "commands: {COMMANDS}")?;
                return Err(Failure::Command("no such command"));
            }
        }
        Ok(Next::Command)
    }

    /// Take the breakpoints out, and have the process go on without the debugger.
    pub fn leave(&mut self) -> Done<(), P> {
        if self.placed.len > 0 {
            self.wait_stopped()?;
        }
        match self.state()? {
            State::Running => Ok(()),
            _ => self.process.send("start").map_err(Failure::Process),
        }
    }

    fn state(&mut self) -> Done<State, P> {
        let mut buf = [0; REASON_LEN];
        Ok(match self.process.reason(&mut buf).map_err(Failure::Process)? {
            "" => State::Running,
            "pending" => State::Asleep,
            _ => State::Stopped,
        })
    }

    /// Wait until the process is stopped, and take the breakpoints out.
    fn wait_stopped(&mut self) -> Done<(), P> {
        loop {
            match self.state()? {
                State::Stopped => return self.take_out(),
                State::Asleep => self.process.pause().map_err(Failure::Process)?,
                State::Running => self.process.send("stop").map_err(Failure::Process)?,
            }
        }
    }

    /// Put `breaks` into the memory, all of them or none.
    fn put_in(&mut self, breaks: &Breaks) -> Done<(), P> {
        for &wanted in breaks.all() {
            let put = match self.word(wanted.at) {
                Ok(found) if found == wanted.whole => {
                    self.process.write(wanted.at, &BREAK.to_le_bytes()).map_err(Failure::Process)
                }
                Ok(_) => Err(Failure::Command("another program is there: delete the breakpoints")),
                Err(failure) => Err(failure),
            };
            if let Err(failure) = put {
                self.take_out()?;
                return Err(failure);
            }
            self.placed.push(wanted);
        }
        Ok(())
    }

    /// Take the breakpoints out of the memory.  One that is gone, as after an exec, is left alone.
    fn take_out(&mut self) -> Done<(), P> {
        while let Some(&placed) = self.placed.all().last() {
            let mut found = [0; 4];
            let is_there = matches!(self.process.read(placed.at, &mut found), Ok(4));
            if is_there && u32::from_le_bytes(found) == BREAK {
                let whole = placed.whole.to_le_bytes();
                self.process.write(placed.at, &whole).map_err(Failure::Process)?;
            }
            self.placed.len -= 1;
        }
        Ok(())
    }

    /// Have the process go on by `message`, which waits for its next stop, and take the breakpoints
    /// out then.  An interrupt stops it, unless it is asleep in a call.
    fn go(&mut self, message: &str) -> Done<(), P> {
        if let Err(err) = self.process.send(message)
            && self.process.send("stop").is_err()
        {
            return Err(Failure::Process(err));
        }
        match self.state()? {
            State::Stopped => self.take_out(),
            _ => Ok(()),
        }
    }

    /// Have the stopped process do one instruction, or a whole sequence that is one, and say
    /// whether it did.
    fn step_once(&mut self) -> Done<bool, P> {
        let pc = self.pc()?;
        let mut bytes = [0; 4 * (REACH + 1)];
        let len = self.process.read(pc, &mut bytes).unwrap_or(0);
        let mut words = [0; REACH + 1];
        for (word, bytes) in words.iter_mut().zip(bytes.as_chunks().0) {
            *word = u32::from_le_bytes(*bytes);
        }
        match exclusive::step(pc, &words[..len / 4]) {
            exclusive::Step::Single => {
                self.go("step")?;
                self.is_reason("step")
            }
            exclusive::Step::Whole(ends, count) => {
                let mut breaks = Breaks::NONE;
                for &at in &ends[..count] {
                    breaks.push(Break { at, whole: self.word(at)? });
                }
                self.put_in(&breaks)?;
                self.go("startstop")?;
                Ok(self.is_reason("breakpoint")? && ends[..count].contains(&self.pc()?))
            }
            exclusive::Step::Unknown => {
                Err(Failure::Command("no step: an atomic operation whose end isn't found"))
            }
        }
    }

    fn is_reason(&mut self, wanted: &str) -> Done<bool, P> {
        let mut buf = [0; REASON_LEN];
        Ok(self.process.reason(&mut buf).map_err(Failure::Process)? == wanted)
    }

    fn step(&mut self, count: &str, out: &mut dyn Write) -> Done<(), P> {
        let count: u32 = match count {
            "" => 1,
            _ => count.parse().map_err(|_| Failure::Command("a count is a decimal number"))?,
        };
        self.wait_stopped()?;
        for _ in 0..count {
            if !self.step_once()? {
                return self.tell(out);
            }
        }
        self.tell_place("step", out)
    }

    fn go_on(&mut self, out: &mut dyn Write) -> Done<(), P> {
        self.wait_stopped()?;
        let pc = self.pc()?;
        if self.wanted.position(pc).is_none() || self.step_once()? {
            let wanted = self.wanted;
            self.put_in(&wanted)?;
            self.go("startstop")?;
        }
        self.tell(out)
    }

    /// Write why the process is stopped, and where.
    fn tell(&mut self, out: &mut dyn Write) -> Done<(), P> {
        let mut buf = [0; REASON_LEN];
        match self.process.reason(&mut buf).map_err(Failure::Process)? {
            "" => writeln!(out, "it runs")?,
            "pending" => writeln!(out, "asleep in a call, and stops when that is done")?,
            reason => self.tell_place(reason, out)?,
        }
        Ok(())
    }

    fn tell_place(&mut self, reason: &str, out: &mut dyn Write) -> Done<(), P> {
        let place = Place::new(self.names, self.pc()?);
        Ok(writeln!(out, "{}: {place}", Clean(reason))?)
    }

    fn pc(&mut self) -> Done<u64, P> {
        Ok(self.process.registers().map_err(Failure::Process)?[PC])
    }

    /// Read memory without the breakpoints that are in it.
    fn read(&mut self, at: u64, buf: &mut [u8]) -> Done<usize, P> {
        let len = self.process.read(at, buf).map_err(Failure::Process)?.min(buf.len());
        for placed in self.placed.all() {
            for (offset, byte) in (0..).zip(placed.whole.to_le_bytes()) {
                let index = placed.at.wrapping_add(offset).wrapping_sub(at);
                if let Some(found) = usize::try_from(index).ok().and_then(|i| buf[..len].get_mut(i))
                {
                    *found = byte;
                }
            }
        }
        Ok(len)
    }

    /// The instruction at `at`.
    fn word(&mut self, at: u64) -> Done<u32, P> {
        let mut bytes = [0; 4];
        match self.read(at, &mut bytes)? {
            4 => Ok(u32::from_le_bytes(bytes)),
            _ => Err(Failure::Command("the memory ends there")),
        }
    }

    fn registers(&mut self, out: &mut dyn Write) -> Done<(), P> {
        let registers = self.process.registers().map_err(Failure::Process)?;
        for (index, value) in registers[..SP].iter().enumerate() {
            let end = if index % 3 == 2 || index == LR { "\n" } else { "  " };
            write!(out, "x{index:<2} {value:016x}{end}")?;
        }
        writeln!(out, "sp  {:016x}  state {:x}", registers[SP], registers[STATE])?;
        Ok(writeln!(out, "pc  {:016x}  {}", registers[PC], Place::new(self.names, registers[PC]))?)
    }

    fn memory(&mut self, rest: &str, out: &mut dyn Write) -> Done<(), P> {
        let counted = rest.rsplit_once(char::is_whitespace);
        let counted = counted.and_then(|(at, count)| Some((at.trim(), count.parse().ok()?)));
        let (at, count) = counted.unwrap_or((rest, WORDS));
        if count > WORDS_MAX {
            return Err(Failure::Command("that is too much memory at once"));
        }
        let at = self.address(at)?;
        for line in (0..count).step_by(WORDS_LINE) {
            let mut bytes = [0; WORDS_LINE * 8];
            let wanted = 8 * (count - line).min(WORDS_LINE);
            let place = at.wrapping_add(8 * line as u64);
            let len = self.read(place, &mut bytes[..wanted])?;
            write!(out, "{place:x}:")?;
            for word in bytes[..len].as_chunks().0 {
                write!(out, " {:016x}", u64::from_le_bytes(*word))?;
            }
            writeln!(out)?;
            if len < wanted {
                return Err(Failure::Command("the memory ends there"));
            }
        }
        Ok(())
    }

    fn stack(&mut self, out: &mut dyn Write) -> Done<(), P> {
        let registers = self.process.registers().map_err(Failure::Process)?;
        let (mut returns, mut count) = ([0; FRAMES_MAX], 0);
        let mut fp = registers[FP];
        while count < FRAMES_MAX && fp != 0 && fp.is_multiple_of(8) {
            let mut record = [0; 16];
            let Ok(16) = self.read(fp, &mut record) else { break };
            let [next, address] = [0, 1].map(|i| u64::from_le_bytes(record.as_chunks().0[i]));
            if address == 0 {
                break;
            }
            returns[count] = address;
            count += 1;
            if next <= fp {
                break;
            }
            fp = next;
        }
        let names = self.names;
        let follows_call = |address: u64| {
            let call = address.checked_sub(4).filter(|call| call.is_multiple_of(4));
            call.is_some_and(|call| self.word(call).is_ok_and(is_call))
        };
        let returns = returns[..count].iter().copied();
        Ok(Lines::new(out, names, follows_call).chain(registers[PC], registers[LR], returns)?)
    }

    fn list(&mut self, out: &mut dyn Write) -> Done<(), P> {
        for wanted in self.wanted.all() {
            writeln!(out, "{:x} {}", wanted.at, Place::new(self.names, wanted.at))?;
        }
        Ok(())
    }

    fn set_break(&mut self, text: &str, out: &mut dyn Write) -> Done<(), P> {
        let at = self.address(text)?;
        if !at.is_multiple_of(4) {
            return Err(Failure::Command("no instruction starts there"));
        }
        if self.wanted.position(at).is_none() {
            let new = Break { at, whole: self.word(at)? };
            if !self.wanted.push(new) {
                return Err(Failure::Command("there are too many breakpoints"));
            }
        }
        Ok(writeln!(out, "break {}", Place::new(self.names, at))?)
    }

    fn delete(&mut self, text: &str) -> Done<(), P> {
        let at = self.address(text)?;
        let index = self.wanted.position(at).ok_or(Failure::Command("no breakpoint is there"))?;
        self.wanted.remove(index);
        Ok(())
    }

    /// The address that `text` is: a number in hex, which starts with a digit, or a name, and then
    /// perhaps `+` and a number.
    fn address(&self, text: &str) -> Done<u64, P> {
        let with_offset = text.rsplit_once('+').and_then(|(base, by)| Some((base, number(by)?)));
        let (base, offset) = with_offset.unwrap_or((text, 0));
        let base = base.trim();
        let start = if base.starts_with(|c: char| c.is_ascii_digit()) {
            number(base).ok_or(Failure::Command("that is no address"))?
        } else {
            self.named(base).map_err(Failure::Command)?
        };
        Ok(start.wrapping_add(offset))
    }

    /// Where the one function starts that has `name`, or whose last names are that.
    fn named(&self, name: &str) -> Result<u64, &'static str> {
        let names = self.names.ok_or("the program has no names")?;
        let is_end = |whole: &str| {
            whole.strip_suffix(name).is_some_and(|start| start.ends_with("::")) && !name.is_empty()
        };
        let mut found = names.functions().filter(|function| function.name == name);
        if let Some(first) = found.next() {
            return found
                .next()
                .map_or(Ok(first.start), |_| Err("several functions have that name"));
        }
        let mut found = names.functions().filter(|function| is_end(function.name));
        match (found.next(), found.next()) {
            (Some(first), None) => Ok(first.start),
            (Some(_), Some(_)) => Err("several functions have that name"),
            _ => Err("no function has that name"),
        }
    }
}

/// The number that `text` is in hex, with `0x` before it or not.
fn number(text: &str) -> Option<u64> {
    let digits = text.trim();
    let digits = digits.strip_prefix("0x").unwrap_or(digits);
    let is_number = digits.bytes().all(|byte| byte.is_ascii_hexdigit());
    is_number.then(|| u64::from_str_radix(digits, 16).ok()).flatten()
}

#[cfg(test)]
mod tests;
