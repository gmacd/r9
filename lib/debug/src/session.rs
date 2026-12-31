//! A debugger's work on a program, by commands of a line each.
//!
//! The process is a [`Process`], which a program has as the files of `/proc`.  Breakpoints are in
//! its memory only while it runs: they go in when it goes on, and out when it stops.  So it and the
//! debugger see the real instructions, and a debugger that ends at its prompt leaves none behind.
//! One that is asleep in a call can't be written, so its breakpoints stay until the call is done,
//! and what is read of the memory has the real instructions in their place.
//!
//! A program may be several processes that share its memory, its threads.  They have one text, and a
//! breakpoint that nobody waits for ends them all, so they stop and go on together, and only a step
//! moves one alone.  One of them is the current one, which the commands are about.  A thread that
//! stands at a breakpoint is stepped over it before all go on, but only when that place was shown: one
//! that came there as the others were stopped has yet to stop for it.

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

/// Why a thread is stopped that has come to the entry of a system call, which isn't begun.
const AT_CALL: &str = "syscall";

/// Why it is stopped once a call is done to whose entry it had come.
const CALL_DONE: &str = "syscall done";

/// The commands, for one who asks for another.
const COMMANDS: &str = "stack, regs, mem address [words], break [address], delete [address], \
                        step [count], cont, threads, thread pid, stacks, kill, quit";

/// How many threads are remembered to have been shown where they are: as many as r9 has processes.
const SHOWN_MAX: usize = 128;

/// The instruction that makes a system call, whose number is in the bits outside of the mask.
const CALL: u32 = 0xd400_0001;
const CALL_MASK: u32 = 0xffe0_001f;

/// A program that is debugged, by the files that `proc(3)` has for its current thread.
pub trait Process {
    type Error;

    /// The registers of its program.
    fn registers(&mut self) -> Result<Registers, Self::Error>;

    /// Read the memory of the program that it runs now, at `at`, into the start of `buf`, and give how much that was: 0 where it has
    /// none.
    fn read(&mut self, at: u64, buf: &mut [u8]) -> Result<usize, Self::Error>;

    /// Write all of `bytes` at `at` to the memory that was last read, or fail if that is another
    /// program's by now.
    fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), Self::Error>;

    /// The pid of the current thread.
    fn current(&self) -> u64;

    /// The thread with the lowest pid above `after`.  There is none when all have ended.
    fn next(&mut self, after: u64) -> Result<Option<u64>, Self::Error>;

    /// Have the thread `pid` be the current one, or return false when it is none of the program's any
    /// more.
    fn select(&mut self, pid: u64) -> Result<bool, Self::Error>;

    /// If the current thread has ended, or runs another program, and others are left, have one of
    /// those be the current one, and say so.
    fn follow(&mut self) -> Result<bool, Self::Error>;

    /// Send it a message for its `ctl`.
    fn send(&mut self, message: &str) -> Result<(), Self::Error>;

    /// What its `ctl` reads as behind the pid, without space around it.
    fn reason<'a>(&mut self, buf: &'a mut [u8; REASON_LEN]) -> Result<&'a str, Self::Error>;

    /// Let some time pass, and fail when the user interrupts that.
    fn pause(&mut self) -> Result<(), Self::Error>;

    /// Whether it still runs the program that the names are of, or did when it crashed.
    fn is_same_program(&mut self) -> Result<bool, Self::Error>;

    /// Whether the user has interrupted the command that is being done.
    fn is_interrupted(&mut self) -> bool;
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
    /// A fault ended it, and it is kept to be read.
    Broken,
}

/// An instruction that a breakpoint takes the place of.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Break {
    at: u64,
    whole: u32,
}

/// A few breakpoints: as many as are wanted and as a sequence has ends.
#[derive(Clone, Copy, Debug)]
struct Breaks {
    list: [Break; BREAKS_MAX + ENDS_MAX],
    len: usize,
}

impl Breaks {
    const NONE: Breaks =
        Breaks { list: [Break { at: 0, whole: 0 }; BREAKS_MAX + ENDS_MAX], len: 0 };

    fn all(&self) -> &[Break] {
        &self.list[..self.len]
    }

    fn position(&self, at: u64) -> Option<usize> {
        self.all().iter().position(|found| found.at == at)
    }

    /// Add `new`, for which there must be room, unless there is one at its place.
    fn push(&mut self, new: Break) {
        if self.position(new.at).is_none() {
            self.list[self.len] = new;
            self.len += 1;
        }
    }

    fn remove(&mut self, index: usize) {
        self.list[..self.len].copy_within(index + 1.., index);
        self.len -= 1;
    }
}

/// What a command gives, or why it was not done.
type Done<T, P> = Result<T, Failure<<P as Process>::Error>>;

/// The work on a program.
pub struct Session<'a, P> {
    process: P,
    names: Option<&'a Names<'a>>,
    /// The breakpoints that are wanted, and those that are in the memory.
    wanted: Breaks,
    placed: Breaks,
    /// Threads and where they were last shown to be, the newest first.
    shown: [(u64, u64); SHOWN_MAX],
    /// The thread that was the current one until it left.
    left: Option<u64>,
}

impl<'a, P: Process> Session<'a, P> {
    /// Work on `process`, whose program has these names, or none that are known.
    pub fn new(process: P, names: Option<&'a Names<'a>>) -> Self {
        let (wanted, placed) = (Breaks::NONE, Breaks::NONE);
        Session { process, names, wanted, placed, shown: [(0, 0); SHOWN_MAX], left: None }
    }

    /// Stop the program, and say where it is.
    pub fn stop(&mut self, out: &mut dyn Write) -> Done<(), P> {
        self.settle()?;
        self.tell(out)
    }

    /// Do the command `line`, and write what it gives to `out`.  When the current thread leaves
    /// meanwhile the command is not done, and another thread is told of.
    pub fn command(&mut self, line: &str, out: &mut dyn Write) -> Done<Next, P> {
        self.follow()?;
        let own = self.process.current();
        let done = self.command_of_current(line, out);
        if matches!(done, Err(Failure::Process(_))) {
            let has_left = self.follow()?;
            self.back_to(own)?;
            if has_left || self.process.current() != own {
                self.tell(out)?;
                return Ok(Next::Command);
            }
        }
        done
    }

    /// Whether no thread is left.
    pub fn is_over(&mut self) -> bool {
        matches!(self.next(0), Ok(None))
    }

    fn command_of_current(&mut self, line: &str, out: &mut dyn Write) -> Done<Next, P> {
        let line = line.trim();
        let (command, rest) = line.split_once(char::is_whitespace).unwrap_or((line, ""));
        let rest = rest.trim();
        let looks = ["stack", "regs", "mem", "threads", "thread", "stacks"].contains(&command);
        if looks || command == "break" && !rest.is_empty() {
            self.settle()?;
        }
        if looks || ["break", "delete"].contains(&command) {
            self.tell_left(out)?;
            self.check_names(out)?;
        }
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
            "threads" if rest.is_empty() => self.threads(false, out)?,
            "stacks" if rest.is_empty() => self.threads(true, out)?,
            "thread" => self.thread(rest, out)?,
            "kill" if rest.is_empty() => {
                let settled = self.settle();
                if settled.is_err() && self.follow()? {
                    return settled.map(|()| Next::Command);
                }
                if self.find(State::Stopped)?.is_some() {
                    self.on_stopped(|session| session.send("kill"))?;
                } else {
                    self.send("kill")?;
                }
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

    /// Take the breakpoints out, and have the program go on without the debugger.
    pub fn leave(&mut self) -> Done<(), P> {
        loop {
            self.follow()?;
            if self.placed.len > 0 && self.state()? != State::Broken {
                self.wait_stopped(false)?;
            }
            if self.find(State::Stopped)?.or(self.find(State::Asleep)?).is_none() {
                return Ok(());
            }
            let sent = self.send("startall");
            if !self.follow()? {
                return sent;
            }
        }
    }

    /// Wait until no processor has any of the threads, which are to be stopped, or asleep.  One
    /// shows as stopped a little before that, and can't be read then.
    fn settle(&mut self) -> Done<(), P> {
        self.send("stopall")
    }

    fn send(&mut self, message: &str) -> Done<(), P> {
        self.process.send(message).map_err(Failure::Process)
    }

    /// Go to another thread if the current one has left, and say whether that was so.
    fn follow(&mut self) -> Done<bool, P> {
        let old = self.process.current();
        let has_left = self.process.follow().map_err(Failure::Process)?;
        if has_left {
            self.left.get_or_insert(old);
        }
        Ok(has_left)
    }

    fn next(&mut self, after: u64) -> Done<Option<u64>, P> {
        self.process.next(after).map_err(Failure::Process)
    }

    fn select(&mut self, pid: u64) -> Done<bool, P> {
        if pid == self.process.current() {
            return Ok(true);
        }
        self.process.select(pid).map_err(Failure::Process)
    }

    /// Have the thread `own` be the current one again, unless it has left meanwhile.
    fn back_to(&mut self, own: u64) -> Done<(), P> {
        if !self.select(own)? {
            self.left.get_or_insert(own);
        }
        Ok(())
    }

    /// The current thread if `is` holds for it, or the first for which it does.
    fn find_by(&mut self, mut is: impl FnMut(&mut Self) -> Done<bool, P>) -> Done<Option<u64>, P> {
        let own = self.process.current();
        if is(self)? {
            return Ok(Some(own));
        }
        let (mut after, mut found) = (0, None);
        while let Some(pid) = self.next(after)? {
            after = pid;
            if pid != own && self.select(pid)? && is(self)? {
                found = Some(pid);
                break;
            }
        }
        self.back_to(own)?;
        Ok(found)
    }

    /// The current thread if it is in the state `wanted`, or the first that is.
    fn find(&mut self, wanted: State) -> Done<Option<u64>, P> {
        self.find_by(|session| Ok(session.state()? == wanted))
    }

    /// Do `f` with a stopped thread as the current one, since only such a one can be written.
    fn on_stopped<T>(&mut self, f: impl FnOnce(&mut Self) -> Done<T, P>) -> Done<T, P> {
        let own = self.process.current();
        let stopped = self.find(State::Stopped)?;
        let is_there = stopped.map_or(Ok(false), |pid| self.select(pid))?;
        let done = if is_there { f(self) } else { Err(Failure::Command("nothing is stopped")) };
        self.back_to(own)?;
        done
    }

    /// Whether the program has more than one thread.
    fn has_several(&mut self) -> Done<bool, P> {
        let first = self.next(0)?.unwrap_or(0);
        Ok(self.next(first)?.is_some())
    }

    /// Forget the names once they may be wrong, as the process has executed another program.
    fn check_names(&mut self, out: &mut dyn Write) -> Done<(), P> {
        if self.names.is_some() && !self.process.is_same_program().map_err(Failure::Process)? {
            self.names = None;
            writeln!(out, "it may run another program now, so there are no names")?;
        }
        Ok(())
    }

    fn state(&mut self) -> Done<State, P> {
        let mut buf = [0; REASON_LEN];
        let reason = self.process.reason(&mut buf).map_err(Failure::Process)?;
        Ok(match reason {
            "" => State::Running,
            "pending" => State::Asleep,
            _ if is_broken(reason) => State::Broken,
            _ => State::Stopped,
        })
    }

    /// Wait until the current thread is stopped, or else any, and take the breakpoints out.
    fn wait_stopped(&mut self, is_current: bool) -> Done<(), P> {
        loop {
            self.follow()?;
            let state = self.state()?;
            let any = if is_current { None } else { self.find(State::Stopped)? };
            match state {
                State::Broken => return Err(Failure::Command("it crashed, and can't go on")),
                _ if state == State::Stopped || any.is_some() => return self.take_out(),
                State::Asleep => self.process.pause().map_err(Failure::Process)?,
                _ => self.settle()?,
            }
        }
    }

    /// Put `breaks` into the memory, all of them or none.
    fn put_in(&mut self, breaks: &Breaks) -> Done<(), P> {
        self.on_stopped(|session| session.put_in_here(breaks))
    }

    fn put_in_here(&mut self, breaks: &Breaks) -> Done<(), P> {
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

    /// Take the breakpoints out of the memory of the stopped program.  One that is gone, as after an
    /// exec, is left alone, and one that can't be taken out now is still known afterwards.
    fn take_out(&mut self) -> Done<(), P> {
        self.settle()?;
        if self.placed.len == 0 { Ok(()) } else { self.on_stopped(Self::take_out_here) }
    }

    fn take_out_here(&mut self) -> Done<(), P> {
        while let Some(&placed) = self.placed.all().last() {
            let mut found = [0; 4];
            let len = self.process.read(placed.at, &mut found).map_err(Failure::Process)?;
            if len == found.len() && u32::from_le_bytes(found) == BREAK {
                let whole = placed.whole.to_le_bytes();
                self.process.write(placed.at, &whole).map_err(Failure::Process)?;
            }
            self.placed.len -= 1;
        }
        Ok(())
    }

    /// Have the current thread or all go on by `message`, which waits for the next stop, and take
    /// the breakpoints out then.  An interrupt stops them, but for those that are asleep in a call.
    /// After a fault the breakpoints stay, as nothing can be written any more.  Gives whether the
    /// current thread is still the one that it was.  A message to all goes by a stopped thread, which
    /// can't leave before it comes.
    fn go(&mut self, message: &str) -> Done<bool, P> {
        let own = self.process.current();
        let is_moved = |pid: u64| message == "startstopall" || pid == own;
        self.shown.iter_mut().filter(|(pid, _)| is_moved(*pid)).for_each(|shown| *shown = (0, 0));
        let sent = if message == "startstopall" {
            self.on_stopped(|session| session.send(message))
        } else {
            self.send(message)
        };
        self.follow()?;
        let has_left = self.process.current() != own;
        if sent.is_err() && self.settle().is_err() {
            return sent.map(|()| false);
        }
        if self.find(State::Stopped)?.is_some() {
            self.take_out()?;
        }
        Ok(!has_left)
    }

    /// Have the current thread, which is stopped, do one instruction, or a whole sequence that is one, and say
    /// whether it did.  A note's handler may run before the sequence, so the breakpoints that are
    /// wanted elsewhere are in the memory too.
    fn step_once(&mut self) -> Done<bool, P> {
        if self.is_reason(AT_CALL)? {
            return Ok(self.go("startsyscall")? && self.is_reason(CALL_DONE)?);
        }
        let pc = self.pc()?;
        let mut bytes = [0; 4 * (REACH + 1)];
        let len = self.process.read(pc, &mut bytes).unwrap_or(0);
        let mut words = [0; REACH + 1];
        for (word, bytes) in words.iter_mut().zip(bytes.as_chunks().0) {
            *word = u32::from_le_bytes(*bytes);
        }
        match exclusive::step(pc, &words[..len / 4]) {
            exclusive::Step::Single => Ok(self.go("step")? && self.is_reason("step")?),
            exclusive::Step::Whole(ends, count) => {
                let mut breaks = Breaks::NONE;
                for &at in &ends[..count] {
                    breaks.push(Break { at, whole: self.word(at)? });
                }
                let is_outside = |wanted: &&Break| !(pc..ends[0]).contains(&wanted.at);
                self.wanted.all().iter().filter(is_outside).for_each(|&wanted| breaks.push(wanted));
                self.put_in(&breaks)?;
                Ok(self.go("startstop")?
                    && self.is_reason("breakpoint")?
                    && ends[..count].contains(&self.pc()?))
            }
            exclusive::Step::Unknown => {
                Err(Failure::Command("no step: an atomic operation whose end isn't found"))
            }
        }
    }

    /// Have the current thread, which is stopped, leave the breakpoint that it is at, and say whether it
    /// did.  A system call may wait for what another thread does, or start or be another program.  So
    /// when there are others it isn't done but come to, and begins when all go on.  A note that is due
    /// stops the thread before that, and is told.  One that was told is delivered by a step, so that
    /// its handler begins when all go on, with the breakpoints there.
    fn leave_break(&mut self) -> Done<bool, P> {
        let pc = self.pc()?;
        let mut buf = [0; REASON_LEN];
        let reason = self.process.reason(&mut buf).map_err(Failure::Process)?;
        let has_note = reason.split(' ').next() == Some("note");
        if has_note || self.word(pc)? & CALL_MASK != CALL || !self.has_several()? {
            return self.step_once();
        }
        Ok(self.go("startsyscall")? && self.is_reason(AT_CALL)?)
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
        self.wait_stopped(true)?;
        for _ in 0..count {
            if !self.step_once()? || self.process.is_interrupted() {
                return self.tell(out);
            }
        }
        self.tell_left(out)?;
        let has_several = self.has_several()?;
        self.tell_place("step", has_several, out)
    }

    /// Have each thread leave the breakpoint that it was shown at, and then have all go on.
    fn go_on(&mut self, out: &mut dyn Write) -> Done<(), P> {
        self.wait_stopped(false)?;
        let own = self.process.current();
        let mut after = 0;
        while let Some(pid) = self.next(after)? {
            after = pid;
            if !self.select(pid)? || self.state()? != State::Stopped || !self.is_shown_at_break()? {
                continue;
            }
            match self.leave_break() {
                Ok(true) => {
                    let pc = self.pc()?;
                    if self.wanted.position(pc).is_none() {
                        self.show_at(pc);
                    }
                }
                Ok(false) => return self.tell(out),
                Err(failure) => {
                    if matches!(failure, Failure::Command(_)) {
                        self.tell_pid(true, out)?;
                        writeln!(out, "can't leave its breakpoint")?;
                        self.back_to(own)?;
                    }
                    return Err(failure);
                }
            }
        }
        self.back_to(own)?;
        let wanted = self.wanted;
        self.put_in(&wanted)?;
        if self.process.is_interrupted() {
            self.take_out()?;
        } else {
            self.go("startstopall")?;
            if let Some(pid) = self.find_by(Self::has_reason)? {
                self.select(pid)?;
            }
        }
        self.tell(out)
    }

    fn is_shown_at_break(&mut self) -> Done<bool, P> {
        let place = (self.process.current(), self.pc()?);
        Ok(self.wanted.position(place.1).is_some()
            && self.shown.contains(&place)
            && !self.is_reason(AT_CALL)?)
    }

    /// Whether the current thread is stopped or was ended by what itself did.
    fn has_reason(&mut self) -> Done<bool, P> {
        let mut buf = [0; REASON_LEN];
        let reason = self.process.reason(&mut buf).map_err(Failure::Process)?;
        Ok(!["", "pending", "stop", "step", AT_CALL, CALL_DONE].contains(&reason))
    }

    /// Remember that the current thread was shown to be at `pc`.
    fn show_at(&mut self, pc: u64) {
        let pid = self.process.current();
        let old = self.shown.iter().position(|shown| shown.0 == pid).unwrap_or(SHOWN_MAX - 1);
        self.shown[..=old].rotate_right(1);
        self.shown[0] = (pid, pc);
    }

    /// Say that another thread is the current one, if that is new.
    fn tell_left(&mut self, out: &mut dyn Write) -> Done<(), P> {
        if let Some(old) = self.left.take() {
            writeln!(out, "{old} has left, and {} is current", self.process.current())?;
        }
        Ok(())
    }

    /// Write why the current thread is stopped, and where, and the same of every other that has a
    /// reason of its own which wasn't told yet.
    fn tell(&mut self, out: &mut dyn Write) -> Done<(), P> {
        self.tell_left(out)?;
        let own = self.process.current();
        let has_several = self.has_several()?;
        self.tell_one(has_several, out)?;
        let mut after = 0;
        while let Some(pid) = self.next(after)? {
            after = pid;
            if pid != own && self.select(pid)? && self.has_reason()? && !self.is_shown()? {
                self.tell_one(true, out)?;
            }
        }
        self.back_to(own)
    }

    fn is_shown(&mut self) -> Done<bool, P> {
        let place = (self.process.current(), self.pc()?);
        Ok(self.shown.contains(&place))
    }

    /// Write why the current thread is stopped, and where, after its pid if `has_several`.
    fn tell_one(&mut self, has_several: bool, out: &mut dyn Write) -> Done<(), P> {
        let mut buf = [0; REASON_LEN];
        let reason = self.process.reason(&mut buf).map_err(Failure::Process)?;
        if !["", "pending"].contains(&reason) {
            self.settle()?;
            return self.tell_place(reason, has_several, out);
        }
        self.tell_pid(has_several, out)?;
        let what = match reason {
            "" => "it runs",
            _ => "asleep in a call, and stops when that is done",
        };
        Ok(writeln!(out, "{what}")?)
    }

    fn tell_pid(&mut self, has_several: bool, out: &mut dyn Write) -> Done<(), P> {
        if has_several {
            write!(out, "{} ", self.process.current())?;
        }
        Ok(())
    }

    fn tell_place(&mut self, reason: &str, has_several: bool, out: &mut dyn Write) -> Done<(), P> {
        self.check_names(out)?;
        self.tell_pid(has_several, out)?;
        let pc = self.pc()?;
        self.show_at(pc);
        Ok(writeln!(out, "{}: {}", Clean(reason), Place::new(self.names, pc))?)
    }

    /// Write a line for each thread, with a mark at the current one, and its stack if `has_stacks`.
    fn threads(&mut self, has_stacks: bool, out: &mut dyn Write) -> Done<(), P> {
        let own = self.process.current();
        let mut after = 0;
        while let Some(pid) = self.next(after)? {
            after = pid;
            if !self.select(pid)? {
                continue;
            }
            let mut buf = [0; REASON_LEN];
            let reason = match self.process.reason(&mut buf).map_err(Failure::Process)? {
                "pending" => "asleep",
                reason => reason,
            };
            let place = Place::new(self.names, self.pc()?);
            let mark = if pid == own { '>' } else { ' ' };
            writeln!(out, "{mark} {pid} {}: {place}", Clean(reason))?;
            if has_stacks {
                self.stack(out)?;
            }
        }
        self.back_to(own)
    }

    /// Have the thread that `text` says be the current one.
    fn thread(&mut self, text: &str, out: &mut dyn Write) -> Done<(), P> {
        let pid: Option<u64> = text.parse().ok().filter(|&pid| pid > 0);
        let pid = pid.ok_or(Failure::Command("a thread is a decimal number"))?;
        if self.next(pid - 1)? != Some(pid) || !self.select(pid)? {
            return Err(Failure::Command("no thread has that number"));
        }
        self.tell(out)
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
        if self.state()? == State::Stopped {
            self.show_at(registers[PC]);
        }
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
            if self.read(fp, &mut record)? < record.len() {
                break;
            }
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
            let whole = self.word(at)?;
            if self.wanted.len == BREAKS_MAX {
                return Err(Failure::Command("there are too many breakpoints"));
            }
            self.wanted.push(Break { at, whole });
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

/// Whether a process that is stopped for `reason` had a fault.
fn is_broken(reason: &str) -> bool {
    reason.split(' ').next() == Some("broken")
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
