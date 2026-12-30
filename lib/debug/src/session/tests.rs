use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;

use super::*;
use crate::stack::tests::table_from;

const TEXT: u64 = 0x1_0000;
const STACK: u64 = 0x8_0000;
const NOP: u32 = 0xd503_201f;
const CALL: u32 = 0x9400_0001;
const LDAXR: u32 = 0x885f_fc01;
const STXR: u32 = 0x8802_7c03;

/// A process whose instructions each only go on to the next.
struct Fake {
    registers: Registers,
    text: Vec<u32>,
    stack: Vec<u64>,
    reason: String,
    /// What each next message that lets it run does instead of that.
    events: VecDeque<Event>,
    messages: Vec<String>,
    /// How often it is asked why until a pending stop has come.
    sleeps: usize,
}

enum Event {
    /// It stops with this reason.
    Reason(&'static str),
    /// The wait is interrupted while it is asleep.
    Asleep,
    /// It ends.
    Ended,
    /// It runs another program, up to its first instruction.
    Exec,
}

#[derive(Clone)]
struct Shared(Rc<RefCell<Fake>>);

impl Process for Shared {
    type Error = &'static str;

    fn registers(&mut self) -> Result<Registers, &'static str> {
        Ok(self.0.borrow().registers)
    }

    fn read(&mut self, at: u64, buf: &mut [u8]) -> Result<usize, &'static str> {
        let fake = self.0.borrow();
        let text = fake.text.iter().flat_map(|word| word.to_le_bytes());
        let stack = fake.stack.iter().flat_map(|word| word.to_le_bytes());
        let (start, bytes): (u64, Vec<u8>) =
            if at < STACK { (TEXT, text.collect()) } else { (STACK, stack.collect()) };
        let rest = at.checked_sub(start).and_then(|at| bytes.get(at as usize..));
        let rest = rest.filter(|rest| !rest.is_empty()).ok_or("bad address")?;
        let len = rest.len().min(buf.len());
        buf[..len].copy_from_slice(&rest[..len]);
        Ok(len)
    }

    fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), &'static str> {
        let mut fake = self.0.borrow_mut();
        assert!(!["", "pending"].contains(&fake.reason.as_str()), "a write while it isn't stopped");
        let word = u32::from_le_bytes(bytes.try_into().expect("a word"));
        fake.text[(at - TEXT) as usize / 4] = word;
        Ok(())
    }

    fn send(&mut self, message: &str) -> Result<(), &'static str> {
        let mut fake = self.0.borrow_mut();
        fake.messages.push(message.into());
        if fake.reason == "ended" {
            return Err("process does not exist");
        }
        match message {
            "stop" if fake.reason.is_empty() => fake.reason = "stop".into(),
            "stop" => {}
            "start" => fake.reason = String::new(),
            "kill" => fake.reason = "ended".into(),
            "step" | "startstop" => {
                assert!(!["", "pending"].contains(&fake.reason.as_str()), "it isn't stopped");
                match fake.events.pop_front() {
                    Some(Event::Reason(reason)) => fake.reason = reason.into(),
                    Some(Event::Asleep) => {
                        (fake.reason, fake.sleeps) = ("pending".into(), 3);
                        return Err("interrupted");
                    }
                    Some(Event::Ended) => {
                        fake.reason = "ended".into();
                        return Err("process does not exist");
                    }
                    Some(Event::Exec) => {
                        fake.text.fill(NOP + 1);
                        (fake.registers[PC], fake.reason) = (TEXT, "hang".into());
                    }
                    None if message == "step" => {
                        let pc = fake.registers[PC];
                        assert_ne!(fake.text[(pc - TEXT) as usize / 4], BREAK);
                        (fake.registers[PC], fake.reason) = (pc + 4, "step".into());
                    }
                    None => {
                        let at = (fake.registers[PC] - TEXT) as usize / 4;
                        let found = fake.text[at..].iter().position(|&word| word == BREAK);
                        let by = found.expect("it runs for ever") as u64;
                        fake.registers[PC] += 4 * by;
                        fake.reason = "breakpoint".into();
                    }
                }
            }
            other => panic!("{other}"),
        }
        Ok(())
    }

    fn reason<'a>(&mut self, buf: &'a mut [u8; REASON_LEN]) -> Result<&'a str, &'static str> {
        let reason = &self.0.borrow().reason;
        if reason == "ended" {
            return Err("process does not exist");
        }
        buf[..reason.len()].copy_from_slice(reason.as_bytes());
        Ok(str::from_utf8(&buf[..reason.len()]).expect("text"))
    }

    fn pause(&mut self) -> Result<(), &'static str> {
        let mut fake = self.0.borrow_mut();
        fake.sleeps -= 1;
        if fake.sleeps == 0 {
            fake.reason = "stop".into();
        }
        Ok(())
    }
}

/// Run `f` with a session of a stopped process that has the instructions `text`, and the process.
fn with(text: &[u32], f: impl FnOnce(&mut Session<Shared>, &Shared)) {
    let table =
        table_from(TEXT, &[(0, 16, "ls::main"), (16, 16, "ls::show"), (32, 64, "rc::show")]);
    let names = Names::parse(&table).expect("a table");
    let mut registers = [0; 34];
    (registers[PC], registers[SP]) = (TEXT, STACK);
    let fake = Shared(Rc::new(RefCell::new(Fake {
        registers,
        text: text.into(),
        stack: vec![0; 8],
        reason: "stop".into(),
        events: VecDeque::new(),
        messages: Vec::new(),
        sleeps: 0,
    })));
    f(&mut Session::new(fake.clone(), Some(&names)), &fake);
    assert!(fake.0.borrow().text.iter().all(|&word| word != BREAK), "a breakpoint was left");
}

/// What `line` writes, and what it gives.
fn run(session: &mut Session<Shared>, line: &str) -> (String, Done<Next, Shared>) {
    let mut out = String::new();
    let done = session.command(line, &mut out);
    (out, done)
}

#[track_caller]
fn expect(session: &mut Session<Shared>, line: &str, wanted: &str) {
    assert_eq!(run(session, line), (wanted.into(), Ok(Next::Command)), "{line}");
}

#[track_caller]
fn expect_wrong(session: &mut Session<Shared>, line: &str, why: &'static str) {
    assert_eq!(run(session, line).1, Err(Failure::Command(why)), "{line}");
}

#[test]
fn it_goes_from_one_breakpoint_to_the_next() {
    with(&[NOP; 24], |session, fake| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, " break  10018 ", "break ls::show+0x8\n");
        expect(session, "break", "10010 ls::show+0x0\n10018 ls::show+0x8\n");
        assert!(fake.0.borrow().messages.is_empty());
        expect(session, "cont", "breakpoint: ls::show+0x0\n");
        expect(session, "mem 10010 1", "10010: d503201fd503201f\n");
        expect(session, "step", "step: ls::show+0x4\n");
        expect(session, "cont", "breakpoint: ls::show+0x8\n");
        assert_eq!(fake.0.borrow().messages, ["startstop", "step", "startstop"]);
        expect(session, "delete ls::show+8", "");
        expect(session, "break rc::show+0x4", "break rc::show+0x4\n");
        expect(session, "cont", "breakpoint: rc::show+0x4\n");
        expect(session, "delete", "");
        expect(session, "break", "");
        expect(session, "step 5", "step: rc::show+0x18\n");
        assert_eq!(run(session, "quit").1, Ok(Next::Quit));
        assert_eq!(fake.0.borrow().reason, "");
    });
}

/// An atomic sequence is done as a whole, from a breakpoint too, and one without an end isn't.
#[test]
fn it_steps_over_a_sequence() {
    let mut text = [NOP; 24];
    (text[2], text[4], text[20]) = (LDAXR, STXR, LDAXR);
    with(&text, |session, fake| {
        expect(session, "break 10008", "break ls::main+0x8\n");
        expect(session, "break 10014", "break ls::show+0x4\n");
        expect(session, "cont", "breakpoint: ls::main+0x8\n");
        expect(session, "step", "step: ls::show+0x4\n");
        expect(session, "step", "step: ls::show+0x8\n");
        assert_eq!(fake.0.borrow().messages, ["startstop", "startstop", "step"]);
        fake.0.borrow_mut().registers[PC] = TEXT + 8;
        expect(session, "cont", "breakpoint: ls::show+0x4\n");
        fake.0.borrow_mut().registers[PC] = TEXT + 80;
        let why = "no step: an atomic operation whose end isn't found";
        expect_wrong(session, "step", why);
    });
}

/// Another stop comes first: a note, a fault, or the end of the process.
#[test]
fn it_tells_of_other_stops() {
    with(&[NOP; 24], |session, fake| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        fake.0.borrow_mut().events.extend([
            Event::Reason("note a\u{1b}b"),
            Event::Reason("broken fault"),
            Event::Reason("note alarm"),
        ]);
        expect(session, "cont", "note a?b: ls::main+0x0\n");
        expect(session, "step 3", "broken fault: ls::main+0x0\n");
        fake.0.borrow_mut().registers[PC] = TEXT + 16;
        expect(session, "cont", "note alarm: ls::show+0x0\n");
        assert_eq!(fake.0.borrow().messages, ["startstop", "step", "step"]);
        fake.0.borrow_mut().registers[PC] = TEXT;
        fake.0.borrow_mut().events.push_back(Event::Reason("breakpoint"));
        expect(session, "step", "breakpoint: ls::main+0x0\n");
        assert_eq!(run(session, "kill").1, Ok(Next::Quit));
        let gone = Err(Failure::Process("process does not exist"));
        assert_eq!(run(session, "cont").1, gone);
        fake.0.borrow_mut().reason = "stop".into();
        fake.0.borrow_mut().events.push_back(Event::Ended);
        assert_eq!(run(session, "step").1, gone);
    });
}

/// While it is asleep its breakpoints stay, but aren't shown.  The next command that has it go on
/// waits until it is stopped, and so does the end.
#[test]
fn a_sleeper_keeps_its_breakpoints() {
    for last in ["cont", "step", "quit"] {
        with(&[NOP; 24], |session, fake| {
            expect(session, "break ls::show", "break ls::show+0x0\n");
            fake.0.borrow_mut().events.push_back(Event::Asleep);
            expect(session, "cont", "asleep in a call, and stops when that is done\n");
            assert_eq!(fake.0.borrow().text[4], BREAK);
            expect(session, "mem 1000e 1", "1000e: 201fd503201fd503\n");
            expect(session, "mem 10010 1", "10010: d503201fd503201f\n");
            expect(session, "break ls::show+4", "break ls::show+0x4\n");
            match last {
                "cont" => expect(session, "cont", "breakpoint: ls::show+0x0\n"),
                "step" => expect(session, "step", "step: ls::main+0x4\n"),
                _ => assert_eq!(run(session, last), (String::new(), Ok(Next::Quit))),
            }
            assert_eq!(fake.0.borrow().sleeps, 0);
        });
    }
}

/// The instructions of another program are left alone, and get no breakpoints.
#[test]
fn an_exec_takes_the_breakpoints_away() {
    with(&[NOP; 24], |session, fake| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        fake.0.borrow_mut().events.push_back(Event::Exec);
        expect(session, "cont", "hang: ls::main+0x0\n");
        assert!(fake.0.borrow().text.iter().all(|&word| word == NOP + 1));
        expect_wrong(session, "cont", "another program is there: delete the breakpoints");
    });
}

#[test]
fn it_shows_registers_and_the_stack() {
    let mut text = [NOP; 24];
    (text[1], text[5]) = (CALL, CALL);
    with(&text, |session, fake| {
        {
            let mut fake = fake.0.borrow_mut();
            fake.stack[..4].copy_from_slice(&[STACK + 16, TEXT + 24, 0, TEXT + 8]);
            (fake.registers[0], fake.registers[PC]) = (0xabc, TEXT + 36);
            (fake.registers[FP], fake.registers[LR]) = (STACK, TEXT + 8);
        }
        let stack =
            "    rc::show+0x4\n    ls::main+0x8 perhaps\n    ls::show+0x8\n    ls::main+0x8\n";
        expect(session, "stack", stack);
        let (text, _) = run(session, "regs");
        assert_eq!(text.lines().count(), 13);
        assert!(text.starts_with("x0  0000000000000abc  x1  0000000000000000  x2  "));
        assert!(text.ends_with("pc  0000000000010024  rc::show+0x4\n"));
        for (fp, count) in [(0, 2), (4, 2), (STACK + 16, 2), (0x9_0000, 2)] {
            fake.0.borrow_mut().registers[FP] = fp;
            assert_eq!(run(session, "stack").0.lines().count(), count, "{fp:#x}");
        }
        fake.0.borrow_mut().stack[0] = STACK;
        fake.0.borrow_mut().registers[FP] = STACK;
        assert_eq!(run(session, "stack").0.lines().count(), 3);
    });
}

#[test]
fn a_wrong_command_does_nothing() {
    with(&[NOP; 24], |session, fake| {
        for (line, why) in [
            ("jump", "no such command"),
            ("cont 3", "no such command"),
            ("quit now", "no such command"),
            ("step x", "a count is a decimal number"),
            ("break 10002", "no instruction starts there"),
            ("break show", "several functions have that name"),
            ("break w", "no function has that name"),
            ("break 0xg", "that is no address"),
            ("break 1000000000000000000", "that is no address"),
            ("mem", "no function has that name"),
            ("mem 10000 1025", "that is too much memory at once"),
            ("mem 10058 2", "the memory ends there"),
            ("delete main", "no breakpoint is there"),
        ] {
            expect_wrong(session, line, why);
        }
        assert_eq!(run(session, "break 90000").1, Err(Failure::Process("bad address")));
        expect(session, "", "");
        expect(session, "break main", "break ls::main+0x0\n");
        for at in 1..BREAKS_MAX {
            assert_eq!(run(session, &format!("break {:x}", 0x10000 + 4 * at)).1, Ok(Next::Command));
        }
        expect_wrong(session, "break 10050", "there are too many breakpoints");
        assert!(fake.0.borrow().messages.is_empty());
    });
}
