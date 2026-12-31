//! A program of several threads.

use super::*;

/// The threads of a program whose instructions each only go on to the next, and from the last to
/// the first.
struct Team {
    text: Vec<u32>,
    threads: Vec<Thread>,
    current: u64,
    messages: Vec<String>,
    /// What each next message that lets one or all run does instead of that.
    events: VecDeque<Act>,
    /// What the next stop of all does instead of that.
    at_stop: Option<Act>,
    /// Whether the threads can't be told.
    is_untold: bool,
    is_interrupted: bool,
    killed: Vec<u64>,
}

type Act = fn(&mut Team) -> Result<(), &'static str>;

#[derive(Clone)]
struct Thread {
    pid: u64,
    pc: u64,
    reason: &'static str,
    /// How often it did the instruction at [`AT`].
    count: usize,
}

const AT: u64 = TEXT + 16;
const SVC: u32 = 0xd400_0001;
const GONE: &str = "process does not exist";

impl Team {
    fn new(pids: &[u64]) -> Team {
        let thread = |&pid| Thread { pid, pc: TEXT, reason: "stop", count: 0 };
        Team {
            text: vec![NOP; 24],
            threads: pids.iter().map(thread).collect(),
            current: pids[0],
            messages: Vec::new(),
            events: VecDeque::new(),
            at_stop: None,
            is_untold: false,
            is_interrupted: false,
            killed: Vec::new(),
        }
    }

    fn index(&self, pid: u64) -> Result<usize, &'static str> {
        self.threads.iter().position(|thread| thread.pid == pid).ok_or(GONE)
    }

    fn thread(&mut self, pid: u64) -> &mut Thread {
        let index = self.index(pid).expect("it is there");
        &mut self.threads[index]
    }

    fn word(&self, at: u64) -> u32 {
        self.text[(at - TEXT) as usize / 4]
    }

    /// Have the thread `index` do an instruction, or stop at a breakpoint.
    fn run_one(&mut self, index: usize) {
        let end = TEXT + 4 * self.text.len() as u64;
        let is_at_break = self.word(self.threads[index].pc) == BREAK;
        let thread = &mut self.threads[index];
        if is_at_break {
            thread.reason = "breakpoint";
            return;
        }
        thread.count += usize::from(thread.pc == AT);
        thread.pc = if thread.pc + 4 == end { TEXT } else { thread.pc + 4 };
    }

    /// Have all go on, the one that comes `n`th by `n` instructions a turn, until one stops.
    fn run_all(&mut self) {
        let is_stopped = |thread: &Thread| !["", "pending"].contains(&thread.reason);
        self.threads.iter_mut().filter(|thread| is_stopped(thread)).for_each(|thread| {
            thread.reason = "";
        });
        for _ in 0..1000 {
            for index in 0..self.threads.len() {
                for _ in 0..=index {
                    if self.threads[index].reason.is_empty() {
                        self.run_one(index);
                    }
                }
            }
            if self.threads.iter().any(is_stopped) {
                return self.stop_all();
            }
        }
        panic!("it runs for ever");
    }

    fn stop_all(&mut self) {
        self.threads.iter_mut().filter(|thread| thread.reason.is_empty()).for_each(|thread| {
            thread.reason = "stop";
        });
    }

    fn end(&mut self, pid: u64) {
        self.threads.retain(|thread| thread.pid != pid);
    }
}

#[derive(Clone)]
struct Program(Rc<RefCell<Team>>);

impl Process for Program {
    type Error = &'static str;

    fn registers(&mut self) -> Result<Registers, &'static str> {
        let team = self.0.borrow();
        let mut registers = [0; 34];
        registers[PC] = team.threads[team.index(team.current)?].pc;
        Ok(registers)
    }

    fn read(&mut self, at: u64, buf: &mut [u8]) -> Result<usize, &'static str> {
        let team = self.0.borrow();
        team.index(team.current)?;
        let bytes: Vec<u8> = team.text.iter().flat_map(|word| word.to_le_bytes()).collect();
        let rest = at.checked_sub(TEXT).and_then(|at| bytes.get(at as usize..)).unwrap_or(&[]);
        let len = rest.len().min(buf.len());
        buf[..len].copy_from_slice(&rest[..len]);
        Ok(len)
    }

    fn write(&mut self, at: u64, bytes: &[u8]) -> Result<(), &'static str> {
        let mut team = self.0.borrow_mut();
        let own = team.current;
        if ["", "pending"].contains(&team.thread(own).reason) {
            return Err("process not stopped");
        }
        assert!(team.threads.iter().all(|thread| !thread.reason.is_empty()), "one still runs");
        team.text[(at - TEXT) as usize / 4] = u32::from_le_bytes(bytes.try_into().expect("a word"));
        Ok(())
    }

    fn current(&self) -> u64 {
        self.0.borrow().current
    }

    fn next(&mut self, after: u64) -> Result<Option<u64>, &'static str> {
        let team = self.0.borrow();
        if team.is_untold {
            return Err("no memory");
        }
        Ok(team.threads.iter().map(|thread| thread.pid).filter(|&pid| pid > after).min())
    }

    fn select(&mut self, pid: u64) -> Result<bool, &'static str> {
        let mut team = self.0.borrow_mut();
        let is_there = team.index(pid).is_ok();
        if is_there {
            team.current = pid;
        }
        Ok(is_there)
    }

    fn follow(&mut self) -> Result<bool, &'static str> {
        let mut team = self.0.borrow_mut();
        let left = team.index(team.current).is_err().then(|| team.threads.first()).flatten();
        let Some(pid) = left.map(|thread| thread.pid) else { return Ok(false) };
        team.current = pid;
        Ok(true)
    }

    fn send(&mut self, message: &str) -> Result<(), &'static str> {
        let mut team = self.0.borrow_mut();
        if message != "stopall" {
            team.messages.push(message.into());
        }
        let own = team.index(team.current)?;
        match message {
            "stopall" => match team.at_stop.take() {
                Some(act) => return act(&mut team),
                None => team.stop_all(),
            },
            "kill" => {
                let pid = team.current;
                team.killed.push(pid);
            }
            "startall" => {
                assert!(team.text.iter().all(|&word| word != BREAK), "a breakpoint was left");
                team.threads.iter_mut().for_each(|thread| thread.reason = "");
            }
            "startsyscall" if team.threads[own].reason == "syscall" => {
                team.threads[own].reason = "syscall done";
            }
            "startsyscall" => {
                assert_eq!(team.word(team.threads[own].pc), SVC, "it does no call");
                if let Some(act) = team.events.pop_front() {
                    return act(&mut team);
                }
                team.run_one(own);
                team.threads[own].reason = "syscall";
            }
            "step" | "startstop" | "startstopall" => {
                if let Some(act) = team.events.pop_front() {
                    return act(&mut team);
                }
                if message == "step" {
                    assert_eq!(team.text.iter().filter(|&&word| word == BREAK).count(), 0);
                    team.run_one(own);
                    team.threads[own].reason = "step";
                } else {
                    team.run_all();
                }
            }
            other => panic!("{other}"),
        }
        Ok(())
    }

    fn reason<'a>(&mut self, buf: &'a mut [u8; REASON_LEN]) -> Result<&'a str, &'static str> {
        let team = self.0.borrow();
        let reason = team.threads[team.index(team.current)?].reason;
        buf[..reason.len()].copy_from_slice(reason.as_bytes());
        Ok(str::from_utf8(&buf[..reason.len()]).expect("text"))
    }

    fn pause(&mut self) -> Result<(), &'static str> {
        let mut team = self.0.borrow_mut();
        let asleep = team.threads.iter_mut().filter(|thread| thread.reason == "pending");
        asleep.for_each(|thread| thread.reason = "stop");
        Ok(())
    }

    fn is_same_program(&mut self) -> Result<bool, &'static str> {
        Ok(true)
    }

    fn is_interrupted(&mut self) -> bool {
        self.0.borrow().is_interrupted
    }
}

/// Run `f` with a session of a stopped program with the threads `pids`, and the program.
fn with(pids: &[u64], f: impl FnOnce(&mut Session<Program>, &Program)) {
    let table = table_from(TEXT, &[(0, 16, "ls::main"), (16, 80, "ls::show")]);
    let names = Names::parse(&table).expect("a table");
    let program = Program(Rc::new(RefCell::new(Team::new(pids))));
    f(&mut Session::new(program.clone(), Some(&names)), &program);
}

fn run(session: &mut Session<Program>, line: &str) -> (String, Done<Next, Program>) {
    let mut out = String::new();
    let done = session.command(line, &mut out);
    (out, done)
}

#[track_caller]
fn expect(session: &mut Session<Program>, line: &str, wanted: &str) {
    assert_eq!(run(session, line), (wanted.into(), Ok(Next::Command)), "{line}");
}

/// Each thread is told of each time that it comes to a breakpoint, whoever is stepped over it
/// meanwhile, and those that stand there when all go on do its instruction once.
#[test]
fn no_thread_passes_a_breakpoint_unseen() {
    with(&[5, 7, 11, 20], |session, program| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "break ls::show+4", "break ls::show+0x4\n");
        let mut told = [(5, 0), (7, 0), (11, 0), (20, 0)];
        for _ in 0..200 {
            let (text, done) = run(session, "cont");
            assert_eq!(done, Ok(Next::Command));
            assert!(!text.is_empty());
            for line in text.lines().filter(|line| line.ends_with("breakpoint: ls::show+0x0")) {
                let pid = line.split(' ').next().and_then(|pid| pid.parse().ok()).expect("a pid");
                told.iter_mut().find(|told| told.0 == pid).expect("it is one").1 += 1;
            }
        }
        for (pid, told) in told {
            let thread = program.0.borrow_mut().thread(pid).clone();
            let stands_there = usize::from(thread.pc == AT && thread.reason == "breakpoint");
            assert!(told > 5);
            assert_eq!(thread.count, told - stands_there, "{pid}");
        }
        assert_eq!(run(session, "quit").1, Ok(Next::Quit));
        assert!(program.0.borrow().threads.iter().all(|thread| thread.reason.is_empty()));
    });
}

/// One that is stopped with the others as it comes to a breakpoint has yet to stop for it, and one
/// that was shown there has not.
#[test]
fn only_a_place_that_was_shown_is_stepped_over() {
    with(&[5, 7], |session, program| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        for pid in [5, 7] {
            program.0.borrow_mut().thread(pid).pc = AT;
        }
        expect(session, "thread 5", "5 stop: ls::show+0x0\n");
        expect(session, "cont", "7 breakpoint: ls::show+0x0\n");
        assert_eq!(program.0.borrow().messages, ["step", "startstopall"]);
        let counts: Vec<usize> = program.0.borrow().threads.iter().map(|one| one.count).collect();
        assert_eq!(counts, [1, 0]);
    });
}

/// One that comes back to where it was shown, just as another stops all, has yet to stop there.
#[test]
fn a_place_is_shown_once() {
    with(&[5, 7], |session, program| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "break ls::show+4", "break ls::show+0x4\n");
        program.0.borrow_mut().thread(5).pc = AT;
        expect(session, "cont", "5 breakpoint: ls::show+0x0\n");
        program.0.borrow_mut().events.extend([
            (|team| {
                team.run_one(0);
                team.threads[0].reason = "step";
                Ok(())
            }) as Act,
            |team| {
                (team.thread(5).pc, team.thread(5).reason) = (AT, "stop");
                (team.thread(7).pc, team.thread(7).reason) = (AT + 4, "breakpoint");
                Ok(())
            },
        ]);
        expect(session, "cont", "7 breakpoint: ls::show+0x4\n");
        expect(session, "cont", "5 breakpoint: ls::show+0x0\n");
        assert_eq!(program.0.borrow_mut().thread(5).count, 1);
    });
    with(&[5, 7], |session, program| {
        program.0.borrow_mut().thread(5).pc = AT;
        expect(session, "thread 5", "5 stop: ls::show+0x0\n");
        expect(session, "thread 7", "7 stop: ls::main+0x0\n");
        program.0.borrow_mut().events.push_back(|team| {
            team.thread(7).reason = "note alarm";
            Ok(())
        });
        expect(session, "cont", "7 note alarm: ls::main+0x0\n");
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "cont", "5 breakpoint: ls::show+0x0\n");
    });
}

/// A step moves the current thread alone.
#[test]
fn a_step_is_of_one() {
    with(&[5, 7], |session, program| {
        expect(session, "threads", "> 5 stop: ls::main+0x0\n  7 stop: ls::main+0x0\n");
        expect(session, "thread 7", "7 stop: ls::main+0x0\n");
        expect(session, "step 3", "7 step: ls::main+0xc\n");
        assert_eq!(program.0.borrow_mut().thread(5).pc, TEXT);
        let stacks =
            "  5 stop: ls::main+0x0\n    ls::main+0x0\n> 7 step: ls::main+0xc\n    ls::main+0xc\n";
        expect(session, "stacks", stacks);
        for (line, why) in [
            ("thread 6", "no thread has that number"),
            ("thread", "a thread is a decimal number"),
            ("thread 0", "a thread is a decimal number"),
            ("threads 5", "no such command"),
        ] {
            assert_eq!(run(session, line).1, Err(Failure::Command(why)), "{line}");
        }
    });
}

/// One that is asleep doesn't keep the others from going on, but a step of it waits.
#[test]
fn a_sleeper_is_waited_for_only_when_it_must_be() {
    with(&[5, 7], |session, program| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        program.0.borrow_mut().thread(5).reason = "pending";
        expect(session, "threads", "> 5 asleep: ls::main+0x0\n  7 stop: ls::main+0x0\n");
        expect(session, "cont", "7 breakpoint: ls::show+0x0\n");
        assert_eq!(program.0.borrow_mut().thread(5).reason, "pending");
        assert!(program.0.borrow().text.iter().all(|&word| word == NOP));
        let asleep = "5 asleep in a call, and stops when that is done\n";
        expect(session, "thread 5", asleep);
        expect(session, "step", "5 step: ls::main+0x4\n");
    });
}

/// When the current thread ends, by itself or in a step, another is current.  When a fault ends
/// all but one, that is.
#[test]
fn another_follows_one_that_ends() {
    with(&[5, 7, 9], |session, program| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        program.0.borrow_mut().events.push_back(|team| {
            team.end(5);
            team.run_all();
            Ok(())
        });
        let text = "5 has left, and 7 is current\n9 breakpoint: ls::show+0x0\n";
        let (found, done) = run(session, "cont");
        assert_eq!(done, Ok(Next::Command));
        assert_eq!(found.lines().last(), text.lines().last());
        assert!(found.starts_with("5 has left, and "), "{found}");

        let current = program.0.borrow().current;
        assert_eq!(current, 9);
        program.0.borrow_mut().events.push_back(|team| {
            team.end(9);
            Err(GONE)
        });
        expect(session, "step", "9 has left, and 7 is current\nstop: ls::main+0xc\n");
        program.0.borrow_mut().end(7);
        assert_eq!(run(session, "cont").1, Err(Failure::Process(GONE)));
    });
    with(&[5, 7], |session, program| {
        program.0.borrow_mut().events.push_back(|team| {
            team.end(5);
            team.thread(7).reason = "broken fault";
            Ok(())
        });
        let text = "5 has left, and 7 is current\nbroken fault: ls::main+0x0\n";
        expect(session, "cont", text);
        assert_eq!(run(session, "quit").1, Ok(Next::Quit));
        assert_eq!(program.0.borrow().messages, ["startstopall"]);
    });
}

/// One that stops for another reason while it is stepped over its breakpoint ends the `cont`, and
/// nobody has moved but those that were stepped.
#[test]
fn a_note_ends_a_cont_before_all_go_on() {
    with(&[5, 7], |session, program| {
        expect(session, "break ls::main", "break ls::main+0x0\n");
        for pid in ["5", "7"] {
            let told = format!("{pid} stop: ls::main+0x0\n");
            expect(session, &format!("thread {pid}"), &told);
        }
        program.0.borrow_mut().events.extend([
            (|team| {
                team.run_one(0);
                team.threads[0].reason = "step";
                Ok(())
            }) as Act,
            |team| {
                team.thread(7).reason = "note alarm";
                Ok(())
            },
        ]);
        expect(session, "cont", "7 note alarm: ls::main+0x0\n");
        assert_eq!(program.0.borrow().messages, ["step", "step"]);
        expect(session, "threads", "  5 step: ls::main+0x4\n> 7 note alarm: ls::main+0x0\n");
    });
}

/// A thread leaves a breakpoint at a system call to the entry of that only, as the call may wait for
/// another thread.  A step from there ends the call.  One that is alone does the whole call.
#[test]
fn a_call_begins_when_all_go_on() {
    for pids in [&[5, 7][..], &[5]] {
        with(pids, |session, program| {
            program.0.borrow_mut().text[4] = SVC;
            program.0.borrow_mut().thread(5).pc = AT;
            expect(session, "break ls::show", "break ls::show+0x0\n");
            expect(session, "break ls::show+4", "break ls::show+0x4\n");
            assert!(run(session, "regs").0.ends_with("ls::show+0x0\n"));
            let (leaves, who) = if pids.len() > 1 { ("startsyscall", "5 ") } else { ("step", "") };
            expect(session, "cont", &format!("{who}breakpoint: ls::show+0x4\n"));
            assert_eq!(program.0.borrow().messages, [leaves, "startstopall"]);
            assert_eq!(program.0.borrow_mut().thread(5).count, 1);
        });
    }
    with(&[5, 7], |session, program| {
        program.0.borrow_mut().text[4] = SVC;
        expect(session, "break ls::show", "break ls::show+0x0\n");
        for pid in [5, 7] {
            program.0.borrow_mut().thread(pid).pc = AT;
            assert_eq!(run(session, &format!("thread {pid}")).1, Ok(Next::Command));
        }
        program.0.borrow_mut().text[4] = NOP;
        program.0.borrow_mut().thread(5).reason = "syscall";
        assert!(run(session, "thread 5").0.starts_with("5 syscall: "));
        expect(session, "step", "5 step: ls::show+0x0\n");
        assert_eq!(program.0.borrow().messages, ["startsyscall"]);
    });
}

/// Where a sleeper is it wasn't shown to stop, so it does that once it comes back, whatever was
/// looked at.
#[test]
fn a_sleeper_is_not_shown_at_a_breakpoint() {
    with(&[5, 7], |session, program| {
        program.0.borrow_mut().thread(5).pc = AT;
        program.0.borrow_mut().thread(5).reason = "pending";
        assert!(run(session, "regs").0.ends_with("ls::show+0x0\n"));
        expect(session, "break ls::show", "break ls::show+0x0\n");
        program.0.borrow_mut().thread(5).reason = "stop";
        expect(session, "cont", "5 breakpoint: ls::show+0x0\n");
        assert_eq!(program.0.borrow_mut().thread(5).count, 0);
    });
}

/// However many there are, each is told of once.
#[test]
fn many_are_told_of_once() {
    let pids: Vec<u64> = (1..=100).collect();
    with(&pids, |session, program| {
        expect(session, "break ls::show", "break ls::show+0x0\n");
        for thread in &mut program.0.borrow_mut().threads {
            (thread.pc, thread.reason) = (AT, "breakpoint");
        }
        assert_eq!(run(session, "thread 1").0.lines().count(), 100);
        expect(session, "thread 1", "1 breakpoint: ls::show+0x0\n");
        assert_eq!(run(session, "cont").1, Ok(Next::Command));
        let steps = program.0.borrow().messages.iter().filter(|&one| one == "step").count();
        assert_eq!(steps, 100);
    });
}

/// A program of which all threads are asleep goes on too when the debugger leaves it.
#[test]
fn sleepers_go_on_at_the_end() {
    with(&[5, 7], |session, program| {
        for thread in &mut program.0.borrow_mut().threads {
            thread.reason = "pending";
        }
        assert_eq!(run(session, "quit"), (String::new(), Ok(Next::Quit)));
        assert_eq!(program.0.borrow().messages, ["startall"]);
        assert!(!session.is_over());
    });
}

/// A step says so when it is of another thread than the last, as that has left.
#[test]
fn a_step_says_who_has_left() {
    with(&[5, 7, 9], |session, program| {
        expect(session, "step", "5 step: ls::main+0x4\n");
        program.0.borrow_mut().end(5);
        expect(session, "step", "5 has left, and 7 is current\n7 step: ls::main+0x4\n");
        program.0.borrow_mut().threads.clear();
        assert_eq!(run(session, "step").1, Err(Failure::Process(GONE)));
        assert!(session.is_over());
    });
}

/// The end of a sequence that a thread was brought over is no breakpoint to tell of.  When there is
/// no end `cont` says whose sequence that is, and the current thread stays.
#[test]
fn a_sequence_on_the_way_is_not_told_of() {
    with(&[5, 7], |session, program| {
        let team = &program.0;
        (team.borrow_mut().text[4], team.borrow_mut().text[5]) = (LDAXR, STXR);
        for pid in [5, 7] {
            team.borrow_mut().thread(pid).pc = if pid == 5 { AT } else { TEXT };
            assert_eq!(run(session, &format!("thread {pid}")).1, Ok(Next::Command));
        }
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "break ls::main", "break ls::main+0x0\n");
        team.borrow_mut().events.extend([
            (|team| {
                (team.thread(5).pc, team.thread(5).reason) = (AT + 8, "breakpoint");
                Ok(())
            }) as Act,
            |team| {
                team.thread(7).reason = "note alarm";
                Ok(())
            },
        ]);
        expect(session, "cont", "7 note alarm: ls::main+0x0\n");

        expect(session, "break ls::show+8", "break ls::show+0x8\n");
        (team.borrow_mut().thread(5).pc, team.borrow_mut().thread(5).reason) = (AT, "stop");
        assert_eq!(run(session, "thread 5").1, Ok(Next::Command));
        team.borrow_mut().events.extend([
            (|team| {
                (team.thread(5).pc, team.thread(5).reason) = (AT + 8, "breakpoint");
                Ok(())
            }) as Act,
            |team| {
                team.thread(7).reason = "note alarm";
                Ok(())
            },
        ]);
        let told = "7 note alarm: ls::main+0x0\n5 breakpoint: ls::show+0x8\n";
        expect(session, "cont", told);
        expect(session, "delete ls::show+8", "");

        team.borrow_mut().text[5] = NOP;
        (team.borrow_mut().thread(5).pc, team.borrow_mut().thread(5).reason) = (AT, "stop");
        assert_eq!(run(session, "thread 5").1, Ok(Next::Command));
        expect(session, "thread 7", "7 note alarm: ls::main+0x0\n");
        let why = "no step: an atomic operation whose end isn't found";
        let told = "5 can't leave its breakpoint\n";
        assert_eq!(run(session, "cont"), (told.into(), Err(Failure::Command(why))));
        assert_eq!(program.0.borrow().current, 7);
    });
}

/// A note that is due when a thread leaves a breakpoint at a call is told first.  A step delivers it
/// then, and the handler begins with the breakpoints there.
#[test]
fn a_note_is_told_before_a_call() {
    with(&[5, 7], |session, program| {
        program.0.borrow_mut().text[4] = SVC;
        program.0.borrow_mut().thread(5).pc = AT;
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "thread 5", "5 stop: ls::show+0x0\n");
        program.0.borrow_mut().events.push_back(|team| {
            team.thread(5).reason = "note alarm";
            Ok(())
        });
        expect(session, "cont", "5 note alarm: ls::show+0x0\n");
        program.0.borrow_mut().events.push_back(|team| {
            (team.thread(5).pc, team.thread(5).reason) = (TEXT + 12, "step");
            Ok(())
        });
        expect(session, "cont", "5 breakpoint: ls::show+0x0\n");
        let messages = ["startsyscall", "step", "startstopall"];
        assert_eq!(program.0.borrow().messages, messages);
        assert_eq!(program.0.borrow_mut().thread(5).count, 0);
    });
}

/// One that is at the entry of a call right before a breakpoint has yet to come to that.
#[test]
fn an_entry_is_before_the_next_instruction() {
    with(&[5, 7], |session, program| {
        program.0.borrow_mut().thread(5).pc = AT;
        program.0.borrow_mut().thread(5).reason = "syscall";
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "thread 5", "5 syscall: ls::show+0x0\n");
        expect(session, "cont", "5 breakpoint: ls::show+0x0\n");
        assert_eq!(program.0.borrow().messages, ["startstopall"]);
        assert_eq!(program.0.borrow_mut().thread(5).count, 0);
    });
}

/// A kill goes to one that is stopped, as that can't run another program meanwhile, or to the current
/// one when there is none or somebody else waits for the program.  It goes to none when the current
/// one has just left.
#[test]
fn a_kill_goes_to_one_that_is_stopped() {
    let killed = |reasons: [&'static str; 2], at_stop: Option<Act>| {
        let mut killed = Vec::new();
        with(&[5, 7], |session, program| {
            for (pid, reason) in [5, 7].into_iter().zip(reasons) {
                program.0.borrow_mut().thread(pid).reason = reason;
            }
            program.0.borrow_mut().at_stop = at_stop;
            let next = run(session, "kill").1;
            killed = program.0.borrow().killed.clone();
            assert_eq!(next, Ok(if killed.is_empty() { Next::Command } else { Next::Quit }));
        });
        killed
    };
    assert_eq!(killed(["pending", ""], None), [7]);
    assert_eq!(killed(["pending", "pending"], None), [5]);
    assert_eq!(killed(["", ""], Some(|_| Err("in use"))), [5]);
    let leaves: Act = |team| {
        team.end(5);
        Err(GONE)
    };
    assert_eq!(killed(["", ""], Some(leaves)), []);
}

#[test]
fn it_is_over_when_none_is_left() {
    with(&[5], |session, program| {
        assert!(!session.is_over());
        program.0.borrow_mut().is_untold = true;
        assert!(!session.is_over(), "an error is no end");
        program.0.borrow_mut().is_untold = false;
        program.0.borrow_mut().end(5);
        assert!(session.is_over());
    });
}

/// One whose call was done on the way stopped for nothing of its own.
#[test]
fn a_call_that_is_done_is_not_told() {
    with(&[5, 7], |session, program| {
        expect(session, "thread 5", "5 stop: ls::main+0x0\n");
        program.0.borrow_mut().events.push_back(|team| {
            team.thread(5).reason = "breakpoint";
            team.thread(7).reason = "syscall done";
            Ok(())
        });
        expect(session, "cont", "5 breakpoint: ls::main+0x0\n");
    });
}

/// Only one that can't get past its breakpoint is told as such, not one that ends there.
#[test]
fn one_that_ends_at_a_breakpoint_has_left() {
    with(&[5, 7], |session, program| {
        program.0.borrow_mut().thread(5).pc = AT;
        expect(session, "break ls::show", "break ls::show+0x0\n");
        expect(session, "thread 5", "5 stop: ls::show+0x0\n");
        program.0.borrow_mut().events.push_back(|team| {
            team.end(5);
            Err(GONE)
        });
        expect(session, "cont", "5 has left, and 7 is current\nstop: ls::main+0x0\n");
    });
}
