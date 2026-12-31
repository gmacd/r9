//! The plumber: takes messages, and has rules say to which port each goes and what is started.
//!
//! This is all of it but the processes.  A [`Plumber`] is the [`Live`](fileserver::Live) of a file
//! server, and never waits: what may take long is an [`Action`], for which the program around it
//! makes a process.
//!
//! - [`Action::Look`]: a copy of this process calls [`Plumber::look`], which looks at files, and
//!   gives what that returns back to the first by [`Plumber::looked`].  It decides nothing.
//! - [`Action::Kill`]: such a process takes too long, or nobody waits for it any more.  It may
//!   hang all the same, so it counts as one until [`Plumber::gone`] says that it ended.
//! - [`Action::Run`]: a program is started, whose end is told by [`Plumber::ended`].
//! - [`Action::Show`]: something went wrong that no writer can be told any more.
//!
//! Times are milliseconds from any start.  [`Plumber::tick`] does what is due at one, and
//! [`Plumber::until`] says when that is next.  After each call that isn't a request the file server
//! is asked for its answers, as writes to `send` wait for them.
//!
//! # The files
//!
//! | File | |
//! |---|---|
//! | `send` | takes a message in one write or more, and the last one gets the answer |
//! | `trial` | takes a message too, and then reads as what would be done with it |
//! | `rules` | reads as the rules, and takes more of them, or with truncation new ones |
//! | `log` | the last messages and what became of them |
//! | ports | read as messages, of which each open file gets a copy |
//! | `one` | a directory of the ports again, each of which can be open there only once |

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod files;
mod look;
mod looks;
#[cfg(test)]
mod tests;

pub use files::{Node, State};
pub use look::World;
pub use looks::Looks;

use alloc::collections::{BTreeMap, BTreeSet, VecDeque};
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use plumb::{Message, Reader, Rules, is_shown};

use look::{Answer, Program};

pub const ERR_LATE: &str = "the plumber's look at the files takes too long";
pub const ERR_NO_PORT: &str = "no such port";
pub const ERR_NO_READER: &str = "nobody has the port open";
pub const ERR_FULL: &str = "too many messages wait for the port";
pub const ERR_STARTING: &str = "too many programs are being started";
pub const ERR_EMPTY: &str = "empty message";
pub const ERR_BUSY: &str = "too many messages at once";
pub const ERR_IN_USE: &str = "file in use";
pub const ERR_USER: &str = "the plumber is another user's";
pub const ERR_CHILD: &str = "the plumber couldn't look at the files";

/// How long the look at the files for a message may take.
pub const LOOK_MAX: u64 = 2_000;

/// How long a message is kept for a program that is being started.
pub const KEPT_MAX: u64 = 30_000;

/// The most processes that look at files, and programs that are being started.
const LOOKS_MAX: usize = 4;
const RUNS_MAX: usize = 4;

/// The most files that are open to send or try a message, and to read a port.
const SENDERS_MAX: usize = 16;
const READERS_MAX: usize = 32;

/// The most open files that have a copy of the rules or the log.
const TEXTS_MAX: usize = 16;

/// The most messages that one reader has not read, or that are kept for a port, and their bytes.
const QUEUE_MAX: usize = 32;
const QUEUES_LEN_MAX: usize = 4 << 20;

const LOG_MAX: usize = 100;
const LOG_LINE_MAX: usize = 1024;

/// What the program around a [`Plumber`] is to do.
#[derive(Debug, PartialEq, Eq)]
pub enum Action {
    Look(u32),
    Kill(u32),
    Run(u32, Vec<Vec<u8>>),
    Show(String),
}

type Packed = Rc<Vec<u8>>;

#[derive(Default)]
struct Port {
    kept: VecDeque<Packed>,
    /// When what is kept is lost, if anything is.
    until: u64,
    /// The program that is to open it.
    run: Option<u32>,
}

/// What a look at the files is for.
enum Task {
    Send(Message),
    Trial(Message),
    /// These rules, from a line on, are added to the others, or to none but the ports.
    Rules {
        text: Vec<u8>,
        line: usize,
        is_new: bool,
    },
}

struct Job {
    task: Task,
    until: u64,
    is_running: bool,
    /// Whether the file is closed that it is for, so that only the log hears of the end.
    is_alone: bool,
    result: Option<Result<(), String>>,
}

struct Run {
    name: String,
    port: Option<usize>,
    /// When it counts as started, whether it opened a port or not.
    until: u64,
}

/// What an open file has.
enum Open {
    Sender { reader: Reader, is_trial: bool, job: Option<u32>, answer: Vec<u8> },
    Port { port: usize, is_only: bool, queue: VecDeque<Packed>, at: usize },
    Rules { reads: Vec<u8>, writer: Option<Writer> },
    Text(Vec<u8>),
}

/// The rules that are being written.
struct Writer {
    text: Vec<u8>,
    /// The line at which `text` begins.
    line: usize,
    is_new: bool,
    job: Option<u32>,
}

pub struct Plumber {
    user: String,
    /// The time of the files, in seconds.
    time: u32,
    now: u64,
    rules: Rules,
    /// One for each that the rules have, in that order.
    ports: Vec<Port>,
    opened: BTreeMap<u32, Open>,
    jobs: BTreeMap<u32, Job>,
    /// The jobs whose looks were to be ended, and haven't yet.
    ending: BTreeSet<u32>,
    runs: BTreeMap<u32, Run>,
    log: VecDeque<String>,
    actions: Vec<Action>,
    /// The number of the last file, job or program.
    last: u32,
}

impl Plumber {
    /// A plumber for `user`, without rules, whose files are of `time`, in seconds since 1970.
    pub fn new(user: &str, time: u32) -> Plumber {
        Plumber {
            user: user.into(),
            time,
            now: 0,
            rules: Rules::default(),
            ports: Vec::new(),
            opened: BTreeMap::new(),
            jobs: BTreeMap::new(),
            ending: BTreeSet::new(),
            runs: BTreeMap::new(),
            log: VecDeque::new(),
            actions: Vec::new(),
            last: 0,
        }
    }

    /// Whether something is to be done.
    pub fn is_busy(&self) -> bool {
        !self.actions.is_empty()
    }

    /// What is to be done since the last call.
    pub fn actions(&mut self) -> Vec<Action> {
        core::mem::take(&mut self.actions)
    }

    /// Read the file of rules `path` in place of those that there are.  The log says if that fails.
    pub fn load(&mut self, path: &str) {
        let text = format!("include '{}'\n", path.replace('\'', "''")).into_bytes();
        let id = self.begin(Task::Rules { text, line: 1, is_new: true });
        if let Some(job) = self.jobs.get_mut(&id) {
            job.is_alone = true;
        }
    }

    /// Do what is due at `now`, which is no earlier than before.
    pub fn tick(&mut self, now: u64) {
        self.now = now;
        let is_late = |job: &Job| job.result.is_none() && job.until <= now;
        let late: Vec<_> =
            self.jobs.iter().filter(|(_, job)| is_late(job)).map(|(&id, _)| id).collect();
        for id in late {
            self.stop(id);
            self.finish(id, Err(ERR_LATE.into()));
        }
        for at in 0..self.ports.len() {
            let port = &self.ports[at];
            if (port.run.is_some() || !port.kept.is_empty()) && port.until <= now {
                self.lose(at, "nobody opened the port in time");
            }
        }
        self.runs.retain(|_, run| run.until > now);
        self.begin_looks();
    }

    /// When something is due next.
    pub fn until(&self) -> Option<u64> {
        let jobs = self.jobs.values().filter(|job| job.result.is_none()).map(|job| job.until);
        let is_waiting = |port: &&Port| port.run.is_some() || !port.kept.is_empty();
        jobs.chain(self.ports.iter().filter(is_waiting).map(|port| port.until)).min()
    }

    /// Take what [`look`](Plumber::look) gave for `id` in another process, or nothing if that ended
    /// without an answer.
    pub fn looked(&mut self, id: u32, answer: &[u8]) {
        let Some(job) = self.jobs.get_mut(&id).filter(|job| job.is_running) else { return };
        job.is_running = false;
        if job.result.is_none() {
            let result = match Answer::parse(answer) {
                Some(answer) => self.decide(id, answer),
                None => Err(ERR_CHILD.into()),
            };
            self.finish(id, result);
        }
        self.begin_looks();
    }

    /// Hear that the look for `id` has ended, which was to be killed.
    pub fn gone(&mut self, id: u32) {
        self.ending.remove(&id);
        self.begin_looks();
    }

    /// Hear that the program `id` ended, with a status that is empty if all went well.
    pub fn ended(&mut self, id: u32, status: &str) {
        let run = self.runs.remove(&id);
        if status.is_empty() {
            return;
        }
        let Some(run) = run else {
            return self.say(&format!("a program that was started: {status}"));
        };
        let why = format!("{}: {status}", run.name);
        self.say(&why);
        match run.port.filter(|&at| self.ports[at].run == Some(id)) {
            Some(at) => self.lose(at, &why),
            None => self.actions.push(Action::Show(shown(&why))),
        }
    }

    /// Say something in the log.
    pub fn say(&mut self, text: &str) {
        if self.log.len() == LOG_MAX {
            self.log.pop_front();
        }
        self.log.push_back(shown(text));
    }

    fn number(&mut self) -> u32 {
        self.last = self.last.wrapping_add(1);
        self.last
    }

    /// Have `task` done as soon as another process can.
    fn begin(&mut self, task: Task) -> u32 {
        let id = self.number();
        let until = self.now + LOOK_MAX;
        let job = Job { task, until, is_running: false, is_alone: false, result: None };
        self.jobs.insert(id, job);
        self.begin_looks();
        id
    }

    fn begin_looks(&mut self) {
        let running = self.jobs.values().filter(|job| job.is_running).count() + self.ending.len();
        let waiting =
            self.jobs.iter_mut().filter(|(_, job)| !job.is_running && job.result.is_none());
        for (&id, job) in waiting.take(LOOKS_MAX.saturating_sub(running)) {
            job.is_running = true;
            self.actions.push(Action::Look(id));
        }
    }

    /// End the process that looks for `id`, if there is one.
    fn stop(&mut self, id: u32) {
        if let Some(job) = self.jobs.get_mut(&id)
            && job.is_running
        {
            job.is_running = false;
            self.ending.insert(id);
            self.actions.push(Action::Kill(id));
        }
    }

    /// Nobody waits for the job `id` any more, and nothing of it happens that hasn't yet.
    fn drop_job(&mut self, id: u32) {
        self.stop(id);
        self.jobs.remove(&id);
        self.begin_looks();
    }

    /// Keep the end of the job `id` for the write that waits, and say in the log what it was.
    fn finish(&mut self, id: u32, result: Result<(), String>) {
        let Some(job) = self.jobs.get_mut(&id) else { return };
        let what = match &job.task {
            Task::Send(message) => Some(about(message)),
            Task::Trial(_) => None,
            Task::Rules { .. } => Some("rules".into()),
        };
        let (line, why) = match &result {
            Ok(()) => (what.map(|what| format!("{what}: good")), None),
            Err(why) => (what.map(|what| format!("{what}: {why}")), Some(why.clone())),
        };
        let is_alone = job.is_alone;
        job.result = Some(result);
        if is_alone {
            self.jobs.remove(&id);
            if let Some(why) = why {
                self.actions.push(Action::Show(shown(&why)));
            }
        }
        if let Some(line) = line {
            self.say(&line);
        }
    }

    /// Do what was found for the job `id`.
    fn decide(&mut self, id: u32, answer: Answer) -> Result<(), String> {
        let Some(job) = self.jobs.get_mut(&id) else { return Ok(()) };
        match (answer, &mut job.task) {
            (Answer::No(why), _) => Err(why),
            (Answer::Fit { message, program }, Task::Send(_)) => Ok(self.send(message, program)?),
            (Answer::Report(report), Task::Trial(_)) => {
                for open in self.opened.values_mut() {
                    if let Open::Sender { job, answer, .. } = open
                        && *job == Some(id)
                    {
                        *answer = report;
                        break;
                    }
                }
                Ok(())
            }
            (Answer::Files(files), Task::Rules { text, line, is_new }) => {
                let (text, line, is_new) = (core::mem::take(text), *line, *is_new);
                self.add_rules(&text, line, is_new, &mut |name| {
                    let file = files.iter().find(|(known, _)| known == name);
                    file.map(|(_, text)| text.clone()).ok_or(ERR_CHILD)
                })
            }
            _ => Err(ERR_CHILD.into()),
        }
    }

    /// Add the rules in `text` to the others, or to none but the ports.
    fn add_rules(
        &mut self,
        text: &[u8],
        line: usize,
        is_new: bool,
        include: &mut dyn FnMut(&str) -> Result<Vec<u8>, &'static str>,
    ) -> Result<(), String> {
        let mut new = if is_new { Some(self.rules.only_ports()?) } else { None };
        let rules = new.as_mut().unwrap_or(&mut self.rules);
        rules.add(look::RULES, line, text, include).map_err(|fault| format!("{fault}"))?;
        if let Some(new) = new {
            self.rules = new;
        }
        self.ports.resize_with(self.rules.ports().count(), Port::default);
        Ok(())
    }

    /// Give the packed `message` to its port, or start `program` for it.
    fn send(&mut self, message: Vec<u8>, program: Program) -> Result<(), &'static str> {
        let port = Message::unpack(&message)?.dst;
        if port.is_empty() {
            return self.run(program, None).map(drop);
        }
        let at = self.rules.ports().position(|name| name.as_bytes() == port).ok_or(ERR_NO_PORT)?;
        let message = Rc::new(message);
        let mut left = QUEUES_LEN_MAX.saturating_sub(self.queues_len());
        let (mut readers, mut missed) = (0, 0);
        for open in self.opened.values_mut() {
            let Open::Port { port, queue, .. } = open else { continue };
            if *port != at {
                continue;
            }
            readers += 1;
            if queue.len() < QUEUE_MAX && message.len() <= left {
                left -= message.len();
                queue.push_back(message.clone());
            } else {
                missed += 1;
            }
        }
        if readers > 0 {
            if missed > 0 {
                self.say(&format!("{missed} of {readers} readers of the port missed a message"));
            }
            return if missed < readers { Ok(()) } else { Err(ERR_FULL) };
        }
        let is_kept = self.ports[at].run.is_some() || matches!(program, Program::Client(_));
        if is_kept && (self.ports[at].kept.len() >= QUEUE_MAX || message.len() > left) {
            return Err(ERR_FULL);
        }
        if self.ports[at].run.is_none() {
            if matches!(program, Program::None) {
                return Err(ERR_NO_READER);
            }
            let run = self.run(program, is_kept.then_some(at))?;
            if !is_kept {
                return Ok(());
            }
            self.ports[at].run = Some(run);
            self.ports[at].until = self.now + KEPT_MAX;
        }
        self.ports[at].kept.push_back(message);
        Ok(())
    }

    /// Start `program`, which is to open `port`.
    fn run(&mut self, program: Program, port: Option<usize>) -> Result<u32, &'static str> {
        let (Program::Start(args) | Program::Client(args)) = program else {
            return Err(plumb::ERR_NO_RULE);
        };
        let args = args.map_err(|()| plumb::ERR_ARGS)?;
        let name = args.first().ok_or(plumb::ERR_PROGRAM)?;
        let name = String::from_utf8_lossy(name).into_owned();
        if self.runs.len() >= RUNS_MAX {
            return Err(ERR_STARTING);
        }
        let id = self.number();
        self.runs.insert(id, Run { name, port, until: self.now + KEPT_MAX });
        self.actions.push(Action::Run(id, args));
        Ok(id)
    }

    /// Let go of what is kept for the port `at`, and say so.
    fn lose(&mut self, at: usize, why: &str) {
        let port = &mut self.ports[at];
        let run = port.run.take();
        let count = core::mem::take(&mut port.kept).len();
        if let Some(run) = run {
            self.runs.remove(&run);
        }
        let name = self.rules.ports().nth(at).unwrap_or("");
        let text = format!("{name}: {count} lost: {why}");
        self.say(&text);
        self.actions.push(Action::Show(shown(&text)));
    }

    /// The bytes of all messages that nobody has read, one for each who hasn't.
    fn queues_len(&self) -> usize {
        let opened = self.opened.values().filter_map(|open| match open {
            Open::Port { queue, .. } => Some(queue),
            _ => None,
        });
        let kept = self.ports.iter().map(|port| &port.kept);
        opened.chain(kept).flatten().map(|message| message.len()).sum()
    }
}

/// The text with a mark for each character that a terminal wouldn't show, or would obey.
fn visible(text: &str) -> String {
    text.chars().map(|c| if is_shown(c) { c } else { '\u{fffd}' }).collect()
}

/// The most of `text` that a line of the log has, without what a terminal wouldn't show.
fn shown(text: &str) -> String {
    let mut shown = visible(text);
    let end = (0..=LOG_LINE_MAX.min(shown.len())).rev().find(|&at| shown.is_char_boundary(at));
    shown.truncate(end.unwrap_or(0));
    shown
}

/// A few words on what `message` is.
fn about(message: &Message) -> String {
    let data = String::from_utf8_lossy(&message.data[..message.data.len().min(200)]);
    format!("{} from {}", data, String::from_utf8_lossy(&message.src))
}
