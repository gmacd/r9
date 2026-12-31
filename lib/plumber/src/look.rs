//! What another process does for the plumber, and the answer that it gives back.
//!
//! An answer is a row of fields, each with its number of bytes and a newline before it.  The first
//! says what the others are.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use plumb::{FileKind, Host, Message, Place, Rules};

use crate::{ERR_CHILD, Job, Plumber, Task, visible};

/// What rules are said to be in that were written to the file `rules`.
pub(crate) const RULES: &str = "rules";

/// The most bytes of the report of a trial.
const REPORT_MAX: usize = 32 << 10;

/// The files, for the process that looks at them.
pub trait World {
    /// What is at `path`, or `None` if nothing is.
    fn kind(&mut self, path: &str) -> Option<FileKind>;

    /// All of the file at `path`, or an error if it has more than `most` bytes.
    fn read(&mut self, path: &str, most: usize) -> Result<Vec<u8>, &'static str>;
}

/// What is started for a message, with its arguments unless they are too many.
#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Program {
    None,
    Start(Result<Vec<Vec<u8>>, ()>),
    Client(Result<Vec<Vec<u8>>, ()>),
}

#[derive(Debug, PartialEq, Eq)]
pub(crate) enum Answer {
    No(String),
    /// The packed message as it is after the rules.
    Fit {
        message: Vec<u8>,
        program: Program,
    },
    Report(Vec<u8>),
    /// The files that rules include, by name.
    Files(Vec<(String, Vec<u8>)>),
}

impl Answer {
    pub(crate) fn pack(&self) -> Vec<u8> {
        let mut to = Vec::new();
        match self {
            Answer::No(why) => {
                field(b"no", &mut to);
                field(why.as_bytes(), &mut to);
            }
            Answer::Report(report) => {
                field(b"report", &mut to);
                field(report, &mut to);
            }
            Answer::Files(files) => {
                field(b"files", &mut to);
                for (name, text) in files {
                    field(name.as_bytes(), &mut to);
                    field(text, &mut to);
                }
            }
            Answer::Fit { message, program } => {
                field(b"fit", &mut to);
                field(message, &mut to);
                let (kind, args) = match program {
                    Program::None => (&b"none"[..], &Ok(Vec::new())),
                    Program::Start(args) => (&b"start"[..], args),
                    Program::Client(args) => (&b"client"[..], args),
                };
                field(kind, &mut to);
                match args {
                    Ok(args) => {
                        field(b"args", &mut to);
                        args.iter().for_each(|arg| field(arg, &mut to));
                    }
                    Err(()) => field(b"long", &mut to),
                }
            }
        }
        to
    }

    /// The answer in `bytes`, or `None` if it isn't all there.
    pub(crate) fn parse(bytes: &[u8]) -> Option<Answer> {
        let mut fields = fields(bytes)?.into_iter();
        let text = |bytes: &[u8]| core::str::from_utf8(bytes).ok().map(String::from);
        let answer = match fields.next()? {
            b"no" => Answer::No(text(fields.next()?)?),
            b"report" => Answer::Report(fields.next()?.into()),
            b"files" => {
                let mut files = Vec::new();
                while let Some(name) = fields.next() {
                    files.push((text(name)?, fields.next()?.into()));
                }
                Answer::Files(files)
            }
            b"fit" => {
                let message = fields.next()?.into();
                let kind = fields.next()?;
                let is_whole = fields.next()? == b"args";
                let args = fields.by_ref().map(Vec::from).collect();
                let args = if is_whole { Ok(args) } else { Err(()) };
                let program = match kind {
                    b"none" => Program::None,
                    b"start" => Program::Start(args),
                    b"client" => Program::Client(args),
                    _ => return None,
                };
                Answer::Fit { message, program }
            }
            _ => return None,
        };
        fields.next().is_none().then_some(answer)
    }
}

fn field(bytes: &[u8], to: &mut Vec<u8>) {
    to.extend_from_slice(format!("{}\n", bytes.len()).as_bytes());
    to.extend_from_slice(bytes);
}

fn fields(mut bytes: &[u8]) -> Option<Vec<&[u8]>> {
    let mut fields = Vec::new();
    while !bytes.is_empty() {
        let end = bytes.iter().position(|&byte| byte == b'\n')?;
        let len: usize = core::str::from_utf8(&bytes[..end]).ok()?.parse().ok()?;
        let (field, rest) = bytes[end + 1..].split_at_checked(len)?;
        fields.push(field);
        bytes = rest;
    }
    Some(fields)
}

/// Passes on what rules ask of the files, and notes which of them didn't fit.
struct Looker<'a> {
    rules: &'a Rules,
    world: &'a mut dyn World,
    report: Vec<u8>,
}

impl Host for Looker<'_> {
    fn kind(&mut self, path: &str) -> Option<FileKind> {
        self.world.kind(path)
    }

    fn missed(&mut self, place: Place, why: &'static str) {
        self.say(&format!("{}:{}: {why}", self.rules.file(place), place.line));
    }
}

impl Looker<'_> {
    fn say(&mut self, line: &str) {
        let line = visible(line);
        if self.report.len() + line.len() < REPORT_MAX {
            self.report.extend_from_slice(line.as_bytes());
            self.report.push(b'\n');
        }
    }
}

impl Plumber {
    /// What the files in `world` say to the job `id`, for [`looked`](Plumber::looked).  A copy of
    /// this process calls it, as `world` may never answer.
    pub fn look(&mut self, id: u32, world: &mut dyn World) -> Vec<u8> {
        let answer = match self.jobs.get(&id).map(|job| &job.task) {
            Some(Task::Send(message)) => self.look_for(message, world, false),
            Some(Task::Trial(message)) => self.look_for(message, world, true),
            Some(Task::Rules { .. }) => self.look_at_rules(id, world),
            None => Answer::No(ERR_CHILD.into()),
        };
        answer.pack()
    }

    fn look_for(&self, message: &Message, world: &mut dyn World, is_trial: bool) -> Answer {
        let rules = &self.rules;
        let mut looker = Looker { rules, world, report: Vec::new() };
        let fit = rules.apply(message, &mut looker);
        let packed = fit.and_then(|fit| fit.message.pack().map(|message| (fit, message)));
        let (fit, message) = match packed {
            Ok(packed) => packed,
            Err(why) if is_trial => {
                looker.say(why);
                return Answer::Report(looker.report);
            }
            Err(why) => return Answer::No(why.into()),
        };
        let program = match fit.start {
            None => Program::None,
            Some(start) if start.is_client => Program::Client(start.args.map_err(drop)),
            Some(start) => Program::Start(start.args.map_err(drop)),
        };
        if !is_trial {
            return Answer::Fit { message, program };
        }
        match fit.place {
            Some(place) => looker.say(&format!("{}:{}: fits", rules.file(place), place.line)),
            None => looker.say("no set fits, and the message goes where it says"),
        }
        let text = |bytes: &[u8]| String::from_utf8_lossy(bytes).into_owned();
        if !fit.message.dst.is_empty() {
            looker.say(&format!("to {}", text(&fit.message.dst)));
        }
        let mut attributes = Vec::new();
        let _ = fit.message.attributes.write(&mut attributes);
        looker.say(&format!("attr {}", text(&attributes)));
        looker.say(&format!("data {}", text(&fit.message.data)));
        let (kind, args) = match &program {
            Program::None => return Answer::Report(looker.report),
            Program::Start(args) => ("start", args),
            Program::Client(args) => ("client", args),
        };
        match args {
            Ok(args) => looker.say(&format!("{kind} {}", text(&args.join(&b' ')))),
            Err(()) => looker.say(&format!("{kind}: {}", plumb::ERR_ARGS)),
        }
        Answer::Report(looker.report)
    }

    /// Add these rules here too, and return the files that they include, or what is wrong.
    fn look_at_rules(&mut self, id: u32, world: &mut dyn World) -> Answer {
        let Some(Job { task: Task::Rules { text, line, is_new }, .. }) = self.jobs.remove(&id)
        else {
            return Answer::No(ERR_CHILD.into());
        };
        let mut files: Vec<(String, Vec<u8>)> = Vec::new();
        let mut include = |name: &str| {
            if let Some((_, text)) = files.iter().find(|(known, _)| known == name) {
                return Ok(text.clone());
            }
            let text = world.read(name, plumb::FILES_MAX)?;
            files.push((name.into(), text.clone()));
            Ok(text)
        };
        match self.add_rules(&text, line, is_new, &mut include) {
            Ok(()) => Answer::Files(files),
            Err(why) => Answer::No(why),
        }
    }
}
