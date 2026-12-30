//! The programs that are run as commands.
//!
//! Text that button 2 points at and that is no command of the editor's is one for `rc`.  It runs in
//! the directory of the window whose tag or body it is in, or in the one that the program was
//! started in when it is in another tag.  The argument of a 2-1 chord comes after it, quoted.
//!
//! | First character | What it reads | Where its output goes |
//! |---|---|---|
//! | none | nothing | `+Errors` of its directory |
//! | `>` | the selection | `+Errors` |
//! | `<` | nothing | in place of the selection |
//! | `\|` | the selection | in place of the selection |
//!
//! The selection is that of the body of the window that the command is in, or in another tag of the
//! one where something was selected or typed last.  What a command writes to its standard error
//! always goes to `+Errors`.
//!
//! `Edit` runs programs too, on the range that it is given instead of the selection, as
//! [`edit`](crate::edit) says.  All below holds for these.
//!
//! # What acme(1) says, and what was chosen
//!
//! - `$%` is the name of the window, and `$winid` its number, for commands in a
//!   window.  `$acmeaddr` is where the argument of a 2-1 chord is, as `file:#1,#5` in characters,
//!   when that is in the body of a window with a name.  The manual has no `$samfile`, and it isn't
//!   set.
//! - The manual says nothing of a status.  One that isn't empty is said in `+Errors`, unless the
//!   last command of a pipeline ended well, and the others had only nobody to read what they wrote.
//! - `Kill` sends the note `kill` to the commands with these names, a name being the first word, or
//!   without any to all.  For a command that goes on after that a second `Kill` ends all processes
//!   in its note group.  For one that is held it closes the outputs, as below.
//! - The tag at the top lists the commands that have been running for a moment.  Their names are at
//!   its end, so that no other word moves away from the mouse.
//! - `Exit` asks only about texts that aren't saved, as the manual says.  Commands that still run
//!   end with the editor.
//!
//! What a command leaves behind when its shell ends, as with `&`, is in a note group that isn't
//! known here.  What it writes goes to `+Errors`.  While it holds the command's outputs, the
//! command stays in the list.  `Kill` and `Exit` close them, so that the next write fails, which
//! ends a program that doesn't care.  One that writes nothing, as `sleep 1000 &`, goes on, and so
//! does a loop of the shell around programs that write, so `Kill` says that something may.
//!
//! # Output that replaces text
//!
//! It is collected, and put in by one change when the command has ended well, where the selected
//! text is by then, also when only another window of that text is left.  That must have the bytes
//! that it had at the start: what the command didn't read, as what the user typed there or another
//! command put there, is never replaced.  Then, and when the command failed or was killed, or the
//! text is gone, or it could not be undone, the text stays, and what came goes to a window
//! `+Output`.
//!
//! # Limits
//!
//! - At most [`MOST`] commands run at once, and they have no more than [`PIPES_MAX`] pipes, as the
//!   whole system has only 32: with the four of the editor itself that is half.  A command has one,
//!   one more for its input, and one more for its errors when its output is collected.
//! - `+Errors` has no more than [`ERRORS_MAX`] bytes.  When more come, whole lines at its start go,
//!   so that some [`ERRORS_LEFT`] are left, and the first line then says how many bytes have gone.
//! - A command whose collected output is more than [`COLLECTED_MAX`] bytes is killed.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::cmp::Reverse;
use core::ops::Range;

use command::{ERR_NOMEM, Error as Reason};
use edittext::{Change, NoMemory, Text};

use crate::dump::TopTag;
use crate::editor::{Error, Piece, Side, TextId, Track, WindowId, copied};
use crate::events::Origin;
use crate::names;
use crate::report::{Report, Request};
use crate::session::Session;

/// The most commands that run at once.
pub(crate) const MOST: usize = 8;

/// The most pipes that they have together.
pub(crate) const PIPES_MAX: usize = 12;

pub(crate) const ERRORS_MAX: usize = 1 << 20;
pub(crate) const ERRORS_LEFT: usize = ERRORS_MAX / 2;
pub(crate) const COLLECTED_MAX: usize = 64 << 20;

/// Where commands have the editor's files.
const MOUNTED: &str = "/mnt/acme";

/// What is said when a selection isn't replaced.
const STAYS: &str = "; the text stays as it is";

/// What a program has said that wrote where nobody reads any more.
const CLOSED_PIPE: &str = "sys: write on closed pipe";

/// The last part of the name of a window for output that could not be put in its place.
const OUTPUT: &str = "+Output";

/// The most characters of a command's name in the tag at the top.
const NAME_MAX: usize = 20;

/// What the program is to do for a command.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Action {
    /// Run it, as these bytes of a [`Request`] say.
    Start { id: u32, request: Vec<u8> },
    /// Send the note `kill` to the group of the process `pid`, or end all processes in it if this
    /// `is_forced`.
    Kill { pid: u64, is_forced: bool },
}

/// The bytes of a character that isn't all there yet.
#[derive(Clone, Copy, Default)]
pub(crate) struct Tail {
    bytes: [u8; 3],
    len: usize,
}

/// What a command's output replaces, and the output.
struct Target {
    track: Track,
    /// What [`digest`] says of the text that it replaces.
    digest: (usize, u64),
    output: Vec<u8>,
    /// Why it won't be put in, whatever the status.
    fault: Option<&'static str>,
}

struct Command {
    id: u32,
    name: String,
    dir: String,
    pipes: usize,
    /// The process that says what it does, once that is known.
    keeper: Option<u64>,
    /// The process whose note group `Kill` is for: its shell while that runs, and then what
    /// holds its outputs.
    pid: Option<u64>,
    is_killed: bool,
    /// Whether its shell has.
    is_ended: bool,
    /// Whether it has written something, for which its window was brought in sight.
    is_heard: bool,
    /// Its name in the tag at the top.
    shown: Option<Track>,
    target: Option<Target>,
    /// What is held back of its output and of its errors.
    tails: [Tail; 2],
}

/// A command that is to be run.
pub(crate) struct Job<'a> {
    /// `|`, `<` or `>`, if it is for a range.
    pub first: Option<u8>,
    /// What is for the shell, and what is added to it.
    pub text: &'a [u8],
    pub argument: Option<&'a Piece>,
    /// The window that it was written in.
    pub own: Option<WindowId>,
    /// The body that it is for, and the range there.
    pub on: Option<(TextId, Range<usize>)>,
    pub dir: &'a str,
}

/// The commands that run, and what is to be done for them.
#[derive(Default)]
pub(crate) struct Commands {
    list: Vec<Command>,
    last_id: u32,
    actions: Vec<Action>,
    /// Whether it was said that a command has no files of the editor.
    is_unserved: bool,
}

impl Tail {
    /// Whether nothing is held back.
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes[..self.len]
    }

    /// What was held back and `bytes`, but for the start of a character at the end, which is held
    /// back now.  Without memory nothing is changed.
    pub fn join(&mut self, bytes: &[u8]) -> Result<Vec<u8>, NoMemory> {
        let mut joined = copied([self.bytes(), bytes])?;
        let whole = joined.len() - unfinished(&joined);
        let rest = &joined[whole..];
        self.bytes[..rest.len()].copy_from_slice(rest);
        self.len = rest.len();
        joined.truncate(whole);
        Ok(joined)
    }
}

impl Command {
    /// What the tag at the top has for it.
    fn shown_name(&self) -> String {
        self.name.chars().take(NAME_MAX).collect::<String>() + " "
    }
}

/// How much at the start and at the end of `held` is of `name`, or nothing if some of that is
/// missing.
fn parts(held: &[u8], name: &[u8]) -> (usize, usize) {
    let most = held.len().min(name.len());
    let first = held.iter().zip(name).take_while(|(a, b)| a == b).count();
    let ends = held.iter().rev().zip(name.iter().rev());
    let last = ends.take(most - first).take_while(|(a, b)| a == b).count();
    if first + last < most { (0, 0) } else { (first, last) }
}

impl Session {
    /// What is to be done next for the commands, until there is nothing.
    pub fn next_action(&mut self) -> Option<Action> {
        let actions = &mut self.commands.actions;
        (!actions.is_empty()).then(|| actions.remove(0))
    }

    /// Run `piece` as a command in the directory `dir`, on the selection of `window` if it asks for
    /// one.
    pub(crate) fn start(
        &mut self,
        piece: &Piece,
        argument: Option<&Piece>,
        window: Option<WindowId>,
        dir: &str,
    ) {
        let text = piece.bytes.trim_ascii();
        let (first, text) = match text {
            [first @ (b'|' | b'<' | b'>'), rest @ ..] => (Some(*first), rest.trim_ascii_start()),
            _ => (None, text),
        };
        let body = window.map(TextId::Body);
        let on = body.and_then(|body| Some((body, self.editor.selection(body).ok()?)));
        self.launch(Job { first, text, argument, own: piece.text.window(), on, dir });
    }

    /// Run a command, and say so if that can't be done.  One without a name is nothing.
    pub(crate) fn launch(&mut self, job: Job) {
        let Job { first, text, dir, .. } = job;
        let name = text.split(u8::is_ascii_whitespace).next().unwrap_or_default();
        if name.is_empty() {
            return;
        }
        let command = Command {
            id: self.commands.last_id.wrapping_add(1).max(1),
            name: String::from_utf8_lossy(name).into_owned(),
            dir: dir.into(),
            pipes: 1
                + usize::from(matches!(first, Some(b'|' | b'>')))
                + usize::from(matches!(first, Some(b'|' | b'<'))),
            keeper: None,
            pid: None,
            is_killed: false,
            is_ended: false,
            is_heard: false,
            shown: None,
            target: None,
            tails: Default::default(),
        };
        let name = command.name.clone();
        if let Err(why) = self.try_start(command, job) {
            self.say(dir, &format!("{name}: {why}\n"));
        }
    }

    fn try_start(&mut self, mut command: Command, job: Job) -> Result<(), Reason> {
        let Job { first, text, argument, own, on, .. } = job;
        let argument = argument.filter(|argument| !argument.bytes.trim_ascii().is_empty());
        let line = line(text, argument)?;
        let pipes = self.commands.list.iter().map(|command| command.pipes).sum::<usize>();
        if self.commands.list.len() >= MOST || pipes + command.pipes > PIPES_MAX {
            return Err("too many commands run already".into());
        }
        let file = own.map(|id| self.editor.name(id).map(<[u8]>::to_vec)).transpose()?;
        let number = own.map_or(String::new(), |id| format!("{}", id.0));
        let place = argument.and_then(|piece| self.place(piece)).unwrap_or_default();
        let selection = match first {
            Some(_) => Some(on.ok_or("no window")?),
            None => None,
        };
        let is_collected = matches!(first, Some(b'|' | b'<'));
        let input = match &selection {
            Some((body, range)) if first != Some(b'<') => {
                Some(self.editor.text(*body)?.slices(range.clone()))
            }
            _ => None,
        };
        let request = Request {
            id: command.id,
            dir: &command.dir,
            command: &line,
            file: file.as_deref().unwrap_or_default(),
            window: number.as_bytes(),
            place: place.as_bytes(),
            is_collected,
            input,
        };
        let request = request.bytes().map_err(|_| ERR_NOMEM)?;
        if let Some((body, range)) = selection.filter(|_| is_collected) {
            let digest = digest(self.editor.text(body)?, range.clone());
            let track = self.editor.track(body, range)?;
            command.target = Some(Target { track, digest, output: Vec::new(), fault: None });
        }
        let id = command.id;
        self.commands.last_id = id;
        self.commands.list.push(command);
        self.commands.actions.push(Action::Start { id, request });
        Ok(())
    }

    /// Where a piece of a body is, for `$acmeaddr`.
    pub(crate) fn place(&mut self, piece: &Piece) -> Option<String> {
        let id = piece.text.window().filter(|&id| piece.text == TextId::Body(id))?;
        let text = self.editor.text(piece.text).ok()?;
        let [start, end] = [piece.range.start, piece.range.end].map(|at| text.chars_before(at));
        let name = self.editor.name(id).ok().filter(|name| !name.is_empty())?;
        Some(format!("{}:#{start},#{end}", String::from_utf8_lossy(name)))
    }

    /// End the commands called `names`, or all if there are none.
    pub(crate) fn kill<'a>(&mut self, dir: &str, names: impl Iterator<Item = &'a [u8]>) {
        let mut names = names.peekable();
        if names.peek().is_none() {
            self.kill_those(|_| true);
        }
        for name in names {
            if !self.kill_those(|command| command.name.as_bytes() == name) {
                let name = String::from_utf8_lossy(name);
                self.say(dir, &format!("{name}: no such command runs\n"));
            }
        }
    }

    /// End the commands that `is_wanted` says, and return whether there are any.
    fn kill_those(&mut self, is_wanted: impl Fn(&Command) -> bool) -> bool {
        let Commands { list, actions, .. } = &mut self.commands;
        let mut is_any = false;
        for command in list.iter_mut().filter(|command| is_wanted(command)) {
            is_any = true;
            let is_forced = core::mem::replace(&mut command.is_killed, true);
            actions.extend(command.pid.map(|pid| Action::Kill { pid, is_forced }));
        }
        is_any
    }

    /// Take what a command did.
    pub fn take_report(&mut self, id: u32, report: Report) {
        self.heed_report(id, report);
        self.tell_changes(Origin::File);
    }

    /// Say that commands have to do without the editor's files from now on.  Then no command says it
    /// of itself.
    pub fn say_unserved(&mut self, why: &str) {
        self.commands.is_unserved = true;
        self.say(&self.dir().clone(), &format!("commands have no {MOUNTED}: {why}\n"));
    }

    fn heed_report(&mut self, id: u32, report: Report) {
        let Some(at) = self.commands.list.iter().position(|command| command.id == id) else {
            return;
        };
        let command = &mut self.commands.list[at];
        match report {
            Report::Kept(pid) => command.keeper = Some(pid),
            Report::Started(pid) | Report::Held(pid) => {
                command.pid = Some(pid);
                if command.is_killed {
                    self.commands.actions.push(Action::Kill { pid, is_forced: false });
                }
            }
            Report::Unserved(why) if !self.commands.is_unserved => self.say_unserved(why),
            Report::Unserved(_) => (),
            Report::Message(_) => (),
            Report::Long => self.show_name(at),
            Report::Output(bytes) if command.target.is_some() => self.collect(at, bytes),
            Report::Output(bytes) => self.hear(at, 0, bytes),
            Report::Errors(bytes) => self.hear(at, 1, bytes),
            Report::Ended(status) => self.end(at, Some(status)),
            Report::Failed(why) => {
                let (name, dir) = (command.name.clone(), command.dir.clone());
                self.forget(at);
                self.say(&dir, &format!("{name}: can't start: {why}\n"));
            }
            Report::Gone => {
                let is_left = command.is_killed && command.pid.is_some();
                if command.is_ended {
                    self.flush(at);
                } else {
                    self.end(at, None);
                }
                let command = &self.commands.list[at];
                if is_left {
                    let (name, dir) = (command.name.clone(), command.dir.clone());
                    self.say(&dir, &format!("{name}: what it left behind may still run\n"));
                }
                self.forget(at);
            }
        }
    }

    /// The commands that there are: the number of each, and its keeper and its shell once they
    /// are known.
    pub fn commands(&self) -> impl Iterator<Item = (u32, Option<u64>, Option<u64>)> {
        self.commands.list.iter().map(|command| (command.id, command.keeper, command.pid))
    }

    /// Leave a command out, of which nothing more comes.
    fn forget(&mut self, at: usize) {
        self.hide_name(at);
        if let Some(target) = self.commands.list.remove(at).target {
            self.editor.untrack(target.track);
        }
    }

    /// Put the name of a command at the end of the tag at the top.
    fn show_name(&mut self, at: usize) {
        let command = &self.commands.list[at];
        if command.shown.is_some() {
            return;
        }
        let shown = self.add_name(&command.shown_name());
        self.commands.list[at].shown = shown.ok();
    }

    /// What the tag at the top says, and what is selected there, without the commands that run.
    pub(crate) fn lasting_tag(&self) -> Result<TopTag, Error> {
        let text = self.editor.text(TextId::Screen)?;
        let mut bytes = copied(text.slices(0..text.len()))?;
        let mut selection = self.editor.selection(TextId::Screen)?;
        let mut shown: Vec<_> = Vec::new();
        shown.try_reserve(self.commands.list.len()).map_err(NoMemory::from)?;
        shown.extend(
            self.commands
                .list
                .iter()
                .filter_map(|command| Some((self.editor.tracked(command.shown?).ok()?, command))),
        );
        shown.sort_unstable_by_key(|(range, _)| Reverse(range.start));
        for (range, command) in shown {
            let (first, last) = parts(&bytes[range.clone()], command.shown_name().as_bytes());
            for part in [range.end - last..range.end, range.start..range.start + first] {
                selection = Change { at: part.start, old: part.len(), new: 0 }.adjust(selection);
                bytes.drain(part);
            }
        }
        Ok((bytes, selection))
    }

    /// Write the names of the commands that run in the tag at the top, which is another.
    pub(crate) fn show_names_again(&mut self) {
        for at in 0..self.commands.list.len() {
            if self.commands.list[at].shown.take().is_some() {
                self.show_name(at);
            }
        }
    }

    fn add_name(&mut self, name: &str) -> Result<Track, Error> {
        let tag = self.editor.text(TextId::Screen)?;
        let len = tag.len();
        let is_apart = tag.char_before(len).is_none_or(|(c, _)| c.is_whitespace());
        let blank = if is_apart { "" } else { " " };
        let new = format!("{blank}{name}");
        self.editor.change(TextId::Screen, len..len, new.as_bytes())?;
        self.editor.track(TextId::Screen, len + blank.len()..len + new.len())
    }

    /// Take the name out of the tag at the top, but for what the user has put into it.
    fn hide_name(&mut self, at: usize) {
        let command = &mut self.commands.list[at];
        if let Some(track) = command.shown.take() {
            let name = command.shown_name();
            let range = self.editor.tracked(track);
            self.editor.untrack(track);
            let _ = self.editor.end_group(TextId::Screen);
            let _ = range.and_then(|range| self.take_out(range, name.as_bytes()));
        }
    }

    /// Take what is there of `name` out of a range of the tag at the top: some at its start, and
    /// some at its end.
    fn take_out(&mut self, range: Range<usize>, name: &[u8]) -> Result<(), Error> {
        let held = self.editor.bytes(TextId::Screen, range.clone())?;
        let (first, last) = parts(held, name);
        if first + last == 0 {
            return Ok(());
        }
        self.editor.change(TextId::Screen, range.end - last..range.end, b"")?;
        self.editor.change(TextId::Screen, range.start..range.start + first, b"")
    }

    /// Keep output that is to replace text.
    fn collect(&mut self, at: usize, bytes: &[u8]) {
        let command = &mut self.commands.list[at];
        let id = command.id;
        let Some(target) = command.target.as_mut().filter(|target| target.fault.is_none()) else {
            return;
        };
        let output = &mut target.output;
        let fault = if output.len() + bytes.len() > COLLECTED_MAX {
            "its output is too large"
        } else if output.try_reserve(bytes.len()).is_err() {
            ERR_NOMEM
        } else {
            output.extend_from_slice(bytes);
            return;
        };
        target.fault = Some(fault);
        self.kill_those(|command| command.id == id);
    }

    /// Print what a command wrote to one of its two outputs, but for the start of a character whose
    /// rest is to come.
    fn hear(&mut self, at: usize, stream: usize, bytes: &[u8]) {
        let tail = &mut self.commands.list[at].tails[stream];
        if tail.is_empty() && unfinished(bytes) == 0 {
            self.print(at, bytes);
            return;
        }
        let whole = tail.join(bytes).map_err(Error::from);
        if let Some(whole) = self.heed(whole) {
            self.print(at, &whole);
        }
    }

    /// Print what was held back.
    fn flush(&mut self, at: usize) {
        for tail in core::mem::take(&mut self.commands.list[at].tails) {
            self.print(at, tail.bytes());
        }
    }

    fn print(&mut self, at: usize, bytes: &[u8]) {
        if bytes.is_empty() {
            return;
        }
        let command = &mut self.commands.list[at];
        let is_first = !core::mem::replace(&mut command.is_heard, true);
        let dir = command.dir.clone();
        let result = self.add_errors(&dir, bytes, is_first);
        self.heed(result);
    }

    /// Do what the end of a command's shell asks for, or of one that is gone without a status.
    fn end(&mut self, at: usize, status: Option<&str>) {
        self.flush(at);
        let command = &mut self.commands.list[at];
        command.pid = None;
        command.is_ended = true;
        let target = command.target.take();
        let (name, dir) = (command.name.clone(), command.dir.clone());
        let why = match target.as_ref().and_then(|target| target.fault) {
            Some(fault) => fault.into(),
            None if command.is_killed => "killed".into(),
            None => match status {
                Some(status) if is_good(status) => String::new(),
                Some(status) => format!("exit status: {status}"),
                None => "it is gone without a status".into(),
            },
        };
        let said = match target {
            Some(target) => self.put_output(target, why, &dir),
            None => why,
        };
        if !said.is_empty() {
            self.say(&dir, &format!("{name}: {said}\n"));
        }
    }

    /// Put collected output in its place, or, if there is a `why` not to or it can't be, in a
    /// window of its own.  Return what is to be said, which is nothing in the first case.
    fn put_output(&mut self, target: Target, why: String, dir: &str) -> String {
        let Target { track, digest: before, output, .. } = target;
        let range = self.editor.tracked(track);
        let home = self.editor.home(track);
        let text = home.and_then(|home| self.editor.text(home));
        let is_same = matches!((text, &range), (Ok(text), Ok(range))
            if digest(text, range.clone()) == before);
        let mut said = match range {
            _ if !why.is_empty() => why + STAYS,
            Ok(_) if !is_same => String::from("the selected text has changed") + STAYS,
            Ok(range) => {
                let put =
                    home.map_err(Reason::from).and_then(|home| self.put_new(home, range, &output));
                put.map_or_else(|why| format!("{why}"), |()| String::new())
            }
            Err(why) => format!("{why}"),
        };
        self.editor.untrack(track);
        if said.is_empty() || output.is_empty() {
            return said;
        }
        let name = names::of_directory(dir) + OUTPUT;
        said += &match self.editor.open(name.as_bytes(), output, Side::Right) {
            Ok(_) => format!("; the output is in {name}"),
            Err(_) => "; the output is lost".into(),
        };
        said
    }

    /// Put `new` in place of a text, as a group of its own for undo, and select it if the old text
    /// is selected still, wherever the user types by now.  It isn't selected when a button is held
    /// there, as a chord would then replace it.  What could not be undone is always refused, as
    /// nobody asked for it with its length in sight.
    fn put_new(&mut self, body: TextId, range: Range<usize>, new: &[u8]) -> Result<(), Reason> {
        let start = range.start;
        let is_selected = self.editor.selection(body)? == range;
        self.editor.end_group(body)?;
        if !self.editor.text(body)?.could_undo(range.clone(), new.len()) {
            return Err("too large to undo".into());
        }
        self.editor.change(body, range, new)?;
        self.editor.end_group(body)?;
        if is_selected {
            let end = start + new.len();
            let is_held = self.editor.end_sweep(body);
            let selection = if is_held { end..end } else { start..end };
            self.editor.desk.pane_mut(body)?.select(selection);
            self.editor.settle()?;
        }
        Ok(())
    }

    /// The windows for messages with a name.
    fn message_windows(&mut self, name: &str) -> Vec<WindowId> {
        let mut ids: Vec<_> = self.editor.windows().collect();
        ids.retain(|&id| {
            self.editor.is_kept(id) == Ok(false) && self.editor.name(id) == Ok(name.as_bytes())
        });
        ids
    }

    /// Whether there is a window for messages of the directory `dir`.
    pub(crate) fn has_errors_window(&mut self, dir: &str) -> bool {
        !self.message_windows(&(names::of_directory(dir) + names::ERRORS)).is_empty()
    }

    /// The window for messages of the directory `dir`, which is brought in sight if this
    /// `is_news`.
    pub(crate) fn errors_window(&mut self, dir: &str, is_news: bool) -> Result<WindowId, Error> {
        let name = names::of_directory(dir) + names::ERRORS;
        let ids = self.message_windows(&name);
        let is_seen = |id| self.editor.desk.pane(TextId::Tag(id)).is_ok_and(|tag| tag.is_seen());
        let seen = ids.iter().find(|&&id| is_seen(id));
        match seen.or(ids.first()).copied() {
            Some(id) if is_news => self.editor.reveal(id).map(|()| id),
            Some(id) => Ok(id),
            None => self.editor.open(name.as_bytes(), Vec::new(), Side::Right),
        }
    }

    /// Put `line` at the end of the window for messages of `dir`, as a line of its own.
    pub(crate) fn add_line(&mut self, dir: &str, line: &[u8]) -> Result<(), Error> {
        let id = self.errors_window(dir, true)?;
        let text = self.editor.text(TextId::Body(id))?;
        if text.char_before(text.len()).is_some_and(|(c, _)| c != '\n') {
            self.add_errors(dir, b"\n", false)?;
        }
        self.add_errors(dir, line, false)
    }

    /// Put `bytes` at the end of the window for messages of `dir`.  The end stays in sight if it
    /// was, or if there was nothing.
    pub(crate) fn add_errors(
        &mut self,
        dir: &str,
        bytes: &[u8],
        is_news: bool,
    ) -> Result<(), Error> {
        let id = self.errors_window(dir, is_news)?;
        let body = TextId::Body(id);
        let len = self.editor.text(body)?.len();
        self.editor.change(body, len..len, bytes)?;
        if len == 0 {
            self.editor.show(body, bytes.len())?;
        }
        if len + bytes.len() > ERRORS_MAX { self.drop_oldest(id) } else { Ok(()) }
    }

    /// Have the start of a window for messages go, and say so there.
    fn drop_oldest(&mut self, id: WindowId) -> Result<(), Error> {
        let body = TextId::Body(id);
        let len = self.editor.text(body)?.len();
        let first = self.editor.bytes(body, 0..len.min(DROPPED_MAX))?;
        let (told, before) = dropped(first).unwrap_or((0, 0));
        let text = self.editor.text(body)?;
        let middle = text.floor(len - ERRORS_LEFT);
        let line_end = text.line(text.line_at(middle)).map_or(middle, |line| line.end);
        let end = if line_end < len { line_end } else { middle };
        let line = format!("({}{DROPPED}", before.saturating_add(end - told));
        self.editor.end_group(body)?;
        self.editor.change(body, 0..end, line.as_bytes())
    }
}

/// What the first line of a window whose start has gone says after a bracket and the number of
/// bytes.
const DROPPED: &str = " bytes before this were dropped)\n";

/// More than that line has.
const DROPPED_MAX: usize = 64;

/// The length of the first line in `bytes`, and its number, if it says that bytes were dropped.
fn dropped(bytes: &[u8]) -> Option<(usize, usize)> {
    let len = bytes.iter().position(|&byte| byte == b'\n')? + 1;
    let line = core::str::from_utf8(&bytes[..len]).ok()?;
    Some((len, line.strip_prefix('(')?.strip_suffix(DROPPED)?.parse().ok()?))
}

/// The length of a part of a text, and a hash of it: FNV-1a.
fn digest(text: &Text, range: Range<usize>) -> (usize, u64) {
    let bytes = text.slices(range.clone()).into_iter().flatten();
    let hash = bytes.fold(0xcbf2_9ce4_8422_2325, |hash, &byte| {
        (hash ^ u64::from(byte)).wrapping_mul(0x100_0000_01b3)
    });
    (range.len(), hash)
}

/// Whether a status, which has a part for each command of a pipeline, says that the last ended
/// well, and the others too but for what they couldn't write.
fn is_good(status: &str) -> bool {
    let (others, last) = status.rsplit_once('|').unwrap_or(("", status));
    last.is_empty() && others.split('|').all(|part| part.is_empty() || part == CLOSED_PIPE)
}

/// The line for the shell: `text`, and `argument` after it as one word.
fn line(text: &[u8], argument: Option<&Piece>) -> Result<String, Reason> {
    let mut line = String::from(core::str::from_utf8(text).map_err(|_| "not text")?);
    if let Some(argument) = argument {
        let argument = core::str::from_utf8(&argument.bytes).map_err(|_| "not text")?;
        line += &format!(" '{}'", argument.trim_ascii().replace('\'', "''"));
    }
    Ok(line)
}

/// How many bytes at the end of `bytes` begin a character of which more is to come.
fn unfinished(bytes: &[u8]) -> usize {
    let start = bytes.iter().rev().take(3).position(|byte| byte & 0xc0 != 0x80);
    let Some(count) = start.map(|at| at + 1) else { return 0 };
    let len = match bytes[bytes.len() - count] {
        0xc2..=0xdf => 2,
        0xe0..=0xef => 3,
        0xf0..=0xf4 => 4,
        _ => 1,
    };
    if len > count { count } else { 0 }
}
