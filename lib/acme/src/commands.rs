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
//! # What acme(1) says, and what was chosen
//!
//! - `$%` is the name of the window, and `$winid` its number, for commands in a
//!   window.  `$acmeaddr` is where the argument of a 2-1 chord is, as `file:#1,#5` in characters,
//!   when that is in the body of a window with a name.  The manual has no `$samfile`, and it isn't
//!   set.
//! - The manual says nothing of a status.  One that isn't empty is said in `+Errors`.
//! - `Kill` sends the note `kill` to the commands with these names, a name being the first word, or
//!   without any to all.  For a command that goes on after that a second `Kill` ends all processes
//!   in its note group.
//! - The tag at the top lists the commands that have been running for a moment.  Their names are at
//!   its end, so that no other word moves away from the mouse.
//! - `Exit` asks only about texts that aren't saved, as the manual says.  Commands that still run
//!   end with the editor.
//!
//! What a command leaves behind when its shell ends, as with `&`, is no command any more: it isn't
//! listed, `Kill` doesn't reach it, and it goes on after `Exit`.  What it writes goes to `+Errors`.
//!
//! # Output that replaces text
//!
//! It is collected, and put in by one change when the command has ended with an empty status, where
//! the selected text is by then.  When the command failed or was killed, the text stays, and the
//! output is dropped.  When the output can't be put in, as the window is gone or it could not be
//! undone, it goes to a window `+Output`.
//!
//! # Limits
//!
//! - At most [`MOST`] commands run at once, since each needs up to three pipes, of which the whole
//!   system has few.
//! - `+Errors` has no more than [`ERRORS_MAX`] bytes.  When more come, whole lines at its start go,
//!   so that some [`ERRORS_LEFT`] are left, and the first line then says how many bytes have gone.
//! - A command whose collected output is more than [`COLLECTED_MAX`] bytes is killed.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use command::{ERR_NOMEM, Error as Reason};

use crate::editor::{Error, Piece, Side, TextId, Track, WindowId};
use crate::names;
use crate::report::{Report, Request};
use crate::session::Session;

/// The most commands that run at once.
pub(crate) const MOST: usize = 8;

pub(crate) const ERRORS_MAX: usize = 1 << 20;
pub(crate) const ERRORS_LEFT: usize = ERRORS_MAX / 2;
pub(crate) const COLLECTED_MAX: usize = 64 << 20;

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
#[derive(Default)]
struct Tail {
    bytes: [u8; 3],
    len: usize,
}

/// What a command's output replaces, and the output.
struct Target {
    track: Track,
    output: Vec<u8>,
    /// Why it won't be put in, whatever the status.
    fault: Option<&'static str>,
}

struct Command {
    id: u32,
    name: String,
    dir: String,
    /// Its shell, once that runs.
    pid: Option<u64>,
    is_killed: bool,
    /// Whether its shell has ended, and only what that left behind may still write.
    is_ended: bool,
    /// Whether it has written something, for which its window was brought in sight.
    is_heard: bool,
    /// Its name in the tag at the top.
    shown: Option<Track>,
    target: Option<Target>,
    /// What is held back of its output and of its errors.
    tails: [Tail; 2],
}

/// The commands that run, and what is to be done for them.
#[derive(Default)]
pub(crate) struct Commands {
    list: Vec<Command>,
    last_id: u32,
    actions: Vec<Action>,
    /// How many bytes at the start of windows for messages have gone.
    dropped: Vec<(WindowId, usize)>,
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
        let name = text.split(u8::is_ascii_whitespace).next().unwrap_or_default();
        if name.is_empty() {
            return;
        }
        let command = Command {
            id: self.commands.last_id.wrapping_add(1),
            name: String::from_utf8_lossy(name).into_owned(),
            dir: dir.into(),
            pid: None,
            is_killed: false,
            is_ended: false,
            is_heard: false,
            shown: None,
            target: None,
            tails: Default::default(),
        };
        let name = command.name.clone();
        let own = piece.text.window();
        let started = line(text, argument)
            .and_then(|line| self.try_start(command, first, &line, own, argument, window));
        if let Err(why) = started {
            self.say(dir, &format!("{name}: {why}\n"));
        }
    }

    fn try_start(
        &mut self,
        mut command: Command,
        first: Option<u8>,
        line: &str,
        own: Option<WindowId>,
        argument: Option<&Piece>,
        window: Option<WindowId>,
    ) -> Result<(), Reason> {
        if self.commands.list.iter().filter(|command| !command.is_ended).count() >= MOST {
            return Err("too many commands run already".into());
        }
        let file = own.map(|id| self.editor.name(id).map(<[u8]>::to_vec)).transpose()?;
        let number = own.map_or(String::new(), |id| format!("{}", id.0));
        let place = argument.and_then(|piece| self.place(piece)).unwrap_or_default();
        let selection = match first {
            Some(_) => {
                let body = TextId::Body(window.ok_or("no window")?);
                Some((body, self.editor.selection(body)?))
            }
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
            command: line,
            file: file.as_deref().unwrap_or_default(),
            window: number.as_bytes(),
            place: place.as_bytes(),
            is_collected,
            input,
        };
        let request = request.bytes().map_err(|_| ERR_NOMEM)?;
        if let Some((body, range)) = selection.filter(|_| is_collected) {
            let track = self.editor.track(body, range)?;
            command.target = Some(Target { track, output: Vec::new(), fault: None });
        }
        let id = command.id;
        self.commands.last_id = id;
        self.commands.list.push(command);
        self.commands.actions.push(Action::Start { id, request });
        Ok(())
    }

    /// Where a piece of a body is, for `$acmeaddr`.
    fn place(&mut self, piece: &Piece) -> Option<String> {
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
        for command in list.iter_mut().filter(|command| !command.is_ended && is_wanted(command)) {
            is_any = true;
            let is_forced = core::mem::replace(&mut command.is_killed, true);
            actions.extend(command.pid.map(|pid| Action::Kill { pid, is_forced }));
        }
        is_any
    }

    /// Take what a command did.
    pub fn take_report(&mut self, id: u32, report: Report) {
        let Some(at) = self.commands.list.iter().position(|command| command.id == id) else {
            return;
        };
        let command = &mut self.commands.list[at];
        match report {
            Report::Started(pid) => {
                command.pid = Some(pid);
                if command.is_killed {
                    self.commands.actions.push(Action::Kill { pid, is_forced: false });
                }
            }
            Report::Long => self.show_name(at),
            Report::Output(bytes) if command.target.is_some() => self.collect(at, bytes),
            Report::Output(bytes) => self.hear(at, 0, bytes),
            Report::Errors(bytes) => self.hear(at, 1, bytes),
            Report::Ended(status) => self.end(at, status),
            Report::Failed(why) => {
                let (name, dir) = (command.name.clone(), command.dir.clone());
                self.forget(at);
                self.say(&dir, &format!("{name}: can't start: {why}\n"));
            }
            Report::Gone => {
                self.flush(at);
                self.forget(at);
            }
        }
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
        if command.shown.is_some() || command.is_ended {
            return;
        }
        let name = command.name.chars().take(NAME_MAX).collect::<String>() + " ";
        let shown = self.add_name(&name);
        self.commands.list[at].shown = shown.ok();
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

    fn hide_name(&mut self, at: usize) {
        if let Some(track) = self.commands.list[at].shown.take() {
            let range = self.editor.tracked(track);
            self.editor.untrack(track);
            let _ = self.editor.end_group(TextId::Screen);
            let _ = range.and_then(|range| self.editor.change(TextId::Screen, range, b""));
        }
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
        drop(core::mem::take(output));
        target.fault = Some(fault);
        self.kill_those(|command| command.id == id);
    }

    /// Print what a command wrote to one of its two outputs, but for the start of a character whose
    /// rest is to come.
    fn hear(&mut self, at: usize, stream: usize, bytes: &[u8]) {
        let tail = core::mem::take(&mut self.commands.list[at].tails[stream]);
        let mut joined = Vec::new();
        let bytes = if tail.len == 0 {
            bytes
        } else {
            if joined.try_reserve_exact(tail.len + bytes.len()).is_err() {
                self.heed::<()>(Err(Error::NoMemory));
                return;
            }
            joined.extend_from_slice(&tail.bytes[..tail.len]);
            joined.extend_from_slice(bytes);
            &joined
        };
        let (whole, rest) = bytes.split_at(bytes.len() - unfinished(bytes));
        let tail = &mut self.commands.list[at].tails[stream];
        tail.bytes[..rest.len()].copy_from_slice(rest);
        tail.len = rest.len();
        self.print(at, whole);
    }

    /// Print what was held back.
    fn flush(&mut self, at: usize) {
        for tail in core::mem::take(&mut self.commands.list[at].tails) {
            self.print(at, &tail.bytes[..tail.len]);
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

    /// Do what the end of a command's shell asks for.
    fn end(&mut self, at: usize, status: &str) {
        self.flush(at);
        self.hide_name(at);
        let command = &mut self.commands.list[at];
        command.is_ended = true;
        let target = command.target.take();
        let (name, dir) = (command.name.clone(), command.dir.clone());
        let why = match target.as_ref().and_then(|target| target.fault) {
            Some(fault) => fault.into(),
            None if command.is_killed => "killed".into(),
            None if !status.is_empty() => format!("exit status: {status}"),
            None => String::new(),
        };
        let said = match target {
            Some(target) if why.is_empty() => self.put_output(target, &dir),
            Some(target) => {
                self.editor.untrack(target.track);
                why + "; the text stays as it is"
            }
            None => why,
        };
        if !said.is_empty() {
            self.say(&dir, &format!("{name}: {said}\n"));
        }
    }

    /// Put collected output in its place, and return what is to be said, which is nothing when that
    /// was done.
    fn put_output(&mut self, target: Target, dir: &str) -> String {
        let Target { track, output, .. } = target;
        let result = self.replace_tracked(track, &output);
        self.editor.untrack(track);
        let Err(why) = result else { return String::new() };
        if output.is_empty() {
            return format!("{why}");
        }
        let name = names::of_directory(dir) + OUTPUT;
        match self.editor.open(name.as_bytes(), output, Side::Right) {
            Ok(_) => format!("{why}; the output is in {name}"),
            Err(_) => format!("{why}; the output is lost"),
        }
    }

    /// Put `new` in place of a tracked text, as a group of its own for undo, and select it if the
    /// old text is selected still, wherever the user types by now.
    fn replace_tracked(&mut self, track: Track, new: &[u8]) -> Result<(), Error> {
        let body = track.text;
        let range = self.editor.tracked(track)?;
        let start = range.start;
        let is_selected = self.editor.selection(body)? == range;
        self.editor.end_group(body)?;
        self.editor.change(body, range, new)?;
        self.editor.end_group(body)?;
        if is_selected {
            self.editor.desk.pane_mut(body)?.select(start..start + new.len());
            self.editor.settle()?;
        }
        Ok(())
    }

    /// The window for messages of the directory `dir`, which is brought in sight if this
    /// `is_news`.
    fn errors_window(&mut self, dir: &str, is_news: bool) -> Result<WindowId, Error> {
        let name = names::of_directory(dir) + names::ERRORS;
        let ids: Vec<_> = self.editor.windows().collect();
        let held = ids.into_iter().find(|&id| {
            self.editor.is_kept(id) == Ok(false) && self.editor.name(id) == Ok(name.as_bytes())
        });
        match held {
            Some(id) if is_news => self.editor.reveal(id).map(|()| id),
            Some(id) => Ok(id),
            None => self.editor.open(name.as_bytes(), Vec::new(), Side::Right),
        }
    }

    /// Put `line` at the end of the window for messages of `dir`, as a line of its own.
    pub(crate) fn add_line(&mut self, dir: &str, line: &str) -> Result<(), Error> {
        let id = self.errors_window(dir, true)?;
        let text = self.editor.text(TextId::Body(id))?;
        if text.char_before(text.len()).is_some_and(|(c, _)| c != '\n') {
            self.add_errors(dir, b"\n", false)?;
        }
        self.add_errors(dir, line.as_bytes(), false)
    }

    /// Put `bytes` at the end of the window for messages of `dir`.  The end stays in sight if it
    /// was, or if there was nothing.
    fn add_errors(&mut self, dir: &str, bytes: &[u8], is_news: bool) -> Result<(), Error> {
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
        let Session { editor, commands, .. } = self;
        let body = TextId::Body(id);
        let text = editor.text(body)?;
        let middle = text.floor(text.len() - ERRORS_LEFT);
        let line_end = text.line(text.line_at(middle)).map_or(middle, |line| line.end);
        let end = if line_end < text.len() { line_end } else { middle };
        let before = commands.dropped.iter().find(|(held, _)| *held == id).map(|held| held.1);
        let told = before.map(dropped_line).unwrap_or_default();
        let start = text.slices(0..told.len());
        let is_told = start.into_iter().flatten().eq(told.as_bytes());
        let count = before.unwrap_or(0) + end - if is_told { told.len() } else { 0 };
        editor.end_group(body)?;
        editor.change(body, 0..end, dropped_line(count).as_bytes())?;
        let is_open = |id: WindowId| editor.windows().any(|there| there == id);
        commands.dropped.retain(|&(held, _)| held != id && is_open(held));
        commands.dropped.push((id, count));
        Ok(())
    }
}

/// The first line of a window whose first `count` bytes have gone.
fn dropped_line(count: usize) -> String {
    format!("({count} bytes before this were dropped)\n")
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
