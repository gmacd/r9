//! The command `Edit`, which changes texts by the language of `sam`, as [`sam`] has it.
//!
//! What is after `Edit` are the commands, on one line or several, or what button 1 pointed at when
//! that is given as an argument.  They are for the body of the window that `Edit` is in, or in
//! another tag of the one where something was selected or typed last.  Dot is the selection there,
//! and is selected and shown afterwards.  In the other windows that `X` and `Y` go to it is only
//! selected.
//!
//! If something is after `Edit` and there is an argument too, that comes after a blank, as it is:
//! `Edit ,|grep` with the argument `a b` runs `grep a b`, where other commands get it as one word.
//!
//! What the commands mean here:
//!
//! - The files of the menu, and of `X` and `Y`, are the windows with a text that is to be saved: no
//!   directories and no `+Errors`.  A text with several windows is there once: as the window at
//!   hand if that has it.  In the menu each has `'` if it has changes that
//!   aren't saved, `+`, `.` if it is the window at hand, a blank and its name.
//! - `=` prints the name too, as `name:3,5`, which button 3 can go to.
//! - The names of files are relative to the directory of the window at hand.
//! - `e` is `Get`, but the window gets the name of the file.  It fails the first time when that
//!   would lose changes, and so does `D`.
//! - `w` is `Put`.  A part of the text is only written to other files than the window's own, and in
//!   place.
//! - Files are read and written for some 5 seconds at most.  What is begun then is finished, and
//!   the next is an error.  `X/'/ w` goes on where an `X w` has ended.
//! - `u` undoes changes of the window at hand only, whatever the same command did in others.
//! - `D` closes all windows of a text.
//! - The mark that `k` sets is of the text, for all its windows, stays there while that is changed,
//!   and goes with the last of them.
//!
//! # Programs
//!
//! `|`, `<` and `>` with a program run that on the range, and else as [`commands`] has them for the
//! selection: in the same directory, with the same variables and limits, and `Kill` ends them.
//! `Edit` doesn't wait for the program, which has these consequences:
//!
//! - It is the only command of an `Edit`, as those after it could not see what it does.
//! - The output comes later, by one change that one `Undo` takes back.  If the range has changed by
//!   then, or the program fails, the text stays, and the output goes to `+Output`.
//! - The selection stays what the user has selected.  Only if that is the range is the output
//!   selected.
//!
//! [`commands`]: crate::commands
//!
//! # Errors
//!
//! After an error the texts are as before and so is what is seen of them, but `Redo` may be gone,
//! and what files and windows had done to them stands, as [`sam`] says.
//!
//! What `p`, `=`, `n` and `f` print, and what is wrong, is in `+Errors`.  An error in one of
//! several lines says which.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use command::path::PATH_MAX;
use edittext::{Batch, Text};
use sam::{Failure, FileCommand, Shell, Windows};

use crate::commands::Job;
use crate::editor::{Error, Piece, TextId, WindowId};
use crate::names;
use crate::pane::{Pane, Run, Sheet};
use crate::session::{Fault, Files, Session, lossy, with};

impl From<sam::Error> for Fault {
    fn from(error: sam::Error) -> Fault {
        with("")(error.as_str())
    }
}

/// The windows, for the commands.
pub(crate) struct Host<'a, F> {
    pub session: &'a mut Session,
    pub files: &'a mut F,
    /// The window that each text is known by to the commands: the first that they got to.
    chosen: Vec<WindowId>,
    /// The windows whose text was changed, what was selected there, and where it was seen from.
    selected: Vec<(WindowId, Range<usize>, usize)>,
    /// When the first file was read or written.
    begun: Option<u64>,
}

/// The milliseconds after the first use of a file in which others are begun.
const PATIENCE: u64 = 5000;

/// As much of a name as is said of one that can't be used.
fn shown(name: &[u8]) -> String {
    lossy(&name[..name.len().min(PATH_MAX)])
}

impl Session {
    /// Do the command `Edit` for the body of `window`.
    pub(crate) fn edit(
        &mut self,
        window: Option<WindowId>,
        command: &Piece,
        argument: Option<&Piece>,
        dir: &str,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let own = command.text.window();
        let command = command.bytes.trim_ascii_start();
        let name = command.iter().position(u8::is_ascii_whitespace).unwrap_or(command.len());
        let written = &command[name..];
        let mut joined = Vec::new();
        let source = match argument {
            Some(argument) if written.trim_ascii().is_empty() => &argument.bytes,
            Some(argument) => {
                let len = written.len() + 1 + argument.bytes.len();
                joined.try_reserve_exact(len).map_err(|_| with("Edit")(Error::NoMemory))?;
                joined.extend_from_slice(written);
                joined.push(b' ');
                joined.extend_from_slice(&argument.bytes);
                &joined[..]
            }
            None => written,
        };
        let len =
            window.and_then(|id| self.editor.text(TextId::Body(id)).ok()).map_or(0, Text::len);
        let mut patterns = core::mem::take(&mut self.patterns);
        let mut out = Vec::new();
        let done = self.with_notice("Edit", len, files, |session, files| {
            let mut host = Host::new(session, files);
            let window = match window.map(|id| host.choose(id)).transpose() {
                Ok(window) => window,
                Err(why) => return Err(Failure { at: 0, why: why.into() }),
            };
            sam::run(source, &mut host, window, &mut patterns, &mut out)
        });
        self.patterns = patterns;
        self.print_lines(dir, &out).map_err(with("Edit"))?;
        let shell = done.map_err(|failure| {
            let line = 1 + source[..failure.at].iter().filter(|&&byte| byte == b'\n').count();
            let is_long = source.trim_ascii().contains(&b'\n');
            let Fault { what, why, end } = failure.why;
            let place = if is_long { format!("Edit: line {line}") } else { "Edit".into() };
            let what = if what.is_empty() { place } else { format!("{place}: {what}") };
            Fault { what, why, end }
        })?;
        shell.map_or(Ok(()), |shell| self.edit_with(shell, source, own, dir))
    }

    /// Run a program on a part of a body.  `own` is the window that `Edit` is in.
    fn edit_with(
        &mut self,
        shell: Shell<WindowId>,
        source: &[u8],
        own: Option<WindowId>,
        dir: &str,
    ) -> Result<(), Fault> {
        let Shell { window, range, first, line } = shell;
        if line.is_empty() {
            return Err(with("Edit")(sam::Error::NoCommand.as_str()));
        }
        let on = Some((TextId::Body(window), range));
        self.launch(Job { first: Some(first), text: &source[line], argument: None, own, on, dir });
        Ok(())
    }

    /// Print whole lines in the window for messages.
    fn print_lines(&mut self, dir: &str, out: &[u8]) -> Result<(), Error> {
        if out.is_empty() {
            return Ok(());
        }
        self.add_line(dir, out)?;
        if out.ends_with(b"\n") { Ok(()) } else { self.add_errors(dir, b"\n", false) }
    }
}

impl<'a, F: Files> Host<'a, F> {
    pub fn new(session: &'a mut Session, files: &'a mut F) -> Host<'a, F> {
        Host { session, files, chosen: Vec::new(), selected: Vec::new(), begun: None }
    }

    /// Find out whether there is time to read or write another file.
    fn check_time(&mut self) -> Result<(), Fault> {
        let now = self.files.now();
        let begun = *self.begun.get_or_insert(now);
        if now.saturating_sub(begun) > PATIENCE {
            return Err(sam::Error::TooManyFiles.into());
        }
        Ok(())
    }

    fn pane(&mut self, id: WindowId) -> Result<Pane<&mut Sheet>, Fault> {
        self.session.editor.desk.pane_mut(TextId::Body(id)).map_err(with(""))
    }

    /// The window that the text of the window `id` is known by.
    fn choose(&mut self, id: WindowId) -> Result<WindowId, sam::Error> {
        let editor = &self.session.editor;
        let mut chosen = self.chosen.iter();
        let is_twin = |other: &&WindowId| {
            editor.twins(id).is_ok_and(|mut twins| twins.any(|twin| twin == **other))
        };
        if let Some(&held) = chosen.find(is_twin) {
            return Ok(held);
        }
        self.chosen.try_reserve(1).map_err(|_| sam::Error::NoMemory)?;
        self.chosen.push(id);
        Ok(id)
    }

    /// Close all windows of a text, but the first time only if it is saved.
    fn close(&mut self, id: WindowId) -> Result<(), Error> {
        let editor = &mut self.session.editor;
        editor.check_saved(id)?;
        loop {
            let other = editor.twins(id)?.find(|&other| other != id);
            editor.close(other.unwrap_or(id))?;
            if other.is_none() {
                return Ok(());
            }
        }
    }

    /// The path of `name`, from the directory of a window, or of the window's own file.
    fn path(&mut self, id: Option<WindowId>, name: &[u8]) -> Result<String, Fault> {
        let path = match id {
            Some(id) if name.is_empty() => self.session.path(id),
            _ => {
                let dir = self.session.directory(id.map_or(TextId::Screen, TextId::Body));
                names::resolve(&dir, name)
            }
        };
        path.map_err(|why| with(&shown(name))(why))
    }

    /// Have the name of the window be that of `path`.
    fn rename(&mut self, id: WindowId, path: &str) -> Result<(), Fault> {
        self.session.editor.set_name(id, path.as_bytes()).map_err(with(path))
    }
}

impl<F: Files> Windows for Host<'_, F> {
    type Id = WindowId;
    type Error = Fault;

    fn list(
        &mut self,
        each: &mut dyn FnMut(WindowId) -> Result<(), sam::Error>,
    ) -> Result<(), sam::Error> {
        let editor = &self.session.editor;
        let mut ids = Vec::new();
        for id in editor.texts().filter(|&id| editor.is_kept(id) == Ok(true)) {
            ids.try_reserve(1).map_err(|_| sam::Error::NoMemory)?;
            ids.push(id);
        }
        ids.into_iter().try_for_each(|id| each(self.choose(id)?))
    }

    fn text(&mut self, id: WindowId) -> Result<&mut Text, Fault> {
        Ok(self.pane(id)?.into_text_mut())
    }

    fn dot(&mut self, id: WindowId) -> Result<Range<usize>, Fault> {
        Ok(self.pane(id)?.selection())
    }

    fn mark(&mut self, id: WindowId) -> Option<Range<usize>> {
        let Session { editor, marks, .. } = &*self.session;
        let track = marks.iter().find(|track| editor.is_in(**track, id))?;
        editor.tracked(*track).ok()
    }

    fn name(&mut self, id: WindowId, out: &mut Vec<u8>) -> Result<(), Fault> {
        let name = self.session.editor.name(id).map_err(with(""))?;
        out.try_reserve(name.len()).map_err(|_| with("")(Error::NoMemory))?;
        out.extend_from_slice(name);
        Ok(())
    }

    fn is_unsaved(&mut self, id: WindowId) -> bool {
        self.session.editor.is_unsaved(id) == Ok(true)
    }

    fn change(&mut self, id: WindowId, batch: &Batch, is_first: bool) -> Result<(), Fault> {
        if is_first {
            self.selected.try_reserve(1).map_err(|_| with("")(Error::NoMemory))?;
            let pane = self.pane(id)?;
            let (selection, origin) = (pane.selection(), pane.view().origin());
            self.selected.retain(|(held, ..)| *held != id);
            self.selected.push((id, selection, origin));
        }
        let changed = self.pane(id)?.change_all(batch, is_first);
        changed.map_err(|_| with("")(Error::NoMemory))
    }

    fn take_back(&mut self, id: WindowId) {
        let selected = self.selected.iter().find(|(held, ..)| *held == id);
        let (selection, origin) =
            selected.map_or((0..0, 0), |(_, range, origin)| (range.clone(), *origin));
        if let Ok(mut pane) = self.pane(id) {
            pane.withdraw(selection, origin);
        }
        let _ = self.session.editor.settle();
    }

    fn finish(&mut self, id: WindowId) {
        if let Ok(mut pane) = self.pane(id) {
            pane.begin(Run::Single);
        }
        let _ = self.session.editor.settle();
    }

    fn undo(&mut self, id: WindowId, n: isize) -> Result<(), Fault> {
        let mut pane = self.pane(id)?;
        let _ = (0..n.unsigned_abs()).try_for_each(|_| pane.undo(n < 0).then_some(()));
        let _ = self.session.editor.settle();
        Ok(())
    }

    fn select(&mut self, id: WindowId, range: Range<usize>, is_shown: bool) -> Result<(), Fault> {
        if is_shown {
            return self.session.editor.select(TextId::Body(id), range).map_err(with(""));
        }
        let mut pane = self.pane(id)?;
        pane.end_typing();
        pane.select(range);
        let _ = self.session.editor.settle();
        Ok(())
    }

    fn set_mark(&mut self, id: WindowId, range: Range<usize>) -> Result<(), Fault> {
        let Session { editor, marks, .. } = &mut *self.session;
        marks.try_reserve(1).map_err(|_| with("")(Error::NoMemory))?;
        let track = editor.track(TextId::Body(id), range).map_err(with(""))?;
        marks.retain(|held| {
            let is_other = !editor.is_in(*held, id) && editor.tracked(*held).is_ok();
            if !is_other {
                editor.untrack(*held);
            }
            is_other
        });
        marks.push(track);
        Ok(())
    }

    fn read(&mut self, id: WindowId, name: &[u8]) -> Result<Vec<u8>, Fault> {
        self.check_time()?;
        let path = self.path(Some(id), name)?;
        let stat = self.files.stat(&path).map_err(with(&path))?;
        self.session.load(&path, &stat, self.files).map_err(with(&path))
    }

    fn write(&mut self, id: WindowId, name: &[u8], range: Range<usize>) -> Result<(), Fault> {
        self.check_time()?;
        let path = self.path(Some(id), name)?;
        let len = self.text(id)?.len();
        let own = match self.session.path(id) {
            Ok(own) => own,
            Err(_) if range == (0..len) => {
                self.rename(id, &path)?;
                let dir = self.session.directory(TextId::Body(id));
                let result = self.session.put(id, &dir, None, self.files);
                if result.is_err() {
                    let _ = self.session.editor.set_name(id, b"");
                }
                return result;
            }
            Err(_) => String::new(),
        };
        if range == (0..len) {
            let dir = self.session.directory(TextId::Body(id));
            let to = (own != path).then_some(path.as_bytes());
            return self.session.put(id, &dir, to, self.files);
        }
        if own == path {
            return Err(with(&path)("only the whole text can be written to its own file"));
        }
        self.session.put_part(id, &path, range, self.files)
    }

    fn file(
        &mut self,
        id: Option<WindowId>,
        command: FileCommand,
        names: &[u8],
    ) -> Result<Option<WindowId>, Fault> {
        let here = id.ok_or(sam::Error::NoWindow);
        match command {
            FileCommand::Load => {
                self.check_time()?;
                let path = self.path(id, names)?;
                let filled = self.session.fill(here?, &path, true, true, self.files);
                filled.map_err(with(&path))?;
                return Ok(id);
            }
            FileCommand::Name => {
                let path = self.path(id, names)?;
                self.rename(here?, &path)?;
                return Ok(id);
            }
            FileCommand::Close if names.is_empty() => {
                let name = shown(self.session.editor.name(here?).unwrap_or(b""));
                self.close(here?).map_err(with(&name))?;
                return Ok(None);
            }
            _ => (),
        }
        let mut first = None;
        for name in names.split(u8::is_ascii_whitespace).filter(|name| !name.is_empty()) {
            let path = self.path(id, name)?;
            if command == FileCommand::Open {
                self.check_time()?;
                self.session.show(&path, self.files)?;
            }
            let held = self.session.holder(&path);
            match (command, held) {
                (FileCommand::Close, Some(held)) => {
                    self.close(held).map_err(with(&path))?;
                }
                (FileCommand::Close, None) => return Err(with(&path)("no such window")),
                _ => first = first.or(held),
            }
            if command == FileCommand::Go && first.is_some() {
                break;
            }
        }
        if command == FileCommand::Close {
            return Ok(id.filter(|&id| self.session.editor.text(TextId::Body(id)).is_ok()));
        }
        let first = first.ok_or_else(|| with(&shown(names))("no such window"))?;
        let first = self.choose(first)?;
        self.session.editor.reveal(first).map_err(with(""))?;
        Ok(Some(first))
    }
}
