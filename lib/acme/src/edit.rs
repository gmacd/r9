//! The command `Edit`, which changes texts by the language of `sam`, as [`sam`] has it.
//!
//! What is after `Edit` are the commands, on one line or several, or what button 1 pointed at when
//! that is given as an argument.  They are for the body of the window that `Edit` is in, or in
//! another tag of the one where something was selected or typed last.  Dot is the selection there,
//! and is selected and shown afterwards.  In the other windows that `X` and `Y` go to it is only
//! selected.
//!
//! What the commands mean here:
//!
//! - The files of the menu, and of `X` and `Y`, are the windows with a text that is to be saved: no
//!   directories and no `+Errors`.  In the menu each has `'` if it has changes that
//!   aren't saved, `+`, `.` if it is the window at hand, a blank and its name.
//! - `=` prints the name too, as `name:3,5`, which button 3 can go to.
//! - The names of files are relative to the directory of the window at hand.
//! - `e` is `Get`, but the window gets the name of the file.  It fails the first time when that would
//!   lose changes, and so does `D`.
//! - `w` is `Put`.  A part of the text is only written to other files than the window's own, and in
//!   place.
//! - `u` undoes changes of the window at hand only, whatever the same command did in others.
//! - The mark that `k` sets stays at its text while that is changed, and goes with the window.
//!
//! What `p`, `=`, `n` and `f` print, and what is wrong, is in `+Errors`.  An error in one of several
//! lines says which.

use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;
use core::ops::Range;

use edittext::{Batch, Text};
use sam::{FileCommand, Shell, Windows};

use crate::editor::{Error, Piece, TextId, WindowId};
use crate::names;
use crate::pane::{Pane, Run};
use crate::session::{Fault, Files, NEW_MODE, PERMISSIONS, Session, stat, with};

impl From<sam::Error> for Fault {
    fn from(error: sam::Error) -> Fault {
        with("")(error.as_str())
    }
}

/// The windows, for the commands.
pub(crate) struct Host<'a, F> {
    pub session: &'a mut Session,
    pub files: &'a mut F,
    /// What was selected in the windows whose text was changed.
    pub selected: Vec<(WindowId, Range<usize>)>,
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
            let mut host = Host { session, files, selected: Vec::new() };
            sam::run(source, &mut host, window, &mut patterns, &mut out)
        });
        self.patterns = patterns;
        self.print(dir, &out).map_err(with("Edit"))?;
        let shell = done.map_err(|failure| {
            let line = 1 + source[..failure.at].iter().filter(|&&byte| byte == b'\n').count();
            let is_long = source.trim_ascii().contains(&b'\n');
            let Fault { what, why } = failure.why;
            let place = if is_long { format!("Edit: line {line}") } else { "Edit".into() };
            Fault { what: if what.is_empty() { place } else { format!("{place}: {what}") }, why }
        })?;
        shell.map_or(Ok(()), |shell| self.edit_with(&shell, source, dir))
    }

    /// Run a program on a part of a body.
    fn edit_with(
        &mut self,
        shell: &Shell<WindowId>,
        source: &[u8],
        _dir: &str,
    ) -> Result<(), Fault> {
        let line = String::from_utf8_lossy(&source[shell.line.clone()]).into_owned();
        Err(with(&format!("Edit: {}{line}", char::from(shell.first)))("not yet"))
    }

    /// Print whole lines in the window for messages.
    fn print(&mut self, dir: &str, out: &[u8]) -> Result<(), Error> {
        if out.is_empty() {
            return Ok(());
        }
        self.add_errors(dir, out, true)?;
        if out.ends_with(b"\n") { Ok(()) } else { self.add_errors(dir, b"\n", false) }
    }
}

impl<F: Files> Host<'_, F> {
    fn pane(&mut self, id: WindowId) -> Result<&mut Pane, Fault> {
        self.session.editor.desk.pane_mut(TextId::Body(id)).map_err(with(""))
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
        path.map_err(with(&String::from_utf8_lossy(name)))
    }

    /// Have the name of the window be that of `path`.
    fn rename(&mut self, id: WindowId, path: &str) -> Result<(), Fault> {
        self.session.editor.set_name(id, path.as_bytes()).map_err(with(path))
    }

    /// Write a part of the text over the file `path`, which isn't the window's.
    fn write_part(&mut self, id: WindowId, path: &str, range: Range<usize>) -> Result<(), Fault> {
        let old = stat(path, self.files).map_err(with(path))?;
        if let Some(old) = &old {
            if old.is_dir() {
                return Err(with(path)("is a directory"));
            }
            self.files.check_writable(path).map_err(with(path))?;
            self.session.check_known(id, path, old).map_err(with(path))?;
        }
        let mode = old.map_or(NEW_MODE, |old| old.mode & PERMISSIONS);
        let text = self.session.editor.text(TextId::Body(id)).map_err(with(path))?;
        self.files.write(path, mode, text.slices(range)).map_err(with(path))?;
        if let Ok(now) = self.files.stat(path) {
            self.session.know(id, path, &now);
        }
        Ok(())
    }

    /// Have the text be that of a file, and the window have its name.
    fn load(&mut self, id: WindowId, name: &[u8]) -> Result<(), Fault> {
        let path = self.path(Some(id), name)?;
        let old = self.session.editor.name(id).map(<[u8]>::to_vec).map_err(with(&path))?;
        if !name.is_empty() {
            self.rename(id, &path)?;
        }
        let result = self.session.get(id, "/", None, self.files);
        if result.is_err() {
            let _ = self.session.editor.set_name(id, &old);
        }
        result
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
        editor.windows().filter(|&id| editor.is_kept(id) == Ok(true)).try_for_each(each)
    }

    fn text(&mut self, id: WindowId) -> Result<&mut Text, Fault> {
        Ok(self.pane(id)?.text_mut())
    }

    fn dot(&mut self, id: WindowId) -> Result<Range<usize>, Fault> {
        Ok(self.pane(id)?.selection())
    }

    fn mark(&mut self, id: WindowId) -> Option<Range<usize>> {
        let track = self.session.marks.iter().find(|track| track.text == TextId::Body(id))?;
        self.session.editor.tracked(*track).ok()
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
            let selection = self.pane(id)?.selection();
            self.selected.retain(|(held, _)| *held != id);
            self.selected.push((id, selection));
        }
        let changed = self.pane(id)?.change_all(batch, is_first);
        changed.map_err(|_| with("")(Error::NoMemory))
    }

    fn take_back(&mut self, id: WindowId) {
        let selected = self.selected.iter().find(|(held, _)| *held == id);
        let selection = selected.map_or(0..0, |(_, range)| range.clone());
        if let Ok(pane) = self.pane(id) {
            pane.withdraw(selection);
        }
        let _ = self.session.editor.settle();
    }

    fn finish(&mut self, id: WindowId) {
        if let Ok(pane) = self.pane(id) {
            pane.begin(Run::Single);
        }
        let _ = self.session.editor.settle();
    }

    fn undo(&mut self, id: WindowId, n: isize) -> Result<(), Fault> {
        let pane = self.pane(id)?;
        let _ = (0..n.unsigned_abs()).try_for_each(|_| pane.undo(n < 0).then_some(()));
        let _ = self.session.editor.settle();
        Ok(())
    }

    fn select(&mut self, id: WindowId, range: Range<usize>, is_shown: bool) -> Result<(), Fault> {
        if is_shown {
            return self.session.editor.select(TextId::Body(id), range).map_err(with(""));
        }
        let pane = self.pane(id)?;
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
            let is_other = held.text != track.text && editor.tracked(*held).is_ok();
            if !is_other {
                editor.untrack(*held);
            }
            is_other
        });
        marks.push(track);
        Ok(())
    }

    fn read(&mut self, id: WindowId, name: &[u8]) -> Result<Vec<u8>, Fault> {
        let path = self.path(Some(id), name)?;
        let stat = self.files.stat(&path).map_err(with(&path))?;
        self.session.load(&path, &stat, self.files).map_err(with(&path))
    }

    fn write(&mut self, id: WindowId, name: &[u8], range: Range<usize>) -> Result<(), Fault> {
        let path = self.path(Some(id), name)?;
        let len = self.text(id)?.len();
        let own = match self.session.path(id) {
            Ok(own) => own,
            Err(_) if range == (0..len) => {
                self.rename(id, &path)?;
                path.clone()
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
        self.write_part(id, &path, range)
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
                self.load(here?, names)?;
                return Ok(id);
            }
            FileCommand::Name => {
                let path = self.path(id, names)?;
                self.rename(here?, &path)?;
                return Ok(id);
            }
            FileCommand::Close if names.is_empty() => {
                let name = String::from_utf8_lossy(self.session.editor.name(here?).unwrap_or(b""));
                let name = name.into_owned();
                self.session.editor.delete(here?).map_err(with(&name))?;
                let _ = self.session.editor.settle();
                return Ok(None);
            }
            _ => (),
        }
        let mut first = None;
        for name in names.split(u8::is_ascii_whitespace).filter(|name| !name.is_empty()) {
            let path = self.path(id, name)?;
            if command == FileCommand::Open {
                self.session.show(&path, self.files)?;
            }
            let held = self.session.holder(&path);
            match (command, held) {
                (FileCommand::Close, Some(held)) => {
                    self.session.editor.delete(held).map_err(with(&path))?;
                    let _ = self.session.editor.settle();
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
        let first = first.ok_or(with(&String::from_utf8_lossy(names))("no such window"))?;
        self.session.editor.reveal(first).map_err(with(""))?;
        Ok(Some(first))
    }
}
