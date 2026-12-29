//! What button 3 and `Look` do: show a file or a place in one, or find a text.
//!
//! What is swept is taken as it is, and so is the selection when the click is in it.  Else
//! a click takes what [`pointed`](crate::pointed) says, or the name there, which is as for button
//! 2 but without `.` and `-` at its end unless there is such a file.
//!
//! - **A file** is one that has a window, or that is there, by its name in the directory
//!   of the text.  Its window is shown, or opened, and the place is selected there.  Dot is
//!   the selection of that window, so that the same click on `name:/re/` goes from match
//!   to match.  When there is no such place the message says why, and the file is shown.
//! - **Any other text** is searched for letter for letter in the body of the window, from the
//!   end of the selection on and around the end of the text.  That is so in a tag too, and in one
//!   that is no window's the window is where something was selected or typed last.  When it is
//!   not there nothing changes, and nothing is said.
//!
//! `Look` searches for the text after it, or for what button 1 pointed at when that is given as an
//! argument, or for the selection in the body.
//!
//! # The mouse stays where it is
//!
//! In Plan 9 it jumps to what was found, and another click there finds the next.  No program in
//! a window can move it here.  A click at the same place finds the next all the same while the
//! text under the mouse stays, which it doesn't when the window has to scroll.  Then the mouse
//! is to be moved to what is selected, or `Look` in the tag clicked with button 2, which stays
//! where it is.
//!
//! # What it costs
//!
//! A click asks for at most two files whether they are there, and that waits for their server.
//! A file that has a window is not asked for.

use alloc::format;
use alloc::string::String;
use core::ops::Range;

use edittext::{Address, AddressError};

use crate::editor::{Error, Piece, TextId, WindowId};
use crate::names;
use crate::pointed::{self, Place, REACH, Target};
use crate::session::{Fault, Files, Session, lossy, with};

impl Session {
    /// Do what button 3 asks for, which was swept over `wanted`, or clicked at `click`.
    pub(crate) fn look(&mut self, wanted: &Piece, click: Option<usize>, files: &mut impl Files) {
        let dir = self.directory(wanted.text);
        let result = self.look_in(&dir, wanted, click, files);
        self.report(&dir, result);
    }

    fn look_in(
        &mut self,
        dir: &str,
        wanted: &Piece,
        click: Option<usize>,
        files: &mut impl Files,
    ) -> Result<(), Fault> {
        let text = wanted.text;
        let whole = wanted.bytes.trim_ascii();
        let selection = self.editor.selection(text).map_err(with("Look"))?;
        let Some(at) = click.filter(|at| !selection.contains(at)) else {
            let target = pointed::swept(whole);
            let is_shown = match target {
                Some(target) => self.visit(dir, text, target, files)?,
                None => false,
            };
            if !is_shown && !self.visit(dir, text, unsaid(whole), files)? {
                self.search(text, &wanted.bytes)?;
            }
            return Ok(());
        };
        let around = at.saturating_sub(REACH)..at.saturating_add(REACH);
        let start = self.editor.text(text).map_err(with("Look"))?.floor(around.start);
        let around = self.editor.piece(text, around).map_err(with("Look"))?;
        let target = pointed::clicked(&around.bytes, at - start);
        if let Some(target) = target
            && self.visit(dir, text, target, files)?
        {
            return Ok(());
        }
        let word = pointed::trimmed(whole);
        let asked = target.map(|target| target.name);
        let is_whole = asked.is_none() && word != whole;
        if is_whole && self.visit(dir, text, unsaid(whole), files)? {
            return Ok(());
        }
        if asked == Some(word) || !self.visit(dir, text, unsaid(word), files)? {
            self.search(text, word)?;
        }
        Ok(())
    }

    /// Show the file and the place of `target`, which is in the text `from`.  Return false when
    /// there is no such file.
    fn visit(
        &mut self,
        dir: &str,
        from: TextId,
        target: Target,
        files: &mut impl Files,
    ) -> Result<bool, Fault> {
        let (id, path) = if target.name.is_empty() {
            let id = if target.place == Place::Unsaid { None } else { self.window(from) };
            (id, String::new())
        } else {
            let Ok(path) = names::resolve(dir, target.name) else { return Ok(false) };
            let id = match self.holder(&path) {
                Some(id) => {
                    self.editor.reveal(id).map_err(with(&path))?;
                    Some(id)
                }
                None if files.stat(&path).is_err() => None,
                None => {
                    self.show(&path, files)?;
                    self.holder(&path)
                }
            };
            (id, path)
        };
        let Some(id) = id else { return Ok(false) };
        let named = |place: &[u8]| format!("{path}:{}", lossy(place));
        match target.place {
            Place::Unsaid => (),
            Place::Wrong(rest) => return Err(with(&named(rest))("no address")),
            Place::At(address, column) => {
                let place = self.place(id, &address, column);
                let place = place.map_err(with(&named(address.as_bytes())))?;
                self.editor.select(TextId::Body(id), place).map_err(with(&path))?;
            }
        }
        Ok(true)
    }

    /// Where an address is in the body of a window.  A character after the end of the line is
    /// its end.
    fn place(
        &mut self,
        id: WindowId,
        address: &Address,
        column: Option<usize>,
    ) -> Result<Range<usize>, &'static str> {
        let Session { editor, patterns, .. } = self;
        let gone = |error: Error| error.text();
        let pane = editor.desk.pane_mut(TextId::Body(id)).map_err(gone)?;
        let dot = pane.selection();
        let text = pane.text_mut();
        let found = text.find_address(address, dot, None, patterns);
        let line = found.map_err(AddressError::as_str)?;
        let Some(column) = column else { return Ok(line) };
        let before = text.chars_before(line.start).saturating_add(column.saturating_sub(1));
        let is_ended = !line.is_empty() && text.char_before(line.end) == Some(('\n', 1));
        let end = line.end - usize::from(is_ended);
        let at = text.after_chars(before).map_or(end, |at| at.min(end));
        Ok(at..at)
    }

    /// The window that has the file `path`.
    fn holder(&mut self, path: &str) -> Option<WindowId> {
        self.windows().into_iter().find(|&id| self.path(id).is_ok_and(|held| held == path))
    }

    /// The window that a text is of, or else the one that was used last.
    fn window(&self, text: TextId) -> Option<WindowId> {
        text.window().or(self.editor.last().and_then(TextId::window))
    }

    /// Select where `wanted` is next in the body of the window that `text` is of.
    fn search(&mut self, text: TextId, wanted: &[u8]) -> Result<(), Fault> {
        let Some(id) = self.window(text) else { return Ok(()) };
        self.search_in(id, wanted).map_err(with("Look"))
    }

    fn search_in(&mut self, id: WindowId, wanted: &[u8]) -> Result<(), Error> {
        let body = TextId::Body(id);
        let from = self.editor.selection(body)?.end;
        match self.editor.find(body, wanted, from)? {
            Some(found) => self.editor.select(body, found),
            None => Ok(()),
        }
    }

    /// Do the command `Look` in a window.
    pub(crate) fn look_for(
        &mut self,
        id: WindowId,
        command: &Piece,
        argument: Option<&Piece>,
    ) -> Result<(), Fault> {
        let command = command.bytes.trim_ascii();
        let name = command.iter().position(u8::is_ascii_whitespace).unwrap_or(command.len());
        let selected;
        let wanted = match (command[name..].trim_ascii(), argument) {
            (b"", Some(argument)) => &argument.bytes,
            (b"", None) => {
                selected = self.editor.selected(TextId::Body(id)).map_err(with("Look"))?;
                selected.as_deref().unwrap_or_default()
            }
            (written, _) => written,
        };
        self.search_in(id, wanted).map_err(with("Look"))
    }
}

/// A name without a place.
fn unsaid(name: &[u8]) -> Target<'_> {
    Target { name, place: Place::Unsaid }
}
