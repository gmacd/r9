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
//! - **Any other text** is searched for letter for letter in the body of the window, and around
//!   the end of the text.  From a body the search starts at the end of what was clicked or
//!   swept, or at the end of the selection when that is the same text already, as after the click
//!   before.  From a tag it starts at the end of the selection in the body, and in a tag that is
//!   no window's the window is where something was selected or typed last.  When the text is not
//!   there nothing changes, and nothing is said.
//!
//! `Look` searches for the text after it, or for what button 1 pointed at when that is given as an
//! argument, or for the selection in the body, and starts at the end of that selection.
//!
//! # The mouse stays where it is
//!
//! In Plan 9 it jumps to what was found, and another click there finds the next.  No program in
//! a window can move it here, but as the search goes on from a selection that is the same text,
//! clicks at one spot go from one place to the next too.  What that costs: with one place
//! selected, a click on another of the same word goes on from the selected one, and not from
//! where the mouse is.
//!
//! When the window has to scroll, another text is under the mouse.  Then the mouse is to be moved
//! to what is selected, or the word clicked in the tag, or `Look` there with button 2, which stay
//! where they are.
//!
//! # What it costs
//!
//! A click asks for at most two files whether they are there, and that waits for their server.
//! One that is opened is asked for once more, and one that has a window not at all.  A search has
//! a limit, as [`edittext::Address`] has it, and says so when it comes to that.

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
                self.search(text, &wanted.bytes, wanted.range.end)?;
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
            self.search(text, word, wanted.range.start + word.len())?;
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
        let (first, column, last) = match target.place {
            Place::Unsaid => return Ok(true),
            Place::At(address, column) => (address, column, None),
            Place::Lines(first, last) => (first, None, Some(last)),
        };
        let mut place = 0..0;
        for (at, address) in core::iter::once(first).chain(last).enumerate() {
            let named = format!("{path}:{}", lossy(address.as_bytes()));
            let found = self.locate(id, &address, column).map_err(with(&named))?;
            place = if at == 0 { found } else { place.start..found.end };
        }
        self.editor.select(TextId::Body(id), place).map_err(with(&path))?;
        Ok(true)
    }

    /// Where an address is in the body of a window.  A character after the end of the line is
    /// its end.
    fn locate(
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

    /// Select where `wanted`, which ends at `end` in `text`, is next in the body of the window
    /// that `text` is of.
    fn search(&mut self, text: TextId, wanted: &[u8], end: usize) -> Result<(), Fault> {
        let Some(id) = self.window(text) else { return Ok(()) };
        let is_from_body = matches!(text, TextId::Body(_));
        let is_selected = self.is_selected(id, wanted).map_err(with("Look"))?;
        let from = (is_from_body && !is_selected).then_some(end);
        self.search_in(id, wanted, from).map_err(with("Look"))
    }

    /// Whether the selection in the body of a window is the text `wanted`.
    fn is_selected(&self, id: WindowId, wanted: &[u8]) -> Result<bool, Error> {
        let body = TextId::Body(id);
        let selection = self.editor.selection(body)?;
        let pieces = self.editor.text(body)?.slices(selection.clone());
        Ok(selection.len() == wanted.len() && pieces.into_iter().flatten().eq(wanted))
    }

    /// Select where `wanted` is next in the body of a window from `from` on, or else from the
    /// end of the selection.
    fn search_in(&mut self, id: WindowId, wanted: &[u8], from: Option<usize>) -> Result<(), Error> {
        let body = TextId::Body(id);
        let from = from.unwrap_or(self.editor.selection(body)?.end);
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
        self.search_in(id, wanted, None).map_err(with("Look"))
    }
}

/// A name without a place.
fn unsaid(name: &[u8]) -> Target<'_> {
    Target { name, place: Place::Unsaid }
}
