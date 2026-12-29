//! The whole editor, and what the program does with it.
//!
//! The program gives it what happens: [`Editor::mouse`], [`Editor::key`], [`Editor::tick`] and
//! [`Editor::resize`].  After any number of them it draws once, with [`Editor::draw`].  What
//! only touches texts and windows is done here, and what needs a file or a program comes out
//! as a [`Task`].
//!
//! The program has all other functions to do its tasks with.  A change that it makes keeps the
//! user's selections at the text they are at, and also what is being swept.
//!
//! # Memory
//!
//! What has no memory is not done, and [`Error::NoMemory`] says so.  When there is none
//! to show a text in its new place, or to write the commands in a tag, the text is blank or the
//! commands are old, and each event tries again and says it when that fails.

use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

use edittext::{Mark, NoMemory, Text};
use input::Pointer;

use crate::area::{Damage, Rect};
use crate::desk::{Column, Desk, Window};
use crate::keys::Keys;
use crate::mouse::{Click, Hold};
use crate::pane::Run;
use crate::tag;
use crate::view::Surface;

/// What the tag at the top and that of a column have at first.
const SCREEN_TAG: &[u8] = b"Newcol Exit ";
const COLUMN_TAG: &[u8] = b"New Cut Paste Snarf Delcol ";

/// A window.  No other ever has the same number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct WindowId(pub u64);

/// A column.  No other, and no window, ever has the same number.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct ColumnId(pub u64);

/// One of the texts.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum TextId {
    /// The tag at the top.
    Screen,
    /// The tag of a column.
    Column(ColumnId),
    /// The tag of a window.
    Tag(WindowId),
    Body(WindowId),
}

impl TextId {
    /// The window that the text is of.
    pub fn window(self) -> Option<WindowId> {
        match self {
            TextId::Tag(id) | TextId::Body(id) => Some(id),
            TextId::Screen | TextId::Column(_) => None,
        }
    }
}

/// Some text that was pointed at.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Piece {
    pub bytes: Vec<u8>,
    /// Where it was then.
    pub text: TextId,
    pub range: Range<usize>,
}

/// What the program is to do.
#[derive(Clone, PartialEq, Eq, Debug)]
pub enum Task {
    /// Run `command`, which button 2 was swept over, with what button 1 pointed at last as one
    /// more argument if that was asked for.
    Run { command: Piece, argument: Option<Piece> },
    /// Look for `wanted`, which button 3 was swept over.  If it was only clicked, `click` is
    /// where, and `wanted` what a click of button 2 would run, which may be nothing: the
    /// text there may say more.
    Look { wanted: Piece, click: Option<usize> },
}

/// Why something was not done.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    NoMemory,
    /// There is no such window or column any more.
    Gone,
    /// This window has changes that aren't saved.  Asked once more, it is done.
    Unsaved(WindowId),
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad(match self {
            Error::NoMemory => "out of memory",
            Error::Gone => "window is gone",
            Error::Unsaved(_) => "changes are not saved",
        })
    }
}

impl From<NoMemory> for Error {
    fn from(_: NoMemory) -> Error {
        Error::NoMemory
    }
}

/// Where a new window goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    /// In the column where the user last typed or selected.
    Active,
    /// In the column at the right, as what programs print.
    Right,
}

pub struct Editor {
    pub(crate) desk: Desk,
    last_id: u64,
    /// What was cut or copied last.
    snarf: Vec<u8>,
    /// The text in which something was selected or typed last, which is one there is.
    pub(crate) last: TextId,
    /// The column where the user did that last, which may be gone.
    active: Option<ColumnId>,
    /// How many times the user did something else than typing.
    pub(crate) era: u64,
    /// The last message of the mouse, and the buttons that it means.
    pub(crate) pointer: Pointer,
    pub(crate) buttons: u32,
    /// What button 1 stands for while it is down.
    pub(crate) left_is: u32,
    pub(crate) hold: Hold,
    pub(crate) click: Option<Click>,
    pub(crate) keys: Keys,
    /// The ticks since what repeats began.
    pub(crate) ticks: u32,
}

impl Editor {
    /// An editor with `columns` empty columns, which has no size yet.
    pub fn new(columns: usize) -> Result<Editor, Error> {
        let mut editor = Editor {
            desk: Desk::new(SCREEN_TAG)?,
            last_id: 0,
            snarf: Vec::new(),
            last: TextId::Screen,
            active: None,
            era: 0,
            pointer: Pointer::default(),
            buttons: 0,
            left_is: 1,
            hold: Hold::Free,
            click: None,
            keys: Keys::default(),
            ticks: 0,
        };
        for _ in 0..columns {
            editor.add_column()?;
        }
        Ok(editor)
    }

    /// Have the screen be so large.  All is drawn again, in the next two pictures.
    pub fn resize(&mut self, width: usize, height: usize) -> Result<(), Error> {
        self.desk.resize(width, height);
        self.settle()
    }

    /// Draw in the picture that is to be shown next, which has all but what changed in the last
    /// two.  Return what is different in the picture that is shown now.  When nothing is,
    /// nothing was drawn, and there is nothing to show.
    pub fn draw(&mut self, surface: &mut impl Surface) -> Damage {
        self.desk.draw(surface)
    }

    /// Draw what is in `part` as it is, whatever has changed.
    pub fn draw_part(&self, part: Rect, surface: &mut impl Surface) {
        self.desk.draw_part(part, surface);
    }

    /// Open a window with the name `name`, which should have no blanks, and the text `bytes`,
    /// which counts as saved.
    pub fn open(&mut self, name: &[u8], bytes: Vec<u8>, side: Side) -> Result<WindowId, Error> {
        if self.desk.columns.is_empty() {
            self.add_column()?;
            self.arrange();
        }
        let right = self.desk.columns.len() - 1;
        let active = self.active.and_then(|id| self.desk.find_column(id).ok());
        let column = match side {
            Side::Right => right,
            Side::Active => active.unwrap_or(0),
        };
        let id = WindowId(self.last_id + 1);
        self.desk.add_window(column, Window::new(id, name, bytes)?)?;
        self.last_id += 1;
        self.arrange();
        Ok(id)
    }

    /// Close a window, whatever is in it.
    pub fn close(&mut self, id: WindowId) -> Result<(), Error> {
        let column = self.desk.column_of(TextId::Body(id));
        self.desk.remove_window(id)?;
        self.leave(column);
        self.arrange();
        Ok(())
    }

    /// Find out whether the editor can end.  It is an error when there are changes that aren't
    /// saved, but only once for each.
    pub fn exit(&mut self) -> Result<(), Error> {
        warn(self.desk.windows_mut())
    }

    /// Close a window, but the first time only if its text is saved.
    pub(crate) fn delete(&mut self, id: WindowId) -> Result<(), Error> {
        warn(core::iter::once(self.desk.window_mut(id)?))?;
        self.close(id)
    }

    pub(crate) fn delete_column(&mut self, id: ColumnId) -> Result<(), Error> {
        let at = self.desk.find_column(id)?;
        warn(self.desk.columns.get_mut(at).windows.iter_mut())?;
        self.desk.remove_column(id)?;
        self.leave(None);
        Ok(())
    }

    pub(crate) fn add_column(&mut self) -> Result<(), Error> {
        let id = ColumnId(self.last_id + 1);
        self.desk.add_column(Column::new(id, COLUMN_TAG)?)?;
        self.last_id += 1;
        Ok(())
    }

    /// Have `last` be a text that there is, in `column` if it was one that is gone, and leave
    /// what is gone alone with the mouse.
    fn leave(&mut self, column: Option<ColumnId>) {
        if self.desk.pane(self.last).is_err() {
            self.last = column.map_or(TextId::Screen, TextId::Column);
        }
        if self.hold.text().is_some_and(|text| self.desk.pane(text).is_err()) {
            self.hold = Hold::Spent;
        }
    }

    /// Have `id` be the text that the user selects or types in.
    pub(crate) fn enter(&mut self, id: TextId) {
        self.last = id;
        self.active = self.desk.column_of(id).or(self.active);
    }

    /// Have new windows go to a column.
    pub(crate) fn activate(&mut self, id: ColumnId) {
        self.active = Some(id);
    }

    /// Put `new` in place of the text in `range`.  What the program changes one after another in
    /// a text is undone together, until [`end_group`](Editor::end_group) or the user does
    /// something there.  When the end of a text was in sight and more is put in there, the
    /// new end is, unless the text was empty.
    pub fn change(&mut self, id: TextId, range: Range<usize>, new: &[u8]) -> Result<(), Error> {
        let pane = self.desk.pane_mut(id)?;
        let len = pane.text().len();
        let is_followed = len > 0 && range.start >= len && pane.is_end_seen();
        pane.begin(Run::Program);
        pane.change(range, new)?;
        if is_followed {
            pane.seek(pane.text().len());
        }
        self.arrange();
        Ok(())
    }

    /// Have the next change start a new group for undo.
    pub fn end_group(&mut self, id: TextId) -> Result<(), Error> {
        self.desk.pane_mut(id)?.begin(Run::Single);
        Ok(())
    }

    /// Mark the body of a window as it is, when its bytes are taken to be saved.
    pub fn mark(&mut self, id: WindowId) -> Result<Mark, Error> {
        let body = &mut self.desk.window_mut(id)?.body;
        body.begin(Run::Single);
        Ok(body.text_mut().mark())
    }

    /// Take the body as it was at `mark` for what is saved, or with `None` nothing, as when
    /// saving broke off halfway.
    pub fn mark_saved(&mut self, id: WindowId, mark: Option<Mark>) -> Result<(), Error> {
        self.desk.window_mut(id)?.body.text_mut().mark_saved(mark);
        self.arrange();
        Ok(())
    }

    pub fn text(&self, id: TextId) -> Result<&Text, Error> {
        Ok(self.desk.pane(id)?.text())
    }

    /// The text in `range` in one piece.
    pub fn bytes(&mut self, id: TextId, range: Range<usize>) -> Result<&[u8], Error> {
        Ok(self.desk.pane_mut(id)?.text_mut().bytes(range))
    }

    /// Where `wanted` is, letter for letter: first at `from` or after it, or else before.
    pub fn find(
        &mut self,
        id: TextId,
        wanted: &[u8],
        from: usize,
    ) -> Result<Option<Range<usize>>, Error> {
        Ok(self.desk.pane_mut(id)?.text_mut().find_literal(wanted, from))
    }

    pub fn selection(&self, id: TextId) -> Result<Range<usize>, Error> {
        Ok(self.desk.pane(id)?.selection())
    }

    /// Select `range` and have its start in sight, and the window too.
    pub fn select(&mut self, id: TextId, range: Range<usize>) -> Result<(), Error> {
        let pane = self.desk.pane_mut(id)?;
        pane.seek(range.start);
        pane.select(range);
        self.last = id;
        self.desk.reveal(id);
        self.arrange();
        Ok(())
    }

    /// The text in which something was selected or typed last.
    pub fn last(&self) -> TextId {
        self.last
    }

    /// All windows, column by column and each from the top.
    pub fn windows(&self) -> impl Iterator<Item = WindowId> {
        self.desk.windows().map(|window| window.id)
    }

    /// The name of a window: the first word of its tag.
    pub fn name(&mut self, id: WindowId) -> Result<&[u8], Error> {
        let tag = &mut self.desk.window_mut(id)?.tag;
        let end = tag::name_end(tag);
        Ok(tag.text_mut().bytes(0..end))
    }

    /// Give a window the name `name`, which should have no blanks.
    pub fn set_name(&mut self, id: WindowId, name: &[u8]) -> Result<(), Error> {
        let end = tag::name_end(&self.desk.window(id)?.tag);
        self.change(TextId::Tag(id), 0..end, name)
    }

    /// Whether a window has changes that aren't saved.  A directory and a window like `+Errors`
    /// never have.
    pub fn is_unsaved(&self, id: WindowId) -> Result<bool, Error> {
        Ok(self.desk.window(id)?.is_unsaved())
    }

    /// What was cut or copied last.
    pub fn snarf(&self) -> &[u8] {
        &self.snarf
    }

    pub fn set_snarf(&mut self, bytes: Vec<u8>) {
        self.snarf = bytes;
    }

    /// Copy what is selected in `id`, if anything is.
    pub(crate) fn copy(&mut self, id: TextId) -> Result<(), Error> {
        let pane = self.desk.pane(id)?;
        let range = pane.selection();
        if !range.is_empty() {
            self.snarf = copied(pane.text().slices(range))?;
        }
        Ok(())
    }

    /// Cut what is selected in `id`, and return whether anything was.
    pub(crate) fn cut(&mut self, id: TextId, run: Run) -> Result<bool, Error> {
        let pane = self.desk.pane_mut(id)?;
        let range = pane.selection();
        if range.is_empty() {
            return Ok(false);
        }
        let bytes = copied(pane.text().slices(range.clone()))?;
        pane.begin(run);
        pane.change(range.clone(), b"")?;
        pane.move_to(range.start);
        self.snarf = bytes;
        Ok(true)
    }

    /// Put what was cut or copied last in place of the selection, and select it.  Return
    /// false when there is nothing.
    pub(crate) fn paste(&mut self, id: TextId, run: Run) -> Result<bool, Error> {
        let pane = self.desk.pane_mut(id)?;
        if self.snarf.is_empty() {
            return Ok(false);
        }
        pane.begin(run);
        let change = pane.change(pane.selection(), &self.snarf)?;
        pane.select(change.range());
        pane.seek(change.at);
        Ok(true)
    }

    /// A copy of some text.
    pub(crate) fn piece(&self, text: TextId, range: Range<usize>) -> Result<Piece, Error> {
        let bytes = copied(self.desk.pane(text)?.text().slices(range.clone()))?;
        Ok(Piece { bytes, text, range })
    }

    /// Have all be in order after a call that did what it was to do.  When there is no memory
    /// to show it, the next event says so.
    fn arrange(&mut self) {
        let _ = self.settle();
    }

    /// Have all be in order after an event.  The tags of windows stay as they are while a button
    /// is held.
    pub(crate) fn settle(&mut self) -> Result<(), Error> {
        let is_free = matches!(self.hold, Hold::Free);
        let repaired = if is_free { self.desk.repair_tags() } else { Ok(()) };
        Ok(repaired.and(self.desk.settle(self.last))?)
    }
}

/// Fail with the first of `windows` that has changes which the user wasn't told of, and
/// take it that they are told of all.
fn warn<'a>(windows: impl Iterator<Item = &'a mut Window>) -> Result<(), Error> {
    let mut result = Ok(());
    for window in windows.filter(|window| window.is_unsaved()) {
        if !core::mem::replace(&mut window.body.is_warned, true) {
            result = result.and(Err(Error::Unsaved(window.id)));
        }
    }
    result
}

/// The two pieces in one.
pub(crate) fn copied(pieces: [&[u8]; 2]) -> Result<Vec<u8>, NoMemory> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(pieces[0].len() + pieces[1].len())?;
    pieces.iter().for_each(|piece| bytes.extend_from_slice(piece));
    Ok(bytes)
}
