//! The whole editor, and what the program does with it.
//!
//! The program gives it what happens: [`Editor::mouse`], [`Editor::key`], [`Editor::tick`] and
//! [`Editor::resize`].  After any number of them it draws once, with [`Editor::draw`].  What
//! only touches texts and windows is done here, and what needs a file or a program comes out
//! as a [`Task`].
//!
//! No text of a [`Task`] is lost when the user goes on, but what it says of places is of then:
//! a program that is to change a text later has the place kept with [`Editor::track`].
//!
//! Nothing tells that the user closed a window.  It isn't one of [`Editor::windows`] any more, and
//! what is asked of it fails with [`Error::Gone`].
//!
//! # Changes that can't be undone
//!
//! The history of a text has a limit.  What would take text away or put some in, and is too
//! large to be undone, is refused with [`Error::TooLarge`] before anything is changed, and
//! done when it is asked for again before that text changes.  That is so for what the user does
//! and for [`Editor::change`], but there only when it takes text away.  A key is always
//! refused, with [`Error::CutFirst`], since another may follow before anybody reads that.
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
use crate::body::{Body, BodyId};
use crate::desk::{Column, Desk, Window};
use crate::events::Watch;
use crate::keys::Keys;
use crate::mouse::{Click, Hold};
use crate::pane::Run;
use crate::tag;
use crate::view::Surface;

/// What the tag at the top and that of a column have at first.
const SCREEN_TAG: &[u8] = b"Newcol Kill Exit ";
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
    /// Tell the program that reads the events of the window what button 2 pointed at, if it
    /// `is_run`, or button 3.  All else is as for these.
    Tell { is_run: bool, wanted: Piece, click: Option<usize>, argument: Option<Piece> },
}

/// Why something was not done.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Error {
    NoMemory,
    /// There is no such window or column any more.
    Gone,
    /// This window has changes that aren't saved.  Asked once more, it is done.
    Unsaved(WindowId),
    /// So have those of this column that [`Editor::unsaved_in`] names, all of which the user is to
    /// be told of.  Asked once more, it is done.
    UnsavedIn(ColumnId),
    /// The change could not be undone.  Asked once more, it is done.
    TooLarge,
    /// What was typed would take away more than could be undone.
    CutFirst,
}

impl Error {
    pub(crate) fn text(self) -> &'static str {
        match self {
            Error::NoMemory => command::ERR_NOMEM,
            Error::Gone => "window is gone",
            Error::Unsaved(_) | Error::UnsavedIn(_) => "changes are not saved",
            Error::TooLarge => "too large to undo, do it again to have it done",
            Error::CutFirst => "too large to undo, cut it first",
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad(self.text())
    }
}

impl From<Error> for command::Error {
    fn from(error: Error) -> command::Error {
        error.text().into()
    }
}

impl From<NoMemory> for Error {
    fn from(_: NoMemory) -> Error {
        Error::NoMemory
    }
}

/// A range of a text that is kept, for [`Editor::tracked`].
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Track {
    pub text: TextId,
    id: u64,
}

/// Where a new window goes.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Side {
    /// In the column where the user last typed or selected.
    Active,
    /// In the column at the right, as what programs print.
    Right,
}

/// Who has what was cut or copied last in an editor.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Held {
    /// Other programs don't have it yet, and if `is_told` the user knows.
    New { is_told: bool },
    /// They have it, or had it until something else was cut.
    Shared,
    /// It is too large for them, and they have nothing until something else is cut.
    Alone,
}

/// Gives what was cut or copied last in any program, or `None` when that is not known.
pub type Shared<'a> = &'a mut dyn FnMut() -> Option<Vec<u8>>;

pub struct Editor {
    pub(crate) desk: Desk,
    last_id: u64,
    /// The number of the last tracked range.
    last_track: u64,
    /// How many times a window was used.
    uses: u64,
    /// The windows whose events programs read.
    pub(crate) watches: Vec<Watch>,
    /// What was cut or copied last.
    snarf: Vec<u8>,
    held: Held,
    /// The text in which something was selected or typed last, if it is still there.
    pub(crate) last: Option<TextId>,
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
            last_track: 0,
            uses: 0,
            watches: Vec::new(),
            snarf: Vec::new(),
            held: Held::Shared,
            last: None,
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
    /// which counts as saved.  Whether it is a text to be saved at all is as the name says, until
    /// [`set_kept`](Editor::set_kept): a directory's, which ends in `/`, isn't, nor is `+Errors`.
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
        let window = Window::new(id, tag::new(name)?, name.len())?;
        self.desk.add_window(column, window, Body::new(id, name, bytes)?)?;
        self.last_id += 1;
        self.arrange();
        Ok(id)
    }

    /// Open a second window for the text of the window `id`, in the same column.  It has the same
    /// name, selection and place, and what is changed in one is changed in the other.
    pub fn open_twin(&mut self, id: WindowId) -> Result<WindowId, Error> {
        let new = WindowId(self.last_id + 1);
        self.desk.add_twin(new, id)?;
        self.last_id += 1;
        self.arrange();
        Ok(new)
    }

    /// The windows that show the text of the window `id`, with that itself, the oldest first.
    pub fn twins(&self, id: WindowId) -> Result<impl Iterator<Item = WindowId>, Error> {
        Ok(self.desk.bodies.of(id)?.windows())
    }

    /// One window for each text, in the order of [`windows`](Editor::windows).
    pub fn texts(&self) -> impl Iterator<Item = WindowId> {
        self.windows().filter(|&id| self.twins(id).is_ok_and(|mut twins| twins.next() == Some(id)))
    }

    /// The text that is the body of a window.
    pub(crate) fn body_id(&self, id: WindowId) -> Result<BodyId, Error> {
        Ok(self.desk.bodies.of(id)?.id)
    }

    /// Put the windows of a column in the order of their names.
    pub(crate) fn sort_windows(&mut self, id: ColumnId) -> Result<(), Error> {
        self.desk.sort_windows(id)?;
        let at = self.desk.find_column(id)?;
        let last = self.last.filter(|&last| self.desk.column_of(last) == Some(id));
        if let Some(last) = last.filter(|_| !self.desk.columns.get(at).windows.is_alone()) {
            self.desk.reveal(last);
        }
        Ok(())
    }

    /// Close a window, whatever is in it.
    pub fn close(&mut self, id: WindowId) -> Result<(), Error> {
        self.desk.remove_window(id)?;
        self.leave();
        self.arrange();
        Ok(())
    }

    /// Find out whether the text of a window may be lost.  It is an error when it has changes
    /// that aren't saved, but only once until it changes again or a save of it ends.
    pub fn check_saved(&mut self, id: WindowId) -> Result<(), Error> {
        if warn(self.desk.bodies.of_mut(id)?) { Err(Error::Unsaved(id)) } else { Ok(()) }
    }

    /// Say whether the user was told that the text of a window isn't saved, and return whether that
    /// was so before.
    pub(crate) fn set_warned(&mut self, id: WindowId, is_warned: bool) -> Result<bool, Error> {
        let sheet = &mut self.desk.bodies.of_mut(id)?.sheet;
        Ok(core::mem::replace(&mut sheet.is_warned, is_warned))
    }

    /// The windows of a column that have changes which would be lost with it, from the top, one for
    /// each text.
    pub fn unsaved_in(&self, id: ColumnId) -> Result<impl Iterator<Item = WindowId>, Error> {
        let windows = &self.desk.columns.get(self.desk.find_column(id)?).windows;
        let is_named = move |id: &WindowId| {
            let Ok(body) = self.desk.bodies.of(*id) else { return false };
            let mut shown =
                windows.iter().filter(|window| body.windows().any(|id| id == window.id));
            let is_first = shown.next().is_some_and(|window| window.id == *id);
            is_first && body.is_unsaved() && shown.count() + 1 == body.windows().count()
        };
        Ok(windows.iter().map(|window| window.id).filter(is_named))
    }

    /// Have all changes that aren't saved be told of again.
    pub(crate) fn forget_warnings(&mut self) {
        self.desk.bodies.iter_mut().for_each(|body| body.sheet.is_warned = false);
    }

    /// Close a window, but if no other shows its text, the first time only if that is saved.
    pub(crate) fn delete(&mut self, id: WindowId) -> Result<(), Error> {
        if self.twins(id)?.nth(1).is_none() {
            self.check_saved(id)?;
        }
        self.close(id)
    }

    pub(crate) fn delete_column(&mut self, id: ColumnId) -> Result<(), Error> {
        let mut is_new = false;
        let column = self.desk.columns.get(self.desk.find_column(id)?);
        for body in self.desk.bodies.iter_mut() {
            let is_in = |id| column.windows.iter().any(|window| window.id == id);
            is_new |= body.windows().all(is_in) && warn(body);
        }
        if is_new {
            return Err(Error::UnsavedIn(id));
        }
        self.desk.remove_column(id)?;
        self.leave();
        Ok(())
    }

    pub(crate) fn add_column(&mut self) -> Result<(), Error> {
        let id = ColumnId(self.last_id + 1);
        self.desk.add_column(Column::new(id, COLUMN_TAG)?)?;
        self.last_id += 1;
        Ok(())
    }

    /// Forget a text that is gone, also in what the mouse is doing.
    fn leave(&mut self) {
        self.last = self.last.filter(|&last| self.desk.pane(last).is_ok());
        if self.hold.text().is_some_and(|text| self.desk.pane(text).is_err()) {
            self.hold = Hold::Spent;
        }
    }

    /// Have `id` be the text that the user selects or types in.
    pub(crate) fn enter(&mut self, id: TextId) {
        self.set_last(id);
        self.active = self.desk.column_of(id).or(self.active);
    }

    /// Have `id` be the text where something was selected last.
    fn set_last(&mut self, id: TextId) {
        self.last = Some(id);
        if let Some(window) = id.window().and_then(|id| self.desk.window_mut(id).ok()) {
            self.uses += 1;
            window.used = self.uses;
        }
    }

    /// Of the windows that show the text of the window `id` the one that was used last, or the
    /// first.
    pub(crate) fn used_last(&self, id: WindowId) -> Result<WindowId, Error> {
        let used = |id: &WindowId| self.desk.window(*id).map_or(0, |window| window.used);
        let first =
            self.twins(id)?.reduce(|last, id| if used(&id) > used(&last) { id } else { last });
        first.ok_or(Error::Gone)
    }

    /// Have new windows go to a column.
    pub(crate) fn activate(&mut self, id: ColumnId) {
        self.active = Some(id);
    }

    /// Put `new` in place of the text in `range`.  What the program changes one after another in
    /// a text is undone together, until [`end_group`](Editor::end_group) or the user does
    /// something there, or until it is too large.  When the end of a text was in sight in a window
    /// and more is put in there, the new end is, unless the text was empty: [`show`](Editor::show)
    /// does that then.
    pub fn change(&mut self, id: TextId, range: Range<usize>, new: &[u8]) -> Result<(), Error> {
        self.replace(id, range, new, true)
    }

    /// Do as [`change`](Editor::change), but have a new end be in sight only if this `may_follow`.
    pub(crate) fn replace(
        &mut self,
        id: TextId,
        range: Range<usize>,
        new: &[u8],
        may_follow: bool,
    ) -> Result<(), Error> {
        let sheet = self.desk.sheet_mut(id)?;
        let len = sheet.text().len();
        let range = range.start.min(len)..range.end.min(len);
        let is_followed = may_follow && len > 0 && range.start == len;
        if is_followed {
            sheet.note_end();
        }
        let mut pane = sheet.pane_mut();
        pane.begin(Run::Program);
        if range.is_empty() {
            pane.change(range, new)?
        } else {
            pane.edit(range, new)?
        };
        if is_followed {
            sheet.follow_end();
        }
        self.arrange();
        Ok(())
    }

    /// Keep `range` at its text, for a change that comes later, until
    /// [`untrack`](Editor::untrack) or until the window is closed.
    pub fn track(&mut self, id: TextId, range: Range<usize>) -> Result<Track, Error> {
        let track = Track { text: id, id: self.last_track + 1 };
        self.desk.pane_mut(id)?.track(track.id, range)?;
        self.last_track += 1;
        Ok(track)
    }

    /// Where the text is now that was in a range when it was tracked.  What was put in at its
    /// ends, or in place of the first or the last of it, is not part of it, and what was put in
    /// between is.  What was deleted from it is not,
    /// even when that is undone, unless a chord took it back; when all was, the range is empty
    /// and where the text had been.  After [`change`](Editor::change) has put a new text in place
    /// of all of it and no more, it is empty and after that.
    pub fn tracked(&self, track: Track) -> Result<Range<usize>, Error> {
        self.desk.pane(self.home(track)?)?.tracked(track.id).ok_or(Error::Gone)
    }

    /// The text that a tracked range is in: the one that it was tracked in, or if that window is
    /// closed, the body of another that shows the same.
    pub fn home(&self, track: Track) -> Result<TextId, Error> {
        let TextId::Body(id) = track.text else { return Ok(track.text) };
        let mut bodies = self.desk.bodies.iter();
        let body = bodies.find(|body| body.sheet.is_tracking(track.id)).ok_or(Error::Gone)?;
        let id = body.windows().find(|&held| held == id).or(body.windows().next());
        id.map(TextId::Body).ok_or(Error::Gone)
    }

    /// Whether a tracked range is in the body of the window `id`.
    pub(crate) fn is_in(&self, track: Track, id: WindowId) -> bool {
        self.desk.bodies.of(id).is_ok_and(|body| body.sheet.is_tracking(track.id))
    }

    /// Track a range no longer.
    pub fn untrack(&mut self, track: Track) {
        if let Ok(text) = self.home(track)
            && let Ok(sheet) = self.desk.sheet_mut(text)
        {
            sheet.untrack(track.id);
        }
    }

    /// Have the next change start a new group for undo.
    pub fn end_group(&mut self, id: TextId) -> Result<(), Error> {
        self.desk.pane_mut(id)?.begin(Run::Single);
        Ok(())
    }

    /// Mark the body of a window as it is, when its bytes are taken to be saved.
    pub fn mark(&mut self, id: WindowId) -> Result<Mark, Error> {
        Ok(self.desk.bodies.of_mut(id)?.sheet.text_mut().mark())
    }

    /// Take the body as it was at `mark` for what is saved, or with `None` nothing, as when
    /// saving broke off halfway.  The name that the window has is then the one it is saved under.
    pub fn mark_saved(&mut self, id: WindowId, mark: Option<Mark>) -> Result<(), Error> {
        if mark.is_some() {
            self.desk.keep_name(id)?;
            self.set_from_file(id)?;
        }
        let sheet = &mut self.desk.bodies.of_mut(id)?.sheet;
        sheet.is_warned = false;
        sheet.text_mut().mark_saved(mark);
        self.arrange();
        Ok(())
    }

    /// Take the body of a window as it is for saved, or with `false` for changed, whatever is in
    /// its file.
    pub(crate) fn set_clean(&mut self, id: WindowId, is_clean: bool) -> Result<(), Error> {
        if is_clean {
            self.desk.keep_name(id)?;
        }
        let body = self.desk.bodies.of_mut(id)?;
        body.is_from_file = false;
        body.sheet.is_warned = false;
        let text = body.sheet.text_mut();
        let mark = text.mark();
        text.mark_saved(is_clean.then_some(mark));
        self.arrange();
        Ok(())
    }

    /// Select `range` in a body, as the program does it, and leave all else that the user did.
    pub(crate) fn set_dot(&mut self, id: WindowId, range: Range<usize>) -> Result<(), Error> {
        let body = TextId::Body(id);
        let is_held = self.end_sweep(body);
        let mut pane = self.desk.pane_mut(body)?;
        pane.end_typing();
        pane.select(if is_held { range.end..range.end } else { range });
        self.arrange();
        Ok(())
    }

    /// Have some of the selection in a body be in sight, and the window too.
    pub(crate) fn show_dot(&mut self, id: WindowId) -> Result<(), Error> {
        self.reveal(id)?;
        let start = self.selection(TextId::Body(id))?.start;
        if self.spot(TextId::Body(id), start)?.is_none() {
            self.show(TextId::Body(id), start)?;
        }
        Ok(())
    }

    /// Take away all that is after the bar in the tag of a window.
    pub(crate) fn clear_tag(&mut self, id: WindowId) -> Result<(), Error> {
        let tag = self.desk.pane(TextId::Tag(id))?;
        let range = tag.fixed()..tag.text().len();
        self.change(TextId::Tag(id), range, b"")
    }

    /// Say whether the editor has `Undo`, `Redo` and `Put` in the tag of a window.
    pub(crate) fn set_menu(&mut self, id: WindowId, has_menu: bool) -> Result<(), Error> {
        self.desk.window_mut(id)?.has_menu = Some(has_menu);
        self.arrange();
        Ok(())
    }

    /// Take it that the text of a window is what is in its file.
    pub(crate) fn set_from_file(&mut self, id: WindowId) -> Result<(), Error> {
        self.desk.bodies.of_mut(id)?.is_from_file = true;
        Ok(())
    }

    pub fn text(&self, id: TextId) -> Result<&Text, Error> {
        Ok(self.desk.pane(id)?.into_text())
    }

    /// The text in `range` in one piece.
    pub fn bytes(&mut self, id: TextId, range: Range<usize>) -> Result<&[u8], Error> {
        Ok(self.desk.sheet_mut(id)?.text_mut().bytes(range))
    }

    /// Where `wanted` is, letter for letter: first at `from` or after it, or else before.
    pub fn find(
        &mut self,
        id: TextId,
        wanted: &[u8],
        from: usize,
    ) -> Result<Option<Range<usize>>, Error> {
        Ok(self.desk.sheet_mut(id)?.text_mut().find_literal(wanted, from))
    }

    pub fn selection(&self, id: TextId) -> Result<Range<usize>, Error> {
        Ok(self.desk.pane(id)?.selection())
    }

    /// Select `range` and have its start in sight, and the window too.
    pub fn select(&mut self, id: TextId, range: Range<usize>) -> Result<(), Error> {
        let mut pane = self.desk.pane_mut(id)?;
        pane.end_typing();
        pane.seek(range.start);
        pane.select(range);
        self.set_last(id);
        self.desk.reveal(id);
        self.arrange();
        Ok(())
    }

    /// Have the place `at` be in sight in its window, and leave the selection.  A window that is
    /// out of sight stays so.
    pub fn show(&mut self, id: TextId, at: usize) -> Result<(), Error> {
        self.desk.pane_mut(id)?.seek(at);
        self.arrange();
        Ok(())
    }

    /// Bring a window in sight, and leave all else that the user did.
    pub fn reveal(&mut self, id: WindowId) -> Result<(), Error> {
        self.desk.window(id)?;
        self.desk.reveal(TextId::Body(id));
        self.arrange();
        Ok(())
    }

    /// The upper left corner of the character at `at` on the screen, if it is in sight.
    pub fn spot(&self, id: TextId, at: usize) -> Result<Option<(i32, i32)>, Error> {
        Ok(self.desk.pane(id)?.spot(at))
    }

    /// The text in which something was selected or typed last, if it is still there.
    pub fn last(&self) -> Option<TextId> {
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

    /// Have the columns and windows of `desk` in place of all that there are, with numbers up to
    /// `last_id`.
    pub(crate) fn install(&mut self, desk: Desk, last_id: u64) {
        let screen = self.desk.screen();
        self.desk = desk;
        self.desk.resize(screen.width(), screen.height());
        self.last_id = last_id;
        (self.last, self.active, self.click) = (None, None, None);
        self.hold = if self.buttons == 0 { Hold::Free } else { Hold::Spent };
        self.arrange();
    }

    /// The number that was given last.
    pub(crate) fn last_id(&self) -> u64 {
        self.last_id
    }

    /// Give a window the name `name`, which should have no blanks, and so all others of its text.
    /// An error changes none.
    pub fn set_name(&mut self, id: WindowId, name: &[u8]) -> Result<(), Error> {
        let before = self.tags(id)?;
        let end = tag::name_end(&self.desk.window(id)?.tag);
        self.change(TextId::Tag(id), 0..end, name)?;
        let shared = self.desk.share_names(Some(id));
        if shared.is_err() {
            self.restore_tags(before);
        }
        Ok(shared?)
    }

    /// The tags of all windows that show the text of the window `id`, as they are.
    pub(crate) fn tags(&mut self, id: WindowId) -> Result<Vec<TagBefore>, Error> {
        let mut tags = Vec::new();
        tags.try_reserve_exact(self.twins(id)?.count()).map_err(NoMemory::from)?;
        tags.extend(self.twins(id)?.map(|id| TagBefore { id, mark: None, selection: 0..0 }));
        for before in &mut tags {
            let mut pane = self.desk.pane_mut(TextId::Tag(before.id))?;
            (before.mark, before.selection) = (Some(pane.text_mut().mark()), pane.selection());
        }
        Ok(tags)
    }

    /// Have tags be as they were, for which no memory is needed.
    pub(crate) fn restore_tags(&mut self, tags: Vec<TagBefore>) {
        for TagBefore { id, mark, selection } in tags {
            if let Ok(mut pane) = self.desk.pane_mut(TextId::Tag(id)) {
                while Some(pane.text_mut().mark()) != mark && pane.undo(false) {}
                pane.select(selection);
            }
        }
    }

    /// Whether a window has a text that is to be saved, which it goes on having whatever its name
    /// becomes.
    pub fn is_kept(&self, id: WindowId) -> Result<bool, Error> {
        Ok(self.desk.bodies.of(id)?.is_kept)
    }

    /// Say whether a window has a text that is to be saved.  One that has not has again when its
    /// name is not that of a directory or `+Errors`.
    pub fn set_kept(&mut self, id: WindowId, is_kept: bool) -> Result<(), Error> {
        self.desk.bodies.of_mut(id)?.is_kept = is_kept;
        self.arrange();
        Ok(())
    }

    /// Say `text` at the end of the first row, over what is there, or nothing more when it is
    /// empty: what the program is busy with, while it takes no events.
    pub fn set_notice(&mut self, text: &str) -> Result<(), Error> {
        Ok(self.desk.set_notice(text)?)
    }

    /// Whether a window has changes that aren't saved.  Only one that is
    /// [kept](Editor::is_kept) has.
    pub fn is_unsaved(&self, id: WindowId) -> Result<bool, Error> {
        Ok(self.desk.bodies.of(id)?.is_unsaved())
    }

    /// What was cut or copied last.
    pub fn snarf(&self) -> &[u8] {
        &self.snarf
    }

    pub fn set_snarf(&mut self, bytes: Vec<u8>) {
        self.snarf = bytes;
        self.held = Held::New { is_told: false };
    }

    /// What was cut or copied here, until one of the next two says what became of it.
    pub fn new_snarf(&self) -> Option<&[u8]> {
        matches!(self.held, Held::New { .. }).then_some(&self.snarf)
    }

    /// Take it that other programs have what was cut or copied here.
    pub fn share_snarf(&mut self) {
        self.held = Held::Shared;
    }

    /// Take it that they can't have it, and have nothing now.
    pub fn keep_snarf(&mut self) {
        self.held = Held::Alone;
    }

    /// Take it that they can't have it yet, and return whether the user is to be told.
    pub(crate) fn delay_snarf(&mut self) -> bool {
        core::mem::replace(&mut self.held, Held::New { is_told: true })
            != Held::New { is_told: true }
    }

    /// A copy of what is selected in `id`, if anything is.
    pub(crate) fn selected(&self, id: TextId) -> Result<Option<Vec<u8>>, Error> {
        let pane = self.desk.pane(id)?;
        let range = pane.selection();
        Ok(if range.is_empty() { None } else { Some(copied(pane.text().slices(range))?) })
    }

    /// Cut what is selected in `id`, and return whether anything was.
    pub(crate) fn cut(&mut self, id: TextId, run: Run) -> Result<bool, Error> {
        let Some(bytes) = self.selected(id)? else { return Ok(false) };
        let mut pane = self.desk.pane_mut(id)?;
        let range = pane.selection();
        pane.begin(run);
        pane.edit(range.clone(), b"")?;
        pane.move_to(range.start);
        self.set_snarf(bytes);
        Ok(true)
    }

    /// Put what was cut or copied last in place of the selection, and select it.  Return
    /// false when there is nothing.  That is what `shared` gives, unless something was cut here
    /// that others don't have.
    pub(crate) fn paste(&mut self, id: TextId, run: Run, shared: Shared) -> Result<bool, Error> {
        let mut pane = self.desk.pane_mut(id)?;
        if !matches!(self.held, Held::New { .. })
            && let Some(bytes) = shared()
            && !(bytes.is_empty() && self.held == Held::Alone)
        {
            (self.snarf, self.held) = (bytes, Held::Shared);
        }
        if self.snarf.is_empty() {
            return Ok(false);
        }
        pane.begin(run);
        let change = pane.edit(pane.selection(), &self.snarf)?;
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

/// The tag of a window as it was.
pub(crate) struct TagBefore {
    id: WindowId,
    mark: Option<Mark>,
    selection: Range<usize>,
}

/// Take it that the user is told of the changes in a body that aren't saved.  Return whether
/// there are any that weren't told of.
fn warn(body: &mut Body) -> bool {
    body.is_unsaved() && !core::mem::replace(&mut body.sheet.is_warned, true)
}

/// The two pieces in one.
pub(crate) fn copied(pieces: [&[u8]; 2]) -> Result<Vec<u8>, NoMemory> {
    let mut bytes = Vec::new();
    bytes.try_reserve_exact(pieces[0].len() + pieces[1].len())?;
    pieces.iter().for_each(|piece| bytes.extend_from_slice(piece));
    Ok(bytes)
}
