//! A text and where it is seen: every tag and every body is a [`Sheet`].
//!
//! A sheet has the text, its history, and whatever is the same wherever it is seen.  It has a
//! [`Face`] for each window that shows it, with a selection and a place of its own.  A tag has one.
//! A [`Pane`] is a sheet at one of its faces: what the user does goes through one, and all other
//! faces keep their places at the text that they are at.

use alloc::vec::Vec;
use core::ops::{Deref, DerefMut, Range};

use edittext::{Batch, Change, Changed, NoMemory, Text};
use font::{HEIGHT, WIDTH};

use crate::area::{Rect, distance};
use crate::editor::Error;
use crate::events::{Log, Span};
use crate::look;
use crate::view::{Colours, Ink, Spot, Surface, View};

/// What the changes that were made last belong to.  Those of one run are undone together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Run {
    /// A thing by itself.
    Single,
    /// The program's.
    Program,
    /// A cut or a paste with button 1 held.
    Chord,
    /// What is typed at the face with this key.
    Typing(u64),
}

/// A range of the text that the program asked to keep.
struct Tracked {
    id: u64,
    range: Range<usize>,
    /// Where it was before the last chord, if it was tracked then.
    before: Option<Range<usize>>,
}

/// A place where a text is seen, and what is of that alone.
pub struct Face {
    /// What it is found by: the number of the window, for a body.
    key: u64,
    view: View,
    /// Where it is on the screen, which is nowhere when it is out of sight.
    area: Rect,
    colours: Colours,
    /// Whether the view has that area.  It has not when there was no memory for it.
    is_fit: bool,
    /// Whether the view doesn't show the text as it is.
    is_stale: bool,
    /// A place to have in sight.
    sought: Option<usize>,
    /// Where typing began, after as many other actions of the user as the first number.
    typing: Option<(u64, usize)>,
    /// Where a sweep began.
    anchor: usize,
    /// The end of what the editor writes, in the tag of a window, and that before the last
    /// chord.
    fixed: usize,
    fixed_before: usize,
    /// What was selected before the last chord, and the place that was shown, unless they were set
    /// since.
    selected_before: Option<Range<usize>>,
    origin_before: Option<usize>,
    /// Whether the end of the text was in sight when that was asked last.
    is_at_end: bool,
}

/// A text and the places where it is seen.
pub struct Sheet {
    text: Text,
    run: Run,
    tracked: Vec<Tracked>,
    /// Whether the user was told that the text, as it is, isn't saved.
    pub is_warned: bool,
    /// The change that was refused last, if the text is still the same: what it belonged to, its
    /// range, and how many bytes it was to put there.
    refused: Option<(Run, Range<usize>, usize)>,
    /// The changes, while somebody is to be told of them.
    pub log: Option<Log>,
    /// There is always one.
    faces: Vec<Face>,
}

/// A sheet at one of its faces.
#[derive(Clone, Copy)]
pub struct Pane<S> {
    sheet: S,
    at: usize,
}

impl Face {
    fn new(key: u64, colours: Colours) -> Face {
        let mut view = View::new(colours);
        view.select(0..0, look::selected(&colours));
        Face {
            key,
            view,
            area: Rect::default(),
            colours,
            is_fit: true,
            is_stale: true,
            sought: None,
            typing: None,
            anchor: 0,
            fixed: 0,
            fixed_before: 0,
            selected_before: None,
            origin_before: None,
            is_at_end: false,
        }
    }

    /// Keep all places at the text they are at.
    fn adjust(&mut self, change: Change) {
        self.view.adjust(change);
        let moved = |at: usize| change.adjust(at..at).start;
        self.anchor = moved(self.anchor);
        self.sought = self.sought.map(moved);
        self.typing = self.typing.map(|(era, start)| (era, moved(start)));
        let is_over_end = change.at < self.fixed && change.at + change.old > self.fixed;
        self.fixed =
            if is_over_end { change.range().end } else { change.adjust(0..self.fixed).end };
        self.is_stale = true;
    }

    fn is_seen(&self) -> bool {
        self.is_fit && !self.area.is_empty()
    }

    /// The rows that `text` needs in this width, from 1 to `most`.
    fn rows_needed(&self, text: &Text, width: usize, most: usize) -> usize {
        self.view.rows_needed(text, width, most).max(1)
    }

    fn select(&mut self, range: Range<usize>) {
        self.view.select(range, look::selected(&self.colours));
        self.selected_before = None;
        self.is_stale = true;
    }

    fn set_origin(&mut self, text: &Text, at: usize) {
        let rows = self.view.rows();
        let is_whole = self.colours.bar.is_none()
            && self.rows_needed(text, self.area.width(), rows.saturating_add(1)) <= rows;
        self.view.set_origin(if is_whole { 0 } else { at });
        self.sought = None;
        self.origin_before = None;
        self.is_stale = true;
    }

    fn update(&mut self, text: &Text) {
        if !self.is_seen() {
            return;
        }
        let sought = self.sought.take();
        if self.is_stale && self.colours.bar.is_none() && self.view.origin() != 0 {
            self.set_origin(text, self.view.origin());
        }
        match sought {
            Some(at) => self.view.show(text, at),
            None if self.is_stale => self.view.update(text),
            None => (),
        }
        self.is_stale = false;
    }

    /// Where the character at `at` is on the screen, if it is in sight.
    fn spot(&self, text: &Text, at: usize) -> Option<(i32, i32)> {
        match self.view.spot(text, at) {
            Spot::At(x, y) if self.is_seen() => Some((x, y)),
            _ => None,
        }
    }
}

/// Where the text is after `change` that was in `range` before it, as [`Change::adjust`] says,
/// but without what was put in place of the last of it.
fn without_new(change: Change, range: Range<usize>) -> Range<usize> {
    if range.start < change.at && change.at + change.old == range.end {
        range.start..change.at
    } else {
        change.adjust(range)
    }
}

/// What to do with the last group of changes.
#[derive(Clone, Copy)]
enum Replay {
    Undo,
    Redo,
    TakeBack,
}

impl Sheet {
    /// A text of `bytes`, which counts as saved, with one face.
    pub fn new(
        bytes: Vec<u8>,
        key: u64,
        colours: Colours,
        history: usize,
    ) -> Result<Sheet, NoMemory> {
        let mut faces = Vec::new();
        faces.try_reserve(1)?;
        faces.push(Face::new(key, colours));
        Ok(Sheet {
            text: Text::new(bytes, history)?,
            run: Run::Single,
            tracked: Vec::new(),
            is_warned: false,
            refused: None,
            log: None,
            faces,
        })
    }

    pub fn text(&self) -> &Text {
        &self.text
    }

    /// The text, for what doesn't change it.
    pub fn text_mut(&mut self) -> &mut Text {
        &mut self.text
    }

    /// The sheet at its first face.
    pub fn pane(&self) -> Pane<&Sheet> {
        Pane { sheet: self, at: 0 }
    }

    pub fn pane_mut(&mut self) -> Pane<&mut Sheet> {
        Pane { sheet: self, at: 0 }
    }

    fn at(&self, key: u64) -> Option<usize> {
        self.faces.iter().position(|face| face.key == key)
    }

    /// The sheet at the face with this key.
    pub fn at_face(&self, key: u64) -> Option<Pane<&Sheet>> {
        Some(Pane { at: self.at(key)?, sheet: self })
    }

    pub fn at_face_mut(&mut self, key: u64) -> Option<Pane<&mut Sheet>> {
        Some(Pane { at: self.at(key)?, sheet: self })
    }

    /// The keys of the faces, the oldest first.
    pub fn keys(&self) -> impl Iterator<Item = u64> {
        self.faces.iter().map(|face| face.key)
    }

    /// Have room for one more face, so that [`add_face`](Sheet::add_face) works.
    pub fn reserve_face(&mut self) -> Result<(), NoMemory> {
        Ok(self.faces.try_reserve(1)?)
    }

    /// Add a face that has the selection and the place of the one with the key `like`.
    pub fn add_face(&mut self, key: u64, like: u64) {
        let Some(old) = self.at(like).map(|at| &self.faces[at]) else { return };
        let mut face = Face::new(key, old.colours);
        face.select(old.view.selection());
        face.view.set_origin(old.view.asked());
        self.faces.push(face);
    }

    /// Take the face with this key out, and return whether that was the last.
    pub fn remove_face(&mut self, key: u64) -> bool {
        self.faces.retain(|face| face.key != key);
        self.faces.is_empty()
    }

    pub fn is_tracking(&self, id: u64) -> bool {
        self.tracked.iter().any(|tracked| tracked.id == id)
    }

    pub fn untrack(&mut self, id: u64) {
        self.tracked.retain(|tracked| tracked.id != id);
    }

    /// Have all views show the text as it is.
    pub fn update(&mut self) {
        let Sheet { text, faces, .. } = self;
        faces.iter_mut().for_each(|face| face.update(text));
    }

    /// Give `each` what is to be drawn again.
    pub fn damage(&mut self, mut each: impl FnMut(Rect)) {
        for face in self.faces.iter_mut().filter(|face| face.is_seen()) {
            face.view.damage().for_each(&mut each);
        }
    }

    /// Find out for all faces whether the end of the text is in sight there.
    pub fn note_end(&mut self) {
        let Sheet { text, faces, .. } = self;
        for face in faces {
            face.update(text);
            face.is_at_end = face.spot(text, text.len()).is_some();
        }
    }

    /// Have the end of the text be in sight where it was at the last
    /// [`note_end`](Sheet::note_end).
    pub fn follow_end(&mut self) {
        let len = self.text.len();
        for face in self.faces.iter_mut().filter(|face| face.is_at_end) {
            face.sought = Some(len);
        }
    }

    /// Keep all places at the text they are at, and have `span` be about the change too.
    fn adjust(
        tracked: &mut [Tracked],
        faces: &mut [Face],
        span: &mut Option<Span>,
        change: Change,
    ) {
        if let Some(span) = span {
            span.cover(change);
        }
        for tracked in tracked {
            tracked.range = without_new(change, tracked.range.clone());
        }
        faces.iter_mut().for_each(|face| face.adjust(change));
    }

    /// The text as it is before a change, if somebody is to be told of that.
    fn begin_span(&self) -> Option<Span> {
        self.log.as_ref().map(|_| Span::new(&self.text))
    }

    /// Take it that the text has changed, in the part `span` if somebody is to be told.
    fn renew(&mut self, span: Option<Span>) {
        if let (Some(log), Some(span)) = (&mut self.log, span) {
            log.add(&self.text, span);
        }
        self.is_warned = false;
        self.refused = None;
    }

    /// Keep what a chord that is taken back is to leave as it was.
    fn save(&mut self) {
        for tracked in &mut self.tracked {
            tracked.before = Some(tracked.range.clone());
        }
        for face in &mut self.faces {
            face.fixed_before = face.fixed;
            face.selected_before = Some(face.view.selection());
            face.origin_before = face.sought.is_none().then_some(face.view.asked());
        }
    }

    /// Have all be as it was kept, but the selection and the place of the face `at`.
    fn restore(&mut self, at: usize) {
        for tracked in &mut self.tracked {
            if let Some(before) = tracked.before.take() {
                tracked.range = before;
            }
        }
        let Sheet { text, faces, .. } = self;
        for (number, face) in faces.iter_mut().enumerate() {
            face.fixed = face.fixed_before;
            if number == at {
                continue;
            }
            if let Some(selected) = face.selected_before.take() {
                face.select(selected);
            }
            if let Some(origin) = face.origin_before.take() {
                face.set_origin(text, origin);
            }
        }
    }

    /// `range` with ends that are places of the text.
    fn whole(&self, range: Range<usize>) -> Range<usize> {
        let start = self.text.floor(range.start);
        start..self.text.floor(range.end).max(start)
    }
}

impl<'a> Pane<&'a Sheet> {
    pub fn into_text(self) -> &'a Text {
        &self.sheet.text
    }
}

impl<'a> Pane<&'a mut Sheet> {
    pub fn into_text_mut(self) -> &'a mut Text {
        &mut self.sheet.text
    }
}

impl<S: Deref<Target = Sheet>> Pane<S> {
    fn face(&self) -> &Face {
        &self.sheet.faces[self.at]
    }

    pub fn text(&self) -> &Text {
        &self.sheet.text
    }

    pub fn view(&self) -> &View {
        &self.face().view
    }

    pub fn area(&self) -> Rect {
        self.face().area
    }

    pub fn is_seen(&self) -> bool {
        self.face().is_seen()
    }

    pub fn is_stale(&self) -> bool {
        self.face().is_stale
    }

    /// The rows that the text needs in this width, from 1 to `most`.
    pub fn rows_needed(&self, width: usize, most: usize) -> usize {
        self.face().rows_needed(self.text(), width, most)
    }

    /// Draw what is in `part`.
    pub fn draw(&self, part: &Rect, surface: &mut impl Surface) {
        let face = self.face();
        if face.is_fit {
            face.view.draw(*part, surface);
        } else {
            look::draw_lost(face.area, &face.colours, part, surface);
        }
    }

    /// Where the typing of `era` began, if there was any.
    pub fn typed(&self, era: u64) -> Option<usize> {
        self.face().typing.filter(|&(held, _)| held == era).map(|(_, start)| start)
    }

    pub fn tracked(&self, id: u64) -> Option<Range<usize>> {
        let tracked = self.sheet.tracked.iter().find(|tracked| tracked.id == id);
        tracked.map(|tracked| self.sheet.whole(tracked.range.clone()))
    }

    /// The end of what the editor writes.
    pub fn fixed(&self) -> usize {
        self.face().fixed
    }

    pub fn selection(&self) -> Range<usize> {
        self.view().selection()
    }

    /// The place that the text is to be shown from.
    pub fn asked(&self) -> usize {
        self.face().sought.unwrap_or(self.view().asked())
    }

    /// Where the character at `at` is on the screen, if it is in sight.
    pub fn spot(&self, at: usize) -> Option<(i32, i32)> {
        self.face().spot(self.text(), at)
    }

    /// How many rows the point at the height `y` is outside, but no more than there are, and
    /// above if that is negative.  Nothing is outside of a text that is out of sight.
    pub fn rows_outside(&self, y: i32) -> isize {
        if !self.is_seen() {
            return 0;
        }
        let area = self.area();
        let most = self.view().rows().max(1);
        let rows = |pixels: usize| (1 + pixels / HEIGHT).min(most) as isize;
        match y {
            y if y < area.top => -rows(distance(y, area.top)),
            y if y >= area.bottom => rows(distance(area.bottom, y)),
            _ => 0,
        }
    }
}

impl<S: DerefMut<Target = Sheet>> Pane<S> {
    fn face_mut(&mut self) -> &mut Face {
        &mut self.sheet.faces[self.at]
    }

    /// The text, for what doesn't change it.
    pub fn text_mut(&mut self) -> &mut Text {
        &mut self.sheet.text
    }

    /// Be in `area`.  Without memory for that the text is out of sight, until this is asked for
    /// again.
    pub fn fit(&mut self, area: Rect) -> Result<(), NoMemory> {
        let face = self.face_mut();
        if face.is_fit && face.area == area {
            return Ok(());
        }
        face.area = area;
        let result = face.view.resize(area);
        face.is_fit = result.is_ok();
        face.is_stale = true;
        result
    }

    /// Have the view show the text as it is.
    pub fn update(&mut self) {
        let Sheet { text, faces, .. } = &mut *self.sheet;
        faces[self.at].update(text);
    }

    /// Have the next changes belong to `run`.
    pub fn begin(&mut self, run: Run) {
        let sheet = &mut *self.sheet;
        if sheet.run != run || matches!(run, Run::Single | Run::Chord) {
            sheet.text.end_group();
            sheet.run = run;
        }
        if run == Run::Chord {
            sheet.save();
        }
    }

    /// Have the next changes belong to the typing of `era`, or begin it at the selection.
    pub fn begin_typing(&mut self, era: u64) {
        if self.typed(era).is_none() {
            self.begin(Run::Single);
            let start = self.selection().start;
            self.face_mut().typing = Some((era, start));
        }
        self.begin(Run::Typing(self.face().key));
    }

    /// Have what is typed next be typing of its own.
    pub fn end_typing(&mut self) {
        self.begin(Run::Single);
        self.face_mut().typing = None;
    }

    /// Do as [`change`](Pane::change), but refuse what couldn't be undone: the first time, or
    /// always when it is typed, as one key comes after another.
    pub fn edit(&mut self, range: Range<usize>, new: &[u8]) -> Result<Change, Error> {
        let range = self.sheet.whole(range);
        if !self.make_undoable(range.clone(), new.len()) {
            let run = self.sheet.run;
            if matches!(run, Run::Typing(_)) {
                return Err(Error::CutFirst);
            }
            let asked = Some((run, range.clone(), new.len()));
            if self.sheet.refused != asked {
                self.sheet.refused = asked;
                return Err(Error::TooLarge);
            }
        }
        Ok(self.change(range, new)?)
    }

    /// Whether a change can be undone.  What only puts text in begins a new group if it has no
    /// room in the last.
    fn make_undoable(&mut self, range: Range<usize>, new: usize) -> bool {
        let text = &mut self.sheet.text;
        if range.is_empty() && !text.could_undo(range.clone(), new) {
            text.end_group();
        }
        text.could_undo(range, new)
    }

    /// Put `new` in place of the text in `range`, and keep all places at the text they are
    /// at.
    pub fn change(&mut self, range: Range<usize>, new: &[u8]) -> Result<Change, NoMemory> {
        let range = self.sheet.whole(range);
        self.make_undoable(range.clone(), new.len());
        let mut span = self.sheet.begin_span();
        let Sheet { text, tracked, faces, .. } = &mut *self.sheet;
        let Changed { change, is_undoable } = text.change(range, new)?;
        if !is_undoable {
            text.end_group();
        }
        Sheet::adjust(tracked, faces, &mut span, change);
        self.sheet.renew(span);
        Ok(change)
    }

    /// Make all changes of `batch`, as one with those before them if this isn't the first, and keep
    /// all places at the text they are at.  They are to be ones that can be undone.
    pub fn change_all(&mut self, batch: &Batch, is_first: bool) -> Result<(), NoMemory> {
        if is_first {
            self.begin(Run::Chord);
        }
        let mut span = self.sheet.begin_span();
        let Sheet { text, tracked, faces, .. } = &mut *self.sheet;
        text.change_all(batch, |change| Sheet::adjust(tracked, faces, &mut span, change))?;
        self.sheet.renew(span);
        Ok(())
    }

    /// Take back what [`change_all`](Pane::change_all) did since the first, select `selection`
    /// again, and show the text from `origin` on, as before.
    pub fn withdraw(&mut self, selection: Range<usize>, origin: usize) {
        self.take_back();
        self.set_origin(origin);
        self.select(selection);
    }

    /// Keep `range`, as `id`, at its text from now on.
    pub fn track(&mut self, id: u64, range: Range<usize>) -> Result<(), NoMemory> {
        self.sheet.tracked.try_reserve(1)?;
        let range = self.sheet.whole(range);
        self.sheet.tracked.push(Tracked { id, range, before: None });
        Ok(())
    }

    pub fn set_fixed(&mut self, end: usize) {
        self.face_mut().fixed = end;
    }

    /// Have a sweep begin at `at`.
    pub fn set_anchor(&mut self, at: usize) {
        self.face_mut().anchor = at;
    }

    /// Undo or redo a group, and select what changed.  Return false when there is none.
    pub fn undo(&mut self, is_redo: bool) -> bool {
        self.begin(Run::Single);
        self.replay(if is_redo { Replay::Redo } else { Replay::Undo })
    }

    /// Undo a chord, as if it had never been, and select what is there again.  Return false when
    /// that can't be done, as after another change.
    pub fn take_back(&mut self) -> bool {
        let is_done = self.sheet.run == Run::Chord && self.replay(Replay::TakeBack);
        if is_done {
            self.sheet.restore(self.at);
        }
        is_done
    }

    fn replay(&mut self, what: Replay) -> bool {
        let mut span = self.sheet.begin_span();
        let Sheet { text, tracked, faces, .. } = &mut *self.sheet;
        let adjust = |change| Sheet::adjust(tracked, faces, &mut span, change);
        let changed = match what {
            Replay::Undo => text.undo(adjust),
            Replay::Redo => text.redo(adjust),
            Replay::TakeBack => text.take_back(adjust),
        };
        self.sheet.run = Run::Single;
        let Some(range) = changed else { return false };
        self.sheet.renew(span);
        self.seek(range.start);
        self.select(range);
        true
    }

    pub fn select(&mut self, range: Range<usize>) {
        let range = self.sheet.whole(range);
        self.face_mut().select(range);
    }

    /// Have `at` be in sight after the next update.
    pub fn seek(&mut self, at: usize) {
        self.face_mut().sought = Some(at);
    }

    /// Have the caret be at `at`, in sight.
    pub fn move_to(&mut self, at: usize) {
        self.select(at..at);
        self.seek(at);
    }

    /// Show from `at` on.  A text without a scroll bar that has room is seen from its start.
    pub fn set_origin(&mut self, at: usize) {
        let Sheet { text, faces, .. } = &mut *self.sheet;
        faces[self.at].set_origin(text, at);
    }

    /// Show the text from `rows` rows further on.
    pub fn scroll(&mut self, rows: isize) {
        self.update();
        self.set_origin(self.view().moved(self.text(), rows));
    }

    /// The place of the character at a point of the screen.
    pub fn place(&mut self, x: i32, y: i32) -> usize {
        self.update();
        self.view().place(self.text(), x, y)
    }

    /// The text from where the sweep began to a point of the screen.
    pub fn swept(&mut self, x: i32, y: i32) -> Range<usize> {
        let at = self.place(x, y);
        let anchor = self.face().anchor;
        anchor.min(at)..anchor.max(at)
    }

    /// Show `range` as what a button is swept over, with `None` for none.
    pub fn sweep(&mut self, range: Option<Range<usize>>, ink: Ink) {
        let face = self.face_mut();
        face.view.sweep(range.unwrap_or(0..0), ink);
        face.is_stale = true;
    }

    /// The middle of the first character of the selection on the screen, or of the first one in
    /// sight when that isn't.  There is none in a text that has no room.
    pub fn point(&mut self) -> Option<(i32, i32)> {
        self.update();
        let spot = self.spot(self.selection().start);
        let (x, y) = spot.or_else(|| self.spot(self.view().origin()))?;
        Some(((x + WIDTH as i32 / 2).min(self.area().right - 1), y + HEIGHT as i32 / 2))
    }

    /// Whether the end of the text is in sight.
    pub fn is_end_seen(&mut self) -> bool {
        self.update();
        self.spot(self.text().len()).is_some()
    }
}
