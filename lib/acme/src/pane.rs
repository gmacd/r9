//! A text that can be seen, selected and changed: every tag and every body is one.

use alloc::vec::Vec;
use core::ops::Range;

use edittext::{Batch, Change, Changed, NoMemory, Text};
use font::{HEIGHT, WIDTH};

use crate::area::{Rect, distance};
use crate::editor::Error;
use crate::look;
use crate::view::{Colours, Spot, View};

/// What the changes that were made last belong to.  Those of one run are undone together.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Run {
    /// A thing by itself.
    Single,
    /// The program's.
    Program,
    /// A cut or a paste with button 1 held.
    Chord,
    Typing,
}

/// A range of the text that the program asked to keep.
struct Tracked {
    id: u64,
    range: Range<usize>,
    /// Where it was before the last chord, if it was tracked then.
    before: Option<Range<usize>>,
}

/// The places in a text that are kept at the characters they are at.
struct Marks {
    /// A place to have in sight.
    sought: Option<usize>,
    run: Run,
    /// Where typing began, after as many other actions of the user as the first number.
    typing: Option<(u64, usize)>,
    /// Where a sweep began.
    anchor: usize,
    /// The end of what the editor writes, in the tag of a window, and that before the last
    /// chord.
    fixed: usize,
    fixed_before: usize,
    tracked: Vec<Tracked>,
}

impl Marks {
    fn adjust(&mut self, change: Change) {
        let moved = |at: usize| change.adjust(at..at).start;
        self.anchor = moved(self.anchor);
        self.sought = self.sought.map(moved);
        self.typing = self.typing.map(|(era, start)| (era, moved(start)));
        for tracked in &mut self.tracked {
            tracked.range = without_new(change, tracked.range.clone());
        }
        let is_over_end = change.at < self.fixed && change.at + change.old > self.fixed;
        self.fixed =
            if is_over_end { change.range().end } else { change.adjust(0..self.fixed).end };
    }

    /// Keep what a chord that is taken back is to leave as it was.
    fn save(&mut self) {
        self.fixed_before = self.fixed;
        for tracked in &mut self.tracked {
            tracked.before = Some(tracked.range.clone());
        }
    }

    fn restore(&mut self) {
        self.fixed = self.fixed_before;
        for tracked in &mut self.tracked {
            if let Some(before) = tracked.before.take() {
                tracked.range = before;
            }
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

pub struct Pane {
    text: Text,
    view: View,
    /// Where it is on the screen, which is nowhere when it is out of sight.
    area: Rect,
    colours: Colours,
    /// Whether the view has that area.  It has not when there was no memory for it.
    is_fit: bool,
    /// Whether the view doesn't show the text as it is.
    is_stale: bool,
    marks: Marks,
    /// Whether the user was told that the text, as it is, isn't saved.
    pub is_warned: bool,
    /// The change that was refused last, if the text is still the same: what it belonged to, its
    /// range, and how many bytes it was to put there.
    refused: Option<(Run, Range<usize>, usize)>,
}

impl Pane {
    pub fn new(bytes: Vec<u8>, colours: Colours, history: usize) -> Result<Pane, NoMemory> {
        let mut view = View::new(colours);
        view.select(0..0, look::selected(&colours));
        let marks = Marks {
            sought: None,
            run: Run::Single,
            typing: None,
            anchor: 0,
            fixed: 0,
            fixed_before: 0,
            tracked: Vec::new(),
        };
        Ok(Pane {
            text: Text::new(bytes, history)?,
            view,
            area: Rect::default(),
            colours,
            is_fit: true,
            is_stale: true,
            marks,
            is_warned: false,
            refused: None,
        })
    }

    pub fn text(&self) -> &Text {
        &self.text
    }

    /// The text, for what doesn't change it.
    pub fn text_mut(&mut self) -> &mut Text {
        &mut self.text
    }

    pub fn view(&self) -> &View {
        &self.view
    }

    pub fn view_mut(&mut self) -> &mut View {
        &mut self.view
    }

    pub fn area(&self) -> Rect {
        self.area
    }

    pub fn colours(&self) -> &Colours {
        &self.colours
    }

    pub fn is_seen(&self) -> bool {
        self.is_fit && !self.area.is_empty()
    }

    pub fn is_fit(&self) -> bool {
        self.is_fit
    }

    pub fn is_stale(&self) -> bool {
        self.is_stale
    }

    /// Be in `area`.  Without memory for that the text is out of sight, until this is asked for
    /// again.
    pub fn fit(&mut self, area: Rect) -> Result<(), NoMemory> {
        if self.is_fit && self.area == area {
            return Ok(());
        }
        self.area = area;
        let result = self.view.resize(area);
        self.is_fit = result.is_ok();
        self.is_stale = true;
        result
    }

    /// The rows that the text needs in this width, from 1 to `most`.
    pub fn rows_needed(&self, width: usize, most: usize) -> usize {
        self.view.rows_needed(&self.text, width, most).max(1)
    }

    /// Have the view show the text as it is.
    pub fn update(&mut self) {
        if !self.is_seen() {
            return;
        }
        let sought = self.marks.sought.take();
        if self.is_stale && self.colours.bar.is_none() && self.view.origin() != 0 {
            self.set_origin(self.view.origin());
        }
        match sought {
            Some(at) => self.view.show(&self.text, at),
            None if self.is_stale => self.view.update(&self.text),
            None => (),
        }
        self.is_stale = false;
    }

    /// Have the next changes belong to `run`.
    pub fn begin(&mut self, run: Run) {
        if self.marks.run != run || matches!(run, Run::Single | Run::Chord) {
            self.text.end_group();
            self.marks.run = run;
        }
        if run == Run::Chord {
            self.marks.save();
        }
    }

    /// Have the next changes belong to the typing of `era`, or begin it at the selection.
    pub fn begin_typing(&mut self, era: u64) {
        if self.typed(era).is_none() {
            self.begin(Run::Single);
            self.marks.typing = Some((era, self.selection().start));
        }
        self.begin(Run::Typing);
    }

    /// Where the typing of `era` began, if there was any.
    pub fn typed(&self, era: u64) -> Option<usize> {
        self.marks.typing.filter(|&(held, _)| held == era).map(|(_, start)| start)
    }

    /// Have what is typed next be typing of its own.
    pub fn end_typing(&mut self) {
        self.begin(Run::Single);
        self.marks.typing = None;
    }

    /// Do as [`change`](Pane::change), but refuse what couldn't be undone: the first time, or
    /// always when it is typed, as one key comes after another.
    pub fn edit(&mut self, range: Range<usize>, new: &[u8]) -> Result<Change, Error> {
        let range = self.whole(range);
        if !self.make_undoable(range.clone(), new.len()) {
            if self.marks.run == Run::Typing {
                return Err(Error::CutFirst);
            }
            let asked = Some((self.marks.run, range.clone(), new.len()));
            if self.refused != asked {
                self.refused = asked;
                return Err(Error::TooLarge);
            }
        }
        Ok(self.change(range, new)?)
    }

    /// Whether a change can be undone.  What only puts text in begins a new group if it has no
    /// room in the last.
    fn make_undoable(&mut self, range: Range<usize>, new: usize) -> bool {
        if range.is_empty() && !self.text.could_undo(range.clone(), new) {
            self.text.end_group();
        }
        self.text.could_undo(range, new)
    }

    /// Put `new` in place of the text in `range`, and keep all places at the text they are
    /// at.
    pub fn change(&mut self, range: Range<usize>, new: &[u8]) -> Result<Change, NoMemory> {
        let range = self.whole(range);
        self.make_undoable(range.clone(), new.len());
        let Changed { change, is_undoable } = self.text.change(range, new)?;
        if !is_undoable {
            self.text.end_group();
        }
        self.view.adjust(change);
        self.marks.adjust(change);
        self.is_warned = false;
        self.refused = None;
        self.is_stale = true;
        Ok(change)
    }

    /// Make all changes of `batch`, as one with those before them if this isn't the first, and keep
    /// all places at the text they are at.  They are to be ones that can be undone.
    pub fn change_all(&mut self, batch: &Batch, is_first: bool) -> Result<(), NoMemory> {
        if is_first {
            self.begin(Run::Chord);
        }
        let Pane { text, view, marks, .. } = self;
        text.change_all(batch, |change| {
            view.adjust(change);
            marks.adjust(change);
        })?;
        self.is_warned = false;
        self.refused = None;
        self.is_stale = true;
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
        self.marks.tracked.try_reserve(1)?;
        let range = self.whole(range);
        self.marks.tracked.push(Tracked { id, range, before: None });
        Ok(())
    }

    pub fn tracked(&self, id: u64) -> Option<Range<usize>> {
        let tracked = self.marks.tracked.iter().find(|tracked| tracked.id == id);
        tracked.map(|tracked| self.whole(tracked.range.clone()))
    }

    pub fn untrack(&mut self, id: u64) {
        self.marks.tracked.retain(|tracked| tracked.id != id);
    }

    /// `range` with ends that are places of the text.
    fn whole(&self, range: Range<usize>) -> Range<usize> {
        let start = self.text.floor(range.start);
        start..self.text.floor(range.end).max(start)
    }

    /// The end of what the editor writes.
    pub fn fixed(&self) -> usize {
        self.marks.fixed
    }

    pub fn set_fixed(&mut self, end: usize) {
        self.marks.fixed = end;
    }

    /// Have a sweep begin at `at`.
    pub fn set_anchor(&mut self, at: usize) {
        self.marks.anchor = at;
    }

    /// Undo or redo a group, and select what changed.  Return false when there is none.
    pub fn undo(&mut self, is_redo: bool) -> bool {
        self.begin(Run::Single);
        self.replay(if is_redo { Replay::Redo } else { Replay::Undo })
    }

    /// Undo a chord, as if it had never been, and select what is there again.  Return false when
    /// that can't be done, as after another change.
    pub fn take_back(&mut self) -> bool {
        let is_done = self.marks.run == Run::Chord && self.replay(Replay::TakeBack);
        if is_done {
            self.marks.restore();
        }
        is_done
    }

    fn replay(&mut self, what: Replay) -> bool {
        let Pane { text, view, marks, .. } = self;
        let adjust = |change| {
            view.adjust(change);
            marks.adjust(change);
        };
        let changed = match what {
            Replay::Undo => text.undo(adjust),
            Replay::Redo => text.redo(adjust),
            Replay::TakeBack => text.take_back(adjust),
        };
        self.marks.run = Run::Single;
        let Some(range) = changed else { return false };
        self.is_warned = false;
        self.refused = None;
        self.seek(range.start);
        self.select(range);
        true
    }

    pub fn selection(&self) -> Range<usize> {
        self.view.selection()
    }

    pub fn select(&mut self, range: Range<usize>) {
        let range = self.whole(range);
        self.view.select(range, look::selected(&self.colours));
        self.is_stale = true;
    }

    /// Have `at` be in sight after the next update.
    pub fn seek(&mut self, at: usize) {
        self.marks.sought = Some(at);
    }

    /// Have the caret be at `at`, in sight.
    pub fn move_to(&mut self, at: usize) {
        self.select(at..at);
        self.seek(at);
    }

    /// Show from `at` on.  A text without a scroll bar that has room is seen from its start.
    pub fn set_origin(&mut self, at: usize) {
        let rows = self.view.rows();
        let is_whole = self.colours.bar.is_none()
            && self.rows_needed(self.area.width(), rows.saturating_add(1)) <= rows;
        self.view.set_origin(if is_whole { 0 } else { at });
        self.marks.sought = None;
        self.is_stale = true;
    }

    /// Show the text from `rows` rows further on.
    pub fn scroll(&mut self, rows: isize) {
        self.update();
        self.set_origin(self.view.moved(&self.text, rows));
    }

    /// The place of the character at a point of the screen.
    pub fn place(&mut self, x: i32, y: i32) -> usize {
        self.update();
        self.view.place(&self.text, x, y)
    }

    /// The text from where the sweep began to a point of the screen.
    pub fn swept(&mut self, x: i32, y: i32) -> Range<usize> {
        let at = self.place(x, y);
        self.marks.anchor.min(at)..self.marks.anchor.max(at)
    }

    /// Show `range` as what a button is swept over, with `None` for none.
    pub fn sweep(&mut self, range: Option<Range<usize>>, ink: crate::view::Ink) {
        self.view.sweep(range.unwrap_or(0..0), ink);
        self.is_stale = true;
    }

    /// Where the character at `at` is on the screen, if it is in sight.
    pub fn spot(&self, at: usize) -> Option<(i32, i32)> {
        match self.view.spot(&self.text, at) {
            Spot::At(x, y) if self.is_seen() => Some((x, y)),
            _ => None,
        }
    }

    /// The middle of the first character of the selection on the screen, or of the first one in
    /// sight when that isn't.  There is none in a text that has no room.
    pub fn point(&mut self) -> Option<(i32, i32)> {
        self.update();
        let (x, y) = self.spot(self.selection().start).or_else(|| self.spot(self.view.origin()))?;
        Some(((x + WIDTH as i32 / 2).min(self.area.right - 1), y + HEIGHT as i32 / 2))
    }

    /// Whether the end of the text is in sight.
    pub fn is_end_seen(&mut self) -> bool {
        self.update();
        self.spot(self.text.len()).is_some()
    }

    /// How many rows the point at the height `y` is outside, but no more than there are, and
    /// above if that is negative.  Nothing is outside of a text that is out of sight.
    pub fn rows_outside(&self, y: i32) -> isize {
        if !self.is_seen() {
            return 0;
        }
        let most = self.view.rows().max(1);
        let rows = |pixels: usize| (1 + pixels / HEIGHT).min(most) as isize;
        match y {
            y if y < self.area.top => -rows(distance(y, self.area.top)),
            y if y >= self.area.bottom => rows(distance(self.area.bottom, y)),
            _ => 0,
        }
    }
}
