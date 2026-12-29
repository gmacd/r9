//! A text in a rectangle of the screen, from a place in it on.
//!
//! # What is seen
//!
//! The view has whole rows of characters, wrapped at the right edge, and on its left the
//! scroll bar if it has one.  The row at the top starts at the origin.  A few pixels at the right
//! are always free, for the caret after a full row, and those with others that are too few for
//! a character, there and at the bottom, are background.  A view that has no room for one
//! character shows no text.  In a line of more than 16 KiB, a row also starts
//! after each 16 KiB, so that no more than that is looked through to find any row.
//!
//! Tab stops are 8 columns apart, and a tab ends at the right edge at the latest.  What the
//! font has no picture of is a `?`: a byte that is no part of a rune, a control character, and
//! any rune beyond Latin-1.
//!
//! A selected newline shows as the rest of its row.  The caret, which an empty selection
//! is shown as if the view is to have one, is at the left edge of the character after it.
//!
//! # Drawing
//!
//! The view keeps the characters that are on the screen.  After changes to the text or the
//! view, [`View::update`] lays out the rows again and compares them with those, and
//! [`View::damage`] tells where they differ.  All other functions but [`View::show`] take the
//! rows as the last update left them.  A program that draws in two pictures by turns draws
//! in each what was damaged since that one was drawn last.
//!
//! Pixels are never moved, only drawn: the picture to draw in is often not the one that was
//! shown last, and it is slow to read.
//!
//! # Memory
//!
//! Only [`View::resize`] takes any, for the characters that have room.

use alloc::vec::Vec;
use core::mem::take;
use core::ops::Range;

use edittext::{Change, NoMemory, Text};
use font::{HEIGHT, WIDTH};

use crate::area::{Rect, distance};
use crate::wrap::{Row, STRETCH, Start, Wrap};

/// The pixels of the scroll bar's width, and those between it and the text.
pub const BAR: usize = 12;
const GAP: usize = 4;

/// The least height of the scroll bar's thumb.
const THUMB: usize = 4;

/// The pixels of the caret's width.
const CARET: usize = 2;

/// The pixels that are free at the right, enough to point at the caret there.
const EDGE: usize = 4;

/// The largest side of an area.
const SIDE_MAX: i32 = 1 << 15;

/// The colours of a piece of text.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Ink {
    pub text: u32,
    pub background: u32,
}

/// The colours of a scroll bar.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Bar {
    /// The part that stands for what is seen.
    pub thumb: u32,
    pub rest: u32,
}

/// The colours of a view.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Colours {
    pub text: Ink,
    /// Those of the scroll bar, or `None` to have none and all the width for text.
    pub bar: Option<Bar>,
}

/// A button of the mouse.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Button {
    Left,
    Middle,
    Right,
}

/// Where a place of the text is on the screen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Spot {
    /// Before the first row that is seen.
    Above,
    /// In a row that is seen: the upper left corner of the character there.
    At(i32, i32),
    /// After the last row that is seen.
    Below,
}

/// Where a view is drawn: rows of pixels that are written and never read.
pub trait Surface {
    /// The row `y`, or an empty one when the screen has no such row.
    fn row(&mut self, y: usize) -> &mut [u32];
}

/// Which colours a character has.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Look {
    Plain,
    Selected,
    Swept,
}

/// What a column of a row shows.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Cell {
    glyph: u8,
    look: Look,
}

const BLANK: Cell = Cell { glyph: b' ', look: Look::Plain };

/// A range of the text that has its own colours.
struct Span {
    range: Range<usize>,
    ink: Ink,
    /// Whether `ink` is another than the range was drawn with.
    is_ink_new: bool,
}

impl Span {
    fn new(ink: Ink) -> Span {
        Span { range: 0..0, ink, is_ink_new: false }
    }

    fn set(&mut self, range: Range<usize>, ink: Ink) {
        self.range = range;
        self.is_ink_new |= self.ink != ink;
        self.ink = ink;
    }

    /// Have both ends be places of `text`.
    fn floor(&mut self, text: &Text) {
        let start = text.floor(self.range.start);
        self.range = start..text.floor(self.range.end).max(start);
    }
}

/// A row of the screen.
#[derive(Clone, Default)]
struct Line {
    /// The text in it, if the text goes so far.
    row: Option<Row>,
    /// The pixels to draw again, from the left end of the text.
    changed: Range<usize>,
}

/// A view of a text.
pub struct View {
    colours: Colours,
    area: Rect,
    pub(crate) wrap: Wrap,
    lines: Vec<Line>,
    /// The columns of all lines.
    cells: Vec<Cell>,
    /// The place that is to be in the first row.  It is kept as it was asked for, so that the
    /// text stays where it is however often the rows change.
    asked: usize,
    /// Where the row of that place starts, if it was laid out since it was asked for.
    asked_row: Option<usize>,
    /// Where the first row starts.
    origin: usize,
    selected: Span,
    swept: Span,
    has_caret: bool,
    /// The line that the caret is in, and its pixels there.
    caret: Option<(usize, usize)>,
    /// The pixels of the bar's thumb, from the top.
    thumb: Range<usize>,
    /// The pixels of the bar to draw again.
    bar_changed: Range<usize>,
    /// Whether all is to be drawn again.
    is_new: bool,
}

impl View {
    /// A view that has no size yet, of the start of a text.
    pub fn new(colours: Colours) -> View {
        View {
            colours,
            area: Rect::default(),
            wrap: Wrap { columns: 0, stretch: STRETCH },
            lines: Vec::new(),
            cells: Vec::new(),
            asked: 0,
            asked_row: None,
            origin: 0,
            selected: Span::new(colours.text),
            swept: Span::new(colours.text),
            has_caret: true,
            caret: None,
            thumb: 0..0,
            bar_changed: 0..0,
            is_new: false,
        }
    }

    /// Have the view fill `area`, all of which is damaged then.  The area should be on the
    /// screen: what is left of it, above it or past pixel 32768 is cut off here, and what the
    /// [`Surface`] doesn't have is not drawn.
    ///
    /// Without memory for its characters the view stays as it was.  An area with no more rows
    /// and no more columns than one it had before needs no memory.
    pub fn resize(&mut self, area: Rect) -> Result<(), NoMemory> {
        let [left, top, right, bottom] =
            [area.left, area.top, area.right, area.bottom].map(|side| side.clamp(0, SIDE_MAX));
        let area = Rect { left, top, right, bottom };
        let columns = self.columns(area.width());
        let rows = if columns == 0 { 0 } else { area.height() / HEIGHT };
        self.lines.try_reserve_exact(rows.saturating_sub(self.lines.len()))?;
        self.cells.try_reserve_exact((rows * columns).saturating_sub(self.cells.len()))?;
        self.lines.clear();
        self.lines.resize(rows, Line::default());
        self.cells.clear();
        self.cells.resize(rows * columns, BLANK);
        self.area = area;
        self.wrap.columns = columns;
        self.caret = None;
        self.thumb = 0..0;
        self.bar_changed = 0..0;
        self.is_new = true;
        Ok(())
    }

    pub fn area(&self) -> Rect {
        self.area
    }

    /// The number of rows that text has room in.
    pub fn rows(&self) -> usize {
        self.lines.len()
    }

    /// How many rows `text` needs in an area that is `width` pixels wide, but no more than
    /// `most`.  It is 0 when a character has no room.
    pub fn rows_needed(&self, text: &Text, width: usize, most: usize) -> usize {
        let wrap = Wrap { columns: self.columns(width), ..self.wrap };
        if wrap.columns == 0 { 0 } else { wrap.rows(text, Start::FIRST).take(most).count() }
    }

    /// The place that is shown first, as of the last update.
    pub fn origin(&self) -> usize {
        self.origin
    }

    /// The place that is to be in the first row.
    pub fn asked(&self) -> usize {
        self.asked
    }

    pub fn selection(&self) -> Range<usize> {
        self.selected.range.clone()
    }

    /// Keep the origin, the selection and what is swept at the text they are at, which was
    /// changed.  A change in the first row leaves the start of that row where it is, so what is
    /// typed there stays in the view.
    pub fn adjust(&mut self, change: Change) {
        if let Some(start) = &mut self.asked_row {
            if (*start..self.asked).contains(&change.at) {
                self.asked = *start;
            }
            *start = change.adjust(*start..*start).start;
        }
        self.asked = change.adjust(self.asked..self.asked).start;
        for span in [&mut self.selected, &mut self.swept] {
            span.range = change.adjust(span.range.clone());
        }
    }

    /// Select `range`, and show it in `ink`.
    pub fn select(&mut self, range: Range<usize>, ink: Ink) {
        self.selected.set(range, ink);
    }

    /// Show `range` in `ink`, over the selection, as while a button is held.  An empty one
    /// shows nothing.
    pub fn sweep(&mut self, range: Range<usize>, ink: Ink) {
        self.swept.set(range, ink);
    }

    /// Have an empty selection show as a caret, as it does at first, or not at all.
    pub fn show_caret(&mut self, has_caret: bool) {
        self.has_caret = has_caret;
    }

    /// Show the text from the row on that `at` is in.
    pub fn set_origin(&mut self, at: usize) {
        self.asked = at;
        self.asked_row = None;
    }

    /// Update the view, and if `at` isn't seen then, have its row a third from the top.
    pub fn show(&mut self, text: &Text, at: usize) {
        self.update(text);
        if !matches!(self.spot(text, at), Spot::At(..)) {
            self.asked = self.wrap.back(text, at, self.lines.len() / 3).at;
            self.update(text);
        }
    }

    /// Lay out the text as it is now, and find what must be drawn again.
    pub fn update(&mut self, text: &Text) {
        self.asked = text.floor(self.asked);
        let start = self.wrap.back(text, self.asked, 0);
        self.origin = start.at;
        self.asked_row = Some(start.at);
        let (selected, swept) = (&mut self.selected, &mut self.swept);
        selected.floor(text);
        swept.floor(text);
        let is_selected_new = take(&mut selected.is_ink_new);
        let is_swept_new = take(&mut swept.is_ink_new);
        let look = |at: usize| match () {
            _ if swept.range.contains(&at) => Look::Swept,
            _ if selected.range.contains(&at) => Look::Selected,
            _ => Look::Plain,
        };
        let is_look_new = |look| match look {
            Look::Swept => is_swept_new,
            Look::Selected => is_selected_new,
            Look::Plain => false,
        };
        let at_caret = selected.range.start;
        let has_caret = self.has_caret && selected.range.is_empty();
        let columns = self.wrap.columns;
        let mut caret = None;
        let mut next = Some(start);
        for (y, line) in self.lines.iter_mut().enumerate() {
            let cells = &mut self.cells[y * columns..][..columns];
            let mut set = |columns: Range<usize>, cell: Cell| {
                for column in columns {
                    if cells[column] != cell || is_look_new(cell.look) {
                        cells[column] = cell;
                        let x = column * WIDTH;
                        join(&mut line.changed, x..x + WIDTH);
                    }
                }
            };
            line.row = next.map(|start| {
                self.wrap.row(text, start, |at, c, columns| {
                    if at == at_caret {
                        caret = Some((y, columns.start * WIDTH));
                    }
                    set(columns, Cell { glyph: glyph(c), look: look(at) });
                })
            });
            next = line.row.and_then(|row| row.next);
            let width = line.row.map_or(0, |row| row.width);
            if line.row.is_some_and(|row| row.end == at_caret && row.has(at_caret)) {
                caret = Some((y, width * WIDTH));
            }
            let look = next.map_or(Look::Plain, |next| look(text.previous(next.at)));
            set(width..columns, Cell { look, ..BLANK });
        }
        self.move_caret(caret.filter(|_| has_caret));
        self.move_thumb(self.thumb(text));
    }

    fn move_caret(&mut self, caret: Option<(usize, usize)>) {
        if self.caret != caret {
            for (y, x) in [self.caret, caret].into_iter().flatten() {
                join(&mut self.lines[y].changed, x..x + CARET);
            }
            self.caret = caret;
        }
    }

    fn move_thumb(&mut self, thumb: Range<usize>) {
        let old = core::mem::replace(&mut self.thumb, thumb.clone());
        for (old, new) in [(old.start, thumb.start), (old.end, thumb.end)] {
            join(&mut self.bar_changed, old.min(new)..old.max(new));
        }
    }

    /// Where the thumb is: as far down as the bytes that are seen are in the text.
    fn thumb(&self, text: &Text) -> Range<usize> {
        let (height, len) = (self.area.height(), text.len());
        let last = self.lines.iter().rev().find_map(|line| line.row);
        let end = last.map_or(self.origin, |row| row.next.map_or(len, |next| next.at));
        let least = THUMB.min(height);
        let top = (height * self.origin).checked_div(len).unwrap_or(0).min(height - least);
        let bottom = if len == 0 { height } else { (height * end).div_ceil(len) };
        top..bottom.max(top + least)
    }

    /// The start of the row that is `rows` rows after the one that the origin was set to, or
    /// before it if that is negative.  It stops at the first row and the last.
    pub fn moved(&self, text: &Text, rows: isize) -> usize {
        let count = rows.unsigned_abs();
        if rows < 0 {
            return self.wrap.back(text, self.asked, count).at;
        }
        self.wrap.forward(text, self.wrap.back(text, self.asked, 0), count).at
    }

    /// The origin that a click in the scroll bar asks for, at the height `y` of the screen.
    /// The left button brings the row at the top down to the mouse, and the right one the row at
    /// the mouse to the top, each by one row at least.  For the middle one the bar stands for
    /// the whole text.
    pub fn scrolled(&self, text: &Text, button: Button, y: i32) -> usize {
        let y = distance(self.area.top, y);
        let rows = (y / HEIGHT).min(self.lines.len()).max(1) as isize;
        match button {
            Button::Left => self.moved(text, -rows),
            Button::Right => self.moved(text, rows),
            Button::Middle => {
                let height = self.area.height();
                let at = (text.len() * y.min(height)).checked_div(height).unwrap_or(0);
                self.wrap.back(text, at, 0).at
            }
        }
    }

    /// The place of the character at a point of the screen.  Right of a row it is its newline or
    /// the end of the text, or else its last character.  Left of the rows and above them it
    /// is as at their edge, and so it is below them, but the end of the text if that is seen.
    pub fn place(&self, text: &Text, x: i32, y: i32) -> usize {
        text.floor(self.place_in_rows(text, x, y))
    }

    /// The place, in the text as it was at the last update.
    fn place_in_rows(&self, text: &Text, x: i32, y: i32) -> usize {
        let column = distance(self.left(), x) / WIDTH;
        let y = distance(self.area.top, y) / HEIGHT;
        let rows = self.lines.iter().filter_map(|line| line.row);
        let Some(row) = rows.take(y.saturating_add(1)).last() else { return self.origin };
        let is_below =
            self.lines.get(y).is_none_or(|line| line.row.is_none()) && row.next.is_none();
        let is_end = row.next.is_none_or(|next| next.at > row.end);
        if is_below || (is_end && column >= row.width) {
            return row.end;
        }
        let mut place = row.start.at;
        self.wrap.row(text, row.start, |at, _, columns| {
            if columns.start <= column {
                place = at;
            }
        });
        place
    }

    /// Where the character at the place `at` is.
    pub fn spot(&self, text: &Text, at: usize) -> Spot {
        let at = text.floor(at);
        if at < self.origin {
            return Spot::Above;
        }
        let mut rows = self.lines.iter().map_while(|line| line.row).enumerate();
        let Some((y, row)) = rows.find(|(_, row)| row.has(at)) else { return Spot::Below };
        let mut column = row.width;
        self.wrap.row(text, row.start, |place, _, columns| {
            if place == at {
                column = columns.start;
            }
        });
        Spot::At(self.left() + (column * WIDTH) as i32, self.area.top + (y * HEIGHT) as i32)
    }

    /// The parts that must be drawn again, each of which is given once.
    pub fn damage(&mut self) -> impl Iterator<Item = Rect> {
        let (left, area) = (self.left(), self.area);
        let is_new = take(&mut self.is_new);
        let bar = take(&mut self.bar_changed);
        let bar = if self.colours.bar.is_some() { bar } else { 0..0 };
        let bar = Rect {
            right: area.right.min(area.left + BAR as i32),
            top: area.top + bar.start as i32,
            bottom: area.top + bar.end as i32,
            ..area
        };
        let rows = self.lines.iter_mut().zip(0..).map(move |(line, y)| {
            let changed = take(&mut line.changed);
            let top = area.top + y * HEIGHT as i32;
            Rect {
                left: left + changed.start as i32,
                top,
                right: left + changed.end as i32,
                bottom: top + HEIGHT as i32,
            }
        });
        let parts = core::iter::once(bar).chain(rows).filter(move |_| !is_new);
        is_new.then_some(area).into_iter().chain(parts).filter(|part| !part.is_empty())
    }

    /// Draw what is in `part`, and the rest of every character that is partly in it.
    pub fn draw(&self, part: Rect, surface: &mut impl Surface) {
        let part = part.and(&self.area);
        if part.is_empty() {
            return;
        }
        let Rect { left: start, top, right: end, .. } = self.area;
        let left = self.left();
        let columns = self.wrap.columns;
        let text_end = left + (columns * WIDTH) as i32;
        let first = distance(left, part.left) / WIDTH;
        let last = distance(left, part.right).div_ceil(WIDTH);
        let background = self.colours.text.background;
        for y in part.top..part.bottom {
            let row = surface.row(y as usize);
            let mut fill = |from: i32, to: i32, colour| {
                let from = from.max(part.left) as usize;
                let to = (to.min(part.right) as usize).min(row.len());
                if from < to {
                    row[from..to].fill(colour);
                }
            };
            let y = distance(top, y);
            if let Some(bar) = self.colours.bar {
                let colour = if self.thumb.contains(&y) { bar.thumb } else { bar.rest };
                fill(start, start + BAR as i32, colour);
                fill(start + BAR as i32, left, background);
            }
            let (line, y) = (y / HEIGHT, y % HEIGHT);
            let is_line = line < self.lines.len();
            fill(if is_line { text_end } else { left }, end, background);
            if !is_line || first > columns {
                continue;
            }
            let cells = &self.cells[line * columns..][first..last.clamp(first, columns)];
            let Some(row) = row.get_mut(left as usize + first * WIDTH..) else { continue };
            for (cell, pixels) in cells.iter().zip(row.as_chunks_mut::<WIDTH>().0) {
                let ink = match cell.look {
                    Look::Plain => self.colours.text,
                    Look::Selected => self.selected.ink,
                    Look::Swept => self.swept.ink,
                };
                let bits = font::row(cell.glyph, y);
                for (x, pixel) in pixels.iter_mut().enumerate() {
                    *pixel = if bits & (0x8000 >> x) != 0 { ink.text } else { ink.background };
                }
            }
            if let Some((_, x)) = self.caret.filter(|&(at, _)| at == line)
                && (first..last).contains(&(x / WIDTH))
                && let Some(pixels) = row.get_mut(x - first * WIDTH..x - first * WIDTH + CARET)
            {
                pixels.fill(self.colours.text.text);
            }
        }
    }

    /// Where the text begins.
    fn left(&self) -> i32 {
        self.area.left + self.margin() as i32
    }

    /// How many columns there are in an area of this width.
    fn columns(&self, width: usize) -> usize {
        width.saturating_sub(self.margin() + EDGE) / WIDTH
    }

    /// The pixels on the left that have no text.
    fn margin(&self) -> usize {
        if self.colours.bar.is_some() { BAR + GAP } else { 0 }
    }
}

/// Have `range` be the least that holds itself and `other`.
fn join(range: &mut Range<usize>, other: Range<usize>) {
    if Range::is_empty(range) {
        *range = other;
    } else if !other.is_empty() {
        *range = range.start.min(other.start)..range.end.max(other.end);
    }
}

/// The character of the font that shows `c`.
fn glyph(c: char) -> u8 {
    match c {
        '\t' => b' ',
        ' '..='~' | '\u{a0}'..='\u{ff}' => c as u8,
        _ => b'?',
    }
}
