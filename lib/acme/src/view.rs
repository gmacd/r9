//! A text in a rectangle of the screen, from a place in it on.
//!
//! # What is seen
//!
//! The view has whole rows of characters, wrapped at the right edge, and on its left the
//! scroll bar if it has one.  The row at the top starts at the origin.  Pixels that are left over
//! at the right and at the bottom, too few for a character, are background.  A view that has
//! no room for one character shows no text.  In a line of more than 16 KiB, a row also starts
//! after each 16 KiB, so that no more than that is looked through to find any row.
//!
//! Tab stops are 8 columns apart, and a tab ends at the right edge at the latest.  What the
//! font has no picture of is a `?`: a byte that is no part of a rune, a control character, and
//! any rune beyond Latin-1.
//!
//! A selected newline shows as the rest of its row.  The caret, which an empty selection
//! is shown as, is at the left edge of the character after it.  When that is a newline that has
//! no room in a full row, or the end of the text there, it is inside the right edge.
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

use crate::area::Rect;
use crate::wrap::{Row, STRETCH, Wrap};

/// The pixels of the scroll bar's width, and those between it and the text.
pub const BAR: usize = 12;
const GAP: usize = 4;

/// The least height of the scroll bar's thumb.
const THUMB: usize = 4;

/// The pixels of the caret's width.
const CARET: usize = 2;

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
    /// The row `y`, which is on the screen.
    fn row(&mut self, y: usize) -> &mut [u32];
}

/// What a column of a row shows.
#[derive(Clone, Copy, PartialEq, Eq)]
struct Cell {
    glyph: u8,
    is_selected: bool,
}

const BLANK: Cell = Cell { glyph: b' ', is_selected: false };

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
    origin: usize,
    selection: Range<usize>,
    ink: Ink,
    /// Whether `ink` is another than the selection was drawn with.
    is_ink_new: bool,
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
            wrap: Wrap { width: 0, stretch: STRETCH },
            lines: Vec::new(),
            cells: Vec::new(),
            origin: 0,
            selection: 0..0,
            ink: colours.text,
            is_ink_new: false,
            caret: None,
            thumb: 0..0,
            bar_changed: 0..0,
            is_new: false,
        }
    }

    /// Have the view fill `area`, which is all on the screen.  All of it is damaged then.
    /// Without memory for its characters the view stays as it was.  An area with no more rows
    /// and no more columns than one it had before needs no memory.
    pub fn resize(&mut self, area: Rect) -> Result<(), NoMemory> {
        let columns = area.width().saturating_sub(self.margin()) / WIDTH;
        let rows = if columns == 0 { 0 } else { area.height() / HEIGHT };
        self.lines.try_reserve_exact(rows.saturating_sub(self.lines.len()))?;
        self.cells.try_reserve_exact((rows * columns).saturating_sub(self.cells.len()))?;
        self.lines.clear();
        self.lines.resize(rows, Line::default());
        self.cells.clear();
        self.cells.resize(rows * columns, BLANK);
        self.area = area;
        self.wrap.width = columns * WIDTH;
        self.caret = None;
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

    /// The place that is shown first.
    pub fn origin(&self) -> usize {
        self.origin
    }

    pub fn selection(&self) -> Range<usize> {
        self.selection.clone()
    }

    /// Keep the origin and the selection at the text they are at, which was changed.
    pub fn adjust(&mut self, change: Change) {
        self.origin = change.adjust(self.origin..self.origin).start;
        self.selection = change.adjust(self.selection.clone());
    }

    /// Select `range`, and show it in `ink`.
    pub fn select(&mut self, range: Range<usize>, ink: Ink) {
        self.selection = range;
        self.is_ink_new |= self.ink != ink;
        self.ink = ink;
    }

    /// Show the text from the row on that `at` is in.
    pub fn set_origin(&mut self, at: usize) {
        self.origin = at;
    }

    /// Update the view, and if `at` isn't seen then, have its row a third from the top.
    pub fn show(&mut self, text: &Text, at: usize) {
        self.update(text);
        if !matches!(self.spot(text, at), Spot::At(..)) {
            self.origin = self.wrap.back(text, at, self.lines.len() / 3).at;
            self.update(text);
        }
    }

    /// Lay out the text as it is now, and find what must be drawn again.
    pub fn update(&mut self, text: &Text) {
        let start = self.wrap.back(text, self.origin, 0);
        self.origin = start.at;
        let from = text.floor(self.selection.start);
        self.selection = from..text.floor(self.selection.end).max(from);
        let columns = self.wrap.width / WIDTH;
        let is_ink_new = take(&mut self.is_ink_new);
        let mut caret = None;
        let mut next = Some(start);
        for (y, line) in self.lines.iter_mut().enumerate() {
            let cells = &mut self.cells[y * columns..][..columns];
            let mut set = |columns: Range<usize>, cell: Cell| {
                for column in columns {
                    if cells[column] != cell || (cell.is_selected && is_ink_new) {
                        cells[column] = cell;
                        let x = column * WIDTH;
                        join(&mut line.changed, x..x + WIDTH);
                    }
                }
            };
            line.row = next.map(|start| {
                self.wrap.row(text, start, |at, c, x| {
                    if at == from {
                        caret = Some((y, x.start));
                    }
                    let is_selected = self.selection.contains(&at);
                    set(x.start / WIDTH..x.end / WIDTH, Cell { glyph: glyph(c), is_selected });
                })
            });
            next = line.row.and_then(|row| row.next);
            let width = line.row.map_or(0, |row| row.width);
            if line.row.is_some_and(|row| row.end == from && row.has(from)) {
                caret = Some((y, width.min(self.wrap.width - CARET)));
            }
            let is_selected =
                next.is_some_and(|next| from < next.at && next.at <= self.selection.end);
            set(width / WIDTH..columns, Cell { is_selected, ..BLANK });
        }
        self.set_caret(caret.filter(|_| self.selection.is_empty()));
        self.set_thumb(self.thumb(text));
    }

    fn set_caret(&mut self, caret: Option<(usize, usize)>) {
        if self.caret != caret {
            for (y, x) in [self.caret, caret].into_iter().flatten() {
                join(&mut self.lines[y].changed, x..x + CARET);
            }
            self.caret = caret;
        }
    }

    fn set_thumb(&mut self, thumb: Range<usize>) {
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

    /// The start of the row that is `rows` rows after the one at the origin, or before it
    /// if that is negative.  It stops at the first row and the last.
    pub fn moved(&self, text: &Text, rows: isize) -> usize {
        let count = rows.unsigned_abs();
        if rows < 0 {
            return self.wrap.back(text, self.origin, count).at;
        }
        self.wrap.forward(text, self.wrap.back(text, self.origin, 0), count).at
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
        let (x, y) = (distance(self.left(), x), distance(self.area.top, y) / HEIGHT);
        let rows = self.lines.iter().filter_map(|line| line.row);
        let Some(row) = rows.take(y.saturating_add(1)).last() else { return self.origin };
        let is_below =
            self.lines.get(y).is_none_or(|line| line.row.is_none()) && row.next.is_none();
        let is_end = row.next.is_none_or(|next| next.at > row.end);
        if is_below || (is_end && x >= row.width) {
            return row.end;
        }
        let mut place = row.start.at;
        self.wrap.row(text, row.start, |at, _, pixels| {
            if pixels.start <= x {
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
        let mut x = row.width;
        self.wrap.row(text, row.start, |place, _, pixels| {
            if place == at {
                x = pixels.start;
            }
        });
        Spot::At(self.left() + x as i32, self.area.top + (y * HEIGHT) as i32)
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
        let columns = self.wrap.width / WIDTH;
        let first = distance(left, part.left) / WIDTH;
        let last = distance(left, part.right).div_ceil(WIDTH).min(columns);
        let background = self.colours.text.background;
        for y in part.top..part.bottom {
            let row = surface.row(y as usize);
            let mut fill = |from: i32, to: i32, colour| {
                let (from, to) = (from.max(part.left), to.min(part.right));
                if from < to {
                    row[from as usize..to as usize].fill(colour);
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
            fill(if is_line { left + self.wrap.width as i32 } else { left }, end, background);
            if !is_line || first >= last {
                continue;
            }
            let cells = &self.cells[line * columns..][first..last];
            let row = &mut row[left as usize..];
            let (columns, _) = row[first * WIDTH..].as_chunks_mut::<WIDTH>();
            for (cell, pixels) in cells.iter().zip(columns) {
                let ink = if cell.is_selected { self.ink } else { self.colours.text };
                let bits = font::row(cell.glyph, y);
                for (x, pixel) in pixels.iter_mut().enumerate() {
                    *pixel = if bits & (0x8000 >> x) != 0 { ink.text } else { ink.background };
                }
            }
            if let Some((_, x)) = self.caret.filter(|&(at, _)| at == line)
                && (first..last).contains(&(x / WIDTH))
            {
                row[x..x + CARET].fill(self.colours.text.text);
            }
        }
    }

    /// Where the text begins.
    fn left(&self) -> i32 {
        self.area.left + self.margin() as i32
    }

    /// The pixels on the left that have no text.
    fn margin(&self) -> usize {
        if self.colours.bar.is_some() { BAR + GAP } else { 0 }
    }
}

/// How far `to` is after `from`, or 0 when it is before.
fn distance(from: i32, to: i32) -> usize {
    usize::try_from(i64::from(to) - i64::from(from)).unwrap_or(0)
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
