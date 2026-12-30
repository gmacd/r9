//! The characters of a window as rows, the cursor, and the rows that are to be seen.
//!
//! Only the last row changes, unless the view gets another size.  Those before it are whole, and all but the ones that a newline
//! ends fill the width.  So a character costs the same however much text there is.

use alloc::collections::VecDeque;
#[cfg(test)]
use alloc::string::String;
use core::ops::Range;

mod select;

/// The most characters that are kept, the newlines among them.  When there are more the first
/// row goes.
pub const KEPT: usize = 256 * 1024;

/// The most columns.
const COLUMNS_MAX: usize = 1024;

/// How far apart the stops of the tabs are.
const TAB: usize = 8;

/// The colours of the text, and of what is behind it.  Under the cursor they are swapped.
pub const INK: u32 = 0xffff_ffff;
pub const PAPER: u32 = 0xff00_0000;

/// What is behind the text that is selected.
pub const SELECTED: u32 = 0xff30_5888;

/// A rectangle of cells, in columns and rows of the view.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Cells {
    pub columns: Range<usize>,
    pub rows: Range<usize>,
}

impl Cells {
    /// The least that holds both.
    pub(crate) fn around(&self, other: &Cells) -> Cells {
        let join = |a: &Range<usize>, b: &Range<usize>| a.start.min(b.start)..a.end.max(b.end);
        Cells { columns: join(&self.columns, &other.columns), rows: join(&self.rows, &other.rows) }
    }
}

/// Characters as rows, and a view of them.
pub struct Text {
    /// The size of the view, in cells.
    columns: usize,
    height: usize,
    /// Characters of Latin-1, tabs, and the newlines that end rows.
    chars: VecDeque<u8>,
    /// How many characters went before the first of `chars`, and before each row's first.
    /// They wrap around.
    base: u32,
    rows: VecDeque<u32>,
    /// The columns that the last row takes, whether there is a tab in it, and the one that the
    /// cursor is before.  With a tab, that is the end.
    width: usize,
    has_tab: bool,
    column: usize,
    /// The first row of the view, and whether that is to follow the end.
    top: usize,
    is_following: bool,
    /// Where the selection was begun and where it ends, as places before the characters of `chars`.
    selection: (usize, usize),
    /// What changed since it was last asked for, and the cell the cursor had then.
    changed: Option<Cells>,
    last_cursor: Option<(usize, usize)>,
}

impl Text {
    /// No text, for a view of `columns` by `height` cells, or one where there is none.
    pub fn new(columns: usize, height: usize) -> Text {
        Text {
            columns: columns.clamp(1, COLUMNS_MAX),
            height: height.max(1),
            chars: VecDeque::new(),
            base: 0,
            rows: VecDeque::from([0]),
            width: 0,
            has_tab: false,
            column: 0,
            top: 0,
            is_following: true,
            selection: (0, 0),
            changed: None,
            last_cursor: None,
        }
    }

    /// Have the view be of `columns` by `height` cells, and wrap all rows anew.
    ///
    /// The character that the view began with is in its first row again, unless it follows the
    /// end.  The cursor stays before the character that it was before.  Where that is above the
    /// last row now, it goes to the start of that.
    pub fn resize(&mut self, columns: usize, height: usize) {
        let first = self.row(self.top).start;
        let after_cursor = self.width - self.column;
        (self.columns, self.height) = (columns.clamp(1, COLUMNS_MAX), height.max(1));
        self.wrap();
        self.measure();
        let is_at = |start: &u32| start.wrapping_sub(self.base) as usize <= first;
        self.top = self.rows.partition_point(is_at) - 1;
        if after_cursor > 0 {
            self.spread_tabs();
            self.column = self.width.saturating_sub(after_cursor);
        }
        self.settle();
        self.is_following |= self.top == self.end();
        self.mark_all();
        self.last_cursor = None;
    }

    /// Find where each row starts.
    fn wrap(&mut self) {
        let mut rows = core::mem::take(&mut self.rows);
        rows.clear();
        rows.push_back(self.base);
        let mut column = 0;
        for (at, &c) in (0..).zip(&self.chars) {
            let here = self.base.wrapping_add(at);
            if c == b'\n' {
                rows.push_back(here.wrapping_add(1));
                column = 0;
                continue;
            }
            if column == self.columns {
                rows.push_back(here);
                column = 0;
            }
            column = self.after(column, c);
        }
        self.rows = rows;
    }

    /// Add `c` at the cursor.
    pub fn put(&mut self, c: char) {
        match c {
            '\n' => {
                self.push(b'\n');
                self.start_row();
            }
            '\r' => {
                self.spread_tabs();
                self.column = 0;
            }
            '\x08' => {
                self.spread_tabs();
                self.column = self.column.saturating_sub(1);
            }
            '\t' if self.column < self.width => {
                let stop = self.stop_after(self.column);
                self.column = stop.min(self.width);
                (self.column..stop).for_each(|_| self.set(b' '));
            }
            '\t' => self.set(b'\t'),
            c if c.is_control() => {}
            c => self.set(u8::try_from(c).unwrap_or(b'?')),
        }
    }

    /// Put `c`, which is no newline, in the cell at the cursor and go on to the next.
    fn set(&mut self, c: u8) {
        if self.column == self.columns {
            self.start_row();
        }
        let from = self.column;
        if from < self.width {
            let at = self.row(self.last()).start + from;
            self.chars[at] = c;
            self.column += 1;
        } else {
            self.push(c);
            self.has_tab |= c == b'\t';
            self.width = self.after(from, c);
            self.column = self.width;
        }
        self.mark(from..self.column);
    }

    /// Whether what is put comes after all the text.
    pub fn is_at_end(&self) -> bool {
        self.column == self.width
    }

    /// Take `columns` columns before the cursor away, or as many as there are up to the last
    /// newline.
    pub fn rub_out(&mut self, columns: usize) {
        for _ in 0..columns {
            if self.column == self.width {
                self.pop();
            } else if let Some(column) = self.column.checked_sub(1) {
                self.column = column;
                self.set(b' ');
                self.column = column;
            }
        }
    }

    /// Take the last character away, unless it is a newline.
    fn pop(&mut self) {
        if self.chars.back().is_none_or(|&c| c == b'\n') {
            return;
        }
        self.chars.pop_back();
        let len = self.chars.len();
        self.selection = (self.selection.0.min(len), self.selection.1.min(len));
        let was = self.width;
        self.measure();
        self.mark(self.width..was);
        let is_whole = self.chars.back().is_none_or(|&c| c == b'\n');
        if self.width == 0 && !is_whole {
            self.rows.pop_back();
            self.measure();
            self.settle();
        }
    }

    /// Set the width of the last row, and put the cursor at its end.
    fn measure(&mut self) {
        let row = self.chars.range(self.row(self.last()));
        self.has_tab = row.clone().any(|&c| c == b'\t');
        self.width = row.fold(0, |column, &c| self.after(column, c));
        self.column = self.width;
    }

    /// Have spaces in place of the tabs in the last row, so that each of its cells has a
    /// character.
    fn spread_tabs(&mut self) {
        if !core::mem::take(&mut self.has_tab) {
            return;
        }
        let start = self.row(self.last()).start;
        let spread = |place: usize| {
            let before = self.chars.range(start.min(place)..place);
            place.min(start) + before.fold(0, |column, &c| self.after(column, c))
        };
        self.selection = (spread(self.selection.0), spread(self.selection.1));
        let row = self.chars.split_off(start);
        let mut column = 0;
        for c in row {
            let end = self.after(column, c);
            (column..end).for_each(|_| self.push(if c == b'\t' { b' ' } else { c }));
            column = end;
        }
    }

    /// The column after `c`, which starts at `column`.
    fn after(&self, column: usize, c: u8) -> usize {
        if c == b'\t' { self.stop_after(column) } else { column + 1 }
    }

    fn stop_after(&self, column: usize) -> usize {
        ((column / TAB + 1) * TAB).min(self.columns)
    }

    fn push(&mut self, c: u8) {
        if self.chars.len() == KEPT {
            self.drop_row();
        }
        self.chars.push_back(c);
    }

    fn start_row(&mut self) {
        if self.rows.len() == KEPT {
            self.drop_row();
        }
        self.rows.push_back(self.base.wrapping_add(self.chars.len() as u32));
        (self.width, self.has_tab, self.column) = (0, false, 0);
        self.settle();
    }

    /// Forget the first row, which is not the last one.
    fn drop_row(&mut self) {
        let first = self.row(0);
        let (from, to) = self.selection;
        self.selection = (from.saturating_sub(first.end), to.saturating_sub(first.end));
        self.chars.drain(first);
        self.rows.pop_front();
        self.base = self.rows[0];
        match self.top.checked_sub(1) {
            Some(top) => self.top = top,
            None => self.mark_all(),
        }
    }

    /// The last row.
    fn last(&self) -> usize {
        self.rows.len() - 1
    }

    /// Where the characters of `row` are.
    fn row(&self, row: usize) -> Range<usize> {
        let start = |start: &u32| start.wrapping_sub(self.base) as usize;
        start(&self.rows[row])..self.rows.get(row + 1).map_or(self.chars.len(), start)
    }

    /// The first row of a view of the end.
    fn end(&self) -> usize {
        self.rows.len().saturating_sub(self.height)
    }

    /// Have the view be where it is to be.
    fn settle(&mut self) {
        let end = self.end();
        self.look_at(if self.is_following { end } else { self.top.min(end) });
    }

    fn look_at(&mut self, top: usize) {
        if self.top != top {
            self.top = top;
            self.mark_all();
        }
    }

    /// Have the view follow the end.
    pub fn follow(&mut self) {
        self.is_following = true;
        self.settle();
    }

    /// Move the view by `rows`, down or, when negative, up.
    pub fn scroll(&mut self, rows: isize) {
        self.look_at(self.top.saturating_add_signed(rows).min(self.end()));
        self.is_following = self.top == self.end();
    }

    /// The cell with the cursor, when that is in the view.
    fn cursor(&self) -> Option<(usize, usize)> {
        let row = self.last().checked_sub(self.top).filter(|&row| row < self.height)?;
        Some((self.column.min(self.columns - 1), row))
    }

    /// Say that `columns` of the last row changed.
    fn mark(&mut self, columns: Range<usize>) {
        if let Some((_, row)) = self.cursor()
            && !columns.is_empty()
        {
            self.mark_cells(Cells { columns, rows: row..row + 1 });
        }
    }

    fn mark_all(&mut self) {
        self.changed = Some(Cells { columns: 0..self.columns, rows: 0..self.height });
    }

    fn mark_cells(&mut self, cells: Cells) {
        self.changed = Some(match &self.changed {
            Some(changed) => changed.around(&cells),
            None => cells,
        });
    }

    /// The cells that hold all that has changed since the last call.
    pub fn take_change(&mut self) -> Option<Cells> {
        let cursor = self.cursor();
        if self.last_cursor != cursor {
            let both = [core::mem::replace(&mut self.last_cursor, cursor), cursor];
            for (column, row) in both.into_iter().flatten() {
                self.mark_cells(Cells { columns: column..column + 1, rows: row..row + 1 });
            }
        }
        self.changed.take()
    }

    /// Put the pixels of the row `y` of the view, from the column `left` on, in `to`.
    pub fn pixels(&self, left: usize, y: usize, to: &mut [u32]) {
        to.fill(PAPER);
        let (row, line) = (y / font::HEIGHT, y % font::HEIGHT);
        if row >= self.height || self.top + row >= self.rows.len() {
            return;
        }
        let cursor = self.cursor().filter(|&(_, at)| at == row).map(|(column, _)| column);
        let right = left + to.len();
        let mut fill = |cells: Range<usize>, color: u32| {
            let at = |column: usize| (column * font::WIDTH).clamp(left, right) - left;
            to[at(cells.start)..at(cells.end)].fill(color);
        };
        let selected = self.selected();
        let chars = self.row(self.top + row);
        let mut column = 0;
        for (place, &c) in chars.clone().zip(self.chars.range(chars.clone())) {
            if column * font::WIDTH >= right {
                break;
            }
            let end = if c == b'\n' { self.columns } else { self.after(column, c) };
            if selected.contains(&place) {
                fill(column..end, SELECTED);
            }
            column = end;
        }
        if let Some(cursor) = cursor {
            fill(cursor..cursor + 1, INK);
        }
        let mut column = 0;
        for &c in self.chars.range(chars).filter(|&&c| c != b'\n') {
            let x = column * font::WIDTH;
            if x >= right {
                return;
            }
            if c != b'\t' {
                let ink = if cursor == Some(column) { PAPER } else { INK };
                let bits = font::row(c, line);
                for x in (x..x + font::WIDTH).filter(|at| bits & (0x8000 >> (at - x)) != 0) {
                    if let Some(pixel) = x.checked_sub(left).and_then(|at| to.get_mut(at)) {
                        *pixel = ink;
                    }
                }
            }
            column = self.after(column, c);
        }
    }
}

#[cfg(test)]
impl Text {
    /// Have `base` characters have gone before the text, which is empty.
    pub fn start_at(&mut self, base: u32) {
        (self.base, self.rows[0]) = (base, base);
    }

    /// What the row `row` of the view says, with spaces for a tab.
    pub fn seen(&self, row: usize) -> String {
        let mut text = String::new();
        let row = self.top + row;
        let chars = if row < self.rows.len() { self.row(row) } else { 0..0 };
        for &c in self.chars.range(chars).filter(|&&c| c != b'\n') {
            let column = text.chars().count();
            let blank = if c == b'\t' { ' ' } else { char::from(c) };
            text.extend((column..self.after(column, c)).map(|_| blank));
        }
        text
    }

    /// The characters and the rows that there are.
    pub fn sizes(&self) -> (usize, usize) {
        (self.chars.len(), self.rows.len())
    }
}
