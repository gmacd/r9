//! The scroll bar.

use core::ops::Range;

use crate::text::{PAPER, Text};

/// The colours of the bar, and of the part of it that stands for what is in view.
const BAR: u32 = 0xff40_4850;
const VIEW: u32 = 0xffa8_b0b8;

/// The least columns of characters of a window that has a bar.
const COLUMNS_MIN: usize = 4;

/// The least pixels of the part for the view.
const VIEW_MIN: usize = 6;

/// The bar of a window.
pub struct Bar {
    /// Its columns of pixels, of which the last has the background of the text, or 0 when there is
    /// none.
    width: usize,
    /// The part for the view when the bar was last asked whether it changed.
    last: Range<usize>,
}

impl Bar {
    /// That of a window of `width` pixels.
    pub fn new(width: usize) -> Bar {
        let has_room = width >= COLUMNS_MIN * font::WIDTH;
        Bar { width: if has_room { font::WIDTH } else { 0 }, last: 0..0 }
    }

    pub fn width(&self) -> usize {
        self.width
    }

    /// Whether the bar for `text` looks other than at the last call.
    pub fn is_changed(&mut self, text: &Text) -> bool {
        let (_, view) = view_of(text);
        self.width > 0 && core::mem::replace(&mut self.last, view.clone()) != view
    }

    /// Put the pixels of the row `y` of the window, from the column `left` of the bar for `text`
    /// on, in `to`.
    pub fn pixels(&self, text: &Text, left: usize, y: usize, to: &mut [u32]) {
        to.fill(PAPER);
        let end = self.width.saturating_sub(left + 1).min(to.len());
        let (height, view) = view_of(text);
        if y < height {
            to[..end].fill(if view.contains(&y) { VIEW } else { BAR });
        }
    }
}

/// How many rows of pixels the bar for `text` has, and which of them are for the view.
fn view_of(text: &Text) -> (usize, Range<usize>) {
    let (top, rows_seen, rows) = text.view();
    let (height, all) = (rows_seen * font::HEIGHT, rows.max(rows_seen));
    let end = ((top + rows_seen) * height).div_ceil(all).clamp(VIEW_MIN, height);
    (height, (top * height / all).min(end - VIEW_MIN)..end)
}
