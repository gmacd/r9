//! Where the game's picture goes on the screen.

use alloc::vec::Vec;
use core::ops::Range;

use crate::{HEIGHT, WIDTH};

pub const BLACK: u32 = 0xff00_0000;

/// The picture in the middle of a screen, each of its pixels `across` wide and `down` high.
/// The game was made for pixels that are 6 to 5 higher than wide, so this is as near that as
/// whole numbers allow.
#[derive(Clone, Copy)]
pub struct Place {
    across: usize,
    down: usize,
    left: usize,
    top: usize,
}

impl Place {
    /// The largest that fits, if the screen has room for any.
    pub fn new(width: usize, height: usize) -> Option<Place> {
        let (most_across, most_down) = (width / WIDTH, height / HEIGHT);
        if most_across == 0 || most_down == 0 {
            return None;
        }
        let across = ((most_down * 10 + 6) / 12).clamp(1, most_across);
        let down = ((across * 12 + 5) / 10).min(most_down);
        let left = (width - across * WIDTH) / 2;
        let top = (height - down * HEIGHT) / 2;
        Some(Place { across, down, left, top })
    }

    pub fn width(&self) -> usize {
        self.across * WIDTH
    }

    pub fn columns(&self) -> Range<usize> {
        self.left..self.left + self.width()
    }

    /// The screen's rows that show the picture's row `i`.
    pub fn rows(&self, i: usize) -> Range<usize> {
        let start = self.top + i * self.down;
        start..start + self.down
    }

    /// Make `row` the screen's version of `line`.
    pub fn widen(&self, line: &[u32], row: &mut Vec<u32>) {
        row.clear();
        for pixel in line {
            row.extend(core::iter::repeat_n(pixel | BLACK, self.across));
        }
    }
}
