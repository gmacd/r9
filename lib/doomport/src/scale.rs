//! Where the game's picture goes on the screen.

use alloc::vec::Vec;
use core::ops::Range;

use crate::{HEIGHT, WIDTH};

pub const BLACK: u32 = 0xff00_0000;

/// The picture in the middle of a screen, each of its pixels `across` wide and `down` high.
/// The game was made for pixels that are 6 to 5 higher than wide, so this is as near that as
/// whole numbers allow.
#[derive(Clone, Copy, Debug)]
pub struct Place {
    across: usize,
    down: usize,
    left: usize,
    top: usize,
}

impl Place {
    /// That of a picture that is not shown.
    pub const NOWHERE: Place = Place { across: 0, down: 0, left: 0, top: 0 };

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

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_picture_is_as_large_as_fits_and_in_the_middle() {
        for (screen, size, corner) in [
            ((320, 200), (320, 200), (0, 0)),
            ((640, 480), (640, 400), (0, 40)),
            ((1024, 768), (960, 600), (32, 84)),
            ((1920, 1080), (1280, 1000), (320, 40)),
        ] {
            let place = Place::new(screen.0, screen.1).unwrap();
            let height = place.rows(HEIGHT - 1).end - place.rows(0).start;
            assert_eq!((place.width(), height), size, "{screen:?}");
            assert_eq!((place.columns().start, place.rows(0).start), corner, "{screen:?}");
        }
        assert!(Place::new(319, 200).is_none() && Place::new(320, 199).is_none());
    }

    #[test]
    fn rows_follow_each_other_inside_every_screen() {
        for (width, height) in
            (320..2600).step_by(53).flat_map(|w| (200..1600).map(move |h| (w, h)))
        {
            let place = Place::new(width, height).unwrap();
            assert!(place.columns().end <= width && place.rows(HEIGHT - 1).end <= height);
            assert!((1..HEIGHT).all(|i| place.rows(i - 1).end == place.rows(i).start));
        }
    }

    #[test]
    fn a_line_is_widened() {
        let place = Place::new(640, 480).unwrap();
        let mut row = vec![7];
        place.widen(&[1, 2], &mut row);
        assert_eq!(row, [1, 1, 2, 2].map(|pixel| pixel | BLACK));
    }

    #[test]
    fn a_picture_without_a_place_takes_no_pixel() {
        assert!(Place::new(WIDTH - 1, HEIGHT).is_none() && Place::new(WIDTH, HEIGHT - 1).is_none());
        let mut row = vec![1; 3];
        Place::NOWHERE.widen(&[0; WIDTH], &mut row);
        assert!(row.is_empty() && Place::NOWHERE.columns().is_empty());
        assert!((0..HEIGHT).all(|i| Place::NOWHERE.rows(i).is_empty()));
    }
}
