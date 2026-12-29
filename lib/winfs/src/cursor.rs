//! The pictures that show where the mouse is: an arrow, whose tip points there, and a cross
//! around the place, while a window or a place for one is asked for.

use crate::area::Rect;

const WIDTH: usize = 14;
const HEIGHT: usize = 13;

/// `#` is the outline and `.` what is in it.
const ARROW: [&[u8; WIDTH]; HEIGHT] = [
    b"##            ",
    b"#.##          ",
    b"#...##        ",
    b"##....##      ",
    b" #......##    ",
    b" ##.......##  ",
    b"  #.........##",
    b"  ##.......## ",
    b"   #....###   ",
    b"   ##..##     ",
    b"    #..#      ",
    b"    ##.#      ",
    b"     ###      ",
];

const OUTLINE: u32 = 0xff00_0000;
const INSIDE: u32 = 0xffff_ffff;

/// How far the cross goes from the place, each way.
const REACH: i32 = 8;

#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub enum Shape {
    #[default]
    Arrow,
    Cross,
}

impl Shape {
    /// What the picture for the place `x`, `y` covers at most.
    pub fn area(self, x: i32, y: i32) -> Rect {
        match self {
            Shape::Arrow => Rect::new(x, y, WIDTH as i32, HEIGHT as i32),
            Shape::Cross => Rect::new(x - REACH, y - REACH, 2 * REACH + 1, 2 * REACH + 1),
        }
    }

    /// The colour at `x`, `y` from the place, where the picture covers what is behind it.
    pub fn pixel(self, x: i32, y: i32) -> Option<u32> {
        if self == Shape::Cross {
            let (near, far) = (x.abs().min(y.abs()), x.abs().max(y.abs()));
            let is_covered = near <= 1 && far <= REACH;
            return is_covered.then_some(if near == 0 && far < REACH { INSIDE } else { OUTLINE });
        }
        let row = ARROW.get(usize::try_from(y).ok()?)?;
        match row.get(usize::try_from(x).ok()?)? {
            b'#' => Some(OUTLINE),
            b'.' => Some(INSIDE),
            _ => None,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn each_shape_has_an_outline_all_around() {
        assert_eq!(Shape::Arrow.pixel(0, 0), Some(OUTLINE));
        assert_eq!(Shape::Cross.pixel(0, 0), Some(INSIDE));
        for shape in [Shape::Arrow, Shape::Cross] {
            let Rect { left, top, right, bottom } = shape.area(0, 0);
            let places = (top - 1..=bottom).flat_map(|y| (left - 1..=right).map(move |x| (x, y)));
            for (x, y) in places.filter(|&(x, y)| shape.pixel(x, y).is_some()) {
                assert!(shape.area(0, 0).has(x, y), "{shape:?} at {x}, {y}");
                let beside = [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)];
                let is_edge = beside.iter().any(|&(x, y)| shape.pixel(x, y).is_none());
                assert!(!is_edge || shape.pixel(x, y) == Some(OUTLINE), "{shape:?} at {x}, {y}");
            }
        }
    }
}
