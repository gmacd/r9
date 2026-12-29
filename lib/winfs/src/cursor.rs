//! The arrow that shows where the mouse is, which its tip points at.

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

/// What the arrow with its tip at `x`, `y` covers at most.
pub fn area(x: i32, y: i32) -> Rect {
    Rect::new(x, y, WIDTH as i32, HEIGHT as i32)
}

/// The colour of the arrow at `x`, `y` from its tip, where it covers what is behind it.
pub fn pixel(x: i32, y: i32) -> Option<u32> {
    let row = ARROW.get(usize::try_from(y).ok()?)?;
    match row.get(usize::try_from(x).ok()?)? {
        b'#' => Some(OUTLINE),
        b'.' => Some(INSIDE),
        _ => None,
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_arrow_has_an_outline_all_around() {
        assert_eq!(pixel(0, 0), Some(OUTLINE));
        let Rect { left, top, right, bottom } = area(0, 0);
        let places = (top..bottom).flat_map(|y| (left..right).map(move |x| (x, y)));
        for (x, y) in places.filter(|&(x, y)| pixel(x, y) == Some(INSIDE)) {
            for (beside_x, beside_y) in [(x - 1, y), (x + 1, y), (x, y - 1), (x, y + 1)] {
                assert!(pixel(beside_x, beside_y).is_some(), "at {x}, {y}");
            }
        }
    }
}
