//! What is drawn above all windows: the cursor, and the outline of a place that is chosen.

use crate::area::Rect;
use crate::cursor::Shape;
use crate::desk::Surface;

/// The pixels that the outline is wide, and its colour.
const LINE: i32 = 2;
const OUTLINE: u32 = 0xffe0_4040;

#[derive(Clone, Copy, PartialEq, Eq, Default)]
pub(crate) struct Overlay {
    /// Where the mouse is, if it is known.
    pub cursor: Option<(i32, i32)>,
    pub shape: Shape,
    /// The outline is drawn along the inside of this.
    pub outline: Option<Rect>,
}

impl Overlay {
    /// What it covers at most.
    pub fn areas(self) -> impl Iterator<Item = Rect> {
        self.cursor.map(|(x, y)| self.shape.area(x, y)).into_iter().chain(self.lines())
    }

    fn lines(self) -> impl Iterator<Item = Rect> {
        self.outline.into_iter().flat_map(|all| {
            let Rect { left, top, right, bottom } = all;
            [
                Rect { bottom: top + LINE, ..all },
                Rect { top: bottom - LINE, ..all },
                Rect { right: left + LINE, ..all },
                Rect { left: right - LINE, ..all },
            ]
            .map(|line| line.and(&all))
        })
    }

    /// Draw what is in `part`, which is on the screen.
    pub fn draw(self, part: &Rect, surface: &mut impl Surface) {
        for line in self.lines().map(|line| line.and(part)).filter(|line| !line.is_empty()) {
            for y in line.top..line.bottom {
                surface.row(y as usize)[line.left as usize..line.right as usize].fill(OUTLINE);
            }
        }
        let Some((left, top)) = self.cursor else { return };
        let part = self.shape.area(left, top).and(part);
        for y in part.top..part.bottom {
            let row = surface.row(y as usize);
            for x in part.left..part.right {
                if let Some(pixel) = self.shape.pixel(x - left, y - top) {
                    row[x as usize] = pixel;
                }
            }
        }
    }
}
