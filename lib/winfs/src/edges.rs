//! The edges of a window: which of them the mouse is at, and where they go with it.

use crate::area::Rect;
use crate::desk::{BORDER, SIDE_MAX, SIDE_MIN};

/// How far beside a window its edge can still be held, as the border is narrow.
pub(crate) const REACH: i32 = 4;

/// How far along an edge from its end the corner goes.
const CORNER: i32 = 16;

/// An edge of a window, or two that meet in a corner.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) struct Edges {
    across: Option<End>,
    down: Option<End>,
}

/// The left or the right edge, or the top or the bottom one.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
enum End {
    First,
    Last,
}

impl Edges {
    /// Those at `x`, `y` of a window that covers `outside`, if the place is on the border or beside
    /// the window.  The border above a title that is at the top of the screen counts as the title,
    /// which can then be clicked with the mouse as far up as it goes.
    pub fn at(outside: &Rect, x: i32, y: i32) -> Option<Edges> {
        let Rect { left, top, right, bottom } = *outside;
        let within = |y, reach| Edges {
            across: End::near(x, left, right, reach),
            down: End::near(y, top, bottom, reach),
        };
        let below = if top > 0 { y } else { y.max(top + BORDER) };
        let is_edge = within(below, BORDER) != Edges { across: None, down: None };
        is_edge.then(|| within(y, CORNER))
    }

    /// What a window whose picture is at `area` has when the mouse has moved them by `by`.
    pub fn moved(self, area: &Rect, by: (i32, i32)) -> Rect {
        let (left, right) = End::moved(self.across, (area.left, area.right), by.0);
        let (top, bottom) = End::moved(self.down, (area.top, area.bottom), by.1);
        Rect { left, top, right, bottom }
    }
}

impl End {
    /// The end of `start..end` that `at` is no further than `reach` inside of, or beyond.
    fn near(at: i32, start: i32, end: i32, reach: i32) -> Option<End> {
        let (from_start, from_end) = (at - start, end - 1 - at);
        if from_start.min(from_end) >= reach {
            None
        } else if from_start <= from_end {
            Some(End::First)
        } else {
            Some(End::Last)
        }
    }

    fn moved(end: Option<End>, (from, to): (i32, i32), by: i32) -> (i32, i32) {
        match end {
            None => (from, to),
            Some(End::First) => ((from + by).clamp(to - SIDE_MAX, to - SIDE_MIN), to),
            Some(End::Last) => (from, (to + by).clamp(from + SIDE_MIN, from + SIDE_MAX)),
        }
    }
}
