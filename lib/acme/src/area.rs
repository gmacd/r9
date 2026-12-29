//! Rectangles of the screen.

/// The pixels from `left` to before `right`, in the rows from `top` to before `bottom`.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Rect {
    pub left: i32,
    pub top: i32,
    pub right: i32,
    pub bottom: i32,
}

impl Rect {
    pub const fn is_empty(&self) -> bool {
        self.left >= self.right || self.top >= self.bottom
    }

    pub fn width(&self) -> usize {
        distance(self.left, self.right)
    }

    pub fn height(&self) -> usize {
        distance(self.top, self.bottom)
    }

    /// What is in both, which may be empty.
    pub fn and(&self, other: &Rect) -> Rect {
        Rect {
            left: self.left.max(other.left),
            top: self.top.max(other.top),
            right: self.right.min(other.right),
            bottom: self.bottom.min(other.bottom),
        }
    }
}

/// How far `to` is after `from`, or 0 when it is before.
pub fn distance(from: i32, to: i32) -> usize {
    usize::try_from(i64::from(to) - i64::from(from)).unwrap_or(0)
}
