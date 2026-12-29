//! Rectangles of the screen, and the list of those that changed.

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

    /// Whether the pixel at `x`, `y` is in this.
    pub fn has(&self, x: i32, y: i32) -> bool {
        (self.left..self.right).contains(&x) && (self.top..self.bottom).contains(&y)
    }

    /// The smallest that holds both, neither of which is empty.
    pub fn around(&self, other: &Rect) -> Rect {
        Rect {
            left: self.left.min(other.left),
            top: self.top.min(other.top),
            right: self.right.max(other.right),
            bottom: self.bottom.max(other.bottom),
        }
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

/// The most rectangles a [`Damage`] holds.
const MOST: usize = 16;

/// Rectangles that hold every pixel that changed, and maybe others.
#[derive(Clone, Copy, Debug, Default)]
pub struct Damage {
    areas: [Rect; MOST],
    len: usize,
}

impl Damage {
    /// Add `area`.  When the list is full, it is joined with the one that grows least.
    pub fn add(&mut self, area: Rect) {
        let mut area = area;
        while !area.is_empty() && !self.areas().iter().any(|held| held.and(&area) == area) {
            if self.len < MOST {
                self.areas[self.len] = area;
                self.len += 1;
                return;
            }
            let growth = |held: &Rect| size(&held.around(&area)) - size(held);
            let Some(at) = (0..MOST).min_by_key(|&at| growth(&self.areas[at])) else { return };
            area = self.areas[at].around(&area);
            self.len -= 1;
            self.areas.swap(at, self.len);
        }
    }

    pub fn areas(&self) -> &[Rect] {
        &self.areas[..self.len]
    }

    pub fn is_empty(&self) -> bool {
        self.len == 0
    }
}

/// The number of pixels.
fn size(area: &Rect) -> usize {
    area.width() * area.height()
}
