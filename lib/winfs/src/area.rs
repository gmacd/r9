//! Rectangles of the screen, and the list of those that changed.

use alloc::vec::Vec;

/// The pixels from `left` to before `right`, in the rows from `top` to before `bottom`.
/// They need not be on the screen.
#[derive(Clone, Copy, PartialEq, Eq, Debug, Default)]
pub struct Rect {
    pub left: i32,
    pub top: i32,
    pub right: i32,
    pub bottom: i32,
}

impl Rect {
    pub const fn new(left: i32, top: i32, width: i32, height: i32) -> Rect {
        Rect { left, top, right: left + width, bottom: top + height }
    }

    /// The one with these sides, unless one is negative or an end is no number.
    pub fn checked(left: i32, top: i32, width: i32, height: i32) -> Option<Rect> {
        let (right, bottom) = (left.checked_add(width)?, top.checked_add(height)?);
        (width >= 0 && height >= 0).then_some(Rect { left, top, right, bottom })
    }

    pub const fn is_empty(&self) -> bool {
        self.left >= self.right || self.top >= self.bottom
    }

    pub const fn width(&self) -> i32 {
        self.right - self.left
    }

    pub const fn height(&self) -> i32 {
        self.bottom - self.top
    }

    /// The one with a corner in the pixel `from` and the opposite one in the pixel `to`.
    pub fn between(from: (i32, i32), to: (i32, i32)) -> Rect {
        Rect {
            left: from.0.min(to.0),
            top: from.1.min(to.1),
            right: from.0.max(to.0) + 1,
            bottom: from.1.max(to.1) + 1,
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

    /// The smallest that holds both, neither of which is empty.
    pub fn around(&self, other: &Rect) -> Rect {
        Rect {
            left: self.left.min(other.left),
            top: self.top.min(other.top),
            right: self.right.max(other.right),
            bottom: self.bottom.max(other.bottom),
        }
    }

    /// Whether all of `other`, which is not empty, is in this.
    pub fn holds(&self, other: &Rect) -> bool {
        self.and(other) == *other
    }

    /// Whether the pixel at `x`, `y` is in this.
    pub fn has(&self, x: i32, y: i32) -> bool {
        (self.left..self.right).contains(&x) && (self.top..self.bottom).contains(&y)
    }

    /// The one that goes `by` pixels further on each side.
    pub const fn grown(&self, by: i32) -> Rect {
        Rect {
            left: self.left - by,
            top: self.top - by,
            right: self.right + by,
            bottom: self.bottom + by,
        }
    }

    pub const fn moved(&self, x: i32, y: i32) -> Rect {
        Rect {
            left: self.left + x,
            top: self.top + y,
            right: self.right + x,
            bottom: self.bottom + y,
        }
    }

    /// The number of pixels, of one that is not empty.
    fn size(&self) -> i64 {
        i64::from(self.width()) * i64::from(self.height())
    }
}

/// The most rectangles a [`Damage`] holds.
const MOST: usize = 16;

/// Rectangles that hold every pixel that changed, and maybe others.
#[derive(Clone, Default)]
pub struct Damage(Vec<Rect>);

impl Damage {
    /// Add `area`.  When the list is full, it is joined with the one that grows least.
    pub fn add(&mut self, area: Rect) {
        if area.is_empty() || self.0.iter().any(|held| held.holds(&area)) {
            return;
        }
        self.0.retain(|held| !area.holds(held));
        if self.0.len() < MOST {
            self.0.push(area);
            return;
        }
        let growth = |held: &Rect| held.around(&area).size() - held.size();
        if let Some(at) = (0..self.0.len()).min_by_key(|&at| growth(&self.0[at])) {
            let joined = self.0.swap_remove(at).around(&area);
            self.add(joined);
        }
    }

    pub fn add_all(&mut self, other: &Damage) {
        other.0.iter().for_each(|&area| self.add(area));
    }

    pub fn iter(&self) -> impl Iterator<Item = &Rect> {
        self.0.iter()
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::tests::Random;

    #[test]
    fn damage_holds_all_that_was_added() {
        let mut random = Random(1);
        for _ in 0..200 {
            let mut damage = Damage::default();
            let mut added = Vec::new();
            for _ in 0..random.below(60) {
                let [x, y, width, height] = [(); 4].map(|()| random.below(100) as i32);
                let area = Rect::new(x - 20, y - 20, width, height);
                damage.add(area);
                added.push(area);
            }
            assert!(damage.0.len() <= MOST);
            for area in added.iter().filter(|area| !area.is_empty()) {
                assert!(damage.0.iter().any(|held| held.holds(area)));
            }
        }
    }
}
