//! A menu without its system calls: where its items are, how they look, and which click
//! chooses one.  The program `menu` gives it a window and the mouse.

#![no_std]
#![forbid(unsafe_code)]

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests;

use input::Pointer;

/// The rows of an item, which are more than its text needs, so that it is easy to hit.
pub const ITEM_HEIGHT: usize = font::HEIGHT + 10;

/// The pixels of the frame around the items, and those beside a text.
pub const EDGE: usize = 2;
const MARGIN: usize = 14;

/// The least columns of a menu, whose items may be short.
const WIDTH_MIN: usize = 120;

/// The columns of the screen that a menu leaves free for a click beside it, as `wsys` wants of
/// its window.
const BESIDE: usize = 40;

/// How long the items must have been on the screen, in milliseconds, before a button can choose
/// one.  In less nobody reads them.
pub const SEEN_MS: u32 = 200;

/// How far the mouse is from where a button went down, in pixels along one side, when it was moved
/// on purpose and not by a hand that trembles.  It is less than half an item.
const MOVED: u32 = 8;

pub const FRAME: u32 = 0xff30_4050;
pub const PAPER: u32 = 0xffe8_ecf0;
pub const INK: u32 = 0xff10_1820;
pub const CHOSEN_PAPER: u32 = 0xff40_80d0;
pub const CHOSEN_INK: u32 = 0xffff_ffff;

/// The items of a menu, one below the other.
pub struct Menu<'a> {
    items: &'a [&'a str],
    width: usize,
}

impl<'a> Menu<'a> {
    /// A menu of the first of `items`, as many as fit on a screen of `width` by `height`.  A
    /// text that is too wide is cut where it is shown.
    pub fn new(items: &'a [&'a str], width: usize, height: usize) -> Menu<'a> {
        let most = height.saturating_sub(2 * EDGE) / ITEM_HEIGHT;
        let items = &items[..items.len().min(most)];
        let longest = items.iter().map(|item| item.chars().count()).max().unwrap_or(0);
        let wanted = (longest * font::WIDTH + 2 * (EDGE + MARGIN)).max(WIDTH_MIN);
        Menu { items, width: wanted.min(width.saturating_sub(BESIDE)) }
    }

    /// The items that fit.
    pub fn items(&self) -> &'a [&'a str] {
        self.items
    }

    /// The columns and the rows of the menu.
    pub fn size(&self) -> (usize, usize) {
        (self.width, self.items.len() * ITEM_HEIGHT + 2 * EDGE)
    }

    /// The item at `x`, `y` of the menu, if one is there.
    pub fn item_at(&self, x: i32, y: i32) -> Option<usize> {
        let (x, y) = (usize::try_from(x).ok()?, usize::try_from(y).ok()?);
        let item = y.checked_sub(EDGE)? / ITEM_HEIGHT;
        (x < self.width && item < self.items.len()).then_some(item)
    }

    /// The item in the middle, where the mouse is when the menu is not at an edge of the screen.
    /// It is the lower one of two.
    fn middle(&self) -> usize {
        self.items.len() / 2
    }

    /// Draw the row `y` of the menu, in which `chosen` is under the mouse, in `row`, which is as
    /// wide as the menu.
    pub fn draw(&self, y: usize, chosen: Option<usize>, row: &mut [u32]) {
        row.fill(FRAME);
        let down = y.wrapping_sub(EDGE);
        let end = row.len().saturating_sub(EDGE);
        let (Some(item), Some(inside)) =
            (self.items.get(down / ITEM_HEIGHT), row.get_mut(EDGE..end))
        else {
            return;
        };
        let is_chosen = chosen == Some(down / ITEM_HEIGHT);
        let (paper, ink) = if is_chosen { (CHOSEN_PAPER, CHOSEN_INK) } else { (PAPER, INK) };
        inside.fill(paper);
        let text_y = (down % ITEM_HEIGHT).wrapping_sub((ITEM_HEIGHT - font::HEIGHT) / 2);
        let end = inside.len().saturating_sub(MARGIN);
        let Some(text) = inside.get_mut(MARGIN..end).filter(|_| text_y < font::HEIGHT) else {
            return;
        };
        for (c, cell) in item.chars().zip(text.chunks_mut(font::WIDTH)) {
            let bits = font::row(u8::try_from(c).unwrap_or(b'?'), text_y);
            for (x, pixel) in cell.iter_mut().enumerate() {
                if bits & (0x8000 >> x) != 0 {
                    *pixel = ink;
                }
            }
        }
    }
}

/// The buttons of the mouse, from the press that made a menu come.
pub struct Buttons {
    /// When the items were on the screen, in the time of the mouse's messages.
    shown: u32,
    /// Where the mouse lay then.
    lay: Option<(i32, i32)>,
    /// How those that are down went down.
    press: Option<Press>,
}

struct Press {
    /// How long after the items were on the screen it was, which may be less than none.
    since_shown: i32,
    at: (i32, i32),
    /// The item that was there.
    under: Option<usize>,
    /// The mouse was moved to another item since, or beside all.
    is_moved: bool,
    /// The mouse was away from where it lay when the items came.
    is_away: bool,
}

/// How far `at` is from `from`, in pixels along one side.
fn distance(at: (i32, i32), from: (i32, i32)) -> u32 {
    at.0.abs_diff(from.0).max(at.1.abs_diff(from.1))
}

impl Buttons {
    /// None is down yet, and the items are there since `shown`.
    pub fn new(shown: u32) -> Buttons {
        Buttons { shown, lay: None, press: None }
    }

    /// Take the next message, and return whether with it all buttons were let go in a way that ends
    /// `menu`.
    ///
    /// Those that went down before the items came do so when the items could be read, and the mouse
    /// was moved to another item meanwhile, or beside all: where it lay nobody chose.  Those that
    /// went down later do so at once, but not when nobody could read the items yet: that is the
    /// second click of two that were meant for something else.  Such a click can also come later, so
    /// one with the mouse where it lay when the items came does so only on the middle item.  Near
    /// an edge of the screen another one is there.
    pub fn is_end(&mut self, now: &Pointer, menu: &Menu) -> bool {
        let under = menu.item_at(now.x, now.y);
        let since_shown = now.ms.wrapping_sub(self.shown).cast_signed();
        let is_held = now.held() != 0;
        let at = (now.x, now.y);
        let lay = self.lay.filter(|_| since_shown >= 0).unwrap_or(at);
        self.lay = Some(lay);
        let is_away = distance(at, lay) >= MOVED;
        let Some(press) = &mut self.press else {
            let press = Press { since_shown, at, under, is_moved: false, is_away };
            self.press = is_held.then_some(press);
            return false;
        };
        press.is_moved |= under != press.under && distance(at, press.at) >= MOVED;
        press.is_away |= is_away;
        if is_held {
            return false;
        }
        let seen = SEEN_MS.cast_signed();
        let is_meant = if press.since_shown < 0 {
            press.is_moved
        } else {
            press.since_shown >= seen && (press.is_away || under == Some(menu.middle()))
        };
        self.press = None;
        since_shown >= seen && is_meant
    }
}
