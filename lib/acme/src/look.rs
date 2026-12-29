//! The colours, and what is drawn that is no text.

use font::HEIGHT;

use crate::area::Rect;
use crate::view::{BAR, Bar, Button, Colours, Ink, Surface};

/// The pixels of the line above every tag but the first, and left of every column but the first.
pub const RULE: i32 = 2;

/// The pixels on the left of a tag, which have the box, and which a body has for its bar.
pub const MARGIN: i32 = 16;

/// The most that a screen has each way.
pub const SIDE_MAX: usize = 1 << 15;

const BLACK: u32 = 0xff00_0000;
const WHITE: u32 = 0xffff_ffff;
const RULE_COLOUR: u32 = 0xff40_4048;
const BLANK: u32 = 0xfff4_f4f0;

/// The frame of a box, and the middle of one that is filled.
const BOX_FRAME: u32 = 0xff78_80c0;
const BOX_FILL: u32 = 0xff10_1870;

/// The pixels of a box's frame.
const FRAME: i32 = 2;

pub const TAG: Colours = Colours { text: Ink { text: BLACK, background: 0xffe4_f8fc }, bar: None };

/// What the editor says while it is busy.
pub const NOTICE: Colours =
    Colours { text: Ink { text: WHITE, background: 0xffa8_1818 }, bar: None };

pub const BODY: Colours = Colours {
    text: Ink { text: BLACK, background: 0xffff_fee6 },
    bar: Some(Bar { thumb: 0xffff_fee6, rest: 0xffa4_a060 }),
};

/// The colours of the selection in a text that has `colours`.
pub fn selected(colours: &Colours) -> Ink {
    let background = if colours.bar.is_some() { 0xffec_e494 } else { 0xff98_dce8 };
    Ink { text: BLACK, background }
}

/// The colours of what `button` is swept over.
pub fn swept(button: Button) -> Ink {
    let background = match button {
        Button::Left => BLACK,
        Button::Middle => 0xffa8_1818,
        Button::Right => 0xff10_6c20,
    };
    Ink { text: WHITE, background }
}

/// Fill what of `area` is in `part`.
fn fill(area: Rect, part: &Rect, colour: u32, surface: &mut impl Surface) {
    let area = area.and(part);
    if area.is_empty() || area.left < 0 {
        return;
    }
    for y in area.top.max(0)..area.bottom {
        let row = surface.row(y as usize);
        let right = row.len().min(area.right as usize);
        if let Some(pixels) = row.get_mut(area.left as usize..right) {
            pixels.fill(colour);
        }
    }
}

pub fn draw_rule(area: Rect, part: &Rect, surface: &mut impl Surface) {
    fill(area, part, RULE_COLOUR, surface);
}

/// Draw what has no text.
pub fn draw_blank(area: Rect, part: &Rect, surface: &mut impl Surface) {
    fill(area, part, BLANK, surface);
}

/// Draw a text that has no memory for its view.
pub fn draw_lost(area: Rect, colours: &Colours, part: &Rect, surface: &mut impl Surface) {
    fill(area, part, colours.text.background, surface);
}

/// Draw the margin of a tag, with a box if `is_filled` says how that is.
pub fn draw_margin(area: Rect, is_filled: Option<bool>, part: &Rect, surface: &mut impl Surface) {
    fill(area, part, TAG.text.background, surface);
    let Some(is_filled) = is_filled else { return };
    let inset = |by: i32| {
        Rect {
            left: area.left + by,
            top: area.top + 2 + by,
            right: area.left + BAR as i32 - by,
            bottom: area.top + HEIGHT as i32 - 2 - by,
        }
        .and(&area)
    };
    fill(inset(0), part, BOX_FRAME, surface);
    fill(inset(FRAME), part, WHITE, surface);
    if is_filled {
        fill(inset(FRAME + 1), part, BOX_FILL, surface);
    }
}
