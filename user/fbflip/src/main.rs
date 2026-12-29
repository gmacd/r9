//! Move a white bar over a plain background for the number of frames given, and
//! print how long that took.  Each frame is drawn in the screen's hidden memory and
//! then shown, so on a display that can flip, the bar never has a break in it.  In a window that
//! gets another size it goes on in that.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use core::ops::Range;
use libr9::screen::{Flipped, Pixels, Screen};

/// The width of the bar, and how far it moves in a frame, in pixels.
const BAR: usize = 64;
const STEP: usize = 8;

const WHITE: u32 = 0xffff_ffff;
const GREY: u32 = 0xff40_4040;

/// The program's main: the runtime's `_start` calls it.  Its argument is the number
/// of frames.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let flag = flags.next_flag();
    let mut operands = flags.operands();
    let frames = operands.next().and_then(|count| count.parse::<usize>().ok());
    let (None, Some(frames), None) = (flag, frames, operands.next()) else {
        libr9::eprintln!("usage: fbflip frames");
        libr9::exits("usage")
    };
    let mut pixels = Pixels::open().unwrap_or_else(|err| libr9::fail("/dev/fb", err));
    if pixels.screen().width < BAR + STEP {
        libr9::exits("fbflip: the screen is too small");
    }
    let mut bare = 2;
    while bare > 0 {
        clear(&mut pixels, &mut bare);
    }
    let start = libr9::nsec();
    for frame in 0..frames {
        while bare > 0 {
            clear(&mut pixels, &mut bare);
        }
        let screen = pixels.screen();
        let bar = bar_at(frame, &screen);
        let old = bar_at(frame.saturating_sub(2), &screen);
        draw(&mut pixels, old, bar);
        flip(&mut pixels, &mut bare);
    }
    let ms = (libr9::nsec() - start) / 1_000_000;
    libr9::println!("fbflip: {frames} frames in {ms} ms");
}

/// Show a picture without a bar, one of the `bare` that are left to do.
fn clear(pixels: &mut Pixels, bare: &mut usize) {
    *bare -= 1;
    let width = pixels.screen().width;
    draw(pixels, 0..width, 0..0);
    flip(pixels, bare);
}

/// Show the picture.  In a window that got another size both have to be drawn first.
fn flip(pixels: &mut Pixels, bare: &mut usize) {
    match pixels.flip().unwrap_or_else(|err| libr9::fail("/dev/fbctl", err)) {
        Flipped::Shown => {}
        Flipped::Resized => *bare = 2,
    }
}

/// The columns of the bar in a frame.  It goes from side to side, if there is room for that.
fn bar_at(frame: usize, screen: &Screen) -> Range<usize> {
    let steps = (screen.width.saturating_sub(BAR) / STEP).max(1);
    let step = frame % (2 * steps);
    let start = step.min(2 * steps - step) * STEP;
    let end = (start + BAR).min(screen.width);
    start.min(end)..end
}

/// Draw every row: grey in the columns `background`, and then white in `bar`.
fn draw(pixels: &mut Pixels, background: Range<usize>, bar: Range<usize>) {
    for y in 0..pixels.screen().height {
        let row = pixels.row(y);
        row[background.clone()].fill(GREY);
        row[bar.clone()].fill(WHITE);
    }
}
