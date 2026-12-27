//! Move a white bar over a plain background for the number of frames given, and
//! print how long that took.  Each frame is drawn in the hidden buffer and then
//! shown, so on a display that can flip, the bar never has a break in it.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use core::ops::Range;
use libr9::screen::{PIXEL_LEN, Screen};

/// The width of the bar, and how far it moves in a frame, in pixels.
const BAR: usize = 64;
const STEP: usize = 8;

/// The most pixels drawn with one write.
const RUN: usize = 512;

const WHITE: [u8; PIXEL_LEN] = [0xff; PIXEL_LEN];
const GREY: [u8; PIXEL_LEN] = [0x40, 0x40, 0x40, 0xff];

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
    let Some(screen) = libr9::screen::screen() else { libr9::exits("no screen") };
    if screen.width < BAR + STEP {
        libr9::exits("fbflip: the screen is too small");
    }
    let Some(fb) = libr9::open("/dev/fb", libr9::OWRITE) else { libr9::fail("fbflip") };
    let Some(ctl) = libr9::open("/dev/fbctl", libr9::OWRITE) else { libr9::fail("fbflip") };

    send(ctl, b"double");
    for _ in 0..2 {
        draw(fb, &screen, 0..screen.width, 0..0);
        send(ctl, b"flip");
    }
    let start = libr9::nsec();
    for frame in 0..frames {
        let bar = bar_at(frame, &screen);
        let old = bar_at(frame.saturating_sub(2), &screen);
        draw(fb, &screen, bar.start.min(old.start)..bar.end.max(old.end), bar);
        send(ctl, b"flip");
    }
    let ms = (libr9::nsec() - start) / 1_000_000;
    libr9::println!("fbflip: {frames} frames in {ms} ms");
}

fn send(ctl: u64, message: &[u8]) {
    if libr9::write(ctl, message).is_none() {
        libr9::fail("fbflip");
    }
}

/// The columns of the bar in a frame.  It goes from side to side.
fn bar_at(frame: usize, screen: &Screen) -> Range<usize> {
    let steps = (screen.width - BAR) / STEP;
    let step = frame % (2 * steps);
    let start = step.min(2 * steps - step) * STEP;
    start..start + BAR
}

/// Draw the given columns of every row: white in `bar`, and grey elsewhere.
fn draw(fb: u64, screen: &Screen, columns: Range<usize>, bar: Range<usize>) {
    let mut pixels = [GREY; RUN];
    for from in columns.clone().step_by(RUN) {
        let run = RUN.min(columns.end - from);
        for (x, pixel) in (from..).zip(&mut pixels[..run]) {
            *pixel = if bar.contains(&x) { WHITE } else { GREY };
        }
        let bytes = pixels[..run].as_flattened();
        for y in 0..screen.height {
            if libr9::pwrite(fb, bytes, screen.offset(from, y)) != Some(bytes.len()) {
                libr9::fail("fbflip");
            }
        }
    }
}
