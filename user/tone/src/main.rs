//! `tone [frequency [seconds]]` plays a tone, of 440 Hz and one second long if nothing else is
//! said.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::File;

/// The frames in a second, which is the speed of all of r9's outputs.
const RATE: u32 = 48_000;

/// How far the tone goes up and down: a quarter of the way.
const HEIGHT: i32 = 8192;

/// The frames of a write.
const FRAMES: usize = 512;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let is_right = flags.next_flag().is_none();
    let mut operands = flags.operands();
    let mut number = |default: u32, most: u32| match operands.next() {
        None => Some(default),
        Some(text) => text.parse().ok().filter(|number| (1..=most).contains(number)),
    };
    let (frequency, seconds) = (number(440, RATE / 2), number(1, 3600));
    let (true, Some(frequency), Some(seconds), None) =
        (is_right, frequency, seconds, operands.next())
    else {
        libr9::usage("tone [frequency [seconds]]")
    };
    let audio = File::open("/dev/audio", libr9::OWRITE)
        .unwrap_or_else(|err| libr9::fail("/dev/audio", err));
    let mut phase = 0;
    let mut left = (seconds * RATE) as usize;
    while left > 0 {
        let mut bytes = [0; FRAMES * 4];
        let count = left.min(FRAMES);
        for frame in &mut bytes.as_chunks_mut::<4>().0[..count] {
            let [low, high] = triangle(phase).to_le_bytes();
            *frame = [low, high, low, high];
            phase = (phase + frequency) % RATE;
        }
        audio.write(&bytes[..count * 4]).unwrap_or_else(|err| libr9::fail("/dev/audio", err));
        left -= count;
    }
}

/// The height at `phase` of a wave that is [`RATE`] long, and goes up and down in straight lines.
fn triangle(phase: u32) -> i16 {
    const QUARTER: i32 = RATE as i32 / 4;
    let phase = phase as i32;
    let distance = match phase / QUARTER {
        0 => phase,
        1 | 2 => 2 * QUARTER - phase,
        _ => phase - 4 * QUARTER,
    };
    (distance * HEIGHT / QUARTER) as i16
}
