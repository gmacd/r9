//! Draw a test pattern on the whole screen: eight colour bars over a grey
//! ramp, inside a white border one pixel wide.  A border that is cut off, or a
//! slanted picture, shows that the sizes in `/dev/fbctl` are wrong.
//!
//! The bars are red, green, blue, white, yellow, cyan, magenta and grey.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

const PIXEL_LEN: usize = 4;

/// The pixels drawn with one write, fewer bytes than one write can take.
const RUN: usize = 512;

const WHITE: u32 = 0xffff_ffff;
const BARS: [u32; 8] = [
    0xffff_0000,
    0xff00_ff00,
    0xff00_00ff,
    WHITE,
    0xffff_ff00,
    0xff00_ffff,
    0xffff_00ff,
    0xff80_8080,
];

/// The program's main: the runtime's `_start` calls it.  It takes no arguments.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() || flags.operands().next().is_some() {
        libr9::eprintln!("usage: screentest");
        libr9::exits("usage")
    }
    let Some([width, height, pitch]) = geometry() else { libr9::exits("no screen") };
    let Some(fb) = libr9::open("/dev/fb", libr9::OWRITE) else { libr9::fail("screentest") };
    let mut bytes = [0u8; RUN * PIXEL_LEN];
    for y in 0..height {
        for start in (0..width).step_by(RUN) {
            let run = RUN.min(width - start);
            for (i, pixel) in bytes.as_chunks_mut::<PIXEL_LEN>().0.iter_mut().take(run).enumerate()
            {
                *pixel = colour(start + i, y, width, height).to_le_bytes();
            }
            let offset = y * pitch + start * PIXEL_LEN;
            let len = run * PIXEL_LEN;
            if libr9::pwrite(fb, &bytes[..len], offset as i64) != Some(len) {
                libr9::fail("screentest");
            }
        }
    }
    libr9::println!("screentest: drew {width}x{height}");
}

/// The screen's width, height and pitch, or `None` if there is no screen.
fn geometry() -> Option<[usize; 3]> {
    let fd = libr9::open("/dev/fbctl", libr9::OREAD)?;
    let mut buf = [0u8; 80];
    let n = libr9::read(fd, &mut buf)?;
    libr9::close(fd);
    let mut fields = core::str::from_utf8(&buf[..n]).ok()?.split_ascii_whitespace();
    let mut number = || fields.next()?.parse().ok();
    let sizes = [number()?, number()?, number()?];
    (fields.next() == Some("x8r8g8b8")).then_some(sizes)
}

/// The colour of the pixel at `x`, `y`.
fn colour(x: usize, y: usize, width: usize, height: usize) -> u32 {
    if x == 0 || y == 0 || x == width - 1 || y == height - 1 {
        WHITE
    } else if y < height * 3 / 4 {
        BARS[x * BARS.len() / width]
    } else {
        0xff00_0000 | ((x * 256 / width) as u32 * 0x01_0101)
    }
}
