//! Doom: the C of doomgeneric, and here what it asks of its platform.
//!
//! `doom [option ...]` plays the first game in `/boot/lib`, or the one after `-iwad`.  The options
//! are the game's.  It has the screen to itself, or a window.

#![no_std]
#![no_main]
#![deny(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};
use core::cell::RefCell;
use core::ffi::{c_char, c_int};

use libr9::screen::Pixels;
use libr9::{Dir, Error};

mod scale;

use scale::Place;

/// The size of the game's picture.
const WIDTH: usize = 320;
const HEIGHT: usize = 200;

/// Where the games are.
const GAMES: &str = "/boot/lib";

unsafe extern "C" {
    static mut DG_ScreenBuffer: *mut u32;
    fn doomgeneric_Create(argc: c_int, argv: *mut *mut c_char);
    fn doomgeneric_Tick();
}

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut args: Vec<String> = libr9::args().map(String::from).collect();
    if !args.iter().any(|arg| arg == "-iwad") {
        match game() {
            Ok(Some(path)) => args.extend(["-iwad".into(), path]),
            Ok(None) => {}
            Err(err) => libr9::fail(GAMES, err),
        }
    }
    let (argc, argv) = libc::arguments(args.iter());
    // SAFETY: the arguments are C strings that stay, and the list ends in a null pointer.
    unsafe {
        doomgeneric_Create(argc, argv);
        loop {
            doomgeneric_Tick();
        }
    }
}

/// The first game there is.
fn game() -> Result<Option<String>, Error> {
    let files = Dir::open(GAMES)?.read_all()?;
    let name = files.into_iter().map(|file| file.name).find(|name| name.ends_with(".wad"));
    Ok(name.map(|name| format!("{GAMES}/{name}")))
}

/// The screen, and what is known of it.
struct Display {
    pixels: Pixels,
    place: Place,

    /// How many of the screen's two pictures have no border yet.
    bare: usize,

    /// A row as the screen has it.
    row: Vec<u32>,
}

/// The one display, of the one thread that a program has.
struct Shared(RefCell<Option<Display>>);

// SAFETY: a process has one thread.
unsafe impl Sync for Shared {}

static DISPLAY: Shared = Shared(RefCell::new(None));

/// Take the screen.
#[unsafe(no_mangle)]
extern "C" fn DG_Init() {
    let pixels = Pixels::open().unwrap_or_else(|err| libr9::fail("the screen", err));
    let screen = pixels.screen();
    let place = Place::new(screen.width, screen.height)
        .unwrap_or_else(|| libr9::fail("the screen", "too small".into()));
    let row = Vec::with_capacity(place.width());
    *DISPLAY.0.borrow_mut() = Some(Display { pixels, place, bare: 2, row });
}

/// Show the game's picture.
#[unsafe(no_mangle)]
extern "C" fn DG_DrawFrame() {
    let mut display = DISPLAY.0.borrow_mut();
    let Some(display) = display.as_mut() else { return };
    // SAFETY: the game made the picture, of this size, before it called `DG_Init`, and doesn't
    // write to it while it is here.
    let picture = unsafe { core::slice::from_raw_parts(DG_ScreenBuffer, WIDTH * HEIGHT) };
    if let Err(err) = display.show(picture) {
        libr9::fail("the screen", err);
    }
}

impl Display {
    fn show(&mut self, picture: &[u32]) -> Result<(), Error> {
        let place = self.place;
        if self.bare > 0 {
            self.bare -= 1;
            for y in 0..self.pixels.screen().height {
                self.pixels.row(y).fill(scale::BLACK);
            }
        }
        for (i, line) in picture.as_chunks::<WIDTH>().0.iter().enumerate() {
            place.widen(line, &mut self.row);
            for y in place.rows(i) {
                self.pixels.row(y)[place.columns()].copy_from_slice(&self.row);
            }
        }
        self.pixels.flip()
    }
}

/// Wait for `ms` milliseconds.
#[unsafe(no_mangle)]
extern "C" fn DG_SleepMs(ms: u32) {
    libr9::sleep(ms.into());
}

/// The milliseconds since the machine started, which go round.
#[unsafe(no_mangle)]
extern "C" fn DG_GetTicksMs() -> u32 {
    (libr9::nsec() / 1_000_000) as u32
}

/// The next key that went down or up: there are none yet.
#[unsafe(no_mangle)]
extern "C" fn DG_GetKey(_is_pressed: *mut c_int, _key: *mut u8) -> c_int {
    0
}

/// A window has the title that it was made with.
#[unsafe(no_mangle)]
extern "C" fn DG_SetWindowTitle(_title: *const c_char) {}
