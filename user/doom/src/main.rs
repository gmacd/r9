//! Doom: the C of doomgeneric, and here what it asks of its platform.
//!
//! `doom [option ...]` plays the first game in `/lib`, or the one after `-iwad`.  The options
//! are the game's.  Its saved games, and the demos that it records, are in
//! `$home/lib/doom`.  It has the screen to itself, or a window.  When that gets another size the
//! game goes on there, and shows nothing while it has no room.

#![no_std]
#![no_main]
#![deny(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};
use core::cell::RefCell;
use core::ffi::{c_char, c_int};

use libr9::screen::{Flipped, Pixels};
use libr9::{Dir, Error};

use doomport::scale::{self, Place};
use doomport::{HEIGHT, WIDTH, keys};

mod files;
mod keyboard;
mod music;
mod sound;

use keyboard::Queue;

/// Where the games are.
const GAMES: &str = "/lib";

unsafe extern "C" {
    static mut DG_ScreenBuffer: *mut u32;
    fn doomgeneric_Create(argc: c_int, argv: *mut *mut c_char);
    fn doomgeneric_Tick();
    fn I_AtExit(function: extern "C" fn(), runs_on_error: c_int);

    static mut key_fire: c_int;
    static mut key_use: c_int;
    static mut key_strafeleft: c_int;
    static mut key_straferight: c_int;
}

/// Where the keys come from, if there are any.
struct Input(RefCell<Option<&'static Queue>>);

// SAFETY: a process has one thread.
unsafe impl Sync for Input {}

static INPUT: Input = Input(RefCell::new(None));

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut args: Vec<String> = libr9::args().map(String::from).collect();
    if !args.iter().any(|arg| arg.eq_ignore_ascii_case("-iwad")) {
        match game() {
            Ok(Some(path)) => args.extend(["-iwad".into(), path]),
            Ok(None) => {}
            Err(err) => libr9::fail(GAMES, err),
        }
    }
    if let Err(err) = files::enter(&mut args) {
        libr9::report("$home/lib/doom: no place for saved games", err);
    }
    files::recover();
    files::check_load(&args);
    match keyboard::start() {
        Ok(queue) => *INPUT.0.borrow_mut() = Some(queue),
        Err(err) => libr9::report("no keyboard", err),
    }
    let (argc, argv) = libc::arguments(args.iter());
    // SAFETY: the game isn't running yet.  These are the keys that the original has, for which
    // doomgeneric has numbers of its own.
    unsafe {
        key_fire = keys::FIRE.into();
        key_use = keys::USE.into();
        key_strafeleft = keys::STEP_LEFT.into();
        key_straferight = keys::STEP_RIGHT.into();
    }
    // SAFETY: the arguments are C strings that stay, and the list ends in a null pointer.
    unsafe {
        doomgeneric_Create(argc, argv);
        // The last comes first, and one of the game's own ends the program.
        I_AtExit(leave_screen, 1);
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

/// Leave the screen black: it keeps the last picture of a program that ends.
extern "C" fn leave_screen() {
    // An error while a picture is drawn finds the display taken.
    let Ok(mut display) = DISPLAY.0.try_borrow_mut() else { return };
    if let Some(display) = display.as_mut() {
        display.blacken();
        let _ = display.pixels.flip();
    }
}

/// Show the game's picture.
#[unsafe(no_mangle)]
extern "C" fn DG_DrawFrame() {
    sound::update();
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
    fn blacken(&mut self) {
        for y in 0..self.pixels.screen().height {
            self.pixels.row(y).fill(scale::BLACK);
        }
    }

    fn show(&mut self, picture: &[u32]) -> Result<(), Error> {
        let place = self.place;
        if self.bare > 0 {
            self.bare -= 1;
            self.blacken();
        }
        for (i, line) in picture.as_chunks::<WIDTH>().0.iter().enumerate() {
            place.widen(line, &mut self.row);
            for y in place.rows(i) {
                self.pixels.row(y)[place.columns()].copy_from_slice(&self.row);
            }
        }
        if self.pixels.flip()? == Flipped::Resized {
            let screen = self.pixels.screen();
            self.place = Place::new(screen.width, screen.height).unwrap_or(Place::NOWHERE);
            self.bare = 2;
        }
        Ok(())
    }
}

/// Wait for `ms` milliseconds.
#[unsafe(no_mangle)]
extern "C" fn DG_SleepMs(ms: u32) {
    sound::update();
    libr9::sleep(ms.into());
}

/// The milliseconds since the machine started, which go round.
#[unsafe(no_mangle)]
extern "C" fn DG_GetTicksMs() -> u32 {
    (libr9::nsec() / 1_000_000) as u32
}

/// The next key that went down or up, if there is one.
///
/// # Safety
///
/// Both can be written to.
#[unsafe(no_mangle)]
unsafe extern "C" fn DG_GetKey(is_pressed: *mut c_int, key: *mut u8) -> c_int {
    let Some(change) = INPUT.0.borrow().and_then(Queue::take) else { return 0 };
    // SAFETY: the caller's.
    unsafe {
        *is_pressed = change.is_down.into();
        *key = change.key;
    }
    1
}

/// A window has the title that it was made with.
#[unsafe(no_mangle)]
extern "C" fn DG_SetWindowTitle(_title: *const c_char) {}
