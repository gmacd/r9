//! Ask which of some items is wanted: `menu [-t] item ...` shows them in a window at the mouse,
//! one below the other, and prints the one that a button is let go on.  `wsys` must be running.
//!
//! The window is as one of `window -m`, and has the mouse until it goes.  When a press of a
//! button had `wsys` start a script, which runs this, the same button can choose: it is held,
//! moved to the item, and let go.  When it was let go before the items could be read, less than
//! a fifth of a second after they came, nothing is chosen and the menu stays, for a click.  So it
//! does when the mouse was held still, or never left the item where it lay.  A click that begins
//! in that fifth of a second chooses nothing either.
//!
//! It prints nothing when a button is let go beside the items, when a press beside the window or
//! something else takes that away, and when `wsys` refuses it, as the press is over.  None of
//! these is an error.
//!
//! An item is any text.  Characters that the font has not are shown as `?`, and one too wide for
//! the screen is cut there, but printed whole.  When there are too many for the screen the last
//! are left out, and descriptor 2 is told how many.  That stays what it was, and is not the
//! console of the menu's window, whose text nobody sees.
//!
//! With `-t` descriptor 2 is told when, in milliseconds since the machine started, the mouse's
//! first message was, which is the press if there was one, and when this program started, had its
//! window, and had the items on the screen.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::format;
use alloc::vec::Vec;

use input::{MOUSE_LEN, Pointer};
use libr9::screen::Pixels;
use libr9::{Error, File};
use menu::{Buttons, Menu};

const SERVER: &str = "/srv/wsys";

/// What describes the machine's screen, also for a program whose own is a window.
const SCREEN: &str = "#f/fbctl";

/// The error of `wsys` for a window that comes too late for its press.
const TOO_LATE: &str = "popup is not for the last press";

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let start = now_ms();
    let mut flags = libr9::flags();
    let mut is_timed = false;
    while let Some(flag) = flags.next_flag() {
        match flag {
            't' => is_timed = true,
            _ => usage(),
        }
    }
    let items: Vec<_> = flags.operands().collect();
    if items.is_empty() {
        usage()
    }
    let screen = libr9::screen::screen_of(SCREEN).unwrap_or_else(|err| libr9::fail(SCREEN, err));
    let menu = Menu::new(&items, screen.width, screen.height);
    let left = items.len() - menu.items().len();
    if left > 0 {
        libr9::eprintln!("menu: no room on the screen for the last {left} items");
    }
    match open_window(&menu) {
        Ok(()) => {}
        Err(err) if err == TOO_LATE => return,
        Err(err) => libr9::fail(SERVER, err),
    }
    let Ok(window) = own_window() else { return };
    match ask(&menu, is_timed.then_some(start)) {
        Ok(Some(item)) => libr9::println!("{}", menu.items()[item]),
        Ok(None) => {}
        Err(_) if !window.read(&mut [0; 64]).is_ok_and(|len| len > 0) => {}
        Err(err) => libr9::fail("window", err),
    }
}

/// The time that the mouse's messages have.
fn now_ms() -> u32 {
    (libr9::nsec() / 1_000_000) as u32
}

/// Have the screen and the mouse be those of a new window for `menu`.
fn open_window(menu: &Menu) -> Result<(), Error> {
    let _ = libr9::on_note(|note| note == "hangup" && libr9::exits(""));
    libr9::change_groups(libr9::RFNAMEG | libr9::RFNOTEG)?;
    let (width, height) = menu.size();
    let server = File::open(SERVER, libr9::ORDWR)?;
    let spec = format!("-m -r 0 0 {width} {height} -l menu");
    libr9::screen::open_window(&server, &spec)
}

/// Have a press beside the window that was opened, which removes it, send a `hangup` to this
/// program, which then ends, whatever it does.  Return a file that says something for as long as
/// the window is there.  An error means that it is gone already.
fn own_window() -> Result<File, Error> {
    let window = File::open("/dev/wctl", libr9::OREAD)?;
    let message = format!("notegroup {}", libr9::own_pid()?);
    File::open("/dev/consctl", libr9::OWRITE)?.write(message.as_bytes())?;
    Ok(window)
}

/// Show `menu` and return the item that is chosen, if one is.  Say how long it took if the
/// program's `start` is given.
fn ask(menu: &Menu, mut start: Option<u32>) -> Result<Option<usize>, Error> {
    let opened = now_ms();
    let mut pixels = Pixels::open()?;
    show(menu, None, &mut pixels)?;
    let shown = now_ms();
    let mouse = File::open("/dev/mouse", libr9::OREAD)?;
    let mut buttons = Buttons::new(shown);
    let mut chosen = None;
    let mut message = [0; MOUSE_LEN];
    loop {
        let len = mouse.read(&mut message)?;
        let now = Pointer::parse(&message[..len])?;
        if let Some(start) = start.take() {
            let first = now.ms;
            libr9::eprintln!("menu: first {first} start {start} window {opened} shown {shown}");
        }
        let under = menu.item_at(now.x, now.y);
        if buttons.is_end(&now, under) {
            return Ok(under);
        }
        if under != chosen {
            chosen = under;
            show(menu, chosen, &mut pixels)?;
        }
    }
}

/// Have `menu`, in which `chosen` is under the mouse, be on the screen.  Its window keeps its size.
fn show(menu: &Menu, chosen: Option<usize>, pixels: &mut Pixels) -> Result<(), Error> {
    for y in 0..pixels.screen().height {
        menu.draw(y, chosen, pixels.row(y));
    }
    pixels.flip().map(|_| ())
}

/// Say how the command is used and exit.
fn usage() -> ! {
    libr9::usage("menu [-t] item ...")
}
