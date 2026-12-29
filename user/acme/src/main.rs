//! An editor like Plan 9's `acme`: `acme [file ...]` in a window, or `window acme file ...`.
//! It opens the files and directories, or the current directory, and ends with `Exit`.
//!
//! [`acme::Editor`] says what is on the screen and what the mouse and the keys do, and
//! [`acme::Session`] what the commands do with files.  This program has the system calls:
//! [`processes`] says which processes there are, and what brings the input together.
//!
//! All messages that wait are taken before one picture is drawn, and nothing is shown when nothing
//! has changed.
//!
//! Files are read and written by the process that has the editor, so nothing is drawn meanwhile.
//! What is typed then is done after it.
//!
//! The window's size is asked for once, in [`main`], and what was cut stays in the editor.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod disk;
mod processes;

use acme::{Editor, Message, Rect, Session, Surface, TICK};
use libr9::screen::Pixels;
use libr9::{Error, File};

use disk::Disk;
use processes::Input;

/// A file that a window has, and the machine's own screen has not.
const WINDOW: &str = "/dev/wctl";

const COLUMNS: usize = 2;

const NS_PER_MS: i64 = 1_000_000;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        libr9::usage("acme [file ...]")
    }
    if libr9::path_stat(WINDOW).is_err() {
        libr9::fail("no window", "run it as `window acme` when wsys is running".into())
    }
    let open = |path| File::open(path, libr9::OREAD).unwrap_or_else(|err| libr9::fail(path, err));
    let (mouse, keys) = (open("/dev/mouse"), open("/dev/kbd"));
    let dir = libr9::path_current().unwrap_or_else(|err| libr9::fail(".", err));
    let input = Input::start(mouse, keys).unwrap_or_else(|err| libr9::fail("no process", err));
    let mut pixels = Pixels::open().unwrap_or_else(|err| libr9::fail("/dev/fb", err));
    let editor = Editor::new(COLUMNS).and_then(|mut editor| {
        editor.resize(pixels.screen().width, pixels.screen().height)?;
        Ok(editor)
    });
    let editor = editor.unwrap_or_else(|err| libr9::fail("no editor", err.into()));
    let mut session = Session::new(editor, dir);
    let mut names = flags.operands().peekable();
    let current = names.peek().is_none().then_some(".");
    current.into_iter().chain(names).for_each(|name| session.open(name, &mut Disk));
    if let Err(err) = serve(&mut session, &mut pixels, input) {
        libr9::exits(err.as_str())
    }
}

/// Do what the messages say, until one ends the program, or the window is gone.
fn serve(session: &mut Session, pixels: &mut Pixels, mut input: Input) -> Result<(), Error> {
    let mut tick = None;
    loop {
        show(&mut session.editor, pixels)?;
        let now = libr9::nsec();
        let is_repeating = session.editor.is_repeating();
        tick = tick.or(Some(now + i64::from(TICK) * NS_PER_MS)).filter(|_| is_repeating);
        input.wait(tick.map(|at| ((at - now) / NS_PER_MS).max(1) as u64))?;
        if tick.take_if(|at| libr9::nsec() >= *at).is_some() {
            session.tick();
        }
        loop {
            if take(session, &mut input)? {
                return Ok(());
            }
            if !input.is_waiting() {
                break;
            }
            input.wait(None)?;
        }
    }
}

/// Take all messages that are there, and return whether one ends the program.
fn take(session: &mut Session, input: &mut Input) -> Result<bool, Error> {
    loop {
        let (len, is_end) = match Message::parse(input.bytes()) {
            Ok(None) => return Ok(false),
            Ok(Some((Message::End(why), _))) => return Err(why.into()),
            Ok(Some((Message::Key(key), len))) => {
                session.key(key);
                (len, false)
            }
            Ok(Some((Message::Mouse(pointer), len))) => {
                input.next_mouse();
                (len, session.mouse(pointer, &mut Disk))
            }
            Err(_) => (input.bytes().len(), false),
        };
        input.take(len);
        if is_end {
            return Ok(true);
        }
    }
}

/// Draw what has changed, if anything has, and show it.
fn show(editor: &mut Editor, pixels: &mut Pixels) -> Result<(), Error> {
    let damage = editor.draw(&mut Picture(pixels));
    let Some(all) = damage.areas().iter().copied().reduce(|all, area| all.around(&area)) else {
        return Ok(());
    };
    let Rect { left, top, .. } = all;
    pixels.flip_part([left as usize, top as usize], [all.width(), all.height()])
}

struct Picture<'a>(&'a mut Pixels);

impl Surface for Picture<'_> {
    fn row(&mut self, y: usize) -> &mut [u32] {
        if y < self.0.screen().height { self.0.row(y) } else { &mut [] }
    }
}
