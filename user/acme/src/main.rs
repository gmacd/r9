//! An editor like Plan 9's `acme`: `acme [file ...]` in a window, or `window acme file ...`.
//! It opens the files and directories, or the current directory, and ends with `Exit`.
//! `acme -l file` begins with the state that `Dump` wrote to the file, and opens no others.  When
//! that fails, a window says why, and there is no other.  `acme -l` takes the newest in `$home`,
//! which is that with the highest number.
//!
//! When the window is deleted or a note ends the program, and a text isn't saved, the state is
//! written to a new file `$home/acme.dump.N.PID`, or to `/tmp` if that can't be done, and the
//! console says so.  Nobody removes these files.
//!
//! `kill acme | rc` rescues nothing: it writes to the `ctl` of each process, which can't be caught.
//! `kill acme | sed 's/ctl/note/' | rc` sends notes, and what isn't saved is written.  Nothing can
//! be done either when memory runs out in the middle of something.
//!
//! [`acme::Editor`] says what is on the screen and what the mouse and the keys do, and
//! [`acme::Session`] what the commands do with files.  This program has the system calls:
//! [`processes`] says which processes there are, and what brings the input together,
//! [`programs`] how commands are run, and [`files`] how they get at the editor's own files.
//!
//! All messages that wait are taken before one picture is drawn, and nothing is shown when nothing
//! has changed.  Then comes what commands have printed and asked for, for a moment only, so that
//! one that prints without end holds nothing up.
//!
//! Files are read and written by the process that has the editor, so nothing is drawn meanwhile,
//! and a word at the end of the first row says so where it may take long.  What is typed then is
//! done after it.  A file server that doesn't answer holds up the program until it is killed or
//! its window deleted.
//!
//! When the window gets another size, a picture isn't shown and says so, or the mouse does, and all
//! is laid out and drawn anew.  `mouse` is opened before the pictures, so that none is missed.  What
//! is cut goes to `/dev/snarf`, which all windows have, before a command runs or the program waits,
//! and is taken from there when it is pasted.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

mod disk;
mod files;
mod processes;
mod programs;

use alloc::format;
use alloc::string::String;

use acme::{Editor, Message, Report, Session, TICK, message_len};
use libr9::screen::Pixels;
use libr9::{Error, File};

use disk::Disk;
use processes::Input;
use programs::Programs;

/// A file that a window has, and the machine's own screen has not.
const WINDOW: &str = "/dev/wctl";

const COLUMNS: usize = 2;

/// The nanoseconds to take what commands print, before the next picture.
const MOMENT: i64 = 10 * NS_PER_MS;

const NS_PER_MS: i64 = 1_000_000;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    let (mut is_loading, mut dump) = (false, None);
    while let Some(flag) = flags.next_flag() {
        if flag != 'l' {
            libr9::usage("acme [-l [file] | file ...]")
        }
        (is_loading, dump) = (true, flags.value());
    }
    if libr9::path_stat(WINDOW).is_err() {
        libr9::fail("no window", "run it as `window acme` when wsys is running".into())
    }
    let open = |path| File::open(path, libr9::OREAD).unwrap_or_else(|err| libr9::fail(path, err));
    let (mouse, keys) = (open("/dev/mouse"), open("/dev/kbd"));
    let dir = libr9::path_current().unwrap_or_else(|err| libr9::fail(".", err));
    let pid = libr9::own_pid().unwrap_or_else(|err| libr9::fail("#c/pid", err));
    let started = Input::start(mouse, keys);
    let (input, mut programs) = started.unwrap_or_else(|err| libr9::fail("no process", err));
    let _saves = libr9::File::open("/dev/consctl", libr9::OWRITE)
        .and_then(|control| control.write(format!("saves {pid}").as_bytes()).map(|_| control));
    let pixels = Pixels::open().unwrap_or_else(|err| libr9::fail("/dev/fb", err));
    let editor = Editor::new(COLUMNS).and_then(|mut editor| {
        editor.resize(pixels.screen().width, pixels.screen().height)?;
        Ok(editor)
    });
    let editor = editor.unwrap_or_else(|err| libr9::fail("no editor", err.into()));
    let mut session = Session::new(editor, dir);
    if let Some(home) = home() {
        session.set_home(home);
    }
    let mut disk = Disk::new(pixels, pid);
    if let Some(dump) = dump {
        session.restore(dump, &mut disk);
    } else if is_loading {
        session.restore_newest(&mut disk);
    } else {
        let mut names = flags.operands().peekable();
        let current = names.peek().is_none().then_some(".");
        current.into_iter().chain(names).for_each(|name| session.open(name, &mut disk));
    }
    let result = serve(&mut session, &mut disk, input, &mut programs);
    if result.is_err() {
        processes::begin_rescue();
        match session.rescue(&mut disk) {
            Ok(None) => (),
            Ok(Some(said)) | Err(said) => tell_console(&said),
        }
    }
    let _ = programs::end_others();
    if let Err(err) = result {
        libr9::exits(err.as_str())
    }
}

/// The value of `$home`, if that is a whole path.
fn home() -> Option<String> {
    let mut value = [0; libr9::ENV_VALUE_MAX];
    let home = core::str::from_utf8(libr9::getenv("home", &mut value).ok()?).ok()?;
    home.starts_with('/').then(|| home.into())
}

/// Say something where it is seen without a window, if there is such a place.
fn tell_console(said: &str) {
    let console = File::open("#c/cons", libr9::OWRITE);
    let _ = console.and_then(|console| console.write(format!("acme: {said}\n").as_bytes()));
}

/// Do what the messages say, until one ends the program, or the window is gone.
fn serve(
    session: &mut Session,
    disk: &mut Disk,
    mut input: Input,
    programs: &mut Programs,
) -> Result<(), Error> {
    let mut tick = None;
    loop {
        disk.draw(&mut session.editor)?;
        let now = libr9::nsec();
        let is_repeating = session.editor.is_repeating();
        tick = tick.or(Some(now + i64::from(TICK) * NS_PER_MS)).filter(|_| is_repeating);
        if !input.is_waiting()? && !programs.is_waiting() {
            let look = session.commands().next().is_some().then_some(now + programs::LOOK);
            let until = tick.or(look);
            input.wait(until.map(|at| ((at - now) / NS_PER_MS).max(1) as u64))?;
        }
        if tick.take_if(|at| libr9::nsec() >= *at).is_some() {
            session.tick();
        }
        loop {
            if take(session, disk, &mut input)? {
                return Ok(());
            }
            if !input.is_waiting()? {
                break;
            }
        }
        session.share_snarf(disk);
        programs.carry_out(session);
        programs.look(session, disk);
        programs.answer(session, disk);
        let end = libr9::nsec() + MOMENT;
        while programs.is_waiting() {
            if programs.hear(session, disk)? {
                return Ok(());
            }
            if input.is_waiting()? || libr9::nsec() >= end {
                break;
            }
        }
    }
}

/// Take all messages that are there, and return whether one ends the program.
fn take(session: &mut Session, disk: &mut Disk, input: &mut Input) -> Result<bool, Error> {
    loop {
        let (len, is_end) = match Message::parse(input.bytes()) {
            Ok(None) => return Ok(false),
            Ok(Some((Message::End(why), _))) => return Err(why.into()),
            Ok(Some((Message::Key(key), len))) => {
                session.key(key);
                (len, false)
            }
            Ok(Some((Message::Mouse(pointer), len))) => (len, session.mouse(pointer, disk)),
            Ok(Some((Message::Resized, len))) => {
                disk.draw_all(&mut session.editor)?;
                (len, false)
            }
            Ok(Some((Message::Turn, len))) => {
                input.give_turn();
                (len, false)
            }
            Ok(Some((Message::Reported, len))) => (len, false),
            Ok(Some((Message::Failed(id, why), len))) => {
                session.take_report(id, Report::Failed(why));
                (len, false)
            }
            Err(_) => (message_len(input.bytes()).unwrap_or(1), false),
        };
        input.take(len);
        if is_end {
            return Ok(true);
        }
    }
}
