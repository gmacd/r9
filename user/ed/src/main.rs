//! Plan 9's `ed`: `ed [-] [-o] [file]` edits a copy of the file with the commands on
//! standard input, one on each line, and writes it when told to.  The `ed` crate says
//! what the commands are.
//!
//! - `-` prints no counts of bytes, and no `!` after a shell command.
//! - `-o` prints on descriptor 2, so that standard output is only what is written to
//!   `/fd/1`, which is the remembered file when none is named.
//!
//! `!` has `/bin/rc` do its command, and is `?` when that is not there.  An interrupt
//! prints `?` and goes back to taking commands.
//!
//! `w` empties the file and then writes it: when that fails halfway, `?name`, the file has
//! only a part of the text, which is still in the buffer to be written elsewhere.
//!
//! The end of standard input is `q`, but there is nobody to ask again: when the buffer
//! has changes that are not written they are lost, and the program says so and ends with
//! the status `buffer not written`.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::vec::Vec;
use core::sync::atomic::{AtomicBool, Ordering};

use ed::{Editor, Failed, World};
use libr9::{Error, File, Forked, Input, Output};

/// How many bytes of a file are written at once.
const BLOCK_LEN: usize = 8192;

/// The status of a child that found no shell.
const NO_SHELL: &str = "no shell";

/// The error of a wait that a note ended.
const INTERRUPTED: &str = "interrupted";

/// Whether an interrupt came that the editor does not know of.
static IS_INTERRUPTED: AtomicBool = AtomicBool::new(false);

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let (mut is_quiet, mut is_filter, mut file) = (false, false, None);
    for arg in libr9::args().skip(1) {
        match arg {
            "-" => is_quiet = true,
            "-o" => is_filter = true,
            _ if arg.starts_with('-') || file.is_some() => usage(),
            _ => file = Some(arg),
        }
    }
    if !libr9::on_note(handle) {
        libr9::exits("cannot handle notes");
    }
    let mut editor = Editor::new(is_quiet);
    let fd = if is_filter { 2 } else { 1 };
    let mut world = Terminal { output: Output::new(File::from_fd(fd)), fd };
    if is_filter {
        editor.set_name("/fd/1");
    }
    if let Some(file) = file {
        editor.edit(file, &mut world);
    }
    let mut input = Input::stdin();
    loop {
        if world.is_interrupted() {
            editor.interrupt(&mut world);
        }
        match input.line() {
            Ok(Some(line)) => {
                if !editor.line(line, &mut world) {
                    return;
                }
            }
            Ok(None) => break,
            Err(err) => {
                if !world.is_interrupted() {
                    libr9::report("stdin", err);
                    break;
                }
                editor.interrupt(&mut world);
            }
        }
    }
    if editor.is_changed() {
        const LOST: &str = "buffer not written";
        libr9::eprintln!("ed: {LOST}");
        libr9::exits(LOST);
    }
}

fn usage() -> ! {
    libr9::usage("ed [-] [-o] [file]")
}

fn handle(note: &str) -> bool {
    let is_interrupt = note == "interrupt";
    if is_interrupt {
        IS_INTERRUPTED.store(true, Ordering::Relaxed);
    }
    is_interrupt
}

/// The files, the shell, and where the editor prints.
struct Terminal {
    output: Output,
    /// The descriptor of `output`.
    fd: u64,
}

impl World for Terminal {
    fn print(&mut self, bytes: &[u8]) {
        self.output.write(bytes);
    }

    fn read(&mut self, name: &str, take: &mut dyn FnMut(&[u8]) -> bool) -> Result<(), Failed> {
        let mut read = || -> Result<(), Error> {
            let file = File::open(name, libr9::OREAD)?;
            if file.stat()?.is_dir() {
                return Err("is a directory".into());
            }
            let mut input = Input::new(file);
            while let Some(block) = input.block()? {
                if !take(block) {
                    break;
                }
            }
            Ok(())
        };
        read().map_err(|_| Failed)
    }

    fn write(
        &mut self,
        name: &str,
        is_appended: bool,
        pieces: &mut dyn Iterator<Item = &[u8]>,
    ) -> Result<(), Failed> {
        let write = || -> Result<(), Error> {
            let mut block = Vec::new();
            block.try_reserve_exact(BLOCK_LEN).map_err(|_| "out of memory")?;
            let file = if is_appended { open_end(name)? } else { create(name)? };
            for piece in pieces {
                if block.len() + piece.len() > BLOCK_LEN {
                    file.write(&block)?;
                    block.clear();
                }
                if piece.len() > BLOCK_LEN {
                    file.write(piece)?;
                } else {
                    block.extend_from_slice(piece);
                }
            }
            file.write(&block)?;
            file.close()
        };
        write().map_err(|_| Failed)
    }

    fn shell(&mut self, command: &str) -> Result<(), Failed> {
        let child = match libr9::fork(libr9::RFPROC | libr9::RFFDG).map_err(|_| Failed)? {
            Forked::Child => {
                let _ = File::from_fd(self.fd).dup_to(1);
                libr9::exec("/bin/rc", &["-c", command]);
                libr9::exits(NO_SHELL)
            }
            Forked::Parent(child) => child,
        };
        loop {
            match libr9::wait() {
                Ok(ended) if ended.pid != child => {}
                Ok(ended) if ended.status == NO_SHELL => return Err(Failed),
                Ok(_) => return Ok(()),
                Err(err) if err == INTERRUPTED => {}
                Err(_) => return Err(Failed),
            }
        }
    }

    fn is_interrupted(&mut self) -> bool {
        IS_INTERRUPTED.swap(false, Ordering::Relaxed)
    }
}

fn create(name: &str) -> Result<File, Error> {
    File::create(name, libr9::OWRITE, 0o666)
}

/// Open the file `name` to write after what it holds, or create it.
fn open_end(name: &str) -> Result<File, Error> {
    match File::open(name, libr9::OWRITE) {
        Ok(file) => {
            let len = i64::try_from(file.stat()?.length).map_err(|_| "file too long")?;
            file.seek(len, libr9::SEEK_SET)?;
            Ok(file)
        }
        Err(err) if err.is_not_found() => create(name),
        Err(err) => Err(err),
    }
}
