//! Plan 9's `rc`: `rc [-srdiIlxepvV] [-c command] [-m initial] [file [arg ...]]` runs
//! commands from `command`, from `file`, or from standard input.
//!
//! The `rc` crate has the language and the interpreter, and says what they do.  This is
//! the machine it runs on: children by `fork`, programs by `exec`, `/env` and `/proc`.
//!
//! What a program cannot be given is refused before the kernel is asked: a path or an
//! argument that is not text.  The kernel takes 512 KiB of arguments, with 16 bytes for
//! each, and a variable of 8 KiB.
//!
//! An interactive shell takes the console's interrupt key for the note group that it is in
//! before each prompt.  `rfork` refuses `m`, which the kernel has nothing for.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec::Vec};
use core::mem::ManuallyDrop;
use core::sync::atomic::{AtomicU32, Ordering};

use libr9::{Dir, File, Forked};
use rc::{Directories, Entry, Error, Job, Machine, Mode, State, Task, Waited};

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut arguments = libr9::args().map(|argument| argument.as_bytes().to_vec());
    let name = arguments.next().unwrap_or_default();
    let arguments: Vec<_> = arguments.collect();
    let _ = libr9::on_note(keep_note);
    let pid = libr9::own_pid().unwrap_or_else(|err| libr9::fail("pid", err));
    exits(&rc::run(&mut System { pid }, &name, &arguments))
}

/// The notes that the shell deals with.
const NOTES: [&str; 3] = ["interrupt", "hangup", "alarm"];

/// The notes that came and that the shell hasn't seen, a bit for each of [`NOTES`].
static CAME: AtomicU32 = AtomicU32::new(0);

/// The note handler.  Any other note ends the program.
fn keep_note(text: &str) -> bool {
    match NOTES.iter().position(|note| *note == text) {
        Some(index) => {
            CAME.fetch_or(1 << index, Ordering::Relaxed);
            true
        }
        None => false,
    }
}

fn exits(status: &[u8]) -> ! {
    libr9::exits(&String::from_utf8_lossy(status))
}

/// The kernel, as the interpreter uses it.
struct System {
    pid: u64,
}

fn error(err: libr9::Error) -> Error {
    Error::new(err.as_str())
}

/// Bytes that go to the kernel as text.
fn text(bytes: &[u8]) -> Result<&str, Error> {
    core::str::from_utf8(bytes).map_err(|_| Error::new("not text"))
}

/// The open file `descriptor`, which stays open.
fn borrowed(descriptor: u32) -> ManuallyDrop<File> {
    ManuallyDrop::new(File::from_fd(descriptor.into()))
}

/// The path of an entry of the environment.
fn entry_path(name: &str) -> String {
    format!("/env/{name}")
}

impl Directories for System {
    fn names(&mut self, directory: &[u8]) -> Result<Vec<Vec<u8>>, Error> {
        let entries = text(directory)
            .and_then(|path| Dir::open(path).and_then(|mut dir| dir.read_all()).map_err(error));
        let names = entries.unwrap_or_default().into_iter().map(|entry| entry.name.into_bytes());
        Ok(names.collect())
    }

    fn exists(&mut self, path: &[u8]) -> Result<bool, Error> {
        let stat = text(path).and_then(|path| libr9::path_stat(path).map_err(error));
        Ok(stat.is_ok_and(|stat| stat.is_dir() || !path.ends_with(b"/")))
    }
}

impl Machine for System {
    fn open(&mut self, path: &[u8], mode: Mode) -> Result<u32, Error> {
        const PERMISSIONS: u32 = 0o666;
        let path = text(path)?;
        let file = match mode {
            Mode::Read => File::open(path, libr9::OREAD),
            Mode::ReadWrite => File::open(path, libr9::ORDWR),
            Mode::Write => File::create(path, libr9::OWRITE, PERMISSIONS),
            Mode::Append => File::append(path, PERMISSIONS),
        };
        file.map(|file| file.into_fd() as u32).map_err(error)
    }

    fn open_private(&mut self, path: &[u8]) -> Result<u32, Error> {
        const PRIVATE: u32 = 0o600;
        let path = text(path)?;
        let file = match File::append(path, libr9::DMAPPEND | PRIVATE).map_err(error) {
            Err(error) if error.message() != "interrupted" => {
                File::append(path, PRIVATE).map_err(self::error)
            }
            file => file,
        };
        file.map(|file| file.into_fd() as u32)
    }

    fn pipe(&mut self) -> Result<(u32, u32), Error> {
        let (reader, writer) = File::pipe().map_err(error)?;
        Ok((reader.into_fd() as u32, writer.into_fd() as u32))
    }

    fn copy(&mut self, from: u32, to: u32) -> Result<(), Error> {
        borrowed(from).dup_to(to.into()).map_err(error)
    }

    fn close(&mut self, descriptor: u32) -> Result<(), Error> {
        File::from_fd(descriptor.into()).close().map_err(error)
    }

    fn read(&mut self, descriptor: u32, buffer: &mut [u8]) -> Result<usize, Error> {
        borrowed(descriptor).read(buffer).map_err(error)
    }

    fn write(&mut self, descriptor: u32, bytes: &[u8]) -> Result<(), Error> {
        borrowed(descriptor).write(bytes).map_err(error)
    }

    fn change_directory(&mut self, path: &[u8]) -> Result<(), Error> {
        libr9::path_chdir(text(path)?).map_err(error)
    }

    /// Whether the kernel lets the file be opened to execute: not every device gives its
    /// files permissions in their stat.
    fn is_program(&mut self, path: &[u8]) -> bool {
        text(path).is_ok_and(|path| {
            let stat = File::open(path, libr9::OEXEC).and_then(|file| file.stat());
            stat.is_ok_and(|stat| !stat.is_dir())
        })
    }

    /// This is interrupted if a note has come that the shell hasn't seen, since it was not for
    /// the child, which nobody would tell.  One that comes later goes to the child too, unless that
    /// has a note group of its own.
    fn start(&mut self, state: &mut State, job: &Job) -> Result<u64, Error> {
        let group = if job.is_background { libr9::RFNOTEG } else { 0 };
        let is_write = matches!(job.task, Task::Write(_));
        let parent = if is_write { libr9::RFNOWAIT } else { 0 };
        let flags = libr9::RFPROC | libr9::RFFDG | libr9::RFENVG | group | parent;
        if CAME.load(Ordering::Relaxed) != 0 {
            return Err(Error::new("interrupted"));
        }
        match libr9::fork(flags).map_err(error)? {
            Forked::Parent(pid) => Ok(pid),
            Forked::Child => {
                if job.is_background {
                    CAME.store(0, Ordering::Relaxed);
                }
                exits(&rc::run_job(self, state, job))
            }
        }
    }

    /// A note that the shell has not looked at ends the process, as it would the program.
    fn exec(&mut self, path: &[u8], arguments: &[Vec<u8>]) -> Result<Vec<u8>, Error> {
        let arguments: Result<Vec<_>, _> =
            arguments.iter().map(|argument| text(argument)).collect();
        let (path, arguments) = (text(path)?, arguments?);
        libr9::notify(None);
        if let Some(note) = self.take_note() {
            exits(&note);
        }
        libr9::exec(path, &arguments);
        Err(error(libr9::last_error()))
    }

    /// `/proc` leaves out a process that ended, also before its parent has waited for it.
    fn has_ended(&mut self, pid: u64) -> bool {
        matches!(libr9::process(pid), Ok(None))
    }

    /// A note that has come already doesn't end the kernel's wait, so there is a look first.
    fn wait(&mut self) -> Result<Waited, Error> {
        if CAME.load(Ordering::Relaxed) != 0 {
            return Ok(Waited::Interrupted);
        }
        match libr9::wait() {
            Ok(ended) => Ok(Waited::Ended(ended.pid, ended.status.into_bytes())),
            Err(err) if err == "wait: no children" => Ok(Waited::Nobody),
            Err(err) if err == "interrupted" => Ok(Waited::Interrupted),
            Err(err) => Err(error(err)),
        }
    }

    fn rfork(&mut self, letters: &[u8]) -> Result<(), Error> {
        let mut flags = 0;
        for letter in letters {
            flags |= match letter {
                b'n' => libr9::RFNAMEG,
                b'N' => libr9::RFCNAMEG,
                b'e' => libr9::RFENVG,
                b'E' => libr9::RFCENVG,
                b's' => libr9::RFNOTEG,
                b'f' => libr9::RFFDG,
                b'F' => libr9::RFCFDG,
                _ => return Err(Error::new("bad flags")),
            };
        }
        libr9::rfork(flags).map(|_| ()).ok_or_else(|| error(libr9::last_error()))
    }

    fn environment(&mut self) -> Result<Vec<Entry>, Error> {
        let mut entries = Vec::new();
        let mut value = alloc::vec![0; libr9::ENV_VALUE_MAX];
        for entry in Dir::open("/env").and_then(|mut dir| dir.read_all()).map_err(error)? {
            if let Ok(value) = libr9::getenv(&entry.name, &mut value) {
                entries.push((entry.name.into_bytes(), value.to_vec()));
            }
        }
        Ok(entries)
    }

    fn set_environment(&mut self, name: &[u8], value: Option<&[u8]>) -> Result<(), Error> {
        let name = text(name)?;
        match value {
            Some(value) => libr9::putenv(name, value).map_err(error),
            None if name.contains('/') => Ok(()),
            None => match libr9::path_remove(&entry_path(name)) {
                Err(err) if !err.is_not_found() => Err(error(err)),
                _ => Ok(()),
            },
        }
    }

    /// This names the process, since a file server that has its own `/dev/consctl`, as that of
    /// a window, can't tell who writes.
    fn claim_console(&mut self) {
        let message = format!("notegroup {}", self.pid);
        let _ = File::open("/dev/consctl", libr9::OWRITE)
            .and_then(|console| console.write(message.as_bytes()));
    }

    fn is_console(&mut self, descriptor: u32) -> bool {
        borrowed(descriptor).is_console()
    }

    fn take_note(&mut self) -> Option<Vec<u8>> {
        let came = CAME.load(Ordering::Relaxed);
        let index = (0..NOTES.len()).find(|index| came & (1 << index) != 0)?;
        CAME.fetch_and(!(1 << index), Ordering::Relaxed);
        Some(NOTES[index].as_bytes().to_vec())
    }

    fn pid(&self) -> u64 {
        self.pid
    }
}
