//! `stack [pid]` prints the stacks of the programs that crashed last, the newest last, or that of
//! the process `pid`, with the names of the functions from the programs' files.
//!
//! The kernel keeps the crashes in `/proc/crash`.  A program whose names can't be had is printed
//! with addresses and the reason.  The exit status then is still empty.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

extern crate alloc;

use alloc::{format, string::String, vec, vec::Vec};

use debug::{Code, Crash, Names, names_range, records, write_stack};
use libr9::{Error, File, Output};

/// The file of the crashes.
const CRASHES: &str = "/proc/crash";

/// The most bytes that are read of it, which is several times what the kernel keeps.
const CRASHES_MAX: usize = 64 << 10;

/// How often it is read, as long as crashes come meanwhile that shift the text.
const TRIES: usize = 8;

/// The bytes of a table of names that are read at once.
const PIECE: usize = 64 << 10;

/// The program's main: the runtime's `_start` calls it.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() {
        usage()
    }
    let operands: Vec<&str> = flags.operands().collect();
    let pid: Option<u64> = match operands[..] {
        [] => None,
        [pid] => Some(pid.parse().unwrap_or_else(|_| usage())),
        _ => usage(),
    };
    let text = crashes().unwrap_or_else(|err| libr9::fail(CRASHES, err));
    let mut out = Output::stdout();
    let mut is_found = false;
    for record in records(&text) {
        match record {
            Some(crash) if pid.is_none_or(|pid| pid == crash.pid) => {
                is_found = true;
                out.write(stack(&crash).as_bytes());
            }
            Some(_) => {}
            None => libr9::report(CRASHES, "a record is damaged".into()),
        }
    }
    if let Some(pid) = pid.filter(|_| !is_found) {
        libr9::report(&format!("{pid}"), "no crash is recorded".into());
    }
}

fn usage() -> ! {
    libr9::usage("stack [pid]")
}

/// The text of the file of the crashes.  One read has only a part of a long one, so it is read
/// until its start is the same afterwards and all records are whole.
fn crashes() -> Result<String, Error> {
    let file = File::open(CRASHES, libr9::OREAD)?;
    let (mut text, mut again) = (vec![0; CRASHES_MAX], vec![0; CRASHES_MAX]);
    let mut len = 0;
    for _ in 0..TRIES {
        len = fill(&file, 0, &mut text)?;
        let len_again = read_at(&file, 0, &mut again)?.min(len);
        let is_whole = str::from_utf8(&text[..len]).is_ok_and(|t| records(t).all(|r| r.is_some()));
        if text[..len_again] == again[..len_again] && is_whole {
            break;
        }
    }
    Ok(String::from_utf8_lossy(&text[..len]).into_owned())
}

/// The lines for `crash`.
fn stack(crash: &Crash) -> String {
    let program = match crash.text {
        Some(path) => Program::open(path).map_err(|failure| failure.0),
        None => Err("unknown, as no exec started it".into()),
    };
    let names = program
        .as_ref()
        .map_err(|err| *err)
        .and_then(|program| Names::parse(&program.names).map_err(|err| Error::from(err.as_str())));
    let mut text = String::new();
    let _ = write_stack(&mut text, crash, names.as_ref().map_err(|err| err.as_str()), |address| {
        program.as_ref().is_ok_and(|program| program.follows_call(address))
    });
    text
}

/// What is read of a program's file.
struct Program {
    file: File,
    code: Code,
    /// The table of names, unchecked.
    names: Vec<u8>,
}

impl Program {
    fn open(path: &str) -> Result<Program, Failure> {
        let file = File::open(path, libr9::OREAD).map_err(Failure)?;
        let read = |at, buf: &mut [u8]| read_all(&file, at, buf);
        let (code, range) = (Code::find(read)?, names_range(read)?);
        let mut names = Vec::new();
        let mut at = range.start;
        while at < range.end {
            let len = usize::try_from(range.end - at).map_or(PIECE, |rest| rest.min(PIECE));
            names.try_reserve(len).map_err(|_| Failure(libr9::ERR_NOMEM.into()))?;
            let done = names.len();
            names.resize(done + len, 0);
            if fill(&file, at, &mut names[done..]).map_err(Failure)? < len {
                return Err(debug::Error::BadNames.into());
            }
            at += len as u64;
        }
        Ok(Program { file, code, names })
    }

    fn follows_call(&self, address: u64) -> bool {
        self.code.follows_call(address, |at, buf| read_all(&self.file, at, buf))
    }
}

/// Why a program's names can't be had.
struct Failure(Error);

impl From<debug::Error> for Failure {
    fn from(err: debug::Error) -> Failure {
        Failure(err.as_str().into())
    }
}

/// Read all of `buf` from `at` on, where a program that is whole has that much.
fn read_all(file: &File, at: u64, buf: &mut [u8]) -> Result<(), Failure> {
    let len = fill(file, at, buf).map_err(Failure)?;
    if len < buf.len() { Err(debug::Error::NotElf.into()) } else { Ok(()) }
}

/// Read into all of `buf` from `at` on, or up to the end of `file`, and return how much that was.
fn fill(file: &File, at: u64, buf: &mut [u8]) -> Result<usize, Error> {
    let mut len = 0;
    while len < buf.len() {
        match read_at(file, at.saturating_add(len as u64), &mut buf[len..])? {
            0 => break,
            more => len += more,
        }
    }
    Ok(len)
}

/// Read once into `buf` from `at` on.  No file goes on where a signed number ends.
fn read_at(file: &File, at: u64, buf: &mut [u8]) -> Result<usize, Error> {
    match i64::try_from(at) {
        Ok(at) => libr9::pread(file.fd(), buf, at).ok_or_else(libr9::last_error),
        Err(_) => Ok(0),
    }
}
