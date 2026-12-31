//! What the checks share: running a program with its output caught, expecting,
//! and making and reading files.

use alloc::{string::String, vec::Vec};
use core::panic::Location;

use libr9::{Error, File, Forked};

/// The bytes one read or write of a file asks for, which is no divisor of what a
/// 9P message holds.
pub const PIECE: usize = 5000;

/// What a program that has ended left behind.
pub struct Ran {
    pub pid: u64,
    /// All it wrote to descriptor 1.
    pub output: String,
    /// All it wrote to descriptor 2.
    pub errors: String,
    /// Its exit status, empty for success.
    pub status: String,
}

impl Ran {
    /// Expect success, exactly `output` and no diagnostics.
    #[track_caller]
    pub fn expect_ok(&self, output: &str) {
        self.expect_error(output, "", "");
    }

    /// Expect exactly `output`, the diagnostics `errors` and the exit status
    /// `status`.
    #[track_caller]
    pub fn expect_error(&self, output: &str, errors: &str, status: &str) {
        let is_right = self.output == output && self.errors == errors && self.status == status;
        if !is_right {
            libr9::eprintln!("output {:?}", self.output);
            libr9::eprintln!("errors {:?}", self.errors);
            libr9::eprintln!("status {:?}", self.status);
        }
        expect(is_right, "a program did not do as expected");
    }
}

/// Run the program at `path` with `args` and `stdin` as its standard input, and
/// wait for it to end.  `stdin` and what it writes to descriptor 2 must each fit in
/// a pipe, or neither side goes on.
pub fn capture(path: &str, args: &[&str], stdin: &[u8]) -> Ran {
    try_capture(path, args, stdin).unwrap_or_else(|err| libr9::fail(path, err))
}

fn try_capture(path: &str, args: &[&str], stdin: &[u8]) -> Result<Ran, Error> {
    let (input, child_input) = File::pipe()?;
    let (output, child_output) = File::pipe()?;
    let (errors, child_errors) = File::pipe()?;
    let child_ends = [child_input, child_output, child_errors];
    let forked = libr9::fork(libr9::RFPROC | libr9::RFFDG)?;
    if let Forked::Child = forked {
        for (fd, end) in (0..).zip(&child_ends) {
            end.dup_to(fd)?;
        }
        drop((input, output, errors, child_ends));
        libr9::exec(path, args);
        libr9::fail("exec", libr9::last_error())
    }
    drop(child_ends);
    input.write(stdin)?;
    drop(input);
    let output = text(read_to_end(output)?);
    let errors = text(read_to_end(errors)?);
    let ended = libr9::wait()?;
    Ok(Ran { pid: ended.pid, output, errors, status: ended.status })
}

/// End the program, saying where and that `what` went wrong, unless `is_right`.
#[track_caller]
pub fn expect(is_right: bool, what: &str) {
    if !is_right {
        let at = Location::caller();
        libr9::eprintln!("selftest: {}:{}: {what}", at.file(), at.line());
        libr9::exits("selftest: a check failed");
    }
}

/// Make the file `path` with `data` in it.
pub fn write_file(path: &str, data: &[u8]) {
    try_write_file(path, data).unwrap_or_else(|err| libr9::fail(path, err));
}

/// Do as [`write_file`] does for a new file that can be run.
pub fn write_program(path: &str, data: &[u8]) {
    write_with(path, data, 0o755).unwrap_or_else(|err| libr9::fail(path, err));
}

/// Do as [`write_file`] does, or say why not.
pub fn try_write_file(path: &str, data: &[u8]) -> Result<(), Error> {
    write_with(path, data, 0o644)
}

fn write_with(path: &str, data: &[u8], perm: u32) -> Result<(), Error> {
    let file = File::create(path, libr9::OWRITE, perm)?;
    data.chunks(PIECE).try_for_each(|piece| file.write(piece))?;
    file.close()
}

/// All that the file `path` holds.
pub fn read_file(path: &str) -> Vec<u8> {
    try_read_file(path).unwrap_or_else(|err| libr9::fail(path, err))
}

/// All that the file `path` holds, or why it can't be read.
pub fn try_read_file(path: &str) -> Result<Vec<u8>, Error> {
    File::open(path, libr9::OREAD).and_then(read_to_end)
}

/// Remove the files and empty directories `paths`, in that order.
pub fn remove_all(paths: &[&str]) {
    for path in paths {
        libr9::path_remove(path).unwrap_or_else(|err| libr9::fail(path, err));
    }
}

/// Read `file` to its end and close it.
fn read_to_end(file: File) -> Result<Vec<u8>, Error> {
    let mut data = Vec::new();
    let mut piece = [0; PIECE];
    loop {
        match file.read(&mut piece)? {
            0 => break,
            len => data.extend_from_slice(&piece[..len]),
        }
    }
    file.close()?;
    Ok(data)
}

/// `bytes` as text, which all that a command prints is.
fn text(bytes: Vec<u8>) -> String {
    String::from_utf8(bytes).unwrap_or_else(|_| libr9::exits("selftest: a program printed no text"))
}
