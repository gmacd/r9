//! The user program runtime: the entry point, the system call stubs, and what
//! commands share.  A program links this library and defines `main`; the kernel
//! enters the program at [`_start`] with its stack ready and the arguments
//! it was entered with in x0 and x1, which [`_start`] keeps for [`args`].
//!
//! # The shape of a command
//!
//! A command reads its [`flags`], calling [`usage`] when they are wrong, and then
//! does its work on each operand in turn.  The work is a function that returns
//! `Result<_, Error>` and uses `?`: [`File`], [`Input`], [`Dir`], the `path_`
//! functions, [`fork`] and [`wait`] all do.  When it fails, the command does one of
//! two things:
//!
//! - It stops: [`fail`] prints `cat: file: file does not exist` and ends the
//!   program with that error.  `user/cat` does this.
//! - It carries on: [`report`] prints the same line, and the program ends with the
//!   last error reported once `main` returns or calls [`exits`] with nothing to
//!   say.  `user/kill` does this.
//!
//! For a command that carries on and reads files, [`each_input`] opens them, or
//! takes standard input when there are none, and reports the errors.  This copies
//! its input:
//!
//! ```ignore
//! let mut out = Output::stdout();
//! libr9::each_input(flags.operands(), |_name, mut input| {
//!     while let Some(block) = input.block()? { out.write(block) }
//!     Ok(())
//! });
//! ```
//!
//! [`Input::line`] takes the newline off and does not say when the last one is
//! missing, so a command that counts bytes, as `wc` does, or copies exactly reads
//! by [`Input::block`].
//!
//! `cp` and `mv` take their operands with [`each_target`] and copy with [`Copying`].
//!
//! A command that decides by an error asks it, as in `err.is_not_found()`, and does
//! not compare its text.
//!
//! The functions that return a `bool` or an `Option` are the system calls
//! themselves, for programs that test them.
//!
//! # Output
//!
//! What a command produces goes through [`Output`], or through [`print!`] and
//! [`println!`] when it is a line or two.  `Output` is buffered, and written before
//! the program waits or changes its descriptors, and however it ends.  The macros
//! write at once, after anything buffered.  With both, a write that fails ends the
//! program with `cat: write error: file system full`, so there is no result to
//! look at.  Only what goes to descriptor 2 is dropped when it cannot be written.
//!
//! # Notes
//!
//! A note, such as `interrupt`, ends a program that has not said what to do with it
//! with [`on_note`].  A handler can do little more than set an atomic: see there.  So
//! does a write to a pipe that nobody reads, whose note is [`NOTE_CLOSED_PIPE`].

#![no_std]
#![forbid(unsafe_op_in_unsafe_fn)]
#![feature(alloc_error_handler)]

extern crate alloc;

use core::fmt::Write as _;
use core::sync::atomic::{AtomicBool, AtomicUsize, Ordering};

mod allocator;
mod apart;
mod console;
mod copy;
mod dir;
mod env;
mod error;
mod file;
mod identity;
mod input;
mod lists;
mod newfile;
pub mod note;
mod one_thread;
mod output;
mod plumber;
mod process;
pub mod screen;
mod server;
mod syscall;

pub use apart::{run_apart, wait_for};
pub use command::{
    Date, ERR_BOUND, ERR_ELSEWHERE, ERR_NOMEM, Error, Flags, Mode, OwnedStat, Process, Waited,
    columns, expression, path, time,
};
pub use console::Unseen;
pub use copy::{Copying, Fault, each_target, may_be_one};
pub use dir::Dir;
pub use env::{getenv, putenv};
pub use error::{exits, fail, last_error, quiet, report, reported, usage};
pub use file::{
    ERR_OTHERS_POST, File, TIME, file_number, finish_replace, is_host_owner, open_post, own_user,
    path_bind, path_chdir, path_current, path_mount, path_remove, path_replace, path_replace_with,
    path_stat, path_unmount, path_wstat, read_text,
};
pub use identity::{NAMESPACE, become_user};
pub use input::{Input, each_input};
pub use lists::{HOMES, KEEPER, KEYS, USERS, check_list, home_of};
pub use newfile::{NewFile, may_unmark, remove_unfinished, replace_file};
pub use ninep::{
    DMAPPEND, DMDIR, DMEXCL, DMMOUNT, DMTMP, HEADER_LEN, STR_HEADER_LEN, Stat, record_len,
};
pub use note::on_note;
pub use output::Output;
pub use plumber::{PLUMBER, mount_plumber, mount_plumber_at, plumber_posts};
pub use process::{
    Ended, change_groups, fork, has_ended, new_note_group, own_pid, process, processes, wait,
};
pub use server::{Clock, post_server, start_server};
pub use syscall::{
    ENV_VALUE_MAX, ERRSTR_LEN, Forked, MAFTER, MBEFORE, MCREATE, MOUNT, MREPL, NCONT, NDFLT,
    NOTE_CLOSED_PIPE, NOTE_LEN, OCEXEC, OEXCL, OEXEC, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE,
    RFCENVG, RFCFDG, RFCNAMEG, RFENVG, RFFDG, RFMEM, RFNAMEG, RFNOTEG, RFNOWAIT, RFPROC, SEEK_CUR,
    SEEK_END, SEEK_SET, alarm, await_child, bind, brk, chdir, close, create, dup, errstr, exec,
    exits_alone, fd2path, fstat, fwstat, mount, noted, notify, nsec, open, pipe, pread, pwrite,
    read, read_dir, remove, rfork, rfork_thread, sbrk, seek, segattach, segdetach, sleep, stat,
    unmount, write, write_all, wstat,
};

unsafe extern "C" {
    fn main();
}

/// The argument count and the pair array's address the kernel entered the
/// process with, kept for [`args`].  One process runs this library
/// single-threaded, and a fork copies it, so a plain atomic needs no
/// ordering.
static ARGC: AtomicUsize = AtomicUsize::new(0);
static ARGV: AtomicUsize = AtomicUsize::new(0);

/// The entry point the kernel enters at: it keeps the argument count and
/// pair array address the kernel entered it with — the process's
/// arguments, as [`args`] reads them — then calls the program's `main`
/// and exits with the last error it reported, or with an empty message, which
/// is success.  A program entered without arguments keeps a count of zero.
#[unsafe(no_mangle)]
extern "C" fn _start(argc: usize, argv: usize) -> ! {
    ARGC.store(argc, Ordering::Relaxed);
    ARGV.store(argv, Ordering::Relaxed);
    // SAFETY: `main` is the program's own entry, defined in the program
    // that links this runtime; calling it is the runtime's whole work.
    unsafe { main() };
    exits("")
}

/// The arguments the process was entered with, in order: the byte strings
/// the kernel placed at the top of the process's stack, read back through
/// the pair array [`_start`] kept.  The strings live on the process's
/// stack, which lives as long as the process runs, so they live as long
/// as the process.  Bytes that are not text end the process with a
/// message: there is nowhere else for the error to go.
pub fn args() -> impl Iterator<Item = &'static str> {
    raw_args().map(|bytes| match core::str::from_utf8(bytes) {
        Ok(text) => text,
        Err(_) => exits("args: not text"),
    })
}

/// The bytes of the [`args`].
fn raw_args() -> impl Iterator<Item = &'static [u8]> {
    let argc = ARGC.load(Ordering::Relaxed);
    let argv = ARGV.load(Ordering::Relaxed);
    (0..argc).map(move |i| {
        let pair = (argv + i * 2 * core::mem::size_of::<u64>()) as *const u64;
        // SAFETY: the pair array holds `argc` (pointer, length) pairs the
        // kernel wrote, 16-byte aligned, and lives on the process's stack
        // for as long as the process runs, so the two reads at the pair's
        // address stay in bounds and aligned.
        let (ptr, len) = unsafe { (pair.read(), pair.add(1).read()) };
        // SAFETY: the pair names `len` bytes the kernel wrote at the top
        // of the process's stack, in the segment the process runs in, so
        // the slice is whole and readable for as long as the process runs.
        unsafe { core::slice::from_raw_parts(ptr as *const u8, len as usize) }
    })
}

/// The program's own [`Flags`]: its arguments after its name.
pub fn flags() -> Flags<'static, impl Iterator<Item = &'static str>> {
    Flags::new(args().skip(1))
}

/// Whether the program is ending in [`abort`].
static IS_ABORTING: AtomicBool = AtomicBool::new(false);

/// The panic handler: it ends the program by [`abort`], with the place of the panic and its
/// message.
#[panic_handler]
fn panic(info: &core::panic::PanicInfo) -> ! {
    match info.location() {
        Some(at) => abort(format_args!("panicked at {at}: {}", info.message())),
        None => abort(format_args!("panicked: {}", info.message())),
    }
}

/// End the program as one that went wrong by its own fault: print `program: why` to
/// descriptor 2, write what is buffered as far as that goes, and end with the status
/// `panic`.  The kernel records the stack in `/proc/crash`.  When the program gets here again
/// meanwhile, by a panic in the printing of `why`, it ends at once.
///
/// Nothing keeps the program from that end: notes are ignored from here on, that of a closed
/// pipe too, and what is not written after about a second is lost.
///
/// A note handler may call this, but there the kernel gives the program no notes, and one that it
/// causes itself ends it.  So a child writes in its place, which the program doesn't wait for: what
/// it says can come after its end.  The child has all the program's descriptors, and stays while a
/// pipe is full that somebody may still read; only a kill ends it then.  When it can't be made
/// nothing is printed.
pub fn abort(why: core::fmt::Arguments) -> ! {
    if !IS_ABORTING.swap(true, Ordering::Relaxed) {
        if syscall::is_handling_note() {
            if let Some(Forked::Child) = syscall::rfork_as_it_is(RFPROC | RFNOWAIT) {
                write_last_words(why);
                syscall::exits("")
            }
        } else {
            note::begin_last_words();
            write_last_words(why);
        }
    }
    syscall::trap_panic()
}

/// Write `program: why` to descriptor 2, and what is buffered, as far as that goes.
fn write_last_words(why: core::fmt::Arguments) {
    let name = raw_args().next().and_then(|name| core::str::from_utf8(name).ok());
    let name = path::base_name(name.unwrap_or("?"));
    let _ = print_now(2, format_args!("{name}: {why}\n"));
    output::flush_if_able();
}

/// The most bytes the print buffer holds at once.
const PRINT_BUF_LEN: usize = 256;

/// The writer [`print`] fills and [`print!`] and [`println!`] write
/// through: it collects the formatted bytes into a fixed buffer, with no
/// heap, and writes them to the descriptor `fd` when the buffer fills, when
/// a newline ends a line, and when [`print`] returns.
struct PrintBuf {
    fd: u64,
    result: Result<(), Error>,
    bytes: [u8; PRINT_BUF_LEN],
    len: usize,
}

impl PrintBuf {
    /// A fresh empty buffer for the descriptor `fd`.
    fn new(fd: u64) -> PrintBuf {
        PrintBuf { fd, result: Ok(()), bytes: [0; PRINT_BUF_LEN], len: 0 }
    }

    /// Write the collected bytes to the descriptor, unless a write failed before,
    /// and empty the buffer.
    fn flush(&mut self) {
        if self.result.is_ok() {
            self.result = file::write_whole(self.fd, &self.bytes[..self.len], -1);
        }
        self.len = 0;
    }
}

impl core::fmt::Write for PrintBuf {
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        for &b in s.as_bytes() {
            if self.len == self.bytes.len() {
                self.flush();
            }
            self.bytes[self.len] = b;
            self.len += 1;
            if b == b'\n' {
                self.flush();
            }
        }
        Ok(())
    }
}

/// Print `args` to the descriptor `fd`: the bytes go out as they
/// are formatted, a line ending at each newline, and the buffer's end
/// flushing what is left.  Buffered [`Output`] goes first.  A write that fails
/// ends the program, as one of `Output` does, but on descriptor 2 it is dropped:
/// there is nowhere else for the error to go.
pub fn print(fd: u64, args: core::fmt::Arguments) {
    note::refuse_in_handler("cannot print or report");
    output::flush();
    let result = print_now(fd, args);
    if fd != 2 {
        output::end_on_error(result)
    }
}

/// Print `args` to `fd`, before anything buffered.
fn print_now(fd: u64, args: core::fmt::Arguments) -> Result<(), Error> {
    let mut buf = PrintBuf::new(fd);
    let _ = buf.write_fmt(args);
    buf.flush();
    buf.result
}

/// Print `args` to descriptor 1, the console, without a newline.
#[macro_export]
macro_rules! print {
    ($($arg:tt)*) => {
        $crate::print(1, format_args!($($arg)*))
    };
}

/// Print `args` and a newline to descriptor 1, the console: the line goes
/// out in one write.
#[macro_export]
macro_rules! println {
    () => {
        $crate::print(1, format_args!("\n"))
    };
    ($($arg:tt)*) => {
        $crate::print(1, format_args!("{}\n", format_args!($($arg)*)))
    };
}

/// Print `args` and a newline to descriptor 2, where errors go.
#[macro_export]
macro_rules! eprintln {
    () => {
        $crate::print(2, format_args!("\n"))
    };
    ($($arg:tt)*) => {
        $crate::print(2, format_args!("{}\n", format_args!($($arg)*)))
    };
}
