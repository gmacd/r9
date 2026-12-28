//! The user program runtime: the entry point, the system call stubs, the
//! printing on descriptors 1 and 2, the command-line flags, the environment
//! variables, the allocator, and the panic handler.  A program links this library and defines `main`; the kernel
//! enters the program at [`_start`] with its stack ready and the arguments
//! it was entered with in x0 and x1, which [`_start`] keeps for [`args`].

#![no_std]
#![forbid(unsafe_op_in_unsafe_fn)]
#![feature(alloc_error_handler)]

extern crate alloc;

use core::fmt::Write as _;
use core::sync::atomic::{AtomicUsize, Ordering};

mod allocator;
mod env;
mod flags;
pub mod screen;
mod syscall;

pub use env::{getenv, putenv};
pub use flags::{Flags, flags};
pub use ninep::{DMDIR, HEADER_LEN, STR_HEADER_LEN, Stat, record_len};
pub use syscall::{
    ENV_VALUE_MAX, Forked, MAFTER, MBEFORE, MCREATE, MOUNT, MREPL, OCEXEC, OEXEC, ORCLOSE, ORDWR,
    OREAD, OTRUNC, OWRITE, RFCENVG, RFCFDG, RFCNAMEG, RFENVG, RFFDG, RFNAMEG, RFNOWAIT, RFPROC,
    SEEK_CUR, SEEK_END, SEEK_SET, await_child, bind, brk, chdir, close, create, dup, errstr, exec,
    exits, fd2path, fstat, fwstat, mount, nsec, open, pipe, pread, pwrite, read, read_dir, remove,
    rfork, sbrk, seek, sleep, stat, unmount, write, write_all, wstat,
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
/// and exits with an empty message, which is success.  A program entered
/// without arguments keeps a count of zero.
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
        let bytes: &'static [u8] =
            unsafe { core::slice::from_raw_parts(ptr as *const u8, len as usize) };
        match core::str::from_utf8(bytes) {
            Ok(text) => text,
            Err(_) => exits("args: not text"),
        }
    })
}

/// The panic handler: a panic ends the process with `panic` as the reason
/// its parent collects.
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    exits("panic")
}

/// The most bytes of an error string [`fail`] reports: what `exits` carries.
const FAIL_LEN: usize = 64;

/// End the program `name` because a system call failed: print its error
/// string to descriptor 2 as `<name>: <error>` and exit with it.
pub fn fail(name: &str) -> ! {
    let mut buf = [0u8; FAIL_LEN];
    let err = errstr(&mut buf).unwrap_or("unknown error");
    eprintln!("{name}: {err}");
    exits(err)
}

/// The most bytes the print buffer holds at once.
const PRINT_BUF_LEN: usize = 256;

/// The writer [`print`] fills and [`print!`] and [`println!`] write
/// through: it collects the formatted bytes into a fixed buffer, with no
/// heap, and writes them to the descriptor `fd` when the buffer fills, when
/// a newline ends a line, and when [`print`] returns.
struct PrintBuf {
    fd: u64,
    bytes: [u8; PRINT_BUF_LEN],
    len: usize,
}

impl PrintBuf {
    /// A fresh empty buffer for the descriptor `fd`.
    fn new(fd: u64) -> PrintBuf {
        PrintBuf { fd, bytes: [0; PRINT_BUF_LEN], len: 0 }
    }

    /// Write the collected bytes to the descriptor and empty the buffer.
    fn flush(&mut self) {
        if self.len > 0 {
            let _ = write_all(self.fd, &self.bytes[..self.len]);
            self.len = 0;
        }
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
/// flushing what is left.  A write that fails is dropped: there is
/// nowhere else for the error to go.
pub fn print(fd: u64, args: core::fmt::Arguments) {
    let mut buf = PrintBuf::new(fd);
    let _ = buf.write_fmt(args);
    buf.flush();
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
