//! The user program runtime: the entry point, the system call stubs, the
//! printing on descriptor 1, and the panic handler.  A program links this
//! library and defines `main`; the kernel enters the program at [`_start`]
//! with its stack already ready, so the runtime sets up nothing.

#![no_std]
#![forbid(unsafe_op_in_unsafe_fn)]

use core::fmt::Write as _;

mod syscall;

pub use ninep::{DMDIR, Stat};
pub use syscall::{
    Forked, OCEXEC, OEXEC, ORCLOSE, ORDWR, OREAD, OTRUNC, OWRITE, RFCFDG, RFFDG, RFNOWAIT, RFPROC,
    SEEK_CUR, SEEK_END, SEEK_SET, await_child, brk, chdir, close, dup, errstr, exits, fd2path,
    fstat, nsec, open, pread, pwrite, read, read_dir, rfork, sbrk, seek, sleep, stat, write,
};

unsafe extern "C" {
    fn main();
}

/// The entry point the kernel enters at: it sets up nothing the kernel has
/// not already, the stack is ready, so it calls the program's `main` and
/// then exits with an empty message, which is success.
#[unsafe(no_mangle)]
extern "C" fn _start() -> ! {
    // SAFETY: `main` is the program's own entry, defined in the program
    // that links this runtime; calling it is the runtime's whole work.
    unsafe { main() };
    exits("")
}

/// The panic handler: a panic ends the process with `panic` as the reason
/// its parent collects.
#[panic_handler]
fn panic(_info: &core::panic::PanicInfo) -> ! {
    exits("panic")
}

/// The most bytes the print buffer holds at once.
const PRINT_BUF_LEN: usize = 256;

/// The writer [`print`] fills and [`print!`] and [`println!`] write
/// through: it collects the formatted bytes into a fixed buffer, with no
/// heap, and writes them to descriptor 1 — the console — when the buffer
/// fills, when a newline ends a line, and when [`print`] returns.
struct PrintBuf {
    bytes: [u8; PRINT_BUF_LEN],
    len: usize,
}

impl PrintBuf {
    /// A fresh empty buffer.
    fn new() -> PrintBuf {
        PrintBuf { bytes: [0; PRINT_BUF_LEN], len: 0 }
    }

    /// Write the collected bytes to descriptor 1 and empty the buffer.
    fn flush(&mut self) {
        if self.len > 0 {
            let _ = syscall::pwrite(1, &self.bytes[..self.len], -1);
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

/// Print `args` to descriptor 1, the console: the bytes go out as they
/// are formatted, a line ending at each newline, and the buffer's end
/// flushing what is left.  A write that fails is dropped: there is
/// nowhere else for the error to go.
pub fn print(args: core::fmt::Arguments) {
    let mut buf = PrintBuf::new();
    let _ = buf.write_fmt(args);
    buf.flush();
}

/// Print `args` to descriptor 1, the console, without a newline.
#[macro_export]
macro_rules! print {
    ($($arg:tt)*) => {
        $crate::print(format_args!($($arg)*))
    };
}

/// Print `args` and a newline to descriptor 1, the console: the line goes
/// out in one write.
#[macro_export]
macro_rules! println {
    () => {
        $crate::print(format_args!("\n"))
    };
    ($($arg:tt)*) => {
        $crate::print(format_args!("{}\n", format_args!($($arg)*)))
    };
}
