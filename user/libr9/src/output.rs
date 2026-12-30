//! Buffered output.

use core::fmt;

use command::OutputBuffers;

use crate::error::Line;
use crate::file::write_whole;
use crate::one_thread::OneThread;
use crate::{Error, File, print_now, syscall};

/// What is not yet written, of every [`Output`].
static BUFFERS: OneThread<OutputBuffers> = OneThread::new(OutputBuffers::new());

/// A file written through a buffer.  `write!` and `writeln!` work on it.
///
/// The buffer is written when it is full, before the program waits or changes its
/// descriptors, when the `Output` is dropped, and when the program ends in any way
/// but being killed.  When a write fails the program prints
/// `program: write error: ` and the error, and exits with it.  A command that is to
/// go on after a failed write uses [`File::write`](crate::File::write), which writes
/// what is buffered first, so the two keep their order on one descriptor.
pub struct Output(File);

impl Output {
    /// The output that goes to `file`, open for writing.
    pub fn new(file: File) -> Output {
        Output(file)
    }

    /// The output that goes to descriptor 1.
    pub fn stdout() -> Output {
        Output(File::stdout())
    }

    /// Write `bytes`.
    pub fn write(&mut self, bytes: &[u8]) {
        end_on_error(BUFFERS.with(|buffers| buffers.write(self.0.fd(), bytes, write_out)));
    }

    /// Write formatted text, for `write!`.
    pub fn write_fmt(&mut self, args: fmt::Arguments) {
        let _ = fmt::Write::write_fmt(&mut Text(self), args);
    }

    /// Write out what is in the buffer.
    pub fn flush(&mut self) {
        flush();
    }
}

impl Drop for Output {
    fn drop(&mut self) {
        flush();
        BUFFERS.with(|buffers| buffers.forget(self.0.fd()));
    }
}

/// An [`Output`] as the formatter sees it.
struct Text<'a>(&'a mut Output);

impl fmt::Write for Text<'_> {
    fn write_str(&mut self, text: &str) -> fmt::Result {
        self.0.write(text.as_bytes());
        Ok(())
    }
}

/// Write out every buffer: before the program reads, sleeps, waits for a child,
/// forks, execs, or closes or duplicates a descriptor.  This is one test when
/// nothing was ever buffered.
pub fn flush() {
    end_on_error(BUFFERS.try_with(|buffers| buffers.flush(write_out)).unwrap_or(Ok(())));
}

/// Write out every buffer, as far as they can be, in a program that ends for something else.
pub fn flush_if_able() {
    let _ = BUFFERS.try_with(|buffers| buffers.flush(write_out));
}

fn write_out(fd: u64, bytes: &[u8]) -> Result<(), Error> {
    write_whole(fd, bytes, -1)
}

/// End the program when a write failed.  That error is the one printed: the other
/// buffers are written after it, as far as they can be.
pub fn end_on_error(result: Result<(), Error>) {
    if let Err(err) = result {
        let _ = print_now(2, format_args!("{}\n", Line("write error", err)));
        flush_if_able();
        syscall::exits(err.as_str())
    }
}
