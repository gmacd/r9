//! Buffered input.

use command::InputBuffer;

use crate::{Error, File, OREAD, report};

/// A file read by lines or by blocks.
///
/// ```ignore
/// while let Some(line) = input.line()? {
/// ```
pub struct Input {
    file: File,
    buffer: InputBuffer,
}

impl Input {
    /// The input that `file`, open for reading, gives.
    pub fn new(file: File) -> Input {
        Input { file, buffer: InputBuffer::new() }
    }

    /// The input the file at `path` gives.
    pub fn open(path: &str) -> Result<Input, Error> {
        File::open(path, OREAD).map(Input::new)
    }

    /// The input descriptor 0 gives.
    pub fn stdin() -> Input {
        Input::new(File::stdin())
    }

    /// The next line without its newline, or `None` at the end.  A line may have
    /// any length.  A last line that has no newline is returned like any other, so
    /// lines do not say how many bytes the file has: counting and exact copying use
    /// [`block`](Input::block).
    pub fn line(&mut self) -> Result<Option<&[u8]>, Error> {
        self.buffer.line(|buf| self.file.read(buf))
    }

    /// The next bytes, as many as there are at once, or `None` at the end.  Every
    /// byte of the file comes once, so this is for counting and exact copying.
    pub fn block(&mut self) -> Result<Option<&[u8]>, Error> {
        self.buffer.block(|buf| self.file.read(buf))
    }
}

/// Do `work` on the input of each file in `operands`, which it is also given the
/// name of, or once on standard input, with an empty name, when there are none.
/// An error, of opening a file or of `work`, is [`report`]ed and the next file
/// gets its turn.
pub fn each_input<'a>(
    operands: impl Iterator<Item = &'a str>,
    mut work: impl FnMut(&str, Input) -> Result<(), Error>,
) {
    let mut operands = operands.peekable();
    if operands.peek().is_none()
        && let Err(err) = work("", Input::stdin())
    {
        report("stdin", err);
    }
    for path in operands {
        if let Err(err) = Input::open(path).and_then(|input| work(path, input)) {
            report(path, err);
        }
    }
}
