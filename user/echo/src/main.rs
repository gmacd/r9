//! Plan 9's `echo`: it prints its arguments after its own name,
//! separated by spaces, then a newline; `-n` as the first argument
//! suppresses the newline.  The line goes out in one write when it fits in
//! [`LINE_LEN`] bytes, since a file such as one in `/srv` takes each write for
//! a message of its own.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

/// The most bytes one write carries: as many as the kernel takes in one.
const LINE_LEN: usize = 8 * 1024;

/// The bytes collected for the next write.
struct Line {
    bytes: [u8; LINE_LEN],
    len: usize,
}

impl Line {
    /// Add `text`, writing the line out each time it is full and more follows.
    fn push(&mut self, mut text: &[u8]) {
        while !text.is_empty() {
            if self.len == LINE_LEN {
                self.flush();
            }
            let n = text.len().min(LINE_LEN - self.len);
            self.bytes[self.len..self.len + n].copy_from_slice(&text[..n]);
            self.len += n;
            text = &text[n..];
        }
    }

    /// Write the collected bytes to descriptor 1, or end the program with the
    /// error when they do not go out.
    fn flush(&mut self) {
        if !libr9::write_all(1, &self.bytes[..self.len]) {
            libr9::fail("echo");
        }
        self.len = 0;
    }
}

/// The program's main: the runtime's `_start` calls it.  It prints the
/// arguments after the first, space-separated, then a newline — or, when
/// the first argument is `-n`, the arguments without the newline.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut line = Line { bytes: [0; LINE_LEN], len: 0 };
    let mut args = libr9::args().skip(1).peekable();
    let newline = args.next_if_eq(&"-n").is_none();
    for (i, arg) in args.enumerate() {
        if i > 0 {
            line.push(b" ");
        }
        line.push(arg.as_bytes());
    }
    if newline {
        line.push(b"\n");
    }
    line.flush();
}
