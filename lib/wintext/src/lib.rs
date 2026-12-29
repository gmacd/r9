//! The text of a window, without system calls: what programs print there, what is typed,
//! and which part of it is to be seen.
//!
//! A [`Terminal`] does what the kernel's console and a serial terminal do together.  What is
//! typed is edited by the same [`Line`] as there and echoed at the cursor.  Any bytes at all
//! can be written: each character is one of Latin-1 or shows as `?`, as does what is no
//! UTF-8, and a character may be cut in two between two writes.
//!
//! - A newline ends the row, and a tab goes to the next of the stops, which are 8 columns
//!   apart.
//! - A return goes to the start of the row and a backspace back by one column, and what
//!   comes then is written over what is there.
//! - Other control characters are left out.
//!
//! A row that is full goes on in the next, and when the window gets another size all rows are
//! wrapped anew.  The last [`KEPT`] characters are kept.  The view
//! follows the end of the text, until it is scrolled away from there.
//!
//! [`Text`] is that without the typing and the bytes: it wraps the rows, has the view, and
//! says which cells are to be drawn anew.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

#[cfg(test)]
mod tests;
mod text;
mod utf8;

use input::line::{Echo, Line, Source, is_continuation};

use utf8::Decoder;

pub use text::{Cells, INK, KEPT, PAPER, Text};

/// What the delete key types.
const DELETE: char = '\x7f';

/// A note that a key has sent to the programs of the window.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Note {
    Interrupt,
    Hangup,
}

/// The text of a window, and what was typed there and nobody has read.
pub struct Terminal {
    text: Text,
    line: Line,
    printed: Decoder,
}

impl Terminal {
    /// One without text, in a window of `width` by `height` pixels.
    pub fn new(width: usize, height: usize) -> Terminal {
        let text = Text::new(width / font::WIDTH, height / font::HEIGHT);
        Terminal { text, line: Line::new(), printed: Decoder::default() }
    }

    /// Have the window be of `width` by `height` pixels, and wrap the text anew.
    pub fn resize(&mut self, width: usize, height: usize) {
        self.text.resize(width / font::WIDTH, height / font::HEIGHT);
    }

    /// Print `bytes`, which are any at all.
    pub fn write(&mut self, bytes: &[u8]) {
        self.printed.decode(bytes, |c| self.text.put(c));
    }

    /// Do what the character `key` does that was typed, and show the end of the text.  Unless
    /// the terminal is raw this may be to send a note, which drops all that was typed and
    /// nobody has read.  The delete key does nothing else, and is no backspace as it is on the
    /// kernel's console.
    pub fn type_key(&mut self, key: char) -> Option<Note> {
        self.text.follow();
        if key == DELETE && !self.line.is_raw() {
            if let Echo::RubOut(columns) = self.line.hang_up() {
                self.text.rub_out(columns);
            }
            return Some(Note::Hangup);
        }
        let mut note = None;
        for &b in key.encode_utf8(&mut [0; char::MAX_LEN_UTF8]).as_bytes() {
            let effect = self.line.input(Source::Keyboard, b);
            match effect.echo {
                Echo::Nothing => {}
                Echo::Byte(b) if b.is_ascii() => self.text.put(b.into()),
                Echo::Byte(b) if is_continuation(b) => {}
                Echo::Byte(_) => self.text.put(if key.is_control() { '?' } else { key }),
                Echo::Control(b) => {
                    self.text.put('^');
                    self.text.put((b + b'@').into());
                }
                Echo::RubOut(columns) => self.text.rub_out(columns),
            }
            if effect.is_interrupt {
                self.text.put('\n');
                note = Some(Note::Interrupt);
            }
        }
        note
    }

    /// Whether a read has something to take.
    pub fn is_ready(&self) -> bool {
        self.line.is_ready()
    }

    /// Take what one read gets into `buf`, as [`Line::take`] says.
    pub fn take(&mut self, buf: &mut [u8]) -> Option<usize> {
        self.line.take(buf)
    }

    /// Have what is typed be ready as it comes, without echo, until
    /// [`end_raw`](Terminal::end_raw) was called as often as this.
    pub fn hold_raw(&mut self) {
        self.line.hold_raw();
    }

    pub fn end_raw(&mut self) {
        self.line.end_raw();
    }

    /// Move the view by `rows`, towards the end or, when negative, the start.
    pub fn scroll(&mut self, rows: isize) {
        self.text.scroll(rows);
    }

    /// The cells of the view that hold all that has changed since the last call.
    pub fn take_change(&mut self) -> Option<Cells> {
        self.text.take_change()
    }

    /// Put the pixels of the row `y` of the window, from the column `left` on, in `to`.
    pub fn pixels(&self, left: usize, y: usize, to: &mut [u32]) {
        self.text.pixels(left, y, to);
    }
}
