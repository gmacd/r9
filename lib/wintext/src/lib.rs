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
//! Left of the text is a scroll bar, which is as wide as a character: its bright part is the part
//! of the text that is in view.
//!
//! Text is selected from a place in the window to another, and can be copied.  Text can be pasted:
//! it is typed after what is there, as far as the line that is not complete may be long and
//! nobody has read what is before it, and goes on when somebody does.  It holds only what can be
//! seen, tabs and newlines: whatever else it has is no key.
//!
//! [`Text`] is that without the typing and the bytes: it wraps the rows, has the view, and
//! says which cells are to be drawn anew.

#![no_std]
#![forbid(unsafe_code)]

extern crate alloc;

mod bar;
mod paste;
#[cfg(test)]
mod tests;
mod text;
mod utf8;

use alloc::rc::Rc;
use alloc::vec::Vec;

use input::line::{Echo, LINE_LEN, Line, Source, is_continuation};

use bar::Bar;
use paste::Paste;
use utf8::Decoder;

pub use paste::{ERR_LONG, ERR_PASTING};
pub use text::{Cells, INK, KEPT, PAPER, SELECTED, Text};

/// What the delete key types.
const DELETE: char = '\x7f';

/// What the interrupt key types, and that which removes the pending line.
const INTERRUPT: char = '\x03';
const KILL: char = '\x15';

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
    bar: Bar,
    /// What is being pasted and has no room yet.
    paste: Option<Paste>,
    /// Nothing was printed since the first character of the pending line was typed, and that was at
    /// the end of the text.  So its echo is what the text ends with.
    is_apart: bool,
}

impl Terminal {
    /// One without text, in a window of `width` by `height` pixels.
    pub fn new(width: usize, height: usize) -> Terminal {
        let bar = Bar::new(width);
        let text = Text::new((width - bar.width()) / font::WIDTH, height / font::HEIGHT);
        let (line, printed) = (Line::new(), Decoder::default());
        Terminal { text, line, printed, bar, paste: None, is_apart: false }
    }

    /// Have the window be of `width` by `height` pixels, and wrap the text anew.
    pub fn resize(&mut self, width: usize, height: usize) {
        self.bar = Bar::new(width);
        self.text.resize((width - self.bar.width()) / font::WIDTH, height / font::HEIGHT);
    }

    /// Print `bytes`, which are any at all.
    pub fn write(&mut self, bytes: &[u8]) {
        self.is_apart &= bytes.is_empty();
        self.printed.decode(bytes, |c| self.text.put(c));
    }

    /// Do what the character `key` does that was typed, and show the end of the text.  Unless
    /// the terminal is raw this may be to send a note, which drops all that was typed and
    /// nobody has read.  The delete key does nothing else, and is no backspace as it is on the
    /// kernel's console.
    ///
    /// While something that is pasted waits for a reader there is no room for a key.  The two that
    /// send a note drop what waits, also in a raw terminal.
    pub fn type_key(&mut self, key: char) -> Option<Note> {
        self.text.follow();
        if let DELETE | INTERRUPT = key {
            self.paste = None;
        }
        if self.paste.is_some() {
            return None;
        }
        if key == DELETE && !self.line.is_raw() {
            if let Echo::RubOut(columns) = self.line.hang_up() {
                self.text.rub_out(columns);
            }
            return Some(Note::Hangup);
        }
        self.type_char(key)
    }

    /// Have the line take `key`, and show what it says.
    fn type_char(&mut self, key: char) -> Option<Note> {
        if self.line.pending() == 0 {
            self.is_apart = self.text.is_at_end();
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

    /// Paste `text`, which can be any bytes, and show the end.  Fails, and types nothing, when a
    /// line of it is longer than one can be, as the rest of that would be lost, or while an other
    /// paste waits.
    pub fn paste(&mut self, text: Rc<[u8]>) -> Result<(), &'static str> {
        self.start_paste(Paste::new(text, Vec::new()))
    }

    /// Paste `text` with a newline at its end before the line that is not complete, which is typed
    /// again after it as it was.  What was printed since that was typed stays on the screen, and so
    /// does the echo then.
    pub fn send(&mut self, text: Rc<[u8]>) -> Result<(), &'static str> {
        if text.is_empty() {
            return Ok(());
        }
        let mut rest = Vec::new();
        if !text.ends_with(b"\n") && !text.ends_with(b"\r") {
            rest.push(b'\n');
        }
        rest.extend(self.line.pending_bytes());
        let paste = Paste::new(text, rest);
        self.check_paste(&paste, 0)?;
        let columns = self.line.remove_pending();
        if self.is_apart {
            self.text.rub_out(columns);
        }
        self.start_paste(paste)
    }

    fn check_paste(&self, paste: &Paste, pending: usize) -> Result<(), &'static str> {
        if self.paste.is_some() {
            return Err(ERR_PASTING);
        }
        if !self.line.is_raw() && paste.is_too_long(pending) { Err(ERR_LONG) } else { Ok(()) }
    }

    fn start_paste(&mut self, paste: Paste) -> Result<(), &'static str> {
        self.check_paste(&paste, self.line.pending())?;
        self.text.follow();
        self.paste = Some(paste);
        self.go_on();
        Ok(())
    }

    /// Type as much of what is pasted as there is room for.
    fn go_on(&mut self) {
        while let Some(paste) = &mut self.paste {
            let Some(c) = paste.next_char() else {
                self.paste = None;
                return;
            };
            let len = c.len_utf8();
            if self.line.is_full(len) {
                return;
            }
            let is_text = c != '\n' && !self.line.is_raw();
            if is_text && self.line.pending() + len > LINE_LEN {
                self.paste = None;
                return;
            }
            paste.skip_char();
            self.type_char(c);
        }
    }

    /// Whether a read has something to take.
    pub fn is_ready(&self) -> bool {
        self.line.is_ready()
    }

    /// Take what one read gets into `buf`, as [`Line::take`] says, and go on with what is pasted.
    pub fn take(&mut self, buf: &mut [u8]) -> Option<usize> {
        let len = self.line.take(buf);
        self.go_on();
        len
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

    /// The cells of the window that hold all that has changed since the last call.  The scroll bar
    /// is their first column.
    pub fn take_change(&mut self) -> Option<Cells> {
        let is_moved = self.bar.is_changed(&self.text);
        let columns = self.bar.width() / font::WIDTH;
        let changed = self.text.take_change().map(|cells| Cells {
            columns: cells.columns.start + columns..cells.columns.end + columns,
            ..cells
        });
        let bar = is_moved.then(|| Cells { columns: 0..columns, rows: 0..self.text.view().1 });
        match (changed, bar) {
            (Some(changed), Some(bar)) => Some(changed.around(&bar)),
            (changed, bar) => changed.or(bar),
        }
    }

    /// Put the pixels of the row `y` of the window, from the column `left` on, in `to`.
    pub fn pixels(&self, left: usize, y: usize, to: &mut [u32]) {
        let bar = self.bar.width().saturating_sub(left).min(to.len());
        let (bar, text) = to.split_at_mut(bar);
        self.bar.pixels(&self.text, left, y, bar);
        self.text.pixels(left.saturating_sub(self.bar.width()), y, text);
    }

    /// Whether `x`, in pixels from the left, is in the scroll bar.
    pub fn has_bar_at(&self, x: i32) -> bool {
        (0..self.bar.width() as i32).contains(&x)
    }

    /// The row of the view with the pixel `y`, or the nearest one.
    pub fn row_at(&self, y: i32) -> usize {
        (y.max(0) as usize / font::HEIGHT).min(self.text.view().1 - 1)
    }

    /// Have the view begin as far down in the text as `y` is in the scroll bar.
    pub fn jump(&mut self, y: i32) {
        let (top, height, rows) = self.text.view();
        let to = y.max(0) as usize * rows / (height * font::HEIGHT);
        self.text.scroll(to as isize - top as isize);
    }

    pub fn can_scroll(&self, rows: isize) -> bool {
        self.text.can_scroll(rows)
    }

    /// Have the view stay where it is, though more text comes, or go to the end and follow that if
    /// it did not.  A key and scrolling to the end have it follow again.
    pub fn toggle_following(&mut self) {
        self.text.toggle_following();
    }

    /// The place in the text that is nearest to the pixel `x`, `y`, which may be outside the window.
    fn place_at(&self, (x, y): (i32, i32)) -> usize {
        let x = (x.max(0) as usize).saturating_sub(self.bar.width());
        self.text.place_at(x, self.row_at(y))
    }

    /// Select nothing, and have a selection begin at the pixel `at`.
    pub fn start_selection(&mut self, at: (i32, i32)) {
        let place = self.place_at(at);
        self.text.select(place, place);
    }

    /// Have the selection go to the pixel `at` from where it began.
    pub fn select_to(&mut self, at: (i32, i32)) {
        self.text.select_to(self.place_at(at));
    }

    /// Select what two clicks at the pixel `at` are for, as [`Text::select_around`] says.
    pub fn select_around(&mut self, at: (i32, i32)) {
        self.text.select_around(self.place_at(at));
    }

    /// The text that is selected, which may be none.
    pub fn selected(&self) -> Vec<u8> {
        self.text.copy(self.text.selected())
    }

    /// All the text, and how many bytes that is.
    pub fn copy(&self) -> Vec<u8> {
        self.text.copy(0..self.text.last_place())
    }

    pub fn copy_len(&self) -> usize {
        self.text.copy_len(0..self.text.last_place())
    }

    /// Give the text that is selected, and take what of it is in the pending line out of that.  The
    /// rest stays: programs have printed it, or read it.
    pub fn cut(&mut self) -> Vec<u8> {
        let copy = self.selected();
        if !self.is_apart || copy.is_empty() {
            return copy;
        }
        let typed: Vec<u8> = self.line.pending_bytes().collect();
        let typed = core::str::from_utf8(&typed).unwrap_or("");
        let echo_len = |c: char| if c < ' ' && c != '\t' { 2 } else { 1 };
        let len: usize = typed.chars().map(echo_len).sum();
        let selected = self.text.selected();
        let Some(start) = self.text.last_place().checked_sub(len) else { return copy };
        if selected.end <= start {
            return copy;
        }
        self.type_char(KILL);
        let mut place = start;
        for c in typed.chars() {
            let end = place + echo_len(c);
            if end <= selected.start || place >= selected.end {
                self.type_char(c);
            }
            place = end;
        }
        let place = selected.start.min(self.text.last_place());
        self.text.select(place, place);
        copy
    }
}
