//! Show standard input as text on the whole screen, white on black, until it
//! ends.  Long lines wrap, and the text scrolls when the screen is full.  In a window that got
//! another size, what there is of the text is shown in that with the next that comes: its last
//! rows, as they were wrapped.

#![no_std]
#![no_main]
#![forbid(unsafe_op_in_unsafe_fn)]

use libr9::Error;
use libr9::File;
use libr9::screen::{PIXEL_LEN, RESIZED, Screen};

const GLYPH_WIDTH: usize = font::WIDTH;
const GLYPH_HEIGHT: usize = font::HEIGHT;

/// The most characters shown, enough for a screen of 3840 by 2160.  A larger
/// screen has text in its top left part only.
const MAX_COLUMNS: usize = 384;
const MAX_ROWS: usize = 108;

const TAB: usize = 8;

const BLACK: [u8; PIXEL_LEN] = [0, 0, 0, 0xff];
const WHITE: [u8; PIXEL_LEN] = [0xff; PIXEL_LEN];

/// The most bytes one read takes.
const READ_LEN: usize = 8 * 1024;

/// The most bytes a character of UTF-8 takes, less one.
const MAX_PARTIAL: usize = 3;

/// The program's main: the runtime's `_start` calls it.  It takes no arguments.
#[unsafe(no_mangle)]
extern "C" fn main() {
    let mut flags = libr9::flags();
    if flags.next_flag().is_some() || flags.operands().next().is_some() {
        libr9::eprintln!("usage: fbtext");
        libr9::exits("usage")
    }
    let (mut fb, mut screen) = open();
    let mut text = Text::new(&screen);
    if let Err(err) = clear(&fb, &screen) {
        follow(err, &mut text, &mut fb, &mut screen);
    }
    let mut buf = [0u8; MAX_PARTIAL + READ_LEN];
    let mut partial = 0;
    loop {
        let n =
            File::stdin().read(&mut buf[partial..]).unwrap_or_else(|err| libr9::fail("stdin", err));
        if n == 0 {
            return;
        }
        let now = size_now();
        if (now.width, now.height) != (screen.width, screen.height) {
            follow(RESIZED.into(), &mut text, &mut fb, &mut screen);
        }
        let len = partial + n;
        let left = text.put_bytes(&buf[..len]);
        buf.copy_within(len - left..len, 0);
        partial = left;
        if let Err(err) = text.draw(&fb, &screen) {
            follow(err, &mut text, &mut fb, &mut screen);
        }
    }
}

/// Take the screen, and find its size.
fn open() -> (File, Screen) {
    let fb = File::open("/dev/fb", libr9::OWRITE).unwrap_or_else(|err| libr9::fail("/dev/fb", err));
    (fb, size_now())
}

fn size_now() -> Screen {
    libr9::screen::screen().unwrap_or_else(|err| libr9::fail("/dev/fbctl", err))
}

/// Take the screen again and draw all of `text`, if `err` says that it is a window that got another
/// size.  Any other error ends the program.
fn follow(mut err: Error, text: &mut Text, fb: &mut File, screen: &mut Screen) {
    while err == RESIZED {
        (*fb, *screen) = open();
        text.resize(screen);
        match clear(fb, screen).and_then(|()| text.draw(fb, screen)) {
            Ok(()) => return,
            Err(next) => err = next,
        }
    }
    libr9::fail("/dev/fb", err)
}

/// The characters on the screen, and where the next one goes.
struct Text {
    columns: usize,
    rows: usize,
    /// Characters as U+0000 to U+00FF, which is what the font has.
    cells: [[u8; MAX_COLUMNS]; MAX_ROWS],
    /// The rows whose cells changed since they were drawn.
    changed: [bool; MAX_ROWS],
    column: usize,
    /// One past the last row after a newline there: the text scrolls only once
    /// there is more to show.
    row: usize,
}

impl Text {
    fn new(screen: &Screen) -> Self {
        let (columns, rows) = size(screen);
        if columns == 0 || rows == 0 {
            libr9::exits("fbtext: the screen is too small");
        }
        Self {
            columns,
            rows,
            cells: [[b' '; MAX_COLUMNS]; MAX_ROWS],
            changed: [false; MAX_ROWS],
            column: 0,
            row: 0,
        }
    }

    /// Have the text be on a `screen` of another size, with the last rows of those there are.  One
    /// without room for a character has a part of one.
    fn resize(&mut self, screen: &Screen) {
        let (columns, rows) = size(screen);
        (self.columns, self.rows) = (columns.max(1), rows.max(1));
        let above = self.row.saturating_sub(self.rows);
        self.cells.copy_within(above.., 0);
        self.cells[MAX_ROWS - above..].fill([b' '; MAX_COLUMNS]);
        self.row -= above;
        self.column = self.column.min(self.columns);
        self.changed[..self.rows].fill(true);
    }

    /// Add UTF-8 text, with a `?` for what isn't valid.  Return how many bytes
    /// at the end are the start of a character whose rest is yet to come.
    fn put_bytes(&mut self, mut bytes: &[u8]) -> usize {
        loop {
            match core::str::from_utf8(bytes) {
                Ok(valid) => {
                    valid.chars().for_each(|c| self.put(c));
                    return 0;
                }
                Err(err) => {
                    let (valid, rest) = bytes.split_at(err.valid_up_to());
                    if let Ok(valid) = core::str::from_utf8(valid) {
                        valid.chars().for_each(|c| self.put(c));
                    }
                    let Some(bad) = err.error_len() else { return rest.len() };
                    self.put('?');
                    bytes = &rest[bad..];
                }
            }
        }
    }

    /// Add one character.  Control characters without a meaning here are left
    /// out, and a character that the font lacks shows as `?`.
    fn put(&mut self, c: char) {
        match c {
            '\n' => self.newline(),
            '\r' => self.column = 0,
            '\u{8}' => self.column = self.column.saturating_sub(1),
            '\t' => {
                let stop = (self.column / TAB + 1) * TAB;
                while self.column < stop.min(self.columns) {
                    self.set(b' ');
                }
            }
            c if c.is_control() => {}
            c => {
                if self.column == self.columns {
                    self.newline();
                }
                self.set(u8::try_from(c).unwrap_or(b'?'));
            }
        }
    }

    fn newline(&mut self) {
        self.scroll_if_full();
        self.column = 0;
        self.row += 1;
    }

    /// Put `c` in the next cell, which is in a column that exists.
    fn set(&mut self, c: u8) {
        self.scroll_if_full();
        self.cells[self.row][self.column] = c;
        self.changed[self.row] = true;
        self.column += 1;
    }

    /// Move the text up a row if the next one is past the end.
    fn scroll_if_full(&mut self) {
        if self.row == self.rows {
            self.cells.copy_within(1..self.rows, 0);
            self.cells[self.rows - 1].fill(b' ');
            self.changed[..self.rows].fill(true);
            self.row -= 1;
        }
    }

    /// Draw the rows that changed.
    fn draw(&mut self, fb: &File, screen: &Screen) -> Result<(), Error> {
        let mut line = [BLACK; MAX_COLUMNS * GLYPH_WIDTH];
        for row in 0..self.rows {
            if !core::mem::take(&mut self.changed[row]) {
                continue;
            }
            for y in 0..GLYPH_HEIGHT {
                let cells = &self.cells[row][..self.columns];
                let (glyphs, _) = line.as_chunks_mut::<GLYPH_WIDTH>();
                for (pixels, &c) in glyphs.iter_mut().zip(cells) {
                    let bits = font::row(c, y);
                    for (x, pixel) in pixels.iter_mut().enumerate() {
                        *pixel = if bits & 0x8000 >> x != 0 { WHITE } else { BLACK };
                    }
                }
                let y = row * GLYPH_HEIGHT + y;
                if y < screen.height {
                    let pixels = &line[..(self.columns * GLYPH_WIDTH).min(screen.width)];
                    fb.write_at(pixels.as_flattened(), screen.offset(0, y))?;
                }
            }
        }
        Ok(())
    }
}

/// The columns and the rows of characters that `screen` has room for.
fn size(screen: &Screen) -> (usize, usize) {
    let columns = (screen.width / GLYPH_WIDTH).min(MAX_COLUMNS);
    (columns, (screen.height / GLYPH_HEIGHT).min(MAX_ROWS))
}

/// Make the whole screen black.
fn clear(fb: &File, screen: &Screen) -> Result<(), Error> {
    let black = [BLACK; 1024];
    for y in 0..screen.height {
        for x in (0..screen.width).step_by(black.len()) {
            let run = black.len().min(screen.width - x);
            fb.write_at(black[..run].as_flattened(), screen.offset(x, y))?;
        }
    }
    Ok(())
}
