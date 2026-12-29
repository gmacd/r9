//! The terminal beside a slow model of it, which has a character for each cell.

extern crate std;

use std::string::{String, ToString};
use std::vec::Vec;
use std::{format, vec};

use crate::{INK, KEPT, Note, PAPER, Terminal};

/// The size of the window, which is a bit more than 12 columns and 5 rows.
const WIDTH: usize = 127;
const HEIGHT: usize = 109;
const COLUMNS: usize = 12;
const ROWS: usize = 5;

/// The first cell of a tab in the model, and each other.
const TAB: char = '\t';
const TAB_REST: char = '\x0b';

/// Numbers that look random, the same ones each time.
struct Random(u64);

impl Random {
    fn below(&mut self, end: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % end
    }
}

/// A row of the model, and whether a newline ends it.
#[derive(Default)]
struct Row {
    cells: Vec<char>,
    is_ended: bool,
}

impl Row {
    /// The characters that count for what is kept.
    fn len(&self) -> usize {
        let chars = self.cells.iter().filter(|&&c| c != TAB_REST).count();
        chars + usize::from(self.is_ended)
    }
}

/// The text as it should be.
struct Model {
    rows: Vec<Row>,
    len: usize,
    column: usize,
    top: usize,
    is_following: bool,
}

impl Model {
    fn new() -> Model {
        let rows = vec![Row::default()];
        Model { rows, len: 0, column: 0, top: 0, is_following: true }
    }

    fn last(&mut self) -> &mut Row {
        self.rows.last_mut().unwrap()
    }

    fn make_room(&mut self) {
        if self.len == KEPT {
            self.len -= self.rows.remove(0).len();
            self.top = self.top.saturating_sub(1);
        }
    }

    fn settle(&mut self) {
        let end = self.rows.len().saturating_sub(ROWS);
        self.top = if self.is_following { end } else { self.top.min(end) };
    }

    fn start_row(&mut self) {
        self.rows.push(Row::default());
        self.column = 0;
        self.settle();
    }

    fn spread_tabs(&mut self) {
        for at in 0..self.last().cells.len() {
            let cell = self.last().cells[at];
            if cell == TAB_REST {
                self.make_room();
                self.len += 1;
            }
            if [TAB, TAB_REST].contains(&cell) {
                self.last().cells[at] = ' ';
            }
        }
    }

    fn put(&mut self, c: char) {
        let stop = ((self.column / 8 + 1) * 8).min(COLUMNS);
        let is_inside = self.column < self.last().cells.len();
        match c {
            '\n' => {
                self.make_room();
                self.len += 1;
                self.last().is_ended = true;
                self.start_row();
            }
            '\r' => {
                self.spread_tabs();
                self.column = 0;
            }
            '\x08' => {
                self.spread_tabs();
                self.column = self.column.saturating_sub(1);
            }
            '\t' if is_inside => {
                while self.column < stop {
                    if self.column == self.last().cells.len() {
                        self.put(' ');
                    } else {
                        self.column += 1;
                    }
                }
            }
            c if c.is_control() && c != TAB => {}
            c => {
                if self.column == COLUMNS {
                    self.start_row();
                }
                let column = self.column;
                if column < self.last().cells.len() {
                    self.last().cells[column] = c;
                    self.column += 1;
                    return;
                }
                self.make_room();
                self.len += 1;
                self.last().cells.push(c);
                while c == TAB
                    && self.last().cells.len() % 8 != 0
                    && self.last().cells.len() < COLUMNS
                {
                    self.last().cells.push(TAB_REST);
                }
                self.column = self.last().cells.len();
            }
        }
    }

    fn rub_out(&mut self) {
        let column = self.column;
        if column < self.last().cells.len() {
            if column > 0 {
                self.last().cells[column - 1] = ' ';
                self.column -= 1;
            }
            return;
        }
        if self.last().cells.is_empty() {
            return;
        }
        while self.last().cells.pop() == Some(TAB_REST) {}
        self.len -= 1;
        let count = self.rows.len();
        if self.last().cells.is_empty() && count > 1 && !self.rows[count - 2].is_ended {
            self.rows.pop();
            self.settle();
        }
        self.column = self.last().cells.len();
    }

    fn scroll(&mut self, rows: isize) {
        let end = self.rows.len().saturating_sub(ROWS);
        self.top = self.top.saturating_add_signed(rows).min(end);
        self.is_following = self.top == end;
    }

    fn picture(&self) -> Vec<u32> {
        let mut picture = vec![PAPER; WIDTH * HEIGHT];
        let last = self.rows.len() - 1;
        for (row, line) in self.rows.iter().enumerate().skip(self.top).take(ROWS) {
            for column in 0..COLUMNS {
                let c = line.cells.get(column).filter(|&&c| c != TAB && c != TAB_REST);
                let c = c.map_or(b' ', |&c| u8::try_from(c).unwrap_or(b'?'));
                let is_cursor = row == last && column == self.column.min(COLUMNS - 1);
                for (x, y) in (0..font::HEIGHT).flat_map(|y| (0..font::WIDTH).map(move |x| (x, y)))
                {
                    let is_ink = font::row(c, y) >> (15 - x) & 1 != 0;
                    let at = ((row - self.top) * font::HEIGHT + y) * WIDTH;
                    picture[at + column * font::WIDTH + x] =
                        if is_ink != is_cursor { INK } else { PAPER };
                }
            }
        }
        picture
    }
}

/// A terminal, and its picture, of which only what has changed is drawn.
struct Window {
    terminal: Terminal,
    picture: Vec<u32>,
}

impl Window {
    fn new() -> Window {
        let terminal = Terminal::new(WIDTH, HEIGHT);
        let mut window = Window { terminal, picture: vec![1; WIDTH * HEIGHT] };
        let _ = window.terminal.take_change();
        for (y, row) in window.picture.chunks_mut(WIDTH).enumerate() {
            window.terminal.pixels(0, y, row);
        }
        window
    }

    fn draw(&mut self) {
        let Some(cells) = self.terminal.take_change() else { return };
        assert!(cells.columns.end <= COLUMNS && cells.rows.end <= ROWS, "{cells:?}");
        let columns = cells.columns.start * font::WIDTH..cells.columns.end * font::WIDTH;
        for y in cells.rows.start * font::HEIGHT..cells.rows.end * font::HEIGHT {
            let row = &mut self.picture[y * WIDTH..][columns.clone()];
            self.terminal.pixels(columns.start, y, row);
        }
    }

    /// The rows that are to be seen, without the blanks at their ends.
    fn rows(&self) -> Vec<String> {
        let cell = |row: usize, column: usize| {
            let shows = |&c: &u8| {
                (0..font::HEIGHT).all(|y| {
                    let mut pixels = [0; font::WIDTH];
                    let at = row * font::HEIGHT + y;
                    self.terminal.pixels(column * font::WIDTH, at, &mut pixels);
                    let bits = (0..)
                        .zip(pixels)
                        .map(|(x, pixel)| if pixel == INK { 0x8000_u16 >> x } else { 0 });
                    let bits = bits.sum::<u16>();
                    [font::row(c, y), !font::row(c, y) & 0xffc0].contains(&bits)
                })
            };
            char::from((0x20..=0x7e).chain(0xa1..=0xff).find(shows).unwrap())
        };
        let row = |row| (0..COLUMNS).map(|column| cell(row, column)).collect::<String>();
        (0..ROWS).map(|at| row(at).trim_end().to_string()).collect()
    }

    fn type_all(&mut self, keys: &str) -> Vec<Note> {
        keys.chars().filter_map(|key| self.terminal.type_key(key)).collect()
    }

    /// What each read gets, until none is ready.
    fn reads(&mut self) -> Vec<String> {
        let mut buf = [0; 1000];
        let read = || self.terminal.take(&mut buf).map(|len| buf[..len].to_vec());
        let all = core::iter::from_fn(read).map(|bytes| String::from_utf8(bytes).unwrap());
        all.collect()
    }
}

/// What `bytes` say, with a `?` for what is no character, and how many at the end are the
/// start of one.
fn decoded(bytes: &[u8]) -> (String, usize) {
    let is_cut = |len: &usize| {
        let tail = &bytes[bytes.len() - len..];
        core::str::from_utf8(tail)
            .is_err_and(|err| err.valid_up_to() == 0 && err.error_len().is_none())
    };
    let cut = (1..=3.min(bytes.len())).rev().find(is_cut).unwrap_or(0);
    let text = String::from_utf8_lossy(&bytes[..bytes.len() - cut]).replace('\u{fffd}', "?");
    (text, cut)
}

const PIECES: [&[u8]; 18] = [
    b"\n",
    b"\r",
    b"\x08",
    b"\t",
    b"a",
    b"word ",
    b"a long line that wraps",
    b"\0",
    b"\x1b[2J",
    b"\x7f",
    b"\xff",
    b"\xe2\x82",
    b"\xac",
    b"\xf0\x9f",
    b"\xc3",
    "é".as_bytes(),
    "€".as_bytes(),
    "\u{85}".as_bytes(),
];

/// Do something at random to both, and say what.
fn act(window: &mut Window, model: &mut Model, left: &mut Vec<u8>, random: &mut Random) {
    match random.below(8) {
        0 => {
            let rows = random.below(9) as isize - 4;
            window.terminal.scroll(rows);
            model.scroll(rows);
        }
        1 => {
            let columns = random.below(20);
            window.terminal.text.rub_out(columns);
            (0..columns).for_each(|_| model.rub_out());
        }
        2 => {
            window.terminal.text.follow();
            model.is_following = true;
            model.settle();
        }
        _ => {
            let mut bytes = Vec::new();
            for _ in 0..random.below(6) {
                match random.below(4) {
                    0 => bytes.push(random.below(256) as u8),
                    _ => bytes.extend(PIECES[random.below(PIECES.len())]),
                }
            }
            window.terminal.write(&bytes);
            left.extend(bytes);
            let (text, cut) = decoded(left);
            text.chars().for_each(|c| model.put(c));
            left.drain(..left.len() - cut);
        }
    }
}

fn play(window: &mut Window, model: &mut Model, random: &mut Random, rounds: usize) {
    let mut left = Vec::new();
    for round in 0..rounds {
        act(window, model, &mut left, random);
        window.draw();
        assert!(window.picture == model.picture(), "round {round}");
        assert_eq!(window.terminal.take_change(), None);
    }
}

/// `WINTEXT_FUZZ_ROUNDS` in the environment makes a longer run.
#[test]
fn any_bytes_give_the_picture_of_a_slow_terminal() {
    let rounds = std::env::var("WINTEXT_FUZZ_ROUNDS").map_or(60, |n| n.parse().unwrap());
    for seed in 0..if cfg!(miri) { 1 } else { 20 } {
        play(&mut Window::new(), &mut Model::new(), &mut Random(seed), rounds);
    }
}

/// The same where the text is as long as it gets, so that each character may cost a row.
#[test]
#[cfg_attr(miri, ignore = "slow")]
fn a_full_text_loses_its_first_rows() {
    for (seed, line) in [(1, "\n"), (2, "ab\n"), (3, "wraps around once\n"), (4, "x"), (5, "\t")] {
        let (mut window, mut model) = (Window::new(), Model::new());
        window.terminal.text.start_at(u32::MAX - 1000);
        let text = line.repeat(KEPT / line.len() - 3);
        window.terminal.write(text.as_bytes());
        text.chars().for_each(|c| model.put(c));
        for rows in [0, -(KEPT as isize)] {
            window.terminal.scroll(rows);
            model.scroll(rows);
            play(&mut window, &mut model, &mut Random(seed), 100);
        }
        assert!(window.terminal.text.sizes().0 <= KEPT, "too many characters");
        assert!(window.terminal.text.sizes().1 <= KEPT, "too many rows");
        assert!(window.terminal.text.sizes().0 > KEPT - 100);
    }
}

#[test]
fn a_character_draws_its_cell_and_the_cursor() {
    let mut terminal = Terminal::new(1000, 1000);
    terminal.write(b"$ ");
    terminal.take_change();
    terminal.type_key('x');
    let cells = terminal.take_change().unwrap();
    assert_eq!((cells.columns, cells.rows), (2..4, 0..1));
    assert_eq!(terminal.take_change(), None);
}

#[test]
fn a_line_is_typed_and_edited_after_what_is_printed() {
    let mut window = Window::new();
    window.terminal.write(b"out\n% ");
    assert!(window.type_all("ab\x08cé€\tx").is_empty());
    assert_eq!(window.rows(), ["out", "% acé?  x", "", "", ""]);
    assert!(!window.terminal.is_ready());
    window.type_all("\x08\x08\x08\x08\x08\x08\x08\x08");
    assert_eq!(window.rows()[1], "%", "the prompt stays");
    window.type_all("a line longer than the row\x15b\n");
    assert_eq!(window.rows(), ["out", "% b", "", "", ""]);
    assert_eq!(window.reads(), ["b\n"]);
    window.type_all("ab\x04\x04");
    assert_eq!(window.reads(), ["ab", ""]);
}

#[test]
fn what_is_rubbed_out_stops_at_the_line() {
    let mut window = Window::new();
    window.type_all("ab");
    window.terminal.write(b"\nxy");
    window.type_all("\x15");
    assert_eq!(window.rows()[..2], ["ab", ""]);
    window.terminal.write(b"one\rtwo\x08\x08");
    window.type_all("a\x08");
    assert_eq!(window.rows()[1], "t o");
}

#[test]
fn a_control_character_shows_and_is_rubbed_out() {
    let mut window = Window::new();
    window.type_all("a\x01\x17\u{85}");
    assert_eq!(window.rows()[0], "a^A^W?");
    window.type_all("\x08\x08\x08");
    assert_eq!(window.rows()[0], "a");
}

#[test]
fn the_keys_that_send_notes() {
    let mut window = Window::new();
    assert_eq!(window.type_all("ab\x03c\n"), [Note::Interrupt]);
    assert_eq!(window.rows()[..2], ["ab^C", "c"]);
    assert_eq!(window.reads(), ["c\n"], "the line before is dropped");
    assert_eq!(window.type_all("ab\x7f\n"), [Note::Hangup]);
    assert_eq!(window.reads(), ["ab\n"]);
}

#[test]
fn a_raw_terminal_gives_each_key_and_shows_none() {
    let mut window = Window::new();
    window.type_all("ab");
    window.terminal.hold_raw();
    window.terminal.hold_raw();
    assert_eq!(window.reads(), ["ab"]);
    assert!(window.type_all("\x03\x7f\x08é").is_empty());
    assert_eq!(window.reads(), ["\x03\x7f\x08é"]);
    window.terminal.end_raw();
    window.type_all("x");
    assert_eq!(window.reads(), ["x"]);
    window.terminal.end_raw();
    window.type_all("y");
    assert!(window.reads().is_empty());
    assert_eq!(window.rows()[0], "aby");
}

#[test]
fn the_view_stays_where_it_was_scrolled_until_a_key() {
    let mut window = Window::new();
    (0..20).for_each(|n| window.terminal.write(format!("{n}\n").as_bytes()));
    assert_eq!(window.rows(), ["16", "17", "18", "19", ""]);
    window.terminal.scroll(-3);
    window.terminal.write(b"more\nand more\n");
    assert_eq!(window.rows(), ["13", "14", "15", "16", "17"]);
    window.terminal.scroll(-100);
    assert_eq!(window.rows()[0], "0");
    window.terminal.scroll(100);
    window.terminal.write(b"last\n");
    assert_eq!(window.rows(), ["19", "more", "and more", "last", ""]);
    window.terminal.scroll(-1);
    window.type_all("k");
    assert_eq!(window.rows(), ["19", "more", "and more", "last", "k"]);
}

/// A window with no room for a character still has a text.
#[test]
fn a_window_can_be_smaller_than_a_character() {
    let mut terminal = Terminal::new(1, 1);
    terminal.write(b"ab\tc\r\n\x08d");
    terminal.type_key('\x08');
    let mut pixel = [1];
    terminal.pixels(0, 0, &mut pixel);
    assert_eq!(pixel, [INK], "the cursor");
}
