//! The terminal beside a slow model of it, which has a character for each cell.

extern crate std;

use std::string::{String, ToString};
use std::vec::Vec;
use std::{format, vec};

use crate::{INK, KEPT, Note, PAPER, SELECTED, Terminal};

mod select;

/// The size of the window at first, which is a bit more than 12 columns and 5 rows, and the scroll
/// bar.
const SIZE: (usize, usize) = (137, 109);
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
    /// The size of the window in pixels, and in cells.
    size: (usize, usize),
    columns: usize,
    height: usize,
    rows: Vec<Row>,
    len: usize,
    column: usize,
    top: usize,
    is_following: bool,
    /// How wide the scroll bar is, and between which characters what is selected was begun and ends.
    bar: usize,
    selection: [usize; 2],
}

impl Model {
    fn new(size: (usize, usize)) -> Model {
        let bar = if size.0 < 40 { 0 } else { 10 };
        let columns = ((size.0 - bar) / font::WIDTH).max(1);
        let height = (size.1 / font::HEIGHT).max(1);
        Model {
            size,
            columns,
            height,
            rows: vec![Row::default()],
            len: 0,
            column: 0,
            top: 0,
            is_following: true,
            bar,
            selection: [0; 2],
        }
    }

    /// How many characters are before `row`.
    fn before(&self, row: usize) -> usize {
        let len = |rows: &[Row]| rows.iter().map(Row::len).sum::<usize>();
        let (before, after) = self.rows.split_at(row);
        if before.len() < after.len() { len(before) } else { self.len - len(after) }
    }

    /// How many characters are before the one nearest to `x`, `y`.
    fn place_at(&self, x: i32, y: i32) -> usize {
        let row = self.top + (y.max(0) as usize / font::HEIGHT).min(self.height - 1);
        let Some(Row { cells, .. }) = self.rows.get(row) else { return self.len };
        let edges = |column: &usize| cells.get(*column).is_none_or(|&c| c != TAB_REST);
        let far = |column: usize| (x - (self.bar + column * font::WIDTH) as i32).abs();
        let nearest = (0..=cells.len()).filter(edges).rev().min_by_key(|&column| far(column));
        let column = nearest.unwrap();
        self.before(row) + cells[..column].iter().filter(|&&c| c != TAB_REST).count()
    }

    fn selected(&self) -> core::ops::Range<usize> {
        let [from, to] = self.selection;
        from.min(to)..from.max(to)
    }

    /// The characters that are selected.
    fn copy(&self) -> String {
        let row = |row: &Row| {
            let cells: Vec<_> = row.cells.iter().copied().filter(|&c| c != TAB_REST).collect();
            cells.into_iter().chain(row.is_ended.then_some('\n'))
        };
        let shown = |c: char| if u8::try_from(c).is_ok() { c } else { '?' };
        let selected = self.selected();
        let chars = self.rows.iter().flat_map(row).skip(selected.start);
        chars.take(selected.len()).map(shown).collect()
    }

    /// Put all characters again in a window of another size.
    fn resize(&mut self, size: (usize, usize)) {
        let chars = |rows: &[Row]| -> Vec<char> {
            let row = |row: &Row| {
                let cells: Vec<_> = row.cells.iter().copied().filter(|&c| c != TAB_REST).collect();
                cells.into_iter().chain(row.is_ended.then_some('\n'))
            };
            rows.iter().flat_map(row).collect()
        };
        let first = chars(&self.rows[..self.top]).len();
        let after = self.last().cells.len() - self.column;
        let mut new = Model::new(size);
        let mut top = None;
        for (at, c) in chars(&self.rows).into_iter().enumerate() {
            let rows = new.rows.len();
            new.put(c);
            if at == first {
                top = Some(if c == '\n' { rows - 1 } else { new.rows.len() - 1 });
            }
        }
        new.top = top.unwrap_or(new.rows.len() - 1);
        new.selection = self.selection;
        if after > 0 {
            new.spread_tabs();
            new.column = new.last().cells.len().saturating_sub(after);
        }
        let end = new.rows.len().saturating_sub(new.height);
        new.is_following = self.is_following || new.top >= end;
        new.settle();
        *self = new;
    }

    fn last(&mut self) -> &mut Row {
        self.rows.last_mut().unwrap()
    }

    fn make_room(&mut self) {
        if self.len == KEPT {
            let gone = self.rows.remove(0).len();
            self.len -= gone;
            self.selection = self.selection.map(|place| place.saturating_sub(gone));
            self.top = self.top.saturating_sub(1);
        }
    }

    fn settle(&mut self) {
        let end = self.rows.len().saturating_sub(self.height);
        self.top = if self.is_following { end } else { self.top.min(end) };
    }

    fn start_row(&mut self) {
        self.rows.push(Row::default());
        self.column = 0;
        self.settle();
    }

    fn spread_tabs(&mut self) {
        let start = self.before(self.rows.len() - 1);
        let cells = &self.rows[self.rows.len() - 1].cells;
        let columns: Vec<_> =
            (0..=cells.len()).filter(|&at| cells.get(at) != Some(&TAB_REST)).collect();
        let spread =
            |place: usize| place.checked_sub(start).map_or(place, |at| start + columns[at]);
        self.selection = self.selection.map(spread);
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
        let stop = ((self.column / 8 + 1) * 8).min(self.columns);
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
                if self.column == self.columns {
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
                    && self.last().cells.len() < self.columns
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
        self.selection = self.selection.map(|place| place.min(self.len));
        let count = self.rows.len();
        if self.last().cells.is_empty() && count > 1 && !self.rows[count - 2].is_ended {
            self.rows.pop();
            self.settle();
        }
        self.column = self.last().cells.len();
    }

    fn scroll(&mut self, rows: isize) {
        let end = self.rows.len().saturating_sub(self.height);
        self.top = self.top.saturating_add_signed(rows).min(end);
        self.is_following = self.top == end;
    }

    fn picture(&self) -> Vec<u32> {
        let (width, height) = self.size;
        let mut picture = vec![PAPER; width * height];
        let last = self.rows.len() - 1;
        let bar_height = self.height * font::HEIGHT;
        let all = self.rows.len().max(self.height) as f64;
        let place = |row: usize| (row * bar_height) as f64 / all;
        let view_end = (place(self.top + self.height).ceil() as usize).max(6);
        let view_start = (place(self.top) as usize).min(view_end - 6);
        for (y, row) in picture.chunks_mut(width).enumerate().take(bar_height) {
            let is_view = (view_start..view_end).contains(&y);
            let color = if is_view { 0xffa8_b0b8 } else { 0xff40_4850 };
            row[..self.bar.saturating_sub(1)].fill(color);
        }
        let mut start = self.before(self.top);
        let selected = self.selected();
        for (row, line) in self.rows.iter().enumerate().skip(self.top).take(self.height) {
            for column in 0..self.columns {
                let chars = line.cells.iter().take(column + 1).filter(|&&c| c != TAB_REST).count();
                let is_beside = column >= line.cells.len();
                let place = if is_beside { start + chars } else { start + chars - 1 };
                let is_selected = selected.contains(&place) && (!is_beside || line.is_ended);
                let paper = if is_selected { SELECTED } else { PAPER };
                let c = line.cells.get(column).filter(|&&c| c != TAB && c != TAB_REST);
                let c = c.map_or(b' ', |&c| u8::try_from(c).unwrap_or(b'?'));
                let is_cursor = row == last && column == self.column.min(self.columns - 1);
                for (x, y) in (0..font::HEIGHT).flat_map(|y| (0..font::WIDTH).map(move |x| (x, y)))
                {
                    let is_ink = font::row(c, y) >> (15 - x) & 1 != 0;
                    let at = ((row - self.top) * font::HEIGHT + y) * width + self.bar;
                    picture[at + column * font::WIDTH + x] = match (is_ink, is_cursor) {
                        (true, true) => PAPER,
                        (false, false) => paper,
                        _ => INK,
                    };
                }
            }
            start += line.len();
        }
        picture
    }
}

/// A terminal, and its picture, of which only what has changed is drawn.
struct Window {
    size: (usize, usize),
    terminal: Terminal,
    picture: Vec<u32>,
}

impl Window {
    fn new() -> Window {
        let terminal = Terminal::new(SIZE.0, SIZE.1);
        let mut window = Window { size: SIZE, terminal, picture: Vec::new() };
        window.draw_all();
        window
    }

    fn draw_all(&mut self) {
        let _ = self.terminal.take_change();
        self.picture = vec![1; self.size.0 * self.size.1];
        for (y, row) in self.picture.chunks_mut(self.size.0).enumerate() {
            self.terminal.pixels(0, y, row);
        }
    }

    fn resize(&mut self, size: (usize, usize)) {
        self.size = size;
        self.terminal.resize(size.0, size.1);
        self.draw_all();
    }

    fn draw(&mut self) {
        let Some(cells) = self.terminal.take_change() else { return };
        let (width, height) = self.size;
        let is_in =
            cells.columns.end <= width / font::WIDTH && cells.rows.end <= height / font::HEIGHT;
        assert!(is_in, "{cells:?}");
        let columns = cells.columns.start * font::WIDTH..cells.columns.end * font::WIDTH;
        for y in cells.rows.start * font::HEIGHT..cells.rows.end * font::HEIGHT {
            let row = &mut self.picture[y * width..][columns.clone()];
            self.terminal.pixels(columns.start, y, row);
        }
    }

    /// The rows that are to be seen, without the blanks at their ends.
    fn rows(&self) -> Vec<String> {
        (0..ROWS).map(|row| self.terminal.text.seen(row).trim_end().to_string()).collect()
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
    match random.below(11) {
        10 => {
            let [from, to] = [(); 2].map(|()| {
                let mut at = |side: usize| random.below(side + 40) as i32 - 20;
                (at(model.size.0), at(model.size.1))
            });
            if random.below(3) > 0 {
                window.terminal.start_selection(from);
                model.selection = [model.place_at(from.0, from.1); 2];
            }
            window.terminal.select_to(to);
            model.selection[1] = model.place_at(to.0, to.1);
        }
        9 => {
            window.terminal.toggle_following();
            model.is_following = !model.is_following;
            model.settle();
        }
        8 => {
            let size = [random.below(300) + font::WIDTH, random.below(200) + font::HEIGHT];
            window.resize(size.into());
            model.resize(size.into());
        }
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
        if model.rows.len() < 5000 {
            assert_eq!(String::from_utf8(window.terminal.selected()).unwrap(), model.copy());
        }
    }
}

/// `WINTEXT_FUZZ_ROUNDS` in the environment makes a longer run.
#[test]
fn any_bytes_give_the_picture_of_a_slow_terminal() {
    let rounds = std::env::var("WINTEXT_FUZZ_ROUNDS").map_or(60, |n| n.parse().unwrap());
    let (seeds, rounds) = if cfg!(miri) { (1, 8) } else { (20, rounds) };
    for seed in 0..seeds {
        play(&mut Window::new(), &mut Model::new(SIZE), &mut Random(seed), rounds);
    }
}

/// The same where the text is as long as it gets, so that each character may cost a row.
#[test]
#[cfg_attr(miri, ignore = "slow")]
fn a_full_text_loses_its_first_rows() {
    for (seed, line) in [(1, "\n"), (2, "ab\n"), (3, "wraps around once\n"), (4, "x"), (5, "\t")] {
        let (mut window, mut model) = (Window::new(), Model::new(SIZE));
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
    assert_eq!((cells.columns, cells.rows), (3..5, 0..1));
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
    assert_eq!(window.type_all("ab\x7fd\n"), [Note::Hangup]);
    assert_eq!(window.rows()[..3], ["ab^C", "c", "d"], "the line goes from the window too");
    assert_eq!(window.reads(), ["d\n"]);
}

/// The keys that send notes drop the lines that nobody has read, and nothing that is shown.
#[test]
fn a_note_drops_whole_lines_and_no_text() {
    for (key, note, last) in [('\x03', Note::Interrupt, "^C"), ('\x7f', Note::Hangup, "")] {
        let mut window = Window::new();
        window.terminal.write(b"out\n");
        assert!(window.type_all("one\ntwo\n\x04").is_empty());
        assert_eq!(window.terminal.type_key(key), Some(note));
        assert_eq!(window.rows()[..4], ["out", "one", "two", last]);
        assert!(!window.terminal.is_ready());
        window.type_all("three\n");
        assert_eq!(window.reads(), ["three\n"]);
    }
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

#[test]
fn a_new_size_wraps_the_rows_anew() {
    let mut window = Window::new();
    window.terminal.write(b"0123456789abcdef\nx\ty\n% ");
    window.type_all("some words");
    assert_eq!(window.rows(), ["0123456789ab", "cdef", "x       y", "% some words", ""]);
    window.resize((75, 125));
    let narrow = ["012345", "6789ab", "cdef", "x", "y", "% some"];
    assert_eq!(window.terminal.text.seen(0), "6789ab", "the end is in view");
    window.terminal.scroll(-9);
    let rows: Vec<_> = (0..6).map(|row| window.terminal.text.seen(row)).collect();
    assert_eq!(rows.iter().map(|row| row.trim_end()).collect::<Vec<_>>(), narrow);
    window.resize((215, 109));
    assert_eq!(window.rows(), ["0123456789abcdef", "x       y", "% some words", "", ""]);
    window.type_all("\x08\x08\x08\x08\x08\x08!\n");
    assert_eq!(window.rows()[2..4], ["% some!", ""]);
    assert_eq!(window.reads(), ["some!\n"], "the line that was typed is another");
}

#[test]
fn a_new_size_keeps_what_was_scrolled_to() {
    let mut window = Window::new();
    (0..20).for_each(|n| window.terminal.write(format!("{n:02} and words\n").as_bytes()));
    window.terminal.scroll(-6);
    assert_eq!(window.rows()[0], "10 and words");
    for (size, first) in [((75, 109), "10 and"), ((137, 69), "10 and words")] {
        window.resize(size);
        assert_eq!(window.terminal.text.seen(0).trim_end(), first);
        window.terminal.write(b"more\n");
        assert_eq!(window.terminal.text.seen(0).trim_end(), first, "it follows the end");
    }
    window.resize((137, 1000));
    window.terminal.write(&[b'\n'; 60]);
    assert_eq!(window.terminal.text.seen(0), "", "it does not follow the end");
}

#[test]
fn a_new_size_leaves_the_cursor_where_it_was() {
    let mut window = Window::new();
    window.terminal.write(b"0123456789\rab");
    window.resize((215, 109));
    window.terminal.write(b"c");
    assert_eq!(window.rows()[0], "abc3456789");
    window.resize((55, 109));
    window.terminal.write(b"!");
    assert_eq!(window.rows()[..3], ["abc3", "4567", "!9"], "it is above the last row");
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
