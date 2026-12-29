//! Views compared with pictures that a slow function draws from nothing.

extern crate std;

use std::ops::Range;
use std::string::String;
use std::time::Instant;
use std::vec;
use std::vec::Vec;

use edittext::{NoMemory, Text};

use crate::testalloc::with_allocations;
use crate::view::View;
use crate::wrap::STRETCH;
use crate::{BAR, Bar, Button, Colours, Ink, Rect, Spot, Surface};

const PLAIN: Ink = Ink { text: 1, background: 2 };
const SELECTED: Ink = Ink { text: 3, background: 4 };
const SWEPT: Ink = Ink { text: 5, background: 6 };
const BODY: Colours = Colours { text: PLAIN, bar: Some(Bar { thumb: 7, rest: 8 }) };
const TAG: Colours = Colours { text: PLAIN, bar: None };

/// What no view may draw on.
const OUTSIDE: u32 = 9;

/// The pixels of the random tests' screen.
const WIDTH: usize = 190;
const HEIGHT: usize = 150;

/// What the random texts are made of.
const PARTS: [&[u8]; 20] = [
    b"a",
    b"W",
    b" ",
    b"\t",
    b"\t",
    b"\n",
    b"\n",
    b"\n\n",
    b"\0",
    b"\r",
    b"0123456789abcdefghij",
    "é".as_bytes(),
    "€".as_bytes(),
    "𝄞".as_bytes(),
    "\u{a0}\u{ad}\u{85}\u{fffd}".as_bytes(),
    b"\xc3",
    b"\xa9",
    b"\xe2\x82",
    b"\xac",
    b"\xff",
];

/// A generator of numbers that are not quite random, the same for the same seed.
struct Random(u64);

impl Random {
    fn new(seed: u64) -> Random {
        Random((seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// A number below `limit`.
    fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % limit as u64) as usize
    }

    fn bytes(&mut self, parts: usize) -> Vec<u8> {
        (0..parts).flat_map(|_| PARTS[self.below(PARTS.len())]).copied().collect()
    }

    fn range(&mut self, len: usize) -> Range<usize> {
        let [one, other] = [(); 2].map(|()| self.below(len + 1));
        if self.below(2) == 0 { one..one } else { one.min(other)..one.max(other) }
    }

    /// An area of the screen, which may be empty.
    fn area(&mut self) -> Rect {
        let mut side = |len| {
            let [one, other] = [(); 2].map(|()| self.below(len + 1) as i32);
            (one.min(other), one.max(other))
        };
        let ((left, right), (top, bottom)) = (side(WIDTH), side(HEIGHT));
        Rect { left, top, right, bottom }
    }
}

struct Screen {
    width: usize,
    pixels: Vec<u32>,
}

impl Screen {
    fn new(width: usize, height: usize) -> Screen {
        Screen { width, pixels: vec![OUTSIDE; width * height] }
    }

    /// Draw what `view` asks for, and return the pixels that that was.
    fn draw(&mut self, view: &mut View) -> usize {
        let parts: Vec<_> = view.damage().collect();
        for part in &parts {
            view.draw(*part, self);
        }
        parts.iter().map(|part| part.width() * part.height()).sum()
    }
}

impl Surface for Screen {
    fn row(&mut self, y: usize) -> &mut [u32] {
        &mut self.pixels[y * self.width..][..self.width]
    }
}

/// A character of the slow layout, or the newline or the end of the text, which have no
/// columns.
struct Mark {
    at: usize,
    c: char,
    columns: Range<usize>,
}

/// The rows of a whole text.
struct Layout {
    rows: Vec<Vec<Mark>>,
    len: usize,
}

impl Layout {
    fn new(text: &[u8], columns: usize, stretch: usize) -> Layout {
        let mut chars = Vec::new();
        let mut at = 0;
        for chunk in text.utf8_chunks() {
            chars.extend(chunk.valid().char_indices().map(|(offset, c)| (at + offset, c)));
            at += chunk.valid().len();
            chars.extend((at..at + chunk.invalid().len()).map(|at| (at, '\u{fffd}')));
            at += chunk.invalid().len();
        }
        chars.push((at, '\n'));

        let mut rows: Vec<Vec<Mark>> = vec![vec![]];
        let mut line = 0;
        for (at, c) in chars {
            let row = rows.last().unwrap();
            let column = row.last().map_or(0, |mark| mark.columns.end);
            let is_split =
                row.first().is_some_and(|m| (m.at - line) / stretch < (at - line) / stretch);
            let is_full = c != '\n' && column >= columns && !row.is_empty();
            if is_split || is_full {
                rows.push(vec![]);
            }
            let start = if is_split || is_full { 0 } else { column };
            let end = match c {
                '\n' => start,
                '\t' => (start + 1..).find(|end| end % 8 == 0 || *end >= columns).unwrap(),
                _ => start + 1,
            };
            rows.last_mut().unwrap().push(Mark { at, c, columns: start..end });
            if c == '\n' && at < text.len() {
                line = at + 1;
                rows.push(vec![]);
            }
        }
        Layout { rows, len: text.len() }
    }

    /// The number of the row that has the character `at` is in.
    fn row_of(&self, at: usize) -> usize {
        self.rows.iter().rposition(|row| row[0].at <= at).unwrap()
    }

    fn start(&self, row: usize) -> usize {
        self.rows[row.min(self.rows.len() - 1)][0].at
    }
}

/// What a view should show.
struct Model {
    layout: Layout,
    area: Rect,
    colours: Colours,
    first: usize,
    selection: Range<usize>,
    ink: Ink,
    columns: usize,
    count: usize,
}

impl Model {
    fn new(view: &View, text: &Text, colours: Colours, ink: Ink, stretch: usize) -> Model {
        let area = view.area();
        let columns = area.width().saturating_sub(margin(colours)) / 10;
        let count = if columns == 0 { 0 } else { area.height() / 20 };
        let layout = Layout::new(&text.slices(0..text.len()).concat(), columns, stretch);
        let first = layout.row_of(view.origin());
        Model { layout, area, colours, first, selection: view.selection(), ink, columns, count }
    }

    /// The rows that are seen.
    fn seen(&self) -> &[Vec<Mark>] {
        &self.layout.rows[self.first..][..self.count.min(self.layout.rows.len() - self.first)]
    }

    fn pixel(&self, x: i32, y: i32) -> u32 {
        let Rect { left, top, right, bottom } = self.area;
        if x < left || x >= right || y < top || y >= bottom {
            return OUTSIDE;
        }
        let (x, y) = ((x - left) as usize, (y - top) as usize);
        if let Some(bar) = self.colours.bar
            && x < BAR
        {
            return if self.thumb().contains(&y) { bar.thumb } else { bar.rest };
        }
        let margin = margin(self.colours);
        let Some(row) = self.seen().get(y / 20).filter(|_| x >= margin) else {
            return PLAIN.background;
        };
        let x = x - margin;
        let column = x / 10;
        if column >= self.columns {
            return PLAIN.background;
        }
        let is_last = std::ptr::eq(row, self.layout.rows.last().unwrap());
        if self.selection.is_empty()
            && let Some(mark) = row.iter().find(|mark| mark.at == self.selection.start)
        {
            let caret = (mark.columns.start * 10).min(self.columns * 10 - 2);
            if x == caret || x == caret + 1 {
                return PLAIN.text;
            }
        }
        let mark = row.iter().find(|mark| mark.columns.contains(&column));
        let is_selected = match mark {
            Some(mark) => self.selection.contains(&mark.at),
            None => !is_last && self.selection.contains(&row.last().unwrap().at),
        };
        let ink = if is_selected { self.ink } else { PLAIN };
        let c = match mark.map_or(' ', |mark| mark.c) {
            '\t' => ' ',
            c @ ('\x20'..'\x7f' | '\u{a0}'..='\u{ff}') => c,
            _ => '?',
        };
        let bits = font::row(u8::try_from(c).unwrap(), y % 20);
        if bits >> (15 - x % 10) & 1 == 1 { ink.text } else { ink.background }
    }

    fn thumb(&self) -> Range<usize> {
        let (height, len) = (self.area.height(), self.layout.len);
        if len == 0 {
            return 0..height;
        }
        let end = match self.layout.rows.get(self.first + self.count) {
            Some(row) => row[0].at,
            None => len,
        };
        let start = self.layout.start(self.first) * height / len;
        let end = (0..=height).find(|y| y * len >= end * height).unwrap();
        let start = start.min(height.saturating_sub(4));
        start..end.max((start + 4).min(height))
    }

    fn check_picture(&self, screen: &Screen) {
        let step = if cfg!(miri) { 13 } else { 1 };
        for (at, pixel) in screen.pixels.iter().enumerate().step_by(step) {
            let (x, y) = ((at % screen.width) as i32, (at / screen.width) as i32);
            assert_eq!(*pixel, self.pixel(x, y), "at {x}, {y} of {:?}", self.area);
        }
    }

    fn spot(&self, at: usize) -> Spot {
        let row = self.layout.row_of(at);
        if row < self.first {
            return Spot::Above;
        }
        if row >= self.first + self.count {
            return Spot::Below;
        }
        let mark = self.layout.rows[row].iter().rfind(|mark| mark.at <= at).unwrap();
        let x = margin(self.colours) + mark.columns.start * 10;
        Spot::At(self.area.left + x as i32, self.area.top + (row - self.first) as i32 * 20)
    }

    fn place(&self, x: i32, y: i32) -> usize {
        let seen = self.seen();
        let Some(last) = seen.last() else { return self.layout.start(self.first) };
        let (x, y) = (x - self.area.left - margin(self.colours) as i32, y - self.area.top);
        let y = y.max(0) as usize / 20;
        if y >= seen.len() && last.last().unwrap().at == self.layout.len {
            return self.layout.len;
        }
        let marks = seen.get(y).unwrap_or(last).iter();
        marks.rev().find(|mark| mark.columns.start as i32 * 10 <= x.max(0)).unwrap().at
    }
}

fn margin(colours: Colours) -> usize {
    if colours.bar.is_some() { 16 } else { 0 }
}

/// Do `steps` random things to a view, and expect it to be as the model after each.
fn run(seed: u64, steps: usize) {
    let mut random = Random::new(seed);
    let colours = if random.below(4) == 0 { TAG } else { BODY };
    let stretch = [4, 7, 50, 200, STRETCH][random.below(5)];
    let size = [0, 5, 60, 400][random.below(4)];
    let mut text = Text::new(random.bytes(size), 1 << 20).unwrap();
    let mut view = View::new(colours);
    view.wrap.stretch = stretch;
    let mut ink = SELECTED;
    let mut screen = Screen::new(WIDTH, HEIGHT);
    for step in 0..steps {
        if step == 0 || random.below(12) == 0 {
            view.resize(random.area()).unwrap();
            screen = Screen::new(WIDTH, HEIGHT);
        }
        let len = text.len();
        let mut shown = None;
        match random.below(12) {
            0..=2 => {
                let caret = view.selection();
                let count = random.below(3);
                let change = text.change(caret, &random.bytes(count)).unwrap().change;
                view.adjust(change);
                view.select(change.range().end..change.range().end, ink);
            }
            3 => {
                let at = random.below(len + 1);
                let count = random.below(4);
                let new = random.bytes(count);
                view.adjust(text.change(at..at + random.below(9), &new).unwrap().change);
            }
            4 => {
                text.end_group();
                text.undo(|change| view.adjust(change));
            }
            5..=6 => {
                ink = [SELECTED, SWEPT][random.below(2)];
                view.select(random.range(len), ink);
            }
            7 => view.set_origin(random.below(len + 9)),
            8 => shown = Some(random.below(len + 1)),
            _ => (),
        }
        let before = Model::new(&view, &text, colours, ink, stretch);
        let mut wanted = before.layout.start(before.first);
        if let Some(at) = shown {
            if !matches!(before.spot(at), Spot::At(..)) {
                let row = before.layout.row_of(at);
                wanted = before.layout.start(row.saturating_sub(before.count / 3));
            }
            view.show(&text, at);
        } else {
            with_allocations(0, || view.update(&text));
        }
        assert_eq!(view.origin(), wanted);

        let model = Model::new(&view, &text, colours, ink, stretch);
        assert_eq!(view.rows(), model.count);
        for _ in 0..6 {
            let at = random.below(text.len() + 1);
            assert_eq!(view.spot(&text, at), model.spot(at), "place {at}");
            if let Spot::At(x, y) = view.spot(&text, at) {
                assert_eq!(view.place(&text, x, y), text.floor(at));
                assert_eq!(view.place(&text, x + 9, y + 19), model.place(x + 9, y + 19));
            }
            let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 100) as i32 - 50);
            assert_eq!(view.place(&text, x, y), model.place(x, y), "point {x}, {y}");
        }
        let far = [(i32::MIN, i32::MIN), (i32::MAX, i32::MAX)];
        for (x, y) in far {
            assert!(view.place(&text, x, y) <= text.len());
        }

        let count = random.below(12);
        let earlier = model.layout.start(model.first.saturating_sub(count));
        let later = model.layout.start(model.first + count);
        assert_eq!(view.moved(&text, -(count as isize)), earlier);
        assert_eq!(view.moved(&text, count as isize), later);
        let y = random.below(HEIGHT);
        let from_top = y.saturating_sub(view.area().top as usize);
        let count = (from_top / 20).min(model.count).max(1);
        let ruled = match view.area().height() {
            0 => 0,
            height => text.len() * from_top.min(height) / height,
        };
        let clicks = [
            (Button::Left, model.layout.start(model.first.saturating_sub(count))),
            (Button::Right, model.layout.start(model.first + count)),
            (Button::Middle, model.layout.start(model.layout.row_of(ruled))),
        ];
        for (button, wanted) in clicks {
            assert_eq!(view.scrolled(&text, button, y as i32), wanted, "{button:?} at {y}");
        }
        if random.below(3) == 0 {
            view.set_origin(clicks[random.below(3)].1);
            view.update(&text);
        }

        if random.below(4) > 0 {
            screen.draw(&mut view);
            Model::new(&view, &text, colours, ink, stretch).check_picture(&screen);
            view.update(&text);
            assert_eq!(view.damage().count(), 0);
        }
    }
}

/// How many random runs a test does: the number in the variable `ACME_ROUNDS` if there is
/// one, and `usual` if not, or `few` under Miri.
fn rounds(usual: u64, few: u64) -> u64 {
    match std::env::var("ACME_ROUNDS") {
        Ok(text) => text.parse().unwrap(),
        Err(_) if cfg!(miri) => few,
        Err(_) => usual,
    }
}

#[test]
fn random_views_are_those_of_the_model() {
    for seed in 0..rounds(200, 2) {
        run(seed, if cfg!(miri) { 6 } else { 30 });
    }
}

#[test]
#[ignore = "takes minutes"]
fn long_random_runs_are_those_of_the_model() {
    for seed in 0..rounds(20_000, 20) {
        run(1_000_000 + seed, 60);
    }
}

fn text(bytes: impl AsRef<[u8]>) -> Text {
    Text::new(bytes.as_ref().to_vec(), 1 << 20).unwrap()
}

/// A view with a bar and room for `columns` and `rows`, which was drawn.
fn drawn(text: &Text, columns: usize, rows: usize) -> (View, Screen) {
    let mut view = View::new(BODY);
    let (width, height) = (16 + columns * 10, rows * 20);
    let area = Rect { left: 0, top: 0, right: width as i32, bottom: height as i32 };
    view.resize(area).unwrap();
    view.update(text);
    let mut screen = Screen::new(width, height);
    assert_eq!(screen.draw(&mut view), width * height);
    (view, screen)
}

/// Type `new` at `at`, and return how many characters and how many rows are damaged.
fn typed(text: &mut Text, view: &mut View, at: usize, new: &str) -> (usize, usize) {
    view.select(at..at, SELECTED);
    view.update(text);
    view.damage().for_each(drop);
    let change = text.change(at..at, new.as_bytes()).unwrap().change;
    view.adjust(change);
    view.select(change.range().end..change.range().end, SELECTED);
    view.update(text);
    let rows: Vec<_> = view.damage().filter(|part| part.left >= BAR as i32).collect();
    (rows.iter().map(|part| part.width().div_ceil(10)).sum(), rows.len())
}

#[test]
fn a_typed_character_draws_the_rest_of_its_line() {
    let mut text = text("abcdefgh\nijklmnop\nqrst\n");
    let (mut view, _) = drawn(&text, 20, 5);
    assert_eq!(typed(&mut text, &mut view, 8, "x"), (2, 1));
    assert_eq!(typed(&mut text, &mut view, 4, "x"), (6, 1));
    assert_eq!(typed(&mut text, &mut view, 0, "x"), (11, 1));
}

#[test]
fn a_character_that_wraps_a_line_draws_the_rows_that_change() {
    let mut text = text("0123456789\nab\n\n");
    let (mut view, _) = drawn(&text, 10, 6);
    assert_eq!(typed(&mut text, &mut view, 10, "x"), (5, 3));
}

#[test]
fn a_tab_takes_up_what_is_typed_before_it() {
    let mut text = text("ab\tcdefgh\n");
    let (mut view, _) = drawn(&text, 30, 2);
    assert_eq!(typed(&mut text, &mut view, 2, "x"), (2, 1));
}

#[test]
fn a_line_that_fills_its_row_has_no_empty_one() {
    let text = text("0123456789\nab");
    let (view, _) = drawn(&text, 10, 4);
    assert_eq!(view.spot(&text, 10), Spot::At(116, 0));
    assert_eq!(view.spot(&text, 11), Spot::At(16, 20));
    assert_eq!(view.place(&text, 500, 5), 10);
    assert_eq!(view.place(&text, 500, 500), 13);
}

#[test]
fn a_huge_line_is_laid_out_from_its_stretch() {
    let stretch = 1010;
    let mut line = String::from("start\n");
    line.push_str(&"x".repeat(3 * stretch));
    let mut text = text(&line);
    let (mut view, _) = drawn(&text, 30, 5);
    view.wrap.stretch = stretch;
    let second = 6 + stretch;
    view.set_origin(second);
    view.update(&text);
    assert_eq!(view.origin(), second);
    assert_eq!(view.moved(&text, -1), second - 20);
    assert_eq!(view.moved(&text, 1), second + 30);
    view.show(&text, text.len());
    assert!(matches!(view.spot(&text, text.len()), Spot::At(..)));
    let change = text.change(0..6, b"").unwrap().change;
    view.adjust(change);
    view.update(&text);
    assert!(matches!(view.spot(&text, text.len()), Spot::At(..)));
}

#[test]
fn no_memory_leaves_the_view_as_it_was() {
    let text = text("some\ntext\n");
    let (mut view, mut screen) = drawn(&text, 8, 4);
    let area = view.area();
    let larger = Rect { right: area.right * 2, ..area };
    for allocations in 0..2 {
        let taller = Rect { bottom: area.bottom * 2, ..larger };
        let result = with_allocations(allocations, || view.resize(taller));
        assert_eq!(result, Err(NoMemory));
        assert_eq!(view.area(), area);
        view.update(&text);
        assert_eq!(screen.draw(&mut view), 0);
    }
    let smaller = Rect { left: 50, top: 20, ..area };
    with_allocations(0, || view.resize(smaller)).unwrap();
    with_allocations(0, || view.resize(area)).unwrap();
    view.update(&text);
    screen.draw(&mut view);
    Model::new(&view, &text, BODY, SELECTED, STRETCH).check_picture(&screen);
}

/// Print the middle and the longest of the times that `act` takes.
fn time(name: &str, count: usize, mut act: impl FnMut(usize)) {
    let mut times: Vec<_> = (0..count)
        .map(|n| {
            let start = Instant::now();
            act(n);
            start.elapsed()
        })
        .collect();
    times.sort();
    std::println!("  {name}: {:?}, at most {:?}", times[count / 2], times[count - 1]);
}

#[test]
#[ignore = "measures, in a release build"]
fn speed() {
    let words = "The quick brown fox jumps over the lazy d\u{f6}g (once), and then again it does; ";
    let line = |n: usize| {
        let (start, end) = words.split_at(n * 7 % 40);
        std::format!("\t{n} {end}{start}\n")
    };
    let lines: String = (0..10_000_000 / line(100_000).len()).map(line).collect();
    for (name, bytes) in [("lines", lines.clone()), ("one line", lines.replace('\n', " "))] {
        std::println!("{name}, {} bytes", bytes.len());
        let mut text = text(bytes);
        let middle = text.len() / 2;
        let (mut view, mut screen) = drawn(&text, 188, 50);
        view.set_origin(middle);
        view.update(&text);
        let area = view.area();
        time("draw all", 200, |_| view.draw(area, &mut screen));
        time("update, nothing changed", 200, |_| view.update(&text));
        let mut at = view.place(&text, 800, 500);
        time("type a character", 200, |_| {
            let change = text.change(at..at, b"x").unwrap().change;
            at += 1;
            view.adjust(change);
            view.select(at..at, SELECTED);
            view.update(&text);
            screen.draw(&mut view);
        });
        let page = view.rows() as isize - 1;
        for (name, rows) in
            [("a row down", 1), ("a row up", -1), ("a page down", page), ("a page up", -page)]
        {
            time(&std::format!("find the origin {name}"), 200, |_| {
                assert!(view.moved(&text, rows) != view.origin());
            });
            time(&std::format!("scroll {name}"), 200, |_| {
                view.set_origin(view.moved(&text, rows));
                view.update(&text);
                screen.draw(&mut view);
            });
        }
        time("show a far place", 200, |n| {
            view.show(&text, (n * 7919 * 997) % text.len());
            screen.draw(&mut view);
        });
        let width = screen.width;
        time("move the pixels of all rows but one", 200, |_| {
            screen.pixels.copy_within(20 * width.., 0);
        });
    }
}
