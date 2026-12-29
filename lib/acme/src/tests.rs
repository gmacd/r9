//! Views compared with pictures that a slow function draws from nothing.

extern crate std;

use std::cell::Cell;
use std::ops::Range;
use std::string::String;
use std::time::Instant;
use std::vec;
use std::vec::Vec;

use edittext::{Change, NoMemory, Text};

use crate::testalloc::with_allocations;
use crate::view::View;
use crate::wrap::STRETCH;
use crate::{BAR, Bar, Button, Colours, Ink, Rect, Spot, Surface};

const PLAIN: Ink = Ink { text: 1, background: 2 };
const SELECTED: Ink = Ink { text: 3, background: 4 };
const SWEPT: Ink = Ink { text: 5, background: 6 };
const OTHER: Ink = Ink { text: 10, background: 11 };
const BODY: Colours = Colours { text: PLAIN, bar: Some(Bar { thumb: 7, rest: 8 }) };
const TAG: Colours = Colours { text: PLAIN, bar: None };

std::thread_local! {
    static LAID_OUT: Cell<usize> = const { Cell::new(0) };
}

/// Called for every character that is laid out.
pub fn count_laid_out() {
    LAID_OUT.set(LAID_OUT.get() + 1);
}

/// How many characters `act` lays out.
fn laid_out(act: impl FnOnce()) -> usize {
    LAID_OUT.set(0);
    act();
    LAID_OUT.get()
}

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
pub struct Random(u64);

impl Random {
    pub fn new(seed: u64) -> Random {
        Random((seed + 1).wrapping_mul(0x9e37_79b9_7f4a_7c15) | 1)
    }

    /// A number below `limit`.
    pub fn below(&mut self, limit: usize) -> usize {
        self.0 ^= self.0 << 13;
        self.0 ^= self.0 >> 7;
        self.0 ^= self.0 << 17;
        ((self.0 >> 11) % limit as u64) as usize
    }

    pub fn bytes(&mut self, parts: usize) -> Vec<u8> {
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

pub struct Screen {
    pub width: usize,
    pub pixels: Vec<u32>,
}

impl Screen {
    pub fn new(width: usize, height: usize) -> Screen {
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
        let height = self.pixels.len() / self.width;
        if y < height { &mut self.pixels[y * self.width..][..self.width] } else { &mut [] }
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
            let is_split = c != '\n'
                && row.first().is_some_and(|m| (m.at - line) / stretch < (at - line) / stretch);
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

    /// The character that `at` is in.
    fn floor(&self, at: usize) -> usize {
        let marks = self.rows.iter().flatten();
        marks.take_while(|mark| mark.at <= at).last().unwrap().at
    }

    fn start(&self, row: usize) -> usize {
        self.rows[row.min(self.rows.len() - 1)][0].at
    }
}

/// What a view was told, which it is not asked for.
#[derive(Clone)]
struct Told {
    colours: Colours,
    stretch: usize,
    area: Rect,
    asked: usize,
    /// The start of its row at the last update, unless it was asked for since.
    asked_row: Option<usize>,
    selected: (Range<usize>, Ink),
    swept: (Range<usize>, Ink),
    has_caret: bool,
}

impl Told {
    fn adjust(&mut self, change: Change) {
        if let Some(start) = self.asked_row {
            if start <= change.at && change.at < self.asked {
                self.asked = start;
            }
            self.asked_row = Some(change.adjust(start..start).start);
        }
        self.asked = change.adjust(self.asked..self.asked).start;
        self.selected.0 = change.adjust(self.selected.0.clone());
        self.swept.0 = change.adjust(self.swept.0.clone());
    }

    /// Have all be places of the text, as an update does.
    fn floor(&mut self, layout: &Layout) {
        self.asked = layout.floor(self.asked);
        for (range, _) in [&mut self.selected, &mut self.swept] {
            let start = layout.floor(range.start);
            *range = start..layout.floor(range.end).max(start);
        }
    }
}

/// What a view should show.
struct Model {
    layout: Layout,
    told: Told,
    first: usize,
    columns: usize,
    count: usize,
}

impl Model {
    fn new(text: &Text, told: &mut Told) -> Model {
        let columns = told.area.width().saturating_sub(margin(told.colours) + 4) / 10;
        let count = if columns == 0 { 0 } else { told.area.height() / 20 };
        let layout = Layout::new(&all(text), columns, told.stretch);
        told.floor(&layout);
        let first = layout.row_of(told.asked);
        told.asked_row = Some(layout.start(first));
        Model { layout, told: told.clone(), first, columns, count }
    }

    /// The first row when the row of `at` is shown.
    fn shown(&self, at: usize) -> usize {
        match self.spot(at) {
            Spot::At(..) => self.first,
            _ => self.layout.row_of(at).saturating_sub(self.count / 3),
        }
    }

    /// The rows that are seen.
    fn seen(&self) -> &[Vec<Mark>] {
        &self.layout.rows[self.first..][..self.count.min(self.layout.rows.len() - self.first)]
    }

    fn pixel(&self, x: i32, y: i32) -> u32 {
        let Rect { left, top, right, bottom } = self.told.area;
        if x < left || x >= right || y < top || y >= bottom {
            return OUTSIDE;
        }
        let (x, y) = ((x - left) as usize, (y - top) as usize);
        if let Some(bar) = self.told.colours.bar
            && x < BAR
        {
            return if self.thumb().contains(&y) { bar.thumb } else { bar.rest };
        }
        let margin = margin(self.told.colours);
        let Some(row) = self.seen().get(y / 20).filter(|_| x >= margin) else {
            return PLAIN.background;
        };
        let x = x - margin;
        let column = x / 10;
        let selection = &self.told.selected.0;
        if self.told.has_caret
            && selection.is_empty()
            && let Some(mark) = row.iter().find(|mark| mark.at == selection.start)
            && (x == mark.columns.start * 10 || x == mark.columns.start * 10 + 1)
        {
            return PLAIN.text;
        }
        if column >= self.columns {
            return PLAIN.background;
        }
        let is_last = std::ptr::eq(row, self.layout.rows.last().unwrap());
        let mark = row.iter().find(|mark| mark.columns.contains(&column));
        let at = match mark {
            Some(mark) => Some(mark.at),
            None => row.last().map(|mark| mark.at).filter(|_| !is_last),
        };
        let is_in = |range: &Range<usize>| at.is_some_and(|at| range.contains(&at));
        let ink = match &self.told {
            Told { swept: (range, ink), .. } if is_in(range) => *ink,
            Told { selected: (range, ink), .. } if is_in(range) => *ink,
            _ => PLAIN,
        };
        let c = match mark.map_or(' ', |mark| mark.c) {
            '\t' => ' ',
            c @ ('\x20'..'\x7f' | '\u{a0}'..='\u{ff}') => c,
            _ => '?',
        };
        let bits = font::row(u8::try_from(c).unwrap(), y % 20);
        if bits >> (15 - x % 10) & 1 == 1 { ink.text } else { ink.background }
    }

    fn thumb(&self) -> Range<usize> {
        let (height, len) = (self.told.area.height(), self.layout.len);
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
            assert_eq!(*pixel, self.pixel(x, y), "at {x}, {y} of {:?}", self.told.area);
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
        let x = margin(self.told.colours) + mark.columns.start * 10;
        Spot::At(
            self.told.area.left + x as i32,
            self.told.area.top + (row - self.first) as i32 * 20,
        )
    }

    fn place(&self, x: i32, y: i32) -> usize {
        let seen = self.seen();
        let Some(last) = seen.last() else { return self.layout.start(self.first) };
        let (x, y) =
            (x - self.told.area.left - margin(self.told.colours) as i32, y - self.told.area.top);
        let y = y.max(0) as usize / 20;
        if y >= seen.len() && last.last().unwrap().at == self.layout.len {
            return self.layout.len;
        }
        let marks = seen.get(y).unwrap_or(last).iter();
        marks.rev().find(|mark| mark.columns.start as i32 * 10 <= x.max(0)).unwrap().at
    }
}

fn all(text: &Text) -> Vec<u8> {
    text.slices(0..text.len()).concat()
}

fn margin(colours: Colours) -> usize {
    if colours.bar.is_some() { 16 } else { 0 }
}

/// Do one random thing to a view, and tell `told`.
fn act(random: &mut Random, text: &mut Text, view: &mut View, told: &mut Told) {
    let len = text.len();
    match random.below(17) {
        0..=2 => {
            let count = random.below(3);
            let new = random.bytes(count);
            let change = text.change(told.selected.0.clone(), &new).unwrap().change;
            view.adjust(change);
            told.adjust(change);
            told.selected.0 = change.range().end..change.range().end;
            view.select(told.selected.0.clone(), told.selected.1);
        }
        3..=4 => {
            let at = random.below(len + 1);
            let count = random.below(4);
            let new = random.bytes(count);
            let change = text.change(at..at + random.below(9), &new).unwrap().change;
            view.adjust(change);
            told.adjust(change);
        }
        5 => {
            text.end_group();
            text.undo(|change| {
                view.adjust(change);
                told.adjust(change);
            });
        }
        6 => {
            let at = random.below(len + 1);
            text.change(at..at + random.below(9), b"").unwrap();
        }
        7..=9 => {
            if random.below(3) > 0 {
                told.selected.0 = random.range(len);
            }
            told.selected.1 = [SELECTED, OTHER][random.below(2)];
            view.select(told.selected.0.clone(), told.selected.1);
        }
        10..=11 => {
            told.swept = (random.range(len), [SWEPT, OTHER][random.below(2)]);
            view.sweep(told.swept.0.clone(), told.swept.1);
        }
        12 => {
            told.has_caret = random.below(3) > 0;
            view.show_caret(told.has_caret);
        }
        13 => {
            told.asked = random.below(len + 9);
            told.asked_row = None;
            view.set_origin(told.asked);
        }
        14 => {
            let at = random.below(len + 9);
            view.show(text, at);
            let model = Model::new(text, told);
            if !matches!(model.spot(at), Spot::At(..)) {
                told.asked = model.layout.start(model.shown(at));
                told.asked_row = Some(told.asked);
            }
        }
        _ => (),
    }
}

/// Do random things to a view in `steps` steps, and expect it to be as the model after each.
fn run(seed: u64, steps: usize) {
    let mut random = Random::new(seed);
    let mut told = Told {
        colours: if random.below(4) == 0 { TAG } else { BODY },
        stretch: [4, 7, 50, 200, STRETCH][random.below(5)],
        area: Rect::default(),
        asked: 0,
        asked_row: None,
        selected: (0..0, PLAIN),
        swept: (0..0, PLAIN),
        has_caret: true,
    };
    let size = [0, 5, 60, 400][random.below(4)];
    let mut text = Text::new(random.bytes(size), 1 << 20).unwrap();
    let mut view = View::new(told.colours);
    view.wrap.stretch = told.stretch;
    let mut screen = Screen::new(WIDTH, HEIGHT);
    for step in 0..steps {
        if step == 0 || random.below(12) == 0 {
            told.area = random.area();
            view.resize(told.area).unwrap();
            screen = Screen::new(WIDTH, HEIGHT);
            if random.below(4) == 0 {
                screen.draw(&mut view);
            }
        }
        for _ in 0..1 + random.below(5) {
            act(&mut random, &mut text, &mut view, &mut told);
            let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 100) as i32 - 50);
            let place = view.place(&text, x, y);
            assert_eq!(place, text.floor(place));
            view.spot(&text, random.below(text.len() + 9));
        }
        with_allocations(0, || view.update(&text));

        let model = Model::new(&text, &mut told);
        assert_eq!(view.origin(), model.layout.start(model.first));
        assert_eq!(view.selection(), told.selected.0);
        assert_eq!(view.rows(), model.count);
        for _ in 0..6 {
            let at = random.below(text.len() + 1);
            assert_eq!(view.spot(&text, at), model.spot(at), "place {at}");
            if let Spot::At(x, y) = view.spot(&text, at) {
                assert!(x < told.area.right);
                assert_eq!(view.place(&text, x, y), text.floor(at));
                assert_eq!(view.place(&text, x + 9, y + 19), model.place(x + 9, y + 19));
            }
            let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 100) as i32 - 50);
            assert_eq!(view.place(&text, x, y), model.place(x, y), "point {x}, {y}");
        }

        let count = random.below(12);
        let earlier = model.layout.start(model.first.saturating_sub(count));
        let later = model.layout.start(model.first + count);
        assert_eq!(view.moved(&text, -(count as isize)), earlier);
        assert_eq!(view.moved(&text, count as isize), later);
        let needed = if model.columns == 0 { 0 } else { model.layout.rows.len().min(count) };
        assert_eq!(view.rows_needed(&text, told.area.width(), count), needed);
        let y = random.below(HEIGHT);
        let from_top = y.saturating_sub(told.area.top as usize);
        let count = (from_top / 20).min(model.count).max(1);
        let ruled = match told.area.height() {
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

        if random.below(4) > 0 {
            screen.draw(&mut view);
            model.check_picture(&screen);
            view.update(&text);
            assert_eq!(view.damage().count(), 0);
        }
    }
}

/// How many random runs a test does: the number in the variable `ACME_ROUNDS` if there is
/// one, and `usual` if not, or `few` under Miri.
pub fn rounds(usual: u64, few: u64) -> u64 {
    match std::env::var("ACME_ROUNDS") {
        Ok(text) => text.parse().unwrap(),
        Err(_) if cfg!(miri) => few,
        Err(_) => usual,
    }
}

#[test]
fn random_views_are_those_of_the_model() {
    for seed in 0..rounds(120, 2) {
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
    let (width, height) = (20 + columns * 10, rows * 20);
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
    let (mut view, _) = drawn(&text, 10, 4);
    assert_eq!(view.spot(&text, 10), Spot::At(116, 0));
    assert_eq!(view.spot(&text, 11), Spot::At(16, 20));
    for x in [116, 119, 500] {
        assert_eq!(view.place(&text, x, 5), 10);
    }
    assert_eq!(view.place(&text, 115, 5), 9);
    assert_eq!(view.place(&text, 500, 500), 13);
    view.select(11..11, PLAIN);
    view.update(&text);
    view.damage().for_each(drop);
    view.select(10..10, PLAIN);
    view.update(&text);
    let caret = Rect { left: 116, top: 0, right: 118, bottom: 20 };
    assert!(view.damage().any(|part| part == caret));
}

#[test]
fn a_line_of_a_whole_stretch_has_no_empty_row() {
    let stretch = 250;
    for len in [stretch - 1, stretch, 2 * stretch] {
        for end in ["", "\n", "\nnext"] {
            let text = text("x".repeat(len) + end);
            let mut view = View::new(BODY);
            view.wrap.stretch = stretch;
            let rows = len.div_ceil(stretch) * 3 + end.len().min(1);
            assert_eq!(view.rows_needed(&text, 1020, usize::MAX), rows);
        }
    }
}

#[test]
fn a_view_stays_at_its_text() {
    let mut text = text("x".repeat(500));
    let (mut view, _) = drawn(&text, 20, 5);
    view.set_origin(307);
    for deleted in 1..=45 {
        view.adjust(text.change(5..6, b"").unwrap().change);
        view.update(&text);
        assert_eq!(view.origin(), (307 - deleted) / 20 * 20);
    }
    let area = view.area();
    for columns in [19, 20, 13, 20, 7, 20] {
        view.resize(Rect { right: 20 + columns * 10, ..area }).unwrap();
        view.update(&text);
        assert_eq!(view.origin(), 262 / columns as usize * columns as usize);
    }
}

#[test]
fn what_is_typed_in_the_first_row_stays_in_the_view() {
    let mut text = text("x".repeat(1000));
    let (mut view, _) = drawn(&text, 20, 5);
    view.set_origin(300);
    view.update(&text);
    let area = view.area();
    view.resize(Rect { right: 20 + 17 * 10, ..area }).unwrap();
    view.update(&text);
    assert_eq!(view.origin(), 289);
    for at in 291..340 {
        view.adjust(text.change(at..at, b"y").unwrap().change);
        view.select(at + 1..at + 1, SELECTED);
        view.update(&text);
        assert_eq!(view.origin(), 289);
        assert!(matches!(view.spot(&text, at + 1), Spot::At(..)));
    }
}

#[test]
fn rows_are_counted_from_the_origin_that_was_asked_for() {
    let text = text("x".repeat(1000));
    let (mut view, _) = drawn(&text, 20, 5);
    for origin in [410, 90] {
        view.set_origin(origin);
        assert_eq!(view.moved(&text, 2), origin / 20 * 20 + 40);
        assert_eq!(view.moved(&text, -2), origin / 20 * 20 - 40);
    }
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
    view.set_origin(text.len() - 5);
    let most = stretch + 30 * 6;
    assert!(laid_out(|| view.update(&text)) <= most + 10);
    assert!(laid_out(|| assert!(view.moved(&text, -3) > 0)) <= 2 * most);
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
    let mut told = Told {
        colours: BODY,
        stretch: STRETCH,
        area,
        asked: 0,
        asked_row: None,
        selected: (0..0, PLAIN),
        swept: (0..0, PLAIN),
        has_caret: true,
    };
    Model::new(&text, &mut told).check_picture(&screen);
}

#[test]
fn a_selection_is_drawn_when_only_its_colours_change() {
    let text = text("some\ntext\n");
    let (mut view, _) = drawn(&text, 8, 2);
    view.select(0..4, SELECTED);
    view.update(&text);
    view.damage().for_each(drop);
    view.select(0..4, OTHER);
    view.select(0..4, OTHER);
    view.update(&text);
    let four = Rect { left: 16, top: 0, right: 56, bottom: 20 };
    assert!(view.damage().eq([four]));
}

#[test]
fn places_are_those_on_the_screen_until_an_update() {
    let mut text = text("some\ntext\n".repeat(50));
    let (mut view, _) = drawn(&text, 8, 8);
    view.set_origin(400);
    assert_eq!(view.spot(&text, 5), Spot::At(16, 20));
    text.change(7..500, b"").unwrap();
    assert_eq!(view.place(&text, 0, 100), 7);
}

#[test]
fn a_resized_view_forgets_its_old_bar() {
    let text = text("some\ntext\n".repeat(50));
    let (mut view, _) = drawn(&text, 8, 8);
    view.set_origin(400);
    view.update(&text);
    let area = Rect { bottom: 40, ..view.area() };
    view.resize(area).unwrap();
    assert!(view.damage().eq([area]));
    view.update(&text);
    assert!(view.damage().all(|part| part.and(&area) == part));
}

#[test]
fn an_area_off_the_screen_is_cut() {
    let text = text("some\ntext\n".repeat(50));
    let (low, high) = (i32::MIN, i32::MAX);
    let areas = [
        (low, 0, high, 10),
        (low, low, high, high),
        (10, 10, 0, 0),
        (high, high, low, low),
        (high - 40, high - 40, high, high),
        (-30, -30, 100, 100),
        (30, 5, 105, 85),
        (95, 5, 400, 85),
    ];
    for (left, top, right, bottom) in areas {
        let area = Rect { left, top, right, bottom };
        let mut view = View::new(BODY);
        if cfg!(miri) && area.height() > 1000 {
            continue;
        }
        view.resize(area).unwrap();
        view.select(3..9, SELECTED);
        view.update(&text);
        let mut screen = Screen::new(100, 50);
        screen.draw(&mut view);
        view.draw(area, &mut screen);
        for (x, y) in [(low, low), (high, high), (low, high)] {
            assert!(view.place(&text, x, y) <= text.len());
            for button in [Button::Left, Button::Middle, Button::Right] {
                view.scrolled(&text, button, y);
            }
        }
        view.spot(&text, usize::MAX);
        view.moved(&text, isize::MIN);
        view.moved(&text, isize::MAX);
    }
}

/// Print the middle and the longest of the times that `act` takes.
pub fn time(name: &str, count: usize, mut act: impl FnMut(usize)) {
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
