//! Played events, what must hold after each, and random ones.

#![cfg_attr(miri, allow(dead_code))]

extern crate std;

use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use input::{Key, Pointer};

use crate::area::Rect;
use crate::editor::{Editor, Error, Piece, Side, Task, TextId, WindowId};
use crate::look::MARGIN;
use crate::mouse::Hold;
use crate::testalloc::with_allocations;
use crate::tests::{Random, Screen, rounds};
use crate::view::Spot;

pub const ESC: char = '\u{1b}';
pub const LEFT: &str = "\u{f011}";
pub const RIGHT: &str = "\u{f012}";
pub const DOWN: &str = "\u{f800}";
pub const PAGE_UP: &str = "\u{f00f}";
pub const HOME: &str = "\u{f00d}";
pub const END: &str = "\u{f018}";
pub const CTRL: &str = "\u{f017}";
pub const ALT: &str = "\u{f015}";

/// Every text with what it says, but what the editor writes in tags.
pub type Texts = Vec<(TextId, Vec<u8>)>;

/// Somebody who uses an editor, whose screen has two pictures that are shown by turns.
pub struct Player {
    pub editor: Editor,
    pub pictures: [Screen; 2],
    pub pointer: Pointer,
    pub tasks: Vec<Task>,
    /// The texts of the windows that a warning named, as they were then.
    pub told: Vec<(WindowId, Vec<u8>)>,
    /// Whether a name may not be that of all windows of a text yet, as the mouse is held or was
    /// when the last event came, or there was too little memory.
    is_late: bool,
}

impl Player {
    /// An editor with `columns` columns on a screen of this size.
    pub fn sized(columns: usize, width: usize, height: usize) -> Player {
        let mut editor = Editor::new(columns).unwrap();
        editor.resize(width, height).unwrap();
        let pictures = [(); 2].map(|()| Screen::new(width.max(1), height));
        let mut player = Player {
            editor,
            pictures,
            pointer: Pointer::default(),
            tasks: vec![],
            told: vec![],
            is_late: false,
        };
        player.check();
        player
    }

    /// One with two columns, and a window in the first for each of `texts`.
    pub fn new(texts: &[&str]) -> (Player, Vec<WindowId>) {
        let mut player = Player::sized(2, 1000, 800);
        let open = |text: &&str| player.open("/a/file", text);
        let ids = texts.iter().map(open).collect();
        (player, ids)
    }

    pub fn open(&mut self, name: &str, text: &str) -> WindowId {
        let bytes = text.as_bytes().to_vec();
        let id = self.editor.open(name.as_bytes(), bytes, Side::Active).unwrap();
        self.check();
        id
    }

    pub fn resize(&mut self, width: usize, height: usize) -> Result<(), Error> {
        self.pictures = [(); 2].map(|()| Screen::new(width.max(1), height));
        self.editor.resize(width, height)
    }

    /// Send the mouse, and leave what is wrong to the caller.
    pub fn send(&mut self) -> Result<(), Error> {
        self.pointer.ms = self.pointer.ms.wrapping_add(10);
        let task = self.editor.mouse(self.pointer, &mut || None);
        self.hear(&task);
        self.tasks.extend(task?);
        Ok(())
    }

    /// Remember which windows a warning names.
    pub fn hear<T>(&mut self, result: &Result<T, Error>) {
        let ids: Vec<_> = match result {
            Err(Error::Unsaved(id)) => vec![*id],
            Err(Error::UnsavedIn(id)) => self.editor.unsaved_in(*id).unwrap().collect(),
            _ => vec![],
        };
        for id in ids {
            self.told.push((id, self.bytes(Body(id))));
        }
    }

    /// The windows with changes that aren't saved, and their texts.
    pub fn unsaved(&self) -> Vec<(WindowId, Vec<u8>)> {
        let ids = self.editor.windows().filter(|id| self.editor.is_unsaved(*id) == Ok(true));
        ids.map(|id| (id, self.bytes(Body(id)))).collect()
    }

    pub fn go(&mut self, (x, y): (i32, i32)) -> &mut Player {
        (self.pointer.x, self.pointer.y) = (x, y);
        self.send().unwrap();
        self.check();
        self
    }

    /// Have just these buttons be down.
    pub fn hold(&mut self, buttons: u32) -> &mut Player {
        self.pointer.buttons = buttons;
        self.send().unwrap();
        self.pointer.buttons &= 7;
        self.check();
        self
    }

    /// Let go of all buttons, which may be over a command that fails.
    pub fn let_go(&mut self) {
        self.pointer.buttons = 0;
        let _ = self.send();
        self.tasks.clear();
        self.check();
    }

    pub fn wait(&mut self, ms: u32) -> &mut Player {
        self.pointer.ms = self.pointer.ms.wrapping_add(ms);
        self
    }

    pub fn click(&mut self, button: u32, at: (i32, i32)) -> &mut Player {
        self.wait(1000).go(at).hold(button).hold(0)
    }

    pub fn sweep(&mut self, button: u32, from: (i32, i32), to: (i32, i32)) -> &mut Player {
        self.wait(1000).go(from).hold(button).go(to).hold(0)
    }

    pub fn type_all(&mut self, text: &str) -> &mut Player {
        for c in text.chars() {
            self.editor.key(Key::Typed(c)).unwrap();
        }
        self.check();
        self
    }

    pub fn press(&mut self, key: &str) -> &mut Player {
        self.editor.key(Key::Down(key)).unwrap();
        self.editor.key(Key::Up("")).unwrap();
        self.check();
        self
    }

    pub fn tick(&mut self, count: u32) -> &mut Player {
        for _ in 0..count {
            self.editor.tick().unwrap();
        }
        self.check();
        self
    }

    /// Run a command by a click on it in a tag.
    pub fn run(&mut self, tag: TextId, command: &str) -> &mut Player {
        let at = self.at(tag, command);
        self.click(2, at)
    }

    pub fn said(&self, id: TextId) -> String {
        let text = self.editor.text(id).unwrap();
        String::from_utf8_lossy(&text.slices(0..text.len()).concat()).into_owned()
    }

    pub fn selected(&self, id: TextId) -> String {
        let range = self.editor.selection(id).unwrap();
        String::from_utf8_lossy(&self.editor.text(id).unwrap().slices(range).concat()).into_owned()
    }

    /// Where the place `at` of a text is on the screen.
    pub fn spot(&self, id: TextId, at: usize) -> (i32, i32) {
        let pane = self.editor.desk.pane(id).unwrap();
        match pane.view().spot(pane.text(), at) {
            Spot::At(x, y) if pane.is_seen() => (x + 1, y + 9),
            spot => panic!("{at} of {id:?} is {spot:?}"),
        }
    }

    /// Where the first `wanted` in a text starts on the screen.
    pub fn at(&self, id: TextId, wanted: &str) -> (i32, i32) {
        self.spot(id, self.said(id).find(wanted).unwrap())
    }

    pub fn area(&self, id: TextId) -> Rect {
        self.editor.desk.pane(id).unwrap().area()
    }

    /// The middle of the box of a tag.
    pub fn boxed(&self, id: TextId) -> (i32, i32) {
        let area = self.area(id);
        (area.left - MARGIN / 2, area.top + 9)
    }

    /// The areas of the body of `id`: the top and the height.
    pub fn body(&self, id: WindowId) -> (i32, usize) {
        let area = self.area(TextId::Body(id));
        (area.top, area.height())
    }

    pub fn origin(&self, id: WindowId) -> usize {
        self.editor.desk.pane(Body(id)).unwrap().view().origin()
    }

    pub fn color(&self, (x, y): (i32, i32)) -> u32 {
        let mut screen = Screen::new(self.pictures[0].width, y as usize + 1);
        let pixel = Rect { left: x, top: y, right: x + 1, bottom: y + 1 };
        self.editor.draw_part(pixel, &mut screen);
        screen.pixels[y as usize * screen.width + x as usize]
    }

    /// Whether the box of a tag is filled.
    pub fn is_filled(&self, id: TextId) -> bool {
        let area = self.area(id);
        self.color((area.left - MARGIN + 5, area.top + 9)) == 0xff10_1870
    }

    /// Expect the parts to cover the screen without overlap, and what is held to exist.
    pub fn check_layout(&self) {
        let desk = &self.editor.desk;
        let screen = desk.screen();
        let areas: Vec<_> = desk.areas().into_iter().filter(|(_, area)| !area.is_empty()).collect();
        let size = |area: &Rect| area.width() * area.height();
        assert_eq!(areas.iter().map(|(_, area)| size(area)).sum::<usize>(), size(&screen));
        for (at, (id, area)) in areas.iter().enumerate() {
            assert_eq!(area.and(&screen), *area, "{id:?}");
            for (other, there) in &areas[at + 1..] {
                assert!(area.and(there).is_empty(), "{id:?} {area:?}, {other:?} {there:?}");
            }
            if let Some(id) = id {
                assert_eq!(desk.pane(*id).unwrap().area(), *area);
            }
        }
        assert!(self.editor.last.is_none_or(|last| desk.pane(last).is_ok()));
        assert!(self.editor.hold.text().is_none_or(|text| desk.pane(text).is_ok()));
        for column in desk.columns.iter().filter(|column| column.area.bottom > column.head.bottom) {
            let mut windows = column.windows.iter();
            assert!(column.windows.is_empty() || windows.any(|window| !window.area.is_empty()));
        }
        let is_room = screen.bottom > desk.tag.pane().area().bottom && screen.right > 0;
        let mut columns = desk.columns.iter();
        assert!(!is_room || desk.columns.is_empty() || columns.any(|c| !c.area.is_empty()));
    }

    /// Expect each window to have a body and each body a window, and those with one body one name.
    pub fn check_bodies(&self, is_named: bool) {
        let desk = &self.editor.desk;
        let is_free = matches!(self.editor.hold, Hold::Free);
        let mut ids: Vec<_> = desk.bodies.iter().flat_map(|body| body.windows()).collect();
        let mut windows: Vec<_> = self.editor.windows().collect();
        ids.sort_unstable_by_key(|id| id.0);
        windows.sort_unstable_by_key(|id| id.0);
        assert_eq!(ids, windows);
        for body in desk.bodies.iter() {
            let mut names = body.windows().map(|id| desk.window(id).unwrap().name().concat());
            let first = names.next().unwrap();
            assert!(!is_named || !is_free || names.all(|name| name == first));
        }
    }

    /// Draw what changed, and expect it to be the picture that is drawn anew.
    pub fn check_picture(&mut self) {
        let drawn = self.editor.draw(&mut self.pictures[0]);
        let screen = self.editor.desk.screen();
        for area in drawn.areas() {
            assert_eq!(area.and(&screen), *area, "it is beside the screen");
        }
        let (width, height) = (self.pictures[0].width, self.pictures[0].pixels.len());
        let mut anew = Screen::new(width, height / width);
        self.editor.draw_part(self.editor.desk.screen(), &mut anew);
        let shown = &self.pictures[usize::from(drawn.is_empty())].pixels;
        if *shown != anew.pixels {
            let at = (0..height).find(|&at| shown[at] != anew.pixels[at]).unwrap();
            panic!("the pixel {}, {} is old", at % width, at / width);
        }
        let rows = shown.chunks(width).zip(self.pictures[1].pixels.chunks(width)).enumerate();
        for (y, (new, old)) in rows.filter(|(_, (new, old))| new != old && !drawn.is_empty()) {
            for x in (0..width).filter(|&x| new[x] != old[x]) {
                let is_drawn = drawn.areas().iter().any(|area| area.has(x as i32, y as i32));
                assert!(is_drawn, "nothing says that {x}, {y} changed");
            }
        }
        if !drawn.is_empty() {
            self.pictures.swap(0, 1);
        }
    }

    pub fn check(&mut self) {
        self.check_layout();
        if !cfg!(miri) {
            self.check_picture();
        }
    }

    pub fn texts(&self) -> Texts {
        let desk = &self.editor.desk;
        let mut texts = vec![(TextId::Screen, self.bytes(TextId::Screen))];
        for column in desk.columns.iter() {
            texts.push((TextId::Column(column.id), self.bytes(TextId::Column(column.id))));
        }
        for window in desk.windows() {
            let mut tag = self.bytes(TextId::Tag(window.id));
            tag.drain(crate::tag::name_end(&window.tag)..window.tag.pane().fixed());
            texts.push((TextId::Tag(window.id), tag));
            texts.push((TextId::Body(window.id), self.bytes(TextId::Body(window.id))));
        }
        texts
    }

    pub fn bytes(&self, id: TextId) -> Vec<u8> {
        let text = self.editor.text(id).unwrap();
        text.slices(0..text.len()).concat()
    }

    /// Bring every window in sight by clicks in boxes.
    pub fn reach_all(&mut self) {
        let ids: Vec<_> = self.editor.windows().collect();
        for id in ids {
            let column = TextId::Column(self.editor.desk.column_of(TextId::Body(id)).unwrap());
            let mut clicks = self.editor.desk.columns.len() + 2;
            while !self.editor.desk.pane(column).unwrap().is_seen() {
                clicks = clicks.checked_sub(1).expect("no way to the column");
                let at = self.boxed(TextId::Screen);
                self.click(1, at);
            }
            let mut clicks = self.editor.windows().count() + 2;
            while !self.editor.desk.pane(TextId::Tag(id)).unwrap().is_seen() {
                clicks = clicks.checked_sub(1).expect("no way to the window");
                let at = self.boxed(column);
                self.click(1, at);
            }
        }
    }

    pub fn task(&mut self) -> Option<Task> {
        assert!(self.tasks.len() < 2);
        self.tasks.pop()
    }

    /// What is to be run, and its argument.
    pub fn command(&mut self) -> Option<(String, Option<String>)> {
        let text = |piece: Piece| String::from_utf8(piece.bytes).unwrap();
        match self.task()? {
            Task::Run { command, argument } => Some((text(command), argument.map(text))),
            task => panic!("{task:?}"),
        }
    }
}

pub fn lines(count: usize) -> String {
    (0..count).map(|n| format!("line {n}\n")).collect()
}

use TextId::{Body, Tag};

/// What a random event may change: these texts, and with `true` which there are.
type Allowed = (Vec<TextId>, bool);

/// Do something random, as a user does it or the program.
fn act(random: &mut Random, p: &mut Player) -> (Result<(), Error>, Allowed) {
    let nothing = (vec![], false);
    let ids: Vec<_> = p.editor.windows().collect();
    let id = ids.get(random.below(ids.len().max(1))).copied().unwrap_or(WindowId(999));
    let text = [TextId::Screen, Tag(id), Body(id), Body(id)][random.below(4)];
    let len = p.editor.text(text).map_or(0, |text| text.len());
    let range = {
        let start = random.below(len + 2);
        start..start + random.below(9)
    };
    match random.below(45) {
        0..=11 => {
            if random.below(30) == 0 {
                p.pointer.x = [i32::MIN, -1, 0, i32::MAX][random.below(4)];
                p.pointer.y = [i32::MIN, -1, 0, i32::MAX][random.below(4)];
            }
            p.pointer.x = p.pointer.x.saturating_add(random.below(61) as i32 - 30);
            p.pointer.y = p.pointer.y.saturating_add(random.below(61) as i32 - 30);
            (p.send(), nothing)
        }
        12..=20 => {
            if random.below(3) == 0 {
                let areas = p.editor.desk.areas();
                let area = areas[random.below(areas.len())].1;
                p.pointer.x = area.left + random.below(area.width() + 1) as i32;
                p.pointer.y = area.top + random.below(area.height() + 1) as i32;
            }
            let before = p.pointer.buttons;
            p.pointer.buttons = match random.below(8) {
                0..=2 => 0,
                3 => 1 << random.below(5),
                _ => before ^ 1 << random.below(3),
            };
            let held = p.editor.hold.text();
            let last = p.editor.last;
            let is_run = matches!(p.editor.hold, Hold::Sweep { .. });
            let is_chord = matches!(p.editor.hold, Hold::Select { .. } | Hold::Chord { .. });
            let bodies = held.and_then(TextId::window).or(last.and_then(TextId::window)).map(Body);
            let allowed = match () {
                _ if is_run => ([last, bodies].into_iter().flatten().collect(), true),
                _ if is_chord => (held.into_iter().collect(), false),
                _ => nothing,
            };
            (p.send(), allowed)
        }
        21..=27 => {
            let keys = "ab \n\té\u{1}\u{5}\u{8}\u{7f}\u{15}\u{17}\u{1b}\u{3}€";
            let key = keys.chars().nth(random.below(keys.chars().count())).unwrap();
            let to = p.editor.under_mouse().or(p.editor.last);
            (p.editor.key(Key::Typed(key)), (to.into_iter().collect(), false))
        }
        28..=29 => {
            let keys = [LEFT, RIGHT, DOWN, PAGE_UP, HOME, END, CTRL, ALT, ""][random.below(9)];
            let is_down = !keys.is_empty() && random.below(3) > 0;
            (p.editor.key(if is_down { Key::Down(keys) } else { Key::Up("") }), nothing)
        }
        30..=31 => (p.editor.tick(), nothing),
        32 => {
            let [width, height] = match random.below(8) {
                0 => [random.below(30), random.below(30)],
                _ => [100 + random.below(300), 60 + random.below(250)],
            };
            (p.resize(width, height), nothing)
        }
        33 if ids.len() < 9 => {
            let name = ["", "/a", "/b/", "+Errors"][random.below(4)];
            let bytes = random.bytes(20);
            let side = [Side::Active, Side::Right][random.below(2)];
            (p.editor.open(name.as_bytes(), bytes, side).map(drop), (vec![], true))
        }
        34 if random.below(3) == 0 => {
            p.told.extend(p.unsaved());
            (p.editor.close(id), (vec![], true))
        }
        35 => {
            let new = random.bytes(3);
            (p.editor.change(text, range, &new), (vec![text], false))
        }
        36 => (p.editor.select(text, range), nothing),
        37 => {
            let mark = p.editor.mark(id).ok().filter(|_| random.below(3) > 0);
            (p.editor.mark_saved(id, mark), nothing)
        }
        38 => {
            let bytes = random.bytes(3);
            p.editor.set_snarf(bytes);
            (Ok(()), nothing)
        }
        39 => {
            let command =
                ["Newcol", "New", "Undo", "Redo", "Cut", "Paste", "Sort", "Delcol", "Del"];
            let command = command[random.below(command.len() - usize::from(ids.len() < 5))];
            let command = Piece { bytes: command.into(), text, range: 0..0 };
            let last = p.editor.last;
            let bodies = text.window().or(last.and_then(TextId::window)).map(Body);
            let result = if p.editor.text(text).is_ok() {
                let result = p.editor.run(command, None, &mut || None).map(drop);
                p.hear(&result);
                result.and(p.editor.settle())
            } else {
                Ok(())
            };
            (result, ([last, bodies].into_iter().flatten().collect(), true))
        }
        40 => {
            let result = p.editor.check_saved(id);
            p.hear(&result);
            (result, nothing)
        }
        41 => (p.editor.reveal(id), nothing),
        44 => (p.editor.set_notice(["Get", ""][random.below(2)]), nothing),
        42 | 43 if ids.contains(&id) && ids.len() < 9 => {
            (p.editor.open_twin(id).map(drop), (vec![], true))
        }
        _ => (p.editor.show(text, range.start), nothing),
    }
}

/// Do random things, some with too little memory if `is_poor`.
fn run(seed: u64, steps: usize, is_poor: bool) {
    let mut random = Random::new(seed);
    let mut p = Player::sized(random.below(4), 100 + random.below(300), 60 + random.below(250));
    for step in 0..steps {
        let before = p.texts();
        let unsaved = p.unsaved();
        let twins: Vec<Vec<_>> =
            p.editor.texts().map(|id| p.editor.twins(id).unwrap().collect()).collect();
        let are_twins = |one: WindowId, other: WindowId| {
            one == other || twins.iter().any(|ids| ids.contains(&one) && ids.contains(&other))
        };
        p.is_late = is_poor || !matches!(p.editor.hold, Hold::Free);
        let limit = if is_poor && random.below(2) == 0 { random.below(4) } else { usize::MAX };
        let (result, (allowed, is_new)) = if limit < usize::MAX {
            let mut other = Random::new(seed ^ step as u64);
            poor_act(&mut other, &mut p, limit)
        } else {
            act(&mut random, &mut p)
        };
        if limit == usize::MAX {
            assert!(!matches!(result, Err(Error::NoMemory)));
        }
        let after = p.texts();
        for (id, text) in &before {
            let now = after.iter().find(|(there, _)| there == id);
            assert!(is_new || now.is_some());
            let is_same = now.is_none_or(|(_, now)| now == text);
            let is_allowed = allowed.iter().any(|allowed| match (allowed, id) {
                (Body(one), Body(other)) | (Tag(one), Tag(other)) => are_twins(*one, *other),
                _ => allowed == id,
            });
            let is_twin = |id| twins.iter().any(|ids| ids.len() > 1 && ids.contains(&id));
            let is_late = p.is_late && matches!(id, Tag(id) if is_twin(*id));
            assert!(is_same || is_allowed || is_late, "seed {seed}, step {step}: {id:?} changed");
        }
        for held in unsaved {
            let is_there = p.editor.windows().any(|id| are_twins(id, held.0));
            let mut told = p.told.iter();
            let is_told = told.any(|(id, text)| are_twins(*id, held.0) && *text == held.1);
            assert!(is_there || is_told, "seed {seed}, step {step}: {held:?} lost");
        }
        p.check_layout();
        p.check_bodies(!is_poor);
        if random.below(60) == 0 && !is_poor && matches!(p.editor.hold, Hold::Free) {
            crate::dump::tests::check_round_trip(&p);
        }
        if random.below(3) > 0 && !cfg!(miri) {
            p.check_picture();
        }
        p.tasks.clear();
        let screen = p.editor.desk.screen();
        if random.below(40) == 0 && screen.width() > 40 && screen.height() > 50 {
            p.let_go();
            p.reach_all();
        }
    }
    p.let_go();
    let screen = p.editor.desk.screen();
    if screen.width() > 40 && screen.height() > 50 {
        p.reach_all();
    }
}

/// Type, click or change something with memory for `limit` allocations.
fn poor_act(random: &mut Random, p: &mut Player, limit: usize) -> (Result<(), Error>, Allowed) {
    let last = p.editor.last;
    let to = p.editor.under_mouse().or(last);
    let held = p.editor.hold.text();
    let body = held.or(last).and_then(TextId::window).map(Body);
    let all = [last.or(Some(TextId::Screen)), to, held, body].into_iter().flatten().collect();
    let new = random.bytes(30);
    let result = match random.below(6) {
        0 => with_allocations(limit, || p.editor.key(Key::Typed('x'))),
        1 => with_allocations(limit, || p.editor.key(Key::Typed(ESC))),
        2 => {
            p.pointer.buttons ^= 1 << random.below(3);
            let result =
                with_allocations(limit, || p.editor.mouse(p.pointer, &mut || None)).map(drop);
            p.hear(&result);
            result
        }
        3 => {
            with_allocations(limit, || p.editor.change(last.unwrap_or(TextId::Screen), 0..0, &new))
        }
        4 => {
            let result = with_allocations(limit, || p.editor.open(b"/x", new, Side::Active));
            if let Ok(id) = result {
                assert!(p.editor.text(Body(id)).is_ok());
            }
            result.map(drop)
        }
        _ => {
            let (width, height) = (100 + random.below(400), 60 + random.below(300));
            p.pictures = [(); 2].map(|()| Screen::new(width, height));
            with_allocations(limit, || p.editor.resize(width, height))
        }
    };
    (result, (all, true))
}

#[test]
fn random_events_leave_all_in_order() {
    for seed in 0..rounds(60, 1) {
        run(seed, if cfg!(miri) { 25 } else { 100 }, false);
    }
}

#[test]
fn random_events_with_little_memory_leave_all_in_order() {
    for seed in 0..rounds(40, 1) {
        run(5_000_000 + seed, if cfg!(miri) { 25 } else { 100 }, true);
    }
}

#[test]
#[ignore = "takes minutes"]
fn long_random_events_leave_all_in_order() {
    for seed in 0..rounds(20_000, 10) {
        run(9_000_000 + seed, 200, seed % 2 == 0);
    }
}
