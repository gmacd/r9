//! The server as a client sees it, and its pictures beside those of a slow model.

mod hand;

use alloc::format;
use alloc::rc::Rc;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::cell::{Cell, RefCell};

use input::{CHANGES_LEN, MOUSE_LEN, Pointer, says_resized};
use ninep::msg::{NOFID, NOTAG, Names, ORDWR, OREAD, OWRITE, R, T, VERSION, message_len};
use ninep::{Stat, record_len};
use wintext::{PAPER, Terminal};

mod consoles;
mod resize;
mod select;

use crate::cursor::Shape;
use crate::{MSIZE, Memory, PIXEL_LEN, Pictures, Rect, Server, Surface, WINDOWS_MAX};

/// Numbers that look random, the same ones each time.
pub struct Random(pub u64);

impl Random {
    pub fn below(&mut self, end: usize) -> usize {
        self.0 = self.0.wrapping_mul(6364136223846793005).wrapping_add(1442695040888963407);
        (self.0 >> 33) as usize % end
    }
}

const WIDTH: usize = 160;
const HEIGHT: usize = 120;

const BACKGROUND: u32 = 0xff30_4050;

type Shared = Rc<RefCell<Vec<u8>>>;

/// Memory that the test can write to as a program that attached it does.
#[derive(Clone, Default)]
struct Segments {
    made: Rc<RefCell<Vec<Shared>>>,
    live: Rc<Cell<usize>>,
    /// Nobody gets any more.
    is_full: Rc<Cell<bool>>,
}

struct Segment {
    path: String,
    bytes: Shared,
    live: Rc<Cell<usize>>,
}

impl Memory for Segments {
    type Pictures = Segment;

    fn make(&mut self, len: usize) -> Result<Segment, &'static str> {
        if self.is_full.get() {
            return Err("no memory");
        }
        let bytes = Rc::new(RefCell::new(vec![0; len]));
        self.made.borrow_mut().push(bytes.clone());
        self.live.set(self.live.get() + 1);
        let path = format!("{}", self.made.borrow().len() - 1);
        Ok(Segment { path, bytes, live: self.live.clone() })
    }
}

impl Drop for Segment {
    fn drop(&mut self) {
        self.live.set(self.live.get() - 1);
    }
}

impl Pictures for Segment {
    fn path(&self) -> &str {
        &self.path
    }

    fn unname(&mut self) {
        self.path.clear();
    }

    fn pixels(&self, at: usize, to: &mut [u32]) {
        let bytes = self.bytes.borrow();
        for (pixel, from) in to.iter_mut().zip(bytes[at..].as_chunks::<PIXEL_LEN>().0) {
            *pixel = u32::from_le_bytes(*from);
        }
    }

    fn read(&self, at: usize, to: &mut [u8]) {
        to.copy_from_slice(&self.bytes.borrow()[at..at + to.len()]);
    }

    fn write(&mut self, at: usize, from: &[u8]) {
        self.bytes.borrow_mut()[at..at + from.len()].copy_from_slice(from);
    }
}

struct Buffer(Vec<u32>);

impl Surface for Buffer {
    fn row(&mut self, y: usize) -> &mut [u32] {
        &mut self.0[y * WIDTH..][..WIDTH]
    }
}

/// A client, which is every program and the process that flips the screen.
struct Client {
    server: Server<Segments>,
    segments: Segments,
    buffers: [Buffer; 2],
    shown: usize,
    last_fid: u32,
}

/// The fid of `frame`, and the tag of the read of it.
const FRAME: u32 = 1_000_000;
const FRAME_TAG: u16 = 1000;

/// The fids of the files that the machine's mouse and keyboard are written to.
const MOUSE: u32 = FRAME + 1;
const KBD: u32 = FRAME + 2;

/// The fid of `start`, which is not open at first.
const START: u32 = FRAME + 3;

/// The replies in `out`, as their tags and themselves.
fn replies(out: &[u8]) -> Vec<(u16, R<'_>)> {
    let mut rest = out;
    let mut all = Vec::new();
    while !rest.is_empty() {
        let (reply, after) = rest.split_at(message_len(rest).unwrap());
        all.push(R::decode(reply).unwrap());
        rest = after;
    }
    all
}

/// The replies in `out`, with their data as text, in which zero is `|`, and a message of the
/// mouse is its place and its buttons, after an `r` if it says that the window was resized.
fn read_replies(out: &[u8]) -> Vec<(u16, String)> {
    let text = |reply: &R<'_>| match reply {
        R::Read { data } if data.len() == MOUSE_LEN && b"mr".contains(&data[0]) => {
            let Pointer { x, y, buttons, .. } = Pointer::parse(data).unwrap();
            let letter = if says_resized(data) { "r " } else { "" };
            format!("{letter}{x} {y} {buttons}")
        }
        R::Read { data } => core::str::from_utf8(data).unwrap().replace('\0', "|"),
        R::Write { count } => count.to_string(),
        R::Error { name } => name.to_string(),
        reply => panic!("{reply:?}"),
    };
    replies(out).iter().map(|(tag, reply)| (*tag, text(reply))).collect()
}

impl Client {
    fn new() -> Client {
        let mut client = Client::unopened();
        client.open_links();
        client
    }

    /// A client that has the directory of the private files, as `FRAME`.
    fn unopened() -> Client {
        let segments = Segments::default();
        let buffers = [0x1111_1111, 0x2222_2222].map(|junk| Buffer(vec![junk; WIDTH * HEIGHT]));
        let server = Server::new(segments.clone(), WIDTH, HEIGHT, "test");
        let mut client = Client { server, segments, buffers, shown: 0, last_fid: 0 };
        let version = T::Version { msize: MSIZE as u32, version: VERSION };
        assert_eq!(replies(&client.send(NOTAG, &version)).len(), 1);
        client.attach_as(FRAME, "private").unwrap();
        client
    }

    fn open_links(&mut self) {
        self.walk_as(FRAME, MOUSE, &["mouse"]).unwrap();
        self.walk_as(FRAME, KBD, &["kbd"]).unwrap();
        self.walk_as(FRAME, START, &["start"]).unwrap();
        self.walk_as(FRAME, FRAME, &["frame"]).unwrap();
        for (fid, mode) in [(FRAME, ORDWR), (MOUSE, OWRITE), (KBD, OWRITE)] {
            self.call(&T::Open { fid, mode }).unwrap();
        }
    }

    /// Have the machine's mouse be at `x`, `y` with `buttons`, and return all replies but
    /// that to this.
    fn point(&mut self, x: i32, y: i32, buttons: u32) -> Vec<(u16, String)> {
        self.point_at(x, y, buttons, 7)
    }

    /// Do that at the time `ms`.
    fn point_at(&mut self, x: i32, y: i32, buttons: u32, ms: u32) -> Vec<(u16, String)> {
        self.tell(MOUSE, &Pointer { x, y, buttons, ms }.message())
    }

    /// Have the machine's keyboard say `messages`, in which `|` is zero.
    fn press(&mut self, messages: &str) -> Vec<(u16, String)> {
        self.tell(KBD, messages.replace('|', "\0").as_bytes())
    }

    fn tell(&mut self, fid: u32, data: &[u8]) -> Vec<(u16, String)> {
        let out = self.send(3, &T::Write { fid, offset: 0, data });
        let mut told = read_replies(&out);
        let own = told.iter().position(|(tag, _)| *tag == 3).unwrap();
        assert_eq!(told.remove(own).1, data.len().to_string());
        told
    }

    /// Start a read of `fid`, and return the replies.
    fn start_read(&mut self, tag: u16, fid: u32) -> Vec<(u16, String)> {
        read_replies(&self.send(tag, &T::Read { fid, offset: 0, count: 8000 }))
    }

    /// All that can be read of `fid` now, one message after another.
    fn drain(&mut self, fid: u32) -> Vec<String> {
        let mut all = Vec::new();
        loop {
            let replies = self.start_read(4, fid);
            let Some((_, text)) = replies.into_iter().next() else { break };
            all.push(text);
            assert!(all.len() <= CHANGES_LEN + 1, "there is no end to {fid}");
        }
        assert_eq!(replies(&self.send(5, &T::Flush { oldtag: 4 })), [(5, R::Flush)]);
        all
    }

    fn send(&mut self, tag: u16, request: &T<'_>) -> Vec<u8> {
        let mut message = vec![0; MSIZE];
        let len = request.encode(tag, &mut message).unwrap();
        let mut out = Vec::new();
        self.server.request(&message[..len], &mut out).unwrap();
        out
    }

    /// Send a request that is answered at once, and return the data of its reply.
    fn call(&mut self, request: &T<'_>) -> Result<Vec<u8>, String> {
        let out = self.send(1, request);
        let replies = replies(&out);
        let (tag, reply) = replies.last().unwrap();
        assert_eq!(*tag, 1);
        match reply {
            R::Error { name } => Err(name.to_string()),
            R::Read { data } => Ok(data.to_vec()),
            R::Write { count } => Ok(count.to_string().into()),
            R::Stat { stat } => Ok(stat.name.into()),
            R::Walk { qids } => Ok(qids.as_slice().len().to_string().into()),
            _ => Ok(Vec::new()),
        }
    }

    fn attach_as(&mut self, fid: u32, aname: &str) -> Result<(), String> {
        self.call(&T::Attach { fid, afid: NOFID, uname: "test", aname }).map(drop)
    }

    fn attach(&mut self, spec: &str) -> Result<u32, String> {
        self.last_fid += 1;
        self.attach_as(self.last_fid, spec).map(|()| self.last_fid)
    }

    fn walk_as(&mut self, fid: u32, newfid: u32, names: &[&str]) -> Result<(), String> {
        let walked = self.call(&T::Walk { fid, newfid, names: Names::new(names).unwrap() })?;
        let is_whole = walked == names.len().to_string().as_bytes();
        if is_whole { Ok(()) } else { Err("cut short".into()) }
    }

    fn open(&mut self, dir: u32, path: &str, mode: u8) -> Result<u32, String> {
        self.last_fid += 1;
        let fid = self.last_fid;
        let names: Vec<_> = path.split('/').filter(|name| !name.is_empty()).collect();
        self.walk_as(dir, fid, &names)?;
        match self.call(&T::Open { fid, mode }) {
            Ok(_) => Ok(fid),
            Err(err) => {
                self.clunk(fid);
                Err(err)
            }
        }
    }

    fn clunk(&mut self, fid: u32) {
        self.call(&T::Clunk { fid }).unwrap();
    }

    fn read(&mut self, fid: u32) -> Result<String, String> {
        let data = self.call(&T::Read { fid, offset: 0, count: 8000 })?;
        Ok(String::from_utf8(data).unwrap())
    }

    fn write(&mut self, fid: u32, text: &str) -> Result<(), String> {
        self.call(&T::Write { fid, offset: 0, data: text.as_bytes() }).map(drop)
    }

    /// Read `path` of `dir`.
    fn get(&mut self, dir: u32, path: &str) -> Result<String, String> {
        let fid = self.open(dir, path, OREAD)?;
        let text = self.read(fid);
        self.clunk(fid);
        text
    }

    /// Write `text` to `path` of `dir`.
    fn put(&mut self, dir: u32, path: &str, text: &str) -> Result<(), String> {
        let fid = self.open(dir, path, OWRITE)?;
        let done = self.write(fid, text);
        self.clunk(fid);
        done
    }

    /// Ask for the next frame, and compose it if there is one.  Return whether there was.
    fn frame(&mut self) -> bool {
        self.send(FRAME_TAG, &T::Read { fid: FRAME, offset: 0, count: 100 });
        if !self.server.is_due() {
            self.call(&T::Flush { oldtag: FRAME_TAG }).unwrap();
            return false;
        }
        let mut out = Vec::new();
        self.server.compose(&mut self.buffers[1 - self.shown], &mut out);
        assert!(matches!(replies(&out)[..], [(FRAME_TAG, R::Read { .. })]));
        self.shown = 1 - self.shown;
        true
    }

    /// Say that the frame is on the screen, and return the tags of the flips in it.
    fn say_shown(&mut self) -> Vec<u16> {
        let out = self.send(2, &T::Write { fid: FRAME, offset: 0, data: b"shown" });
        let mut tags: Vec<_> = replies(&out).iter().map(|(tag, _)| *tag).collect();
        assert_eq!(tags.pop(), Some(2));
        tags
    }

    fn pixel(&self, x: usize, y: usize) -> u32 {
        self.buffers[self.shown].0[y * WIDTH + x]
    }
}

/// A window as it should be.
struct Model {
    root: u32,
    ctl: u32,
    fb: Option<u32>,
    fbctl: u32,
    cons: u32,
    terminal: Terminal,
    rect: Rect,
    label: String,
    is_hidden: bool,
    double: bool,
    memory: Shared,
    shown: Vec<u32>,
    hidden: Vec<u32>,
    mouse: u32,
    kbd: u32,
    is_popup: bool,
    /// Its program has drawn a picture.  Until then the text is seen, and a popup is not.
    is_drawn: bool,
    /// What `mouse` and `kbd` are to give, one message after another.
    clicks: Vec<String>,
    keys: String,
    /// The mouse was last told to be here, as the window counts, with these buttons.
    place: (i32, i32),
    pressed: u32,
    /// Where it was before it filled the screen.
    old: Option<Rect>,
    /// It has another size than when `fb` was opened.
    is_stale: bool,
}

/// What a button holds: a window, or its left, top, right and bottom edge.
#[derive(Clone, Copy)]
struct Held {
    root: u32,
    button: u32,
    edges: [bool; 4],
    from: (i32, i32),
    /// How far the window's corner is from the mouse.
    offset: (i32, i32),
    is_moved: bool,
}

impl Held {
    /// `rect` with the edges at the mouse.
    fn pulled(&self, mut rect: Rect, (x, y): (i32, i32)) -> Rect {
        let (across, down) = (x - self.from.0, y - self.from.1);
        let [left, top, right, bottom] = self.edges;
        if left {
            rect.left = (rect.left + across).clamp(rect.right - 4096, rect.right - 8);
        }
        if top {
            rect.top = (rect.top + down).clamp(rect.bottom - 4096, rect.bottom - 8);
        }
        if right {
            rect.right = (rect.right + across).clamp(rect.left + 8, rect.left + 4096);
        }
        if bottom {
            rect.bottom = (rect.bottom + down).clamp(rect.top + 8, rect.top + 4096);
        }
        rect
    }
}

/// The windows, the lowest first, and the machine's mouse and keyboard, as they should be.
#[derive(Default)]
struct World {
    models: Vec<Model>,
    /// The windows that have the keys and the mouse, by the fid of their directory.
    current: Option<u32>,
    holder: Option<u32>,
    held: Option<Held>,
    /// The time, the window whose title was clicked last, and when.
    ms: u32,
    clicked: Option<(u32, u32, (i32, i32))>,
    /// How often the mouse gave a window another size, and a double click did.
    pulled: usize,
    toggled: usize,
    cross: bool,
    outline: Option<Rect>,
    cursor: Option<(i32, i32)>,
    buttons: u32,
    down: String,
}

impl World {
    fn find(&mut self, root: Option<u32>) -> Option<&mut Model> {
        self.models.iter_mut().find(|model| Some(model.root) == root)
    }

    /// Give the keys to the window `current`.
    fn focus(&mut self, current: Option<u32>) {
        if current == self.current {
            return;
        }
        let down = self.down.clone();
        if let Some(last) = self.find(self.current)
            && !down.is_empty()
        {
            last.keys.push_str("K|");
        }
        self.current = current;
        if let Some(next) = self.find(current)
            && !down.is_empty()
        {
            next.keys.push_str(&format!("K{down}|"));
        }
    }

    /// Take the mouse from the window `root`, if it has it, until all buttons are up.
    fn drop_mouse_of(&mut self, root: u32) {
        if self.holder != Some(root) {
            return;
        }
        let is_held = self.buttons != 0;
        if let Some(model) = self.find(Some(root)).filter(|_| is_held) {
            model.clicks.push(format!("{} {} 0", model.place.0, model.place.1));
            model.pressed = 0;
        }
        self.holder = None;
    }

    /// Have the highest be the current window when that is not to be seen.
    fn settle(&mut self) {
        if !self.models.iter().any(|m| Some(m.root) == self.current && !m.is_hidden) {
            let top = self.models.iter().rfind(|model| !model.is_hidden && !model.is_popup);
            self.focus(top.map(|model| model.root));
        }
    }

    fn point(&mut self, x: i32, y: i32, buttons: u32) {
        let hit = self.models.iter().rposition(|model| model.pixel(x, y, false).is_some());
        let hit_root = hit.map(|at| self.models[at].root);
        let is_held = self.buttons != 0;
        let is_in = hit.is_some_and(|at| self.models[at].rect.has(x, y));
        let popup = self.models.iter().position(|model| model.is_popup);
        let is_press = !is_held && buttons != 0;
        let last = self.clicked.take_if(|_| is_press);
        let grasped = if is_press && popup.is_none() { self.grasp(x, y, buttons) } else { None };
        if !is_held {
            let is_its = is_in && hit_root == self.current && grasped.is_none();
            self.holder = hit_root.filter(|_| is_its);
        }
        if let Some(held) = grasped {
            self.held = grasped;
            if buttons != 4 {
                self.raise(held.root);
            }
            if buttons == 1 && held.edges == [false; 4] {
                self.clicked = Some((held.root, self.ms, (x, y)));
                let is_near = |at: (i32, i32)| (x - at.0).abs() < 4 && (y - at.1).abs() < 4;
                if last.is_some_and(|(root, ms, at)| {
                    root == held.root && self.ms - ms < 500 && is_near(at)
                }) {
                    (self.held, self.clicked) = (None, None);
                    self.find(Some(held.root)).unwrap().toggle();
                    self.toggled += 1;
                }
            }
        }
        let is_dismissed =
            popup.is_some_and(|at| !is_held && buttons != 0 && !self.models[at].rect.has(x, y));
        if let Some(at) = popup {
            self.holder = (!is_dismissed).then_some(self.models[at].root);
        }
        self.pull(x, y, buttons);
        let is_changed = buttons != self.buttons;
        if let Some(model) = self.find(self.holder) {
            let place = (x - model.rect.left, y - model.rect.top);
            if place != model.place || is_changed {
                model.clicks.push(format!("{} {} {buttons}", place.0, place.1));
                (model.place, model.pressed) = (place, buttons);
            }
        }
        (self.cursor, self.buttons) = (Some((x, y)), buttons);
        if is_dismissed {
            self.models.remove(popup.unwrap());
        } else if let Some(at) = hit
            && popup.is_none()
            && grasped.is_none()
            && !is_held
            && buttons & 1 != 0
        {
            self.raise(self.models[at].root);
        }
    }

    /// Make the window `root` the highest and the current one, where there is no popup.
    fn raise(&mut self, root: u32) {
        let at = self.models.iter().position(|model| model.root == root).unwrap();
        let model = self.models.remove(at);
        self.models.push(model);
        self.focus(Some(root));
    }

    /// What a press of `button` at `x`, `y` holds, if it is for no window's program.
    fn grasp(&self, x: i32, y: i32, button: u32) -> Option<Held> {
        let held = |model: &Model, edges| Held {
            root: model.root,
            button,
            edges,
            from: (x, y),
            offset: (model.rect.left - x, model.rect.top - y),
            is_moved: button == 4,
        };
        let mut highest_first = self.models.iter().rev().filter(|model| !model.is_hidden);
        if button == 1 || button == 2 {
            let is_near = |model: &&Model| {
                let Rect { left, top, right, bottom } = model.rect;
                (left - 6..right + 6).contains(&x) && (top - 30..bottom + 6).contains(&y)
            };
            if let Some(model) = highest_first.clone().find(is_near)
                && let Some(edges) = model.edges(x, y)
            {
                return Some(held(model, edges));
            }
        }
        let hit = highest_first.find(|model| model.pixel(x, y, false).is_some())?;
        let is_title = !hit.rect.has(x, y) && (button == 1 || button == 4);
        is_title.then(|| held(hit, [false; 4]))
    }

    /// Move what is held to the mouse, or give it up, or have a window get the size it was
    /// given.
    fn pull(&mut self, x: i32, y: i32, buttons: u32) {
        let Some(mut held) = self.held else { return };
        let (across, down) = (x - held.from.0, y - held.from.1);
        held.is_moved |= across.abs() >= 4 || down.abs() >= 4;
        self.held = Some(held);
        let (is_let_go, has_other) = (buttons & held.button == 0, buttons & !held.button != 0);
        if held.is_moved || has_other {
            self.clicked = None;
        }
        let is_whole = held.edges == [false; 4];
        if is_let_go || (has_other && !is_whole) {
            self.held = None;
        }
        let model = self.find(Some(held.root)).unwrap();
        if !held.is_moved {
            return;
        }
        if is_whole {
            let Rect { left, top, .. } = model.rect;
            model.rect = model.rect.moved(x + held.offset.0 - left, y + held.offset.1 - top);
            return;
        }
        let rect = held.pulled(model.rect, (x, y));
        if is_let_go && !has_other && rect != model.rect {
            model.place(rect, None);
            self.pulled += 1;
        }
    }

    /// The place that the window would have whose edge is held.
    fn wanted(&self) -> Option<Rect> {
        let held = self.held.filter(|held| held.is_moved && held.edges != [false; 4])?;
        let model = self.models.iter().find(|model| model.root == held.root)?;
        Some(held.pulled(model.rect, self.cursor?))
    }

    /// Nothing holds the window `root` any more.
    fn let_go_of(&mut self, root: u32) {
        self.clicked.take_if(|(clicked, ..)| *clicked == root);
        self.held.take_if(|held| held.root == root);
    }
}

impl Model {
    /// Have the picture be at `rect`, and the window lose what of it has no room there.
    fn place(&mut self, rect: Rect, old: Option<Rect>) {
        let was = core::mem::replace(&mut self.rect, rect);
        self.old = old;
        if (was.width(), was.height()) == (rect.width(), rect.height()) {
            return;
        }
        let pixel = |x, y| {
            let is_in = x < was.width() && y < was.height();
            if is_in { self.shown[(y * was.width() + x) as usize] } else { 0 }
        };
        let row = |y| (0..rect.width()).map(move |x| (x, y));
        self.shown = (0..rect.height()).flat_map(row).map(|(x, y)| pixel(x, y)).collect();
        self.hidden = vec![0; self.shown.len()];
        self.terminal.resize(rect.width() as usize, rect.height() as usize);
        (self.double, self.is_stale) = (false, true);
        match self.clicks.first_mut() {
            Some(first) => first.insert_str(0, "r "),
            None => {
                let (x, y) = self.place;
                self.clicks.push(format!("r {x} {y} {}", self.pressed));
            }
        }
    }

    /// Fill the screen, or go back.
    fn toggle(&mut self) {
        match self.old {
            Some(old) => self.place(old, None),
            None => self.place(
                Rect { left: 2, top: 26, right: WIDTH as i32 - 2, bottom: HEIGHT as i32 - 2 },
                Some(self.rect),
            ),
        }
    }

    /// The left, top, right and bottom edge that `x`, `y`, which is near the window, is on.
    fn edges(&self, x: i32, y: i32) -> Option<[bool; 4]> {
        let Rect { left, top, right, bottom } = self.rect;
        let far = [x - left + 2, y - top + 26, right + 1 - x, bottom + 1 - y];
        let within = |reach| {
            let [left, top, right, bottom] = far;
            let is_near = |this: i32, other: i32| this < reach && this < other;
            let (is_left, is_top) = (left < reach && left <= right, top < reach && top <= bottom);
            [is_left, is_top, is_near(right, left), is_near(bottom, top)]
        };
        let [is_left, is_top, is_right, is_bottom] = within(2);
        let is_edge = is_left || (is_top && top - 26 > 0) || is_right || is_bottom;
        is_edge.then(|| within(16))
    }

    /// The pixel at `x`, `y` of the screen, if the window has one there.
    fn pixel(&self, x: i32, y: i32, is_current: bool) -> Option<u32> {
        let Rect { left, top, right, bottom } = self.rect;
        if self.is_popup && (!self.is_drawn || !self.rect.has(x, y)) {
            return None;
        }
        if self.is_hidden || x < left - 2 || x >= right + 2 || y < top - 26 || y >= bottom + 2 {
            return None;
        }
        if x >= left && x < right && y >= top && y < bottom {
            if !self.is_drawn {
                let mut pixel = [0];
                self.terminal.pixels((x - left) as usize, (y - top) as usize, &mut pixel);
                return Some(pixel[0]);
            }
            return Some(self.shown[((y - top) * (right - left) + x - left) as usize]);
        }
        let (frame, ink) =
            if is_current { (0xff40_80d0, 0xffff_ffff) } else { (0xff70_7880, 0xffc8_ccd0) };
        let is_text = x >= left && x < right && y >= top - 22 && y < top - 2 && {
            let (column, row) = ((x - left) as usize, (y - top + 22) as usize);
            let c = self.label.as_bytes().get(column / 10);
            c.is_some_and(|&c| font::row(c, row) >> (15 - column % 10) & 1 != 0)
        };
        Some(if is_text { ink } else { frame })
    }
}

fn check_picture(client: &Client, world: &World) {
    for y in 0..HEIGHT as i32 {
        for x in 0..WIDTH as i32 {
            let shape = if world.cross { Shape::Cross } else { Shape::Arrow };
            let mark = world.cursor.and_then(|(left, top)| shape.pixel(x - left, y - top));
            let outline = world.outline.or(world.wanted());
            let is_line = outline.is_some_and(|Rect { left, top, right, bottom }| {
                let is_inside = |by| {
                    (left + by..right - by).contains(&x) && (top + by..bottom - by).contains(&y)
                };
                is_inside(0) && !is_inside(2)
            });
            let mark = mark.or(is_line.then_some(0xffe0_4040));
            let of_windows = || {
                let mut highest_first = world.models.iter().rev();
                highest_first.find_map(|model| model.pixel(x, y, world.current == Some(model.root)))
            };
            let wanted = mark.or_else(of_windows).unwrap_or(BACKGROUND);
            assert_eq!(client.pixel(x as usize, y as usize), wanted, "at {x}, {y}");
        }
    }
}

/// Expect every window to have been told what it should, and no more.
fn check_inputs(client: &mut Client, world: &mut World) {
    for model in &mut world.models {
        assert_eq!(client.drain(model.mouse), model.clicks);
        assert_eq!(client.drain(model.kbd).concat(), model.keys);
        model.clicks.clear();
        model.keys.clear();
    }
}

fn new_model(client: &mut Client, random: &mut Random) -> Model {
    new_model_of(client, random, false)
}

fn new_model_of(client: &mut Client, random: &mut Random, is_popup: bool) -> Model {
    let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 40) as i32 - 40);
    let [width, height] = [(); 2].map(|()| random.below(70) as i32 + 1);
    let label = ["one", "", "a long name for a window"][random.below(3)];
    let kind = if is_popup { "-m " } else { "" };
    let spec = format!("new {kind}-r {x} {y} {width} {height} -l {label}");
    let root = client.attach(&spec).unwrap();
    let [ctl, fb, fbctl, cons] =
        ["wctl", "fb", "fbctl", "cons"].map(|name| client.open(root, name, ORDWR).unwrap());
    let [mouse, kbd] = ["mouse", "kbd"].map(|name| client.open(root, name, OREAD).unwrap());
    let len = (width * height) as usize;
    Model {
        root,
        ctl,
        fb: Some(fb),
        fbctl,
        cons,
        terminal: Terminal::new(width as usize, height as usize),
        rect: Rect::new(x, y, width, height),
        label: label.into(),
        is_hidden: false,
        double: false,
        memory: client.segments.made.borrow().last().unwrap().clone(),
        shown: vec![0; len],
        hidden: vec![0; len],
        mouse,
        kbd,
        is_popup,
        is_drawn: false,
        clicks: Vec::new(),
        keys: String::new(),
        place: (0, 0),
        pressed: 0,
        old: None,
        is_stale: false,
    }
}

/// Draw at random in `model`, through the file or its memory, and flip.  Return the tag
/// of the flip.
fn draw(client: &mut Client, model: &mut Model, random: &mut Random, tag: u16) -> Option<u16> {
    let mut fb = model.fb?;
    if model.is_stale {
        for (fid, text) in [(fb, "abcd"), (model.fbctl, "double"), (model.fbctl, "flip")] {
            assert_eq!(client.write(fid, text).unwrap_err(), "window resized");
        }
        if random.below(2) == 0 {
            return None;
        }
        open_fb(client, model);
        client.clunk(fb);
        fb = model.fb?;
    }
    let width = model.rect.width() as usize;
    let len = model.shown.len();
    if !model.double {
        let start = random.below(len);
        let count = (random.below(200) + 1).min(len - start);
        let color = 0xff00_0000 | random.below(1 << 24) as u32;
        let data = color.to_le_bytes().repeat(count);
        let offset = (start * PIXEL_LEN) as u64;
        client.call(&T::Write { fid: fb, offset, data: &data }).unwrap();
        model.shown[start..start + count].fill(color);
        model.is_drawn = true;
        if random.below(3) == 0 {
            client.write(model.fbctl, "double").unwrap();
            model.double = true;
        }
        return None;
    }
    let text = client.read(model.fbctl).unwrap();
    let start: usize = text.split_ascii_whitespace().nth(4).unwrap().parse().unwrap();
    let (left, top) = (random.below(width), random.below(len / width));
    let across = random.below(width - left) + 1;
    let down = random.below(len / width - top) + 1;
    let color = 0xff00_0000 | random.below(1 << 24) as u32;
    let mut next = model.shown.clone();
    for y in top..top + down {
        next[y * width + left..][..across].fill(color);
    }
    for (at, pixel) in next.iter().enumerate() {
        let at = start + at * PIXEL_LEN;
        model.memory.borrow_mut()[at..at + PIXEL_LEN].copy_from_slice(&pixel.to_le_bytes());
    }
    model.hidden = core::mem::replace(&mut model.shown, next);
    model.is_drawn = true;
    let flip = match random.below(3) {
        0 => "flip".into(),
        _ => format!("flip {left} {top} {across} {down}\n"),
    };
    let out = client.send(tag, &T::Write { fid: model.fbctl, offset: 0, data: flip.as_bytes() });
    assert!(out.is_empty(), "a flip was answered before its frame");
    Some(tag)
}

/// Do something at random with the mouse or the keyboard.
fn play(client: &mut Client, world: &mut World, random: &mut Random) {
    if random.below(3) == 0 {
        let down: String = ["", "a", "b", "ab"][random.below(4)].into();
        let kind = if down.len() > world.down.len() { 'k' } else { 'K' };
        let messages = format!("{kind}{down}|cé|");
        client.press(&messages);
        if let Some(model) = world.find(world.current) {
            model.keys.push_str(&messages);
        }
        world.down = down;
        return;
    }
    let [mut x, mut y] = [WIDTH, HEIGHT].map(|side| random.below(side) as i32);
    if let Some((last_x, last_y)) = world.cursor
        && random.below(3) == 0
    {
        (x, y) = (last_x, last_y);
    }
    let mut clicks = vec![[world.buttons, 0, 1, 1, random.below(8) as u32][random.below(5)]];
    if world.buttons == 0 && !world.models.is_empty() && random.below(2) == 0 {
        let rect = world.models[random.below(world.models.len())].rect;
        let place = |from: i32, to: i32, at| [from - 1, (from + to) / 2, to][at];
        x = place(rect.left, rect.right, random.below(3));
        y = [rect.top - 13, place(rect.top - 24, rect.bottom, random.below(3))][random.below(2)];
        clicks = [vec![1], vec![2], vec![1, 0, 1], vec![1, 0, 1, 0]][random.below(4)].clone();
    }
    let (x, y) = (x.clamp(0, WIDTH as i32 - 1), y.clamp(0, HEIGHT as i32 - 1));
    for buttons in clicks {
        world.ms += random.below(400) as u32;
        client.point_at(x, y, buttons, world.ms);
        world.point(x, y, buttons);
    }
}

/// Close all files of `model`, and with them its window.
fn let_go(client: &mut Client, model: &Model) {
    let fids = [model.root, model.ctl, model.fbctl, model.cons, model.mouse, model.kbd];
    for fid in fids.into_iter().chain(model.fb) {
        client.clunk(fid);
    }
}

/// Make a popup of some size, which takes the mouse from the window that has it.
fn add_popup(client: &mut Client, world: &mut World, random: &mut Random) {
    let mut model = new_model_of(client, random, true);
    if random.below(2) == 0 {
        client.write(model.fbctl, "double").unwrap();
        model.double = true;
    }
    let (width, height) = (model.rect.width(), model.rect.height());
    let (screen_width, screen_height) = (WIDTH as i32, HEIGHT as i32);
    let (x, y) = world.cursor.unwrap_or((screen_width / 2, screen_height / 2));
    let left = (x - width / 2).max(0).min(screen_width - width);
    let top = (y - height / 2).max(0).min(screen_height - height);
    model.rect = Rect::new(left, top, width, height);
    if world.buttons != 0 {
        (model.place, model.pressed) = ((x - left, y - top), world.buttons);
        model.clicks.push(format!("{} {} {}", x - left, y - top, world.buttons));
    }
    if let Some(holder) = world.holder {
        world.drop_mouse_of(holder);
    }
    world.held = None;
    world.holder = Some(model.root);
    world.models.push(model);
}

/// Open `fb` of `model`, and `fbctl` again.
fn open_fb(client: &mut Client, model: &mut Model) {
    if model.fb.is_none() {
        model.shown.fill(0);
        model.hidden.fill(0);
    }
    model.fb = Some(client.open(model.root, "fb", ORDWR).unwrap());
    client.clunk(model.fbctl);
    model.fbctl = client.open(model.root, "fbctl", ORDWR).unwrap();
    let path = client.get(model.root, "fbmem").unwrap();
    let made: usize = path.trim_end().parse().unwrap();
    model.memory = client.segments.made.borrow()[made].clone();
    model.is_stale = false;
}

/// Close `fb` of `model` if it is open, and open it if not.
fn open_or_close_fb(client: &mut Client, model: &mut Model) {
    match model.fb.take() {
        Some(fb) => {
            client.clunk(fb);
            (model.double, model.is_drawn) = (false, false);
        }
        None => open_fb(client, model),
    }
}

/// Do something at random to one of the windows, or to how many there are.
fn act(client: &mut Client, world: &mut World, random: &mut Random) {
    if random.below(2) == 0 {
        return play(client, world, random);
    }
    let popup = world.models.iter().position(|model| model.is_popup);
    match popup {
        None if random.below(12) == 0 => return add_popup(client, world, random),
        Some(at) if random.below(12) == 0 => {
            let model = world.models.remove(at);
            world.holder.take_if(|holder| *holder == model.root);
            return let_go(client, &model);
        }
        Some(at) if random.below(12) == 0 => {
            return open_or_close_fb(client, &mut world.models[at]);
        }
        _ => {}
    }
    let count = popup.unwrap_or(world.models.len());
    if count == 0 || (count < 6 && random.below(6) == 0) {
        let model = new_model(client, random);
        let root = model.root;
        world.models.insert(count, model);
        world.focus(Some(root));
        return;
    }
    let at = random.below(count);
    let model = &mut world.models[at];
    let root = model.root;
    match random.below(13) {
        11 | 12 => {
            let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 80) as i32 - 60);
            let [width, height] = [(); 2].map(|()| random.below(90) as i32 + 3);
            let done = client.write(model.ctl, &format!("resize {x} {y} {width} {height}"));
            assert_eq!(done.is_err(), width < 8 || height < 8);
            if done.is_ok() {
                let (rect, was) = (Rect::new(x, y, width, height), model.rect);
                let is_same = (was.width(), was.height()) == (width, height);
                model.place(rect, model.old.filter(|_| is_same));
                let is_hold = |held: &mut Held| held.root == root && held.edges != [false; 4];
                world.held.take_if(|held| !is_same && is_hold(held));
            }
        }
        8 | 9 => {
            let text = ["a", "word\n", "a longer line\n", "\r", "\x08\t", "é"][random.below(6)];
            client.write(model.cons, text).unwrap();
            model.terminal.write(text.as_bytes());
        }
        10 => {
            open_or_close_fb(client, model);
        }
        0 | 1 => {
            let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 80) as i32 - 60);
            client.write(model.ctl, &format!("move {x} {y}")).unwrap();
            model.rect = model.rect.moved(x - model.rect.left, y - model.rect.top);
        }
        2 => {
            client.write(model.ctl, "top\n").unwrap();
            let model = world.models.remove(at);
            world.models.insert(count - 1, model);
        }
        3 => {
            client.write(model.ctl, "bottom").unwrap();
            let model = world.models.remove(at);
            world.models.insert(0, model);
        }
        4 => {
            model.is_hidden = !model.is_hidden;
            let command = if model.is_hidden { "hide" } else { "unhide" };
            client.write(model.ctl, command).unwrap();
            if model.is_hidden {
                world.let_go_of(root);
                world.drop_mouse_of(root);
            }
            world.settle();
        }
        5 => {
            model.label = format!("name {}", random.below(100));
            client.put(model.root, "label", &model.label).unwrap();
        }
        6 => {
            let done = client.write(model.ctl, "current");
            assert_eq!(done.is_err(), model.is_hidden);
            if !model.is_hidden {
                world.focus(Some(root));
            }
        }
        _ => {
            let model = world.models.remove(at);
            let_go(client, &model);
            world.let_go_of(root);
            if world.holder == Some(root) {
                world.holder = None;
            }
            world.settle();
        }
    }
}

#[test]
fn every_frame_is_the_windows_on_top_of_each_other() {
    let (mut pulled, mut toggled) = (0, 0);
    for seed in 0..60 {
        let mut random = Random(seed);
        let mut client = Client::new();
        let mut world = World::default();
        for _ in 0..60 {
            let mut waiting = Vec::new();
            for _ in 0..random.below(6) {
                act(&mut client, &mut world, &mut random);
                check_inputs(&mut client, &mut world);
            }
            for (at, model) in world.models.iter_mut().enumerate() {
                if random.below(2) == 0 {
                    waiting.extend(draw(&mut client, model, &mut random, 10 + at as u16));
                }
            }
            let is_due = client.frame();
            assert!(is_due || waiting.is_empty());
            check_picture(&client, &world);
            if is_due {
                let mut answered = client.say_shown();
                answered.sort_unstable();
                assert_eq!(answered, waiting);
            }
            assert!(!client.frame(), "nothing changed");
        }
        assert_eq!(client.segments.live.get(), world.models.len());
        (pulled, toggled) = (pulled + world.pulled, toggled + world.toggled);
    }
    assert!(pulled > 20 && toggled > 10, "the mouse resized {pulled} times, a click {toggled}");
}

#[test]
fn an_empty_screen_is_drawn_once_in_each_buffer() {
    let mut client = Client::new();
    assert!(client.frame());
    client.say_shown();
    assert!(!client.frame());
    client.attach("new -r 10 30 5 5").unwrap();
    assert!(client.frame());
    assert_eq!(client.pixel(159, 119), BACKGROUND);
    assert_eq!(client.pixel(13, 33), PAPER ^ 0xff_ffff, "the cursor of the text");
}

/// A window with `fb` open for writing and doubled: its fids `root`, `fb`, `fbctl`.
fn doubled(client: &mut Client) -> [u32; 3] {
    let root = client.attach("new -r 10 30 40 20 -l two words").unwrap();
    let fb = client.open(root, "fb", ORDWR).unwrap();
    let fbctl = client.open(root, "fbctl", ORDWR).unwrap();
    client.write(fbctl, "double").unwrap();
    [root, fb, fbctl]
}

#[test]
fn the_files_say_what_the_window_is() {
    let mut client = Client::new();
    let root = client.attach("new -r 10 -30 40 20 -l two words").unwrap();
    assert_eq!(client.get(root, "fbctl").unwrap(), "40 20 160 x8r8g8b8 0\n");
    assert_eq!(client.get(root, "label").unwrap(), "two words\n");
    assert_eq!(client.get(root, "wctl").unwrap(), "10 -30 40 20 visible current\n");
    assert_eq!(client.get(root, "fbmem").unwrap(), "0\n");
    assert_eq!(client.call(&T::Stat { fid: root }).unwrap(), b"/");
    client.put(root, "wctl", "hide").unwrap();
    assert_eq!(client.get(root, "wctl").unwrap(), "10 -30 40 20 hidden\n");

    let all = client.attach("").unwrap();
    assert_eq!(client.get(all, "1/label").unwrap(), "two words\n");
    assert_eq!(client.get(all, "2/label").unwrap_err(), "file does not exist");
    client.attach("new").unwrap();
    let mut paths = Vec::new();
    const FILES: &str = "fb fbctl fbmem label wctl mouse kbd cons consctl text snarf";
    for (path, wanted) in [("", "sweep pick drag hidden groups 1 2"), ("1", FILES)] {
        let dir = client.open(all, path, OREAD).unwrap();
        let data = client.call(&T::Read { fid: dir, offset: 0, count: 8000 }).unwrap();
        let mut rest = &data[..];
        let mut names = Vec::new();
        while !rest.is_empty() {
            let stat = Stat::decode(rest).unwrap();
            assert!(!paths.contains(&stat.qid.path), "{} has the qid of another", stat.name);
            paths.push(stat.qid.path);
            names.push(stat.name);
            rest = &rest[record_len(rest).unwrap()..];
        }
        assert_eq!(names.join(" "), wanted);
        let offset = data.len() as u64;
        assert!(client.call(&T::Read { fid: dir, offset, count: 8000 }).unwrap().is_empty());
    }
    assert_eq!(client.call(&T::Stat { fid: root }).unwrap(), b"/");
}

#[test]
fn a_window_goes_with_the_last_fid_of_its_mount() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let root = client.attach("new").unwrap();
    let ctl = client.open(root, "wctl", OWRITE).unwrap();
    let other = client.open(all, "1/label", OREAD).unwrap();
    client.clunk(root);
    client.write(ctl, "top").unwrap();
    client.clunk(ctl);
    assert_eq!(client.segments.live.get(), 0);
    assert_eq!(client.read(other).unwrap_err(), "window is gone");
    assert_eq!(client.get(all, "1/label").unwrap_err(), "file does not exist");
}

#[test]
fn a_deleted_window_is_gone_for_its_program() {
    let mut client = Client::new();
    let [root, fb, fbctl] = doubled(&mut client);
    let all = client.attach("").unwrap();
    client.put(all, "1/wctl", "delete").unwrap();
    assert_eq!(client.segments.live.get(), 0);
    for fid in [fb, fbctl] {
        assert_eq!(client.read(fid).unwrap_err(), "window is gone");
    }
    assert_eq!(client.write(fbctl, "flip").unwrap_err(), "window is gone");
    for fid in [fb, fbctl, root] {
        client.clunk(fid);
    }
}

#[test]
fn a_flip_waits_for_the_frame_that_has_it() {
    let mut client = Client::new();
    let [_, _, fbctl] = doubled(&mut client);
    assert!(client.frame());
    let flip = T::Write { fid: fbctl, offset: 0, data: b"flip" };
    assert!(client.send(7, &flip).is_empty());
    assert!(client.say_shown().is_empty(), "the frame shown is the one before");
    assert!(client.frame());
    assert_eq!(client.say_shown(), [7]);
}

#[test]
fn a_window_has_one_flip_at_a_time() {
    let mut client = Client::new();
    let [_, _, fbctl] = doubled(&mut client);
    let flip = T::Write { fid: fbctl, offset: 0, data: b"flip" };
    assert!(client.send(7, &flip).is_empty());
    assert_eq!(client.call(&flip).unwrap_err(), "too many flips wait");
    let [_, _, other] = doubled(&mut client);
    assert!(client.send(8, &T::Write { fid: other, offset: 0, data: b"flip" }).is_empty());
    assert!(client.frame());
    assert_eq!(client.say_shown(), [7, 8]);
    assert!(client.send(7, &flip).is_empty());
}

#[test]
fn a_flushed_flip_is_answered_first() {
    let mut client = Client::new();
    let [_, _, fbctl] = doubled(&mut client);
    let before = client.read(fbctl).unwrap();
    client.send(7, &T::Write { fid: fbctl, offset: 0, data: b"flip" });
    let out = client.send(8, &T::Flush { oldtag: 7 });
    assert_eq!(replies(&out), [(7, R::Write { count: 4 }), (8, R::Flush)]);
    assert_ne!(client.read(fbctl).unwrap(), before);
    assert!(client.frame());
    assert!(client.say_shown().is_empty());
}

#[test]
fn only_one_program_draws_and_the_next_has_other_memory() {
    let mut client = Client::new();
    let root = client.attach("new -r 0 30 8 4").unwrap();
    assert_eq!(client.put(root, "fbctl", "double").unwrap_err(), "fb is not open for writing");
    let fb = client.open(root, "fb", OWRITE).unwrap();
    assert_eq!(client.open(root, "fb", ORDWR).unwrap_err(), "file in use");
    client.open(root, "fb", OREAD).unwrap();
    client.write(fb, "abcd").unwrap();
    assert_eq!(client.get(root, "fbmem").unwrap(), "0\n");
    client.put(root, "fbctl", "double").unwrap();
    assert_eq!(client.get(root, "fbmem").unwrap(), "");
    client.clunk(fb);
    client.open(root, "fb", OWRITE).unwrap();
    assert_eq!(client.get(root, "fbmem").unwrap(), "1\n");
    assert_eq!(client.segments.live.get(), 1);
    client.segments.made.borrow()[0].borrow_mut().fill(b'x');
    let shown = client.open(root, "fb", OREAD).unwrap();
    assert_eq!(&client.read(shown).unwrap()[..5], "\0\0\0\0\0");
}

/// The screen as it is now.
fn picture(client: &mut Client) -> Vec<u32> {
    if client.frame() {
        client.say_shown();
    }
    client.buffers[client.shown].0.to_vec()
}

/// The text stays until the next program draws, and nothing of the last one's picture is left.
#[test]
fn a_new_program_shows_nothing_of_the_last_one() {
    let mut client = Client::new();
    let root = client.attach("new -r 0 30 8 4").unwrap();
    let text = picture(&mut client);
    let fb = client.open(root, "fb", OWRITE).unwrap();
    assert_eq!(picture(&mut client), text);
    client.write(fb, "abcdabcd").unwrap();
    let first = picture(&mut client);
    assert_ne!(first, text);
    client.clunk(fb);
    assert_eq!(picture(&mut client), text);
    let reader = client.open(root, "fb", OREAD).unwrap();
    assert_eq!(client.read(reader).unwrap()[..4], *"\0\0\0\0");
    let fb = client.open(root, "fb", ORDWR).unwrap();
    assert_eq!(picture(&mut client), text);
    client.write(fb, "abcd").unwrap();
    let second = picture(&mut client);
    assert!(second != text && second != first);
    assert_eq!(client.read(fb).unwrap()[..9], *"abcd\0\0\0\0\0");
    client.clunk(fb);
    client.put(root, "wctl", "resize 0 30 48 24").unwrap();
    let fb = client.open(root, "fb", ORDWR).unwrap();
    assert_eq!(client.read(fb).unwrap()[..4], *"\0\0\0\0", "nor after another size");
    client.write(fb, "abcd").unwrap();
    client.put(root, "wctl", "resize 0 30 50 24").unwrap();
    client.get(root, "fbmem").unwrap();
    let again = client.open(root, "fb", ORDWR).unwrap();
    client.clunk(fb);
    assert_eq!(client.read(again).unwrap()[..5], *"abcd\0", "one's own stays");
}

/// Without memory for another picture the next program can't draw, until there is some.
#[test]
fn a_picture_waits_for_memory() {
    let mut client = Client::new();
    let root = client.attach("new -r 0 30 8 4").unwrap();
    let text = picture(&mut client);
    let fb = client.open(root, "fb", OWRITE).unwrap();
    client.write(fb, "abcd").unwrap();
    client.segments.is_full.set(true);
    client.clunk(fb);
    assert_eq!(client.open(root, "fb", ORDWR).unwrap_err(), "no memory");
    assert_eq!(picture(&mut client), text);
    client.segments.is_full.set(false);
    let fb = client.open(root, "fb", ORDWR).unwrap();
    assert_eq!(client.read(fb).unwrap()[..4], *"\0\0\0\0");
}

#[test]
fn what_makes_no_sense_is_refused() {
    let mut client = Client::new();
    for spec in [
        "old",
        "new -r 1 2 3",
        "new -r 0 0 0 5",
        "new -r 0 0 5000 5",
        "new -r 99999 0 5 5",
        "new -r 0 0 4096 4096",
        "new -r 2147483647 0 5 5",
        "new -x",
        "private",
    ] {
        client.attach(spec).unwrap_err();
    }
    let [root, fb, fbctl] = doubled(&mut client);
    for text in ["", "flap", "flipx", "flip 0 0 41 1", "flip 0 0 0 0", "flip -1 0 1 1", "flip 1"] {
        assert_eq!(client.write(fbctl, text).unwrap_err(), "bad argument", "{text}");
    }
    for text in ["move 1", "move 1 x", "top 1", "resize", "move 99999 0", ""] {
        client.put(root, "wctl", text).unwrap_err();
    }
    client.put(root, "label", "two\nlines").unwrap_err();
    client.put(root, "fbmem", "x").unwrap_err();
    for offset in [40 * 20 * 4, u64::MAX] {
        client.call(&T::Write { fid: fb, offset, data: b"abcd" }).unwrap_err();
        assert!(client.call(&T::Read { fid: fb, offset, count: 8 }).unwrap().is_empty());
    }
    let last = T::Write { fid: fb, offset: 40 * 20 * 4 - 2, data: b"abcd" };
    assert_eq!(client.call(&last).unwrap(), b"2");
    for _ in 1..WINDOWS_MAX {
        client.attach("new -r 0 0 1 1").unwrap();
    }
    assert_eq!(client.attach("new").unwrap_err(), "too many windows");
}

#[test]
fn it_is_over_when_nothing_flips_the_screen() {
    let mut client = Client::new();
    doubled(&mut client);
    assert!(!client.server.is_over());
    client.clunk(FRAME);
    assert!(client.server.is_over());
}

#[test]
fn any_message_has_one_answer() {
    let mut random = Random(9);
    let mut client = Client::new();
    doubled(&mut client);
    for _ in 0..20_000 {
        let mut message = vec![0; 7 + random.below(40)];
        message.iter_mut().for_each(|byte| *byte = random.below(8) as u8);
        let len = message.len() as u32;
        message[..4].copy_from_slice(&len.to_le_bytes());
        message[4] = 100 + random.below(28) as u8;
        let own = u16::from_le_bytes([message[5], message[6]]);
        let mut out = Vec::new();
        client.server.request(&message, &mut out).unwrap();
        assert!((0..=1).contains(&replies(&out).iter().filter(|(tag, _)| *tag == own).count()));
        client.server.compose(&mut client.buffers[0], &mut out);
    }
}

fn flip(client: &mut Client, fbctl: u32, tag: u16) -> Vec<u8> {
    client.send(tag, &T::Write { fid: fbctl, offset: 0, data: b"flip" })
}

#[test]
fn a_flip_of_a_window_that_goes_is_answered_and_leaves_room() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let windows: Vec<_> = (0..WINDOWS_MAX).map(|_| doubled(&mut client)).collect();
    for (tag, [_, _, fbctl]) in (100..).zip(&windows) {
        assert!(flip(&mut client, *fbctl, tag).is_empty());
    }
    let ctl = client.open(all, "1/wctl", OWRITE).unwrap();
    let out = client.send(9, &T::Write { fid: ctl, offset: 0, data: b"delete" });
    assert_eq!(replies(&out), [(100, R::Write { count: 4 }), (9, R::Write { count: 6 })]);
    let [_, _, fbctl] = doubled(&mut client);
    assert!(flip(&mut client, fbctl, 7).is_empty());

    let [root, fb, fbctl] = windows[1];
    client.clunk(root);
    client.clunk(fb);
    let out = client.send(9, &T::Clunk { fid: fbctl });
    assert_eq!(replies(&out), [(101, R::Write { count: 4 }), (9, R::Clunk)]);
    assert!(client.frame());
    assert_eq!(client.say_shown().len(), WINDOWS_MAX - 1);
}

#[test]
fn a_second_read_of_a_frame_leaves_the_first() {
    let mut client = Client::new();
    let read = T::Read { fid: FRAME, offset: 0, count: 100 };
    assert!(client.send(5, &read).is_empty());
    let out = client.send(6, &read);
    assert_eq!(replies(&out), [(6, R::Error { name: "file in use" })]);
    let mut out = Vec::new();
    client.server.compose(&mut client.buffers[0], &mut out);
    assert!(matches!(replies(&out)[..], [(5, R::Read { .. })]));
}

#[test]
fn a_flushed_read_of_a_frame_gets_none() {
    let mut client = Client::new();
    client.send(5, &T::Read { fid: FRAME, offset: 0, count: 100 });
    assert!(client.server.is_due());
    assert_eq!(replies(&client.send(6, &T::Flush { oldtag: 5 })), [(6, R::Flush)]);
    assert!(!client.server.is_due());
}

#[test]
fn the_next_program_starts_with_one_black_picture() {
    let mut client = Client::new();
    let root = client.attach("new -r 0 30 8 4").unwrap();
    let fb = client.open(root, "fb", OWRITE).unwrap();
    client.put(root, "fbctl", "double").unwrap();
    client.write(fb, "new!").unwrap();
    let fbctl = client.open(root, "fbctl", OWRITE).unwrap();
    assert!(flip(&mut client, fbctl, 7).is_empty());
    client.write(fb, "old!").unwrap();
    client.clunk(fb);
    client.open(root, "fb", OWRITE).unwrap();
    assert_eq!(client.get(root, "fbmem").unwrap(), "1\n", "memory it can attach");
    assert!(client.get(root, "fbctl").unwrap().ends_with(" 0\n"));
    let shown = client.open(root, "fb", OREAD).unwrap();
    assert_eq!(&client.read(shown).unwrap()[..5], "\0\0\0\0\0");
}

#[test]
fn a_walk_cut_short_makes_no_fid() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let root = client.attach("new").unwrap();
    assert_eq!(client.walk_as(all, 50, &["1", "nothing"]).unwrap_err(), "cut short");
    assert_eq!(client.call(&T::Clunk { fid: 50 }).unwrap_err(), "unknown fid");
    client.walk_as(all, 50, &["1", "..", "1", "label"]).unwrap();
    assert_eq!(client.walk_as(root, 51, &["..", "1"]).unwrap_err(), "cut short");
    client.call(&T::Open { fid: 50, mode: OREAD }).unwrap();
    assert_eq!(client.walk_as(50, 52, &[]).unwrap_err(), "fid already open");
    assert_eq!(client.walk_as(all, 50, &[]).unwrap_err(), "fid in use");
}

#[test]
fn a_remove_lets_go_of_the_fid() {
    let mut client = Client::new();
    let root = client.attach("new").unwrap();
    assert_eq!(client.call(&T::Remove { fid: root }).unwrap_err(), "permission denied");
    assert_eq!(client.segments.live.get(), 0);
    assert_eq!(client.call(&T::Clunk { fid: root }).unwrap_err(), "unknown fid");
}

/// The windows are for the user who runs the window system, and so nobody else makes one.
#[test]
fn an_attach_of_another_user_is_refused() {
    let mut client = Client::new();
    for uname in ["ann", "none", ""] {
        for aname in ["", "private", "new -r 0 0 100 100"] {
            let attach = T::Attach { fid: 9, afid: NOFID, uname, aname };
            assert_eq!(client.call(&attach).map(drop), Err("permission denied".into()));
        }
    }
    client.attach("").unwrap();
}

#[test]
fn a_new_version_starts_again() {
    let mut client = Client::new();
    let [root, _, fbctl] = doubled(&mut client);
    assert!(flip(&mut client, fbctl, 7).is_empty());
    let out = client.send(NOTAG, &T::Version { msize: 100, version: VERSION });
    assert!(matches!(replies(&out)[..], [(NOTAG, R::Error { .. })]));
    assert_eq!(client.segments.live.get(), 0);
    assert_eq!(client.attach("").unwrap_err(), "no version agreed");
    let out = client.send(NOTAG, &T::Version { msize: 1000, version: VERSION });
    assert_eq!(replies(&out), [(NOTAG, R::Version { msize: 1000, version: VERSION })]);
    assert_eq!(client.call(&T::Clunk { fid: root }).unwrap_err(), "unknown fid");
    let auth = T::Attach { fid: 1, afid: 2, uname: "test", aname: "" };
    assert_eq!(client.call(&auth).unwrap_err(), "authentication not required");
    client.attach("").unwrap();
}

/// What no file here can do is refused, and leaves the fids as they were.  A wstat that changes
/// nothing can be done.
#[test]
fn what_the_files_cannot_do_is_refused() {
    let mut client = Client::new();
    let root = client.attach("new").unwrap();
    let auth = T::Auth { afid: 90, uname: "test", aname: "" };
    assert_eq!(client.call(&auth).unwrap_err(), "authentication not required");
    assert_eq!(client.call(&T::Clunk { fid: 90 }).unwrap_err(), "unknown fid");
    let create = T::Create { fid: root, name: "new", perm: 0o644, mode: OREAD };
    assert_eq!(client.call(&create).unwrap_err(), "permission denied");
    let wanted = Stat { name: "other", ..Stat::unchanged() };
    let wstat = T::Wstat { fid: root, stat: wanted };
    assert_eq!(client.call(&wstat).unwrap_err(), "permission denied");
    let nothing = |fid| T::Wstat { fid, stat: Stat::unchanged() };
    assert_eq!(client.call(&nothing(root)), Ok(vec![]));
    assert_eq!(client.call(&nothing(90)).unwrap_err(), "unknown fid");
    client.get(root, "label").unwrap();
    for spec in ["", "new"] {
        assert_eq!(client.attach_as(root, spec).unwrap_err(), "fid in use");
    }
    let label = client.open(root, "label", OREAD).unwrap();
    assert_eq!(client.call(&T::Open { fid: label, mode: OREAD }).unwrap_err(), "fid already open");
    client.read(label).unwrap();
}

/// A read of nothing is answered at once, also where others wait.
#[test]
fn a_read_of_nothing_never_waits() {
    let mut client = Client::new();
    let root = client.attach("new").unwrap();
    for name in ["fb", "fbctl", "mouse", "kbd", "cons", "text", "snarf", "label", "wctl"] {
        let fid = client.open(root, name, OREAD).unwrap();
        if ["mouse", "kbd"].contains(&name) {
            client.drain(fid);
        }
        let out = client.send(9, &T::Read { fid, offset: 0, count: 0 });
        assert_eq!(replies(&out), [(9, R::Read { data: b"" })], "{name}");
    }
}

/// Only a version may have no tag, and one that isn't known starts nothing.
#[test]
fn a_version_is_first_and_alone_without_a_tag() {
    let mut client = Client::new();
    let root = client.attach("").unwrap();
    let requests = [T::Stat { fid: root }, T::Flush { oldtag: 1 }, T::Clunk { fid: root }];
    for request in requests {
        let out = client.send(NOTAG, &request);
        assert_eq!(replies(&out), [(NOTAG, R::Error { name: "bad tag" })]);
    }
    client.call(&T::Stat { fid: root }).unwrap();
    let out = client.send(NOTAG, &T::Version { msize: 1 << 20, version: "9P1999" });
    let unknown = R::Version { msize: MSIZE as u32, version: "unknown" };
    assert_eq!(replies(&out), [(NOTAG, unknown)]);
    assert_eq!(client.attach("").unwrap_err(), "no version agreed");
    assert_eq!(client.call(&T::Stat { fid: root }).unwrap_err(), "unknown fid");
}

/// A directory is read from its start, or from where the last read ended.
#[test]
fn a_directory_is_read_on_only_from_where_it_was() {
    let mut client = Client::new();
    client.attach("new").unwrap();
    let all = client.attach("").unwrap();
    let dir = client.open(all, "", OREAD).unwrap();
    let mut read = |offset, count| client.call(&T::Read { fid: dir, offset, count });
    let first = read(0, 100).unwrap();
    let len = first.len() as u64;
    assert!(len > 0);
    for offset in [1, len - 1, len + 1, u64::MAX] {
        assert_eq!(read(offset, 100).unwrap_err(), "bad offset in directory");
    }
    let second = read(len, 100).unwrap();
    assert!(!second.is_empty() && second != first);
    assert_eq!(read(len, 100).unwrap_err(), "bad offset in directory");
    assert_eq!(read(0, 100).unwrap(), first);
    assert_eq!(read(0, 10).unwrap_err(), "count too small for a directory entry");
}

/// Each of several flushes of a request has its answer, in their order, as has one of a request
/// that nobody made.
#[test]
fn every_flush_is_answered() {
    let mut client = Client::new();
    let root = client.attach("new").unwrap();
    let mouse = client.open(root, "mouse", OREAD).unwrap();
    client.drain(mouse);
    assert_eq!(client.start_read(20, mouse), []);
    for (tag, oldtag) in [(21, 20), (22, 20), (23, 23), (24, 999)] {
        assert_eq!(replies(&client.send(tag, &T::Flush { oldtag })), [(tag, R::Flush)]);
    }
}

#[test]
fn only_some_modes_open_a_file() {
    let mut client = Client::new();
    let root = client.attach("new").unwrap();
    for mode in [3, 0x20, 0x40, 0x80] {
        assert_eq!(client.open(root, "label", mode).unwrap_err(), "bad open mode");
    }
    assert_eq!(client.open(root, "", OWRITE).unwrap_err(), "permission denied");
    client.open(root, "label", OWRITE | 0x10).unwrap();
}

#[test]
fn there_is_an_end_to_fids() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let refused = (100..10_000).find(|&fid| client.walk_as(all, fid, &[]).is_err());
    assert_eq!(refused, Some(100 + 4096 - 5));
    client.clunk(100);
    client.walk_as(all, 100, &[]).unwrap();
}

#[test]
fn a_flip_of_a_part_draws_only_that() {
    let mut client = Client::new();
    let [_, _, fbctl] = doubled(&mut client);
    let part = T::Write { fid: fbctl, offset: 0, data: b"flip 0 0 1 1" };
    client.point(100, 100, 0);
    for tag in 5..8 {
        client.buffers.iter_mut().for_each(|buffer| buffer.0.fill(1));
        assert!(client.send(tag, &part).is_empty());
        assert!(client.frame());
        client.say_shown();
    }
    let drawn = client.buffers[client.shown].0.iter().filter(|&&pixel| pixel != 1).count();
    assert_eq!(drawn, 1);
}

/// A window of 40 by 20 at `x`, 30, with its fids of `mouse` and `kbd`, both open.
fn with_inputs(client: &mut Client, x: i32) -> [u32; 3] {
    let root = client.attach(&format!("new -r {x} 30 40 20")).unwrap();
    let [mouse, kbd] = ["mouse", "kbd"].map(|name| client.open(root, name, OREAD).unwrap());
    [root, mouse, kbd]
}

fn say(tag: u16, text: &str) -> (u16, String) {
    (tag, text.into())
}

#[test]
fn a_read_waits_for_its_window_to_be_told() {
    let mut client = Client::new();
    let [_, mouse, kbd] = with_inputs(&mut client, 10);
    assert!(client.start_read(7, mouse).is_empty());
    assert!(client.start_read(8, kbd).is_empty());
    assert_eq!(client.point(12, 33, 0), [say(7, "2 3 0")]);
    assert_eq!(client.press("ka|ca|"), [say(8, "ka|ca|")]);
    assert!(client.point(13, 33, 0).is_empty());
    assert!(client.point(14, 34, 0).is_empty());
    assert_eq!(client.start_read(7, mouse), [say(7, "4 4 0")]);
}

#[test]
fn a_flushed_read_leaves_what_comes_for_the_next() {
    let mut client = Client::new();
    let [_, mouse, kbd] = with_inputs(&mut client, 10);
    for (tag, fid) in [(7, mouse), (8, kbd)] {
        assert!(client.start_read(tag, fid).is_empty());
        assert_eq!(replies(&client.send(9, &T::Flush { oldtag: tag })), [(9, R::Flush)]);
    }
    assert!(client.point(12, 33, 0).is_empty());
    assert!(client.press("ca|").is_empty());
    assert_eq!(client.start_read(7, mouse), [say(7, "2 3 0")]);
    assert_eq!(client.start_read(8, kbd), [say(8, "ca|")]);
}

#[test]
fn a_file_has_one_reader() {
    let mut client = Client::new();
    let [root, mouse, kbd] = with_inputs(&mut client, 10);
    for (name, fid) in [("mouse", mouse), ("kbd", kbd)] {
        assert_eq!(client.open(root, name, OREAD).unwrap_err(), "file is in use");
        assert!(client.start_read(7, fid).is_empty());
        if name == "mouse" {
            assert_eq!(client.open(root, name, ORDWR).unwrap_err(), "file is in use");
            let writer = client.open(root, name, OWRITE).unwrap();
            assert_eq!(client.read(writer).unwrap_err(), "fid not open for that");
            assert!(client.send(9, &T::Clunk { fid: writer }).len() < 10, "the reader is told");
        } else {
            for mode in [OWRITE, ORDWR] {
                assert_eq!(client.open(root, name, mode).unwrap_err(), "permission denied");
            }
        }
        assert_eq!(client.start_read(8, fid), [say(8, "a read of the file waits already")]);
        let out = client.send(9, &T::Clunk { fid });
        let closed = R::Error { name: "file was closed" };
        assert_eq!(replies(&out), [(7, closed), (9, R::Clunk)]);
        client.open(root, name, OREAD).unwrap();
    }
}

#[test]
fn a_read_with_no_room_for_a_message_takes_nothing() {
    let mut client = Client::new();
    let [_, mouse, kbd] = with_inputs(&mut client, 10);
    let small = |fid, count| T::Read { fid, offset: 0, count };
    assert_eq!(client.call(&small(mouse, 48)).unwrap_err(), "read too small for a message");
    assert!(client.call(&small(mouse, 0)).unwrap().is_empty());
    assert!(client.send(7, &small(kbd, 2)).is_empty());
    assert_eq!(client.press("ka|"), [say(7, "read too small for a message")]);
    assert_eq!(client.start_read(8, kbd), [say(8, "ka|")]);
}

#[test]
fn a_press_in_another_window_only_raises_it() {
    let mut client = Client::new();
    let [first, first_mouse, _] = with_inputs(&mut client, 10);
    let [second, second_mouse, _] = with_inputs(&mut client, 30);
    client.point(12, 33, 0);
    client.point(12, 33, 4);
    client.point(12, 33, 0);
    assert_eq!(client.get(first, "wctl").unwrap(), "10 30 40 20 visible\n");
    client.point(12, 33, 1);
    client.point(14, 33, 5);
    client.point(14, 33, 0);
    assert_eq!(client.get(first, "wctl").unwrap(), "10 30 40 20 visible current\n");
    assert_eq!(client.get(second, "wctl").unwrap(), "30 30 40 20 visible\n");
    client.point(35, 33, 0);
    assert_eq!(client.drain(first_mouse), ["25 3 0"], "it is above the second");
    assert!(client.drain(second_mouse).is_empty());
}

#[test]
fn the_mouse_stays_with_the_window_that_it_was_pressed_in() {
    let mut client = Client::new();
    let [_, _, _] = with_inputs(&mut client, 10);
    let [second, second_mouse, _] = with_inputs(&mut client, 60);
    client.point(62, 33, 2);
    client.point(0, 0, 3);
    client.point(12, 33, 1);
    client.point(12, 34, 0);
    client.point(12, 35, 0);
    assert_eq!(client.drain(second_mouse), ["2 3 2", "-60 -30 3", "-48 3 1", "-48 4 0"]);
    client.point(62, 33, 1);
    assert_eq!(client.drain(second_mouse), ["2 3 1"]);
    client.put(second, "wctl", "hide").unwrap();
    client.put(second, "wctl", "unhide").unwrap();
    client.point(64, 33, 1);
    client.point(64, 33, 0);
    assert_eq!(client.drain(second_mouse), ["2 3 0"], "it let go when it was hidden");
}

#[test]
fn the_wheel_turns_in_the_current_window() {
    let mut client = Client::new();
    let [_, first_mouse, _] = with_inputs(&mut client, 10);
    let [_, second_mouse, _] = with_inputs(&mut client, 60);
    for x in [12, 62] {
        for buttons in [8, 0, 16, 0] {
            client.point(x, 33, buttons);
        }
    }
    assert!(client.drain(first_mouse).is_empty());
    assert_eq!(client.drain(second_mouse), ["2 3 8", "2 3 16", "2 3 0"]);
}

#[test]
fn keys_go_with_the_current_window() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let [first, _, first_kbd] = with_inputs(&mut client, 10);
    client.press("kab|");
    let [second, second_mouse, second_kbd] = with_inputs(&mut client, 60);
    assert_eq!(client.drain(first_kbd), ["kab|K|"]);
    assert_eq!(client.drain(second_kbd), ["Kab|"], "as for one that opens the machine's");
    client.press("Kb|cx|");
    assert!(client.drain(first_kbd).is_empty());
    assert_eq!(client.drain(second_kbd), ["Kb|cx|"]);

    assert!(client.start_read(6, first_kbd).is_empty());
    assert!(client.start_read(7, second_kbd).is_empty());
    assert!(client.start_read(8, second_mouse).is_empty());
    let ctl = client.open(all, "2/wctl", OWRITE).unwrap();
    let out = client.send(9, &T::Write { fid: ctl, offset: 0, data: b"delete" });
    let gone = R::Error { name: "window is gone" };
    let wanted = [(7, gone), (8, gone), (9, R::Write { count: 6 })];
    assert_eq!(replies(&out)[..3], wanted);
    assert_eq!(read_replies(&out)[3..], [say(6, "Kb|")]);
    assert_eq!(client.get(second, "wctl").unwrap_err(), "window is gone");

    client.put(first, "wctl", "hide").unwrap();
    assert_eq!(client.drain(first_kbd), ["K|"]);
    assert_eq!(client.put(first, "wctl", "current").unwrap_err(), "window is hidden");
    client.press("K|cy|");
    client.put(first, "wctl", "unhide").unwrap();
    assert!(client.drain(first_kbd).is_empty());
    client.press("cz|");
    assert_eq!(client.drain(first_kbd), ["cz|"]);
}

#[test]
fn a_mouse_and_a_keyboard_that_go_let_go() {
    let mut client = Client::new();
    let [root, mouse, kbd] = with_inputs(&mut client, 10);
    client.point(12, 33, 4);
    client.press("ka|");
    client.put(root, "cons", "  ").unwrap();
    assert!(client.frame());
    assert_ne!(client.pixel(13, 34), PAPER);
    client.clunk(MOUSE);
    client.clunk(KBD);
    assert_eq!(client.drain(mouse), ["2 3 4", "2 3 0"]);
    assert_eq!(client.drain(kbd), ["ka|K|"]);
    assert!(client.frame());
    assert_eq!(client.pixel(13, 34), 0xffa8_b0b8, "the cursor stays above the scroll bar");
    assert!(!client.server.is_over());
}

#[test]
fn moves_between_two_frames_are_drawn_once() {
    let mut client = Client::new();
    client.frame();
    client.point(5, 5, 0);
    client.frame();
    for x in 5..100 {
        client.point(x, 50, 0);
    }
    client.buffers.iter_mut().for_each(|buffer| buffer.0.fill(1));
    assert!(client.frame());
    let is_far = |at: &usize| (30..90).contains(&(at % WIDTH));
    let pixels = &client.buffers[client.shown].0;
    assert!((0..WIDTH * HEIGHT).filter(is_far).all(|at| pixels[at] == 1));
    assert_eq!(client.pixel(99, 50), 0xff00_0000);
    client.point(99, 50, 1);
    assert!(!client.frame(), "the cursor is where it was");
}

#[test]
fn a_program_that_does_not_read_loses_no_button() {
    let mut client = Client::new();
    let [_, mouse, kbd] = with_inputs(&mut client, 10);
    for count in 0..2 * CHANGES_LEN as u32 + 1 {
        client.point(12, 33, 1 - count % 2);
        client.press("ka|K|");
    }
    client.press("kb|");
    let clicks = client.drain(mouse);
    assert_eq!(clicks.len(), CHANGES_LEN + 1);
    assert_eq!(clicks.last().unwrap(), "2 3 1");
    assert!(client.drain(kbd).concat().ends_with("kb|"));
}

#[test]
fn input_that_makes_no_sense_is_refused() {
    let mut client = Client::new();
    let [_, mouse, kbd] = with_inputs(&mut client, 10);
    for (fid, data) in [(MOUSE, &b"m 1 2"[..]), (MOUSE, b""), (KBD, b"ka\0c"), (KBD, b"x\0")] {
        let refused = client.call(&T::Write { fid, offset: 0, data });
        assert_eq!(refused.unwrap_err(), "bad input message");
    }
    assert!(client.drain(kbd).is_empty());
    for (x, y) in [(i32::MIN, i32::MIN), (i32::MAX, i32::MAX)] {
        client.point(x, y, 0);
        client.frame();
    }
    assert_eq!(client.pixel(159, 119), 0xff00_0000);
    assert!(client.drain(mouse).is_empty());
    assert_eq!(client.attach("private").unwrap_err(), "file in use");
}

#[test]
fn every_window_can_have_both_reads_and_a_flip_wait() {
    let mut client = Client::new();
    for tag in (100..).step_by(3).take(WINDOWS_MAX) {
        let [root, _, fbctl] = doubled(&mut client);
        for (tag, name) in [(tag, "mouse"), (tag + 1, "kbd")] {
            let fid = client.open(root, name, OREAD).unwrap();
            assert!(client.start_read(tag, fid).is_empty());
        }
        assert!(flip(&mut client, fbctl, tag + 2).is_empty());
    }
    let last = 100 + 3 * (WINDOWS_MAX as u16 - 1);
    assert_eq!(client.point(12, 33, 0), [say(last, "2 3 0")]);
    assert_eq!(client.press("ca|"), [say(last + 1, "ca|")]);
    assert!(client.frame());
    assert_eq!(client.say_shown().len(), WINDOWS_MAX);
}

#[test]
fn a_new_version_answers_no_read() {
    let mut client = Client::new();
    let [_, mouse, kbd] = with_inputs(&mut client, 10);
    assert!(client.start_read(7, mouse).is_empty());
    assert!(client.start_read(8, kbd).is_empty());
    let version = T::Version { msize: MSIZE as u32, version: VERSION };
    let agreed = R::Version { msize: MSIZE as u32, version: VERSION };
    assert_eq!(replies(&client.send(NOTAG, &version)), [(NOTAG, agreed)]);
}

#[test]
fn whatever_is_written_has_one_answer() {
    const PIECES: [&[u8]; 14] = [
        b"m",
        b" ",
        b"-",
        b"1",
        b"99999999999",
        b"2147483647",
        b"k",
        b"K",
        b"c",
        b"\0",
        b"\xff",
        "\u{f016}".as_bytes(),
        b"flip ",
        b"move ",
    ];
    let mut random = Random(3);
    let mut client = Client::new();
    let [_, _, fbctl] = doubled(&mut client);
    let [root, _, _] = with_inputs(&mut client, 10);
    let files = ["wctl", "label", "fbctl"].map(|name| client.open(root, name, OWRITE).unwrap());
    let fids = [&[MOUSE, KBD, fbctl][..], &files].concat();
    for _ in 0..20_000 {
        let pieces = (0..random.below(12)).map(|_| PIECES[random.below(PIECES.len())]);
        let data = pieces.collect::<Vec<_>>().concat();
        let fid = fids[random.below(fids.len())];
        let out = client.send(4, &T::Write { fid, offset: 0, data: &data });
        let is_flip = fid == fbctl && data.starts_with(b"flip");
        let count = replies(&out).len();
        assert!(count == 1 || count == 0 && is_flip, "{count} for {data:?}");
        if client.frame() {
            client.say_shown();
        }
    }
}

/// Only the root of a new window's tree is called `/`: its files, and the directories of windows in the
/// tree of all, have their own names.
#[test]
fn only_a_root_is_called_slash() {
    let mut client = Client::new();
    let root = client.attach("new").unwrap();
    let all = client.attach("").unwrap();
    for (fid, (from, names)) in
        (500..).zip([(root, &["label"][..]), (all, &["1"][..]), (all, &["1", "label"][..])])
    {
        client.walk_as(from, fid, names).unwrap();
        let name = client.call(&T::Stat { fid }).unwrap();
        assert_eq!(name, names[names.len() - 1].as_bytes());
    }
}

/// A read of nothing is answered at once for the files of the window system's own processes too, and
/// for those that wait for a press.
#[test]
fn a_read_of_nothing_never_waits_beside_the_windows() {
    let mut client = Client::new();
    let all = client.attach("").unwrap();
    let mut fids = vec![FRAME];
    for name in ["sweep", "pick", "drag", "hidden", "groups"] {
        fids.push(client.open(all, name, OREAD).unwrap());
    }
    for fid in fids {
        let out = client.send(9, &T::Read { fid, offset: 0, count: 0 });
        assert_eq!(replies(&out), [(9, R::Read { data: b"" })], "{fid}");
    }
}
