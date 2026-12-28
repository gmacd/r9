//! The server as a client sees it, and its pictures beside those of a slow model.

use alloc::format;
use alloc::rc::Rc;
use alloc::string::{String, ToString};
use alloc::vec;
use alloc::vec::Vec;
use core::cell::{Cell, RefCell};

use ninep::msg::{NOFID, NOTAG, Names, ORDWR, OREAD, OWRITE, R, T, VERSION, message_len};
use ninep::{Stat, record_len};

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
}

struct Segment {
    path: String,
    bytes: Shared,
    live: Rc<Cell<usize>>,
}

impl Memory for Segments {
    type Pictures = Segment;

    fn make(&mut self, len: usize) -> Result<Segment, &'static str> {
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

impl Client {
    fn new() -> Client {
        let segments = Segments::default();
        let buffers = [0x1111_1111, 0x2222_2222].map(|junk| Buffer(vec![junk; WIDTH * HEIGHT]));
        let server = Server::new(segments.clone(), WIDTH, HEIGHT);
        let mut client = Client { server, segments, buffers, shown: 0, last_fid: 0 };
        let version = T::Version { msize: MSIZE as u32, version: VERSION };
        assert_eq!(replies(&client.send(NOTAG, &version)).len(), 1);
        client.attach_as(FRAME, "frame").unwrap();
        client.walk_as(FRAME, FRAME, &["frame"]).unwrap();
        client.call(&T::Open { fid: FRAME, mode: ORDWR }).unwrap();
        client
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
    fb: u32,
    fbctl: u32,
    rect: Rect,
    label: String,
    is_hidden: bool,
    double: bool,
    memory: Shared,
    shown: Vec<u32>,
    hidden: Vec<u32>,
}

impl Model {
    /// The pixel at `x`, `y` of the screen, if the window has one there.
    fn pixel(&self, x: i32, y: i32, is_top: bool) -> Option<u32> {
        let Rect { left, top, right, bottom } = self.rect;
        if self.is_hidden || x < left - 2 || x >= right + 2 || y < top - 26 || y >= bottom + 2 {
            return None;
        }
        if x >= left && x < right && y >= top && y < bottom {
            return Some(self.shown[((y - top) * (right - left) + x - left) as usize]);
        }
        let (frame, ink) =
            if is_top { (0xff40_80d0, 0xffff_ffff) } else { (0xff70_7880, 0xffc8_ccd0) };
        let is_text = x >= left && x < right && y >= top - 22 && y < top - 2 && {
            let (column, row) = ((x - left) as usize, (y - top + 22) as usize);
            let c = self.label.as_bytes().get(column / 10);
            c.is_some_and(|&c| font::row(c, row) >> (15 - column % 10) & 1 != 0)
        };
        Some(if is_text { ink } else { frame })
    }
}

fn check_picture(client: &Client, models: &[Model]) {
    let top = models.iter().rposition(|model| !model.is_hidden);
    for y in 0..HEIGHT {
        for x in 0..WIDTH {
            let mut of_windows = models.iter().enumerate().rev();
            let wanted = of_windows
                .find_map(|(at, model)| model.pixel(x as i32, y as i32, top == Some(at)))
                .unwrap_or(BACKGROUND);
            assert_eq!(client.pixel(x, y), wanted, "at {x}, {y}");
        }
    }
}

fn new_model(client: &mut Client, random: &mut Random) -> Model {
    let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 40) as i32 - 40);
    let [width, height] = [(); 2].map(|()| random.below(70) as i32 + 1);
    let label = ["one", "", "a long name for a window"][random.below(3)];
    let spec = format!("new -r {x} {y} {width} {height} -l {label}");
    let root = client.attach(&spec).unwrap();
    let [ctl, fb, fbctl] =
        ["wctl", "fb", "fbctl"].map(|name| client.open(root, name, ORDWR).unwrap());
    let len = (width * height) as usize;
    Model {
        root,
        ctl,
        fb,
        fbctl,
        rect: Rect::new(x, y, width, height),
        label: label.into(),
        is_hidden: false,
        double: false,
        memory: client.segments.made.borrow().last().unwrap().clone(),
        shown: vec![0; len],
        hidden: vec![0; len],
    }
}

/// Draw at random in `model`, through the file or its memory, and flip.  Return the tag
/// of the flip.
fn draw(client: &mut Client, model: &mut Model, random: &mut Random, tag: u16) -> Option<u16> {
    let width = model.rect.width() as usize;
    let len = model.shown.len();
    if !model.double {
        let start = random.below(len);
        let count = (random.below(200) + 1).min(len - start);
        let color = 0xff00_0000 | random.below(1 << 24) as u32;
        let data = color.to_le_bytes().repeat(count);
        let offset = (start * PIXEL_LEN) as u64;
        client.call(&T::Write { fid: model.fb, offset, data: &data }).unwrap();
        model.shown[start..start + count].fill(color);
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
    let flip = match random.below(3) {
        0 => "flip".into(),
        _ => format!("flip {left} {top} {across} {down}\n"),
    };
    let out = client.send(tag, &T::Write { fid: model.fbctl, offset: 0, data: flip.as_bytes() });
    assert!(out.is_empty(), "a flip was answered before its frame");
    Some(tag)
}

/// Do something at random to one of the windows, or to how many there are.
fn act(client: &mut Client, models: &mut Vec<Model>, random: &mut Random) {
    if models.is_empty() || (models.len() < 6 && random.below(6) == 0) {
        models.push(new_model(client, random));
        return;
    }
    let at = random.below(models.len());
    let model = &mut models[at];
    match random.below(7) {
        0 | 1 => {
            let [x, y] = [WIDTH, HEIGHT].map(|side| random.below(side + 80) as i32 - 60);
            client.write(model.ctl, &format!("move {x} {y}")).unwrap();
            model.rect = model.rect.moved(x - model.rect.left, y - model.rect.top);
        }
        2 => {
            client.write(model.ctl, "top\n").unwrap();
            let model = models.remove(at);
            models.push(model);
        }
        3 => {
            client.write(model.ctl, "bottom").unwrap();
            let model = models.remove(at);
            models.insert(0, model);
        }
        4 => {
            model.is_hidden = !model.is_hidden;
            let command = if model.is_hidden { "hide" } else { "unhide" };
            client.write(model.ctl, command).unwrap();
        }
        5 => {
            model.label = format!("name {}", random.below(100));
            client.put(model.root, "label", &model.label).unwrap();
        }
        _ => {
            let model = models.remove(at);
            for fid in [model.root, model.ctl, model.fb, model.fbctl] {
                client.clunk(fid);
            }
        }
    }
}

#[test]
fn every_frame_is_the_windows_on_top_of_each_other() {
    for seed in 0..30 {
        let mut random = Random(seed);
        let mut client = Client::new();
        let mut models: Vec<Model> = Vec::new();
        for _ in 0..60 {
            let mut waiting = Vec::new();
            for _ in 0..random.below(4) {
                act(&mut client, &mut models, &mut random);
            }
            for (at, model) in models.iter_mut().enumerate() {
                if random.below(2) == 0 {
                    waiting.extend(draw(&mut client, model, &mut random, 10 + at as u16));
                }
            }
            let is_due = client.frame();
            assert!(is_due || waiting.is_empty());
            check_picture(&client, &models);
            if is_due {
                let mut answered = client.say_shown();
                answered.sort_unstable();
                assert_eq!(answered, waiting);
            }
            assert!(!client.frame(), "nothing changed");
        }
        assert_eq!(client.segments.live.get(), models.len());
    }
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
    assert_eq!(client.pixel(12, 32), 0);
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
    assert_eq!(client.get(root, "wctl").unwrap(), "10 -30 40 20 visible\n");
    assert_eq!(client.get(root, "fbmem").unwrap(), "0\n");
    client.put(root, "wctl", "hide").unwrap();
    assert_eq!(client.get(root, "wctl").unwrap(), "10 -30 40 20 hidden\n");

    let all = client.attach("").unwrap();
    assert_eq!(client.get(all, "1/label").unwrap(), "two words\n");
    assert_eq!(client.get(all, "2/label").unwrap_err(), "file does not exist");
    client.attach("new").unwrap();
    for (path, wanted) in [("", "1 2"), ("1", "fb fbctl fbmem label wctl")] {
        let dir = client.open(all, path, OREAD).unwrap();
        let data = client.call(&T::Read { fid: dir, offset: 0, count: 8000 }).unwrap();
        let mut rest = &data[..];
        let mut names = Vec::new();
        while !rest.is_empty() {
            names.push(Stat::decode(rest).unwrap().name);
            rest = &rest[record_len(rest).unwrap()..];
        }
        assert_eq!(names.join(" "), wanted);
        let offset = data.len() as u64;
        assert!(client.call(&T::Read { fid: dir, offset, count: 8000 }).unwrap().is_empty());
    }
    assert_eq!(client.call(&T::Stat { fid: root }).unwrap(), b"1");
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
    assert_eq!(&client.read(shown).unwrap()[..5], "abcd\0");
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
        "frame",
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
        let mut out = Vec::new();
        client.server.request(&message, &mut out).unwrap();
        assert!(replies(&out).len() <= 2);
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
fn the_next_program_has_the_picture_that_was_shown() {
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
    assert_eq!(&client.read(shown).unwrap()[..5], "new!\0");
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
    assert_eq!(refused, Some(100 + 4096 - 2));
    client.clunk(100);
    client.walk_as(all, 100, &[]).unwrap();
}

#[test]
fn a_flip_of_a_part_draws_only_that() {
    let mut client = Client::new();
    let [_, _, fbctl] = doubled(&mut client);
    let part = T::Write { fid: fbctl, offset: 0, data: b"flip 0 0 1 1" };
    for tag in 5..8 {
        client.buffers.iter_mut().for_each(|buffer| buffer.0.fill(1));
        assert!(client.send(tag, &part).is_empty());
        assert!(client.frame());
        client.say_shown();
    }
    let drawn = client.buffers[client.shown].0.iter().filter(|&&pixel| pixel != 1).count();
    assert_eq!(drawn, 1);
}
