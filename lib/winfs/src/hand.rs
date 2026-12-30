//! What the mouse does beside being the current window's.  Each takes it from the windows until
//! all buttons are up again, and no window is told of the press:
//!
//! - **A popup** has the mouse for as long as it is there.  A press outside it, after it has
//!   come, removes it, so one whose program hangs is in nobody's way.
//! - **A question**: a read of `sweep` waits until a rectangle was drawn with the right button
//!   down, one of `pick` until a window was clicked with it, and one of `drag` until a window
//!   was moved with it.  Another button gives up, and the read is then empty, as it is when
//!   there is no mouse.  A window that was being moved stays where it is then.  A popup goes
//!   before a question, and a question before a press that is kept for a popup.
//! - **A title or a border** that the right button goes down on moves its window.
//! - **A title** that the left button goes down on raises its window, and moves it once the mouse
//!   has gone [`MOVED`].  Two clicks there within [`DOUBLE_MS`], and nearer than that to each other,
//!   have the window fill the screen, or go back to where it was before.
//! - **An edge or a corner** goes with the left or the middle button, by which it can be held also a
//!   little beside the window.  The window stays until the button is up.  Another button gives up,
//!   and so does another size that the window gets meanwhile.
//! - **A script**: when the middle or the right button goes down where no program reads the
//!   mouse, a read of the private file `start` says which button, the number of the press, and
//!   which window.  What the mouse does from the press on is kept for [`KEEP_MS`], and is
//!   given to the popup that comes by then, unless that has the number of another press.  It
//!   is dropped when the time is over, when a question is asked, and when `none` is written to
//!   `start`.  While that question waits, a popup with the number of the press cannot come.
//!   The middle one starts none beside all windows, where no text is.
//!   In a window the right button with the Shift key counts as the middle one, for a mouse that
//!   has none.  In the scroll bar of the current window no script is started.
//!
//! No timer is needed for that: only a request can tell whether the time is over, so it is
//! enough to look at the clock at each.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use input::{Mouse, Pointer};

use crate::Memory;
use crate::area::Rect;
use crate::cursor::Shape;
use crate::desk::{Desk, SIDE_MIN};
use crate::edges::Edges;
use crate::inputs::{Inputs, Reply};

/// How long the mouse's messages are kept for a popup, in milliseconds.
pub(crate) const KEEP_MS: u32 = 2000;

/// The most milliseconds between the presses of two clicks that are one.
pub(crate) const DOUBLE_MS: u32 = 500;

/// How far the mouse goes, in pixels one way, before the left or the middle button moves
/// something.  In a click the hand may tremble.
const MOVED: u32 = 4;

pub(crate) const LEFT: u32 = 1;
pub(crate) const MIDDLE: u32 = 2;
pub(crate) const RIGHT: u32 = 4;

const ERR_INUSE: &str = "file in use";
const ERR_READING: &str = "a read of the file waits already";
const ERR_CLOSED: &str = "file was closed";
const ERR_PRESS: &str = "popup is not for the last press";
const ERR_BADARG: &str = "bad argument";

/// A file whose read waits for what the user does with the mouse.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub(crate) enum Question {
    Sweep,
    Pick,
    Drag,
}

const QUESTIONS: [Question; 3] = [Question::Sweep, Question::Pick, Question::Drag];

struct Read {
    tag: u16,
    offset: u64,
    count: usize,
}

/// What there is of a question.  One opening of its file is for one answer.
#[derive(Default)]
struct Asked {
    is_open: bool,
    read: Option<Read>,
    answer: Option<String>,
}

/// What has the mouse.
enum Grip {
    /// A window, or nobody.
    Free,
    /// Nobody, until all buttons are up.
    Spent,
    /// The popup `window`.  Until its program opens `mouse`, what that will read is in `unread`.
    Popup { window: u32, unread: Option<Box<Mouse>> },
    /// The popup that a script may make, for the press `number` at `at`, of which `start` says
    /// `text`.
    Kept { number: u32, at: (i32, i32), since: u32, text: String, is_told: bool, kept: Box<Mouse> },
    /// A window or its edges.
    Held(Hold),
    /// The rectangle from this place on.
    Sweep((i32, i32)),
    /// A click in this window.
    Pick(u32),
}

/// A press on the title or on the text of a window, which nothing else has followed yet.
#[derive(Clone, Copy)]
pub(crate) struct Click {
    pub window: u32,
    pub at: (i32, i32),
    pub ms: u32,
}

impl Click {
    /// Whether this and `last`, which was before it, are two clicks that are one.
    pub fn is_second(&self, last: &Click) -> bool {
        self.window == last.window
            && self.ms.wrapping_sub(last.ms) < DOUBLE_MS
            && distance(self.at, last.at) < MOVED
    }
}

/// How far `at` is from `from`, in pixels one way.
fn distance(at: (i32, i32), from: (i32, i32)) -> u32 {
    at.0.abs_diff(from.0).max(at.1.abs_diff(from.1))
}

/// A window that a button holds until it is up.
#[derive(Clone, Copy)]
struct Hold {
    window: u32,
    button: u32,
    /// Where the button went down.
    from: (i32, i32),
    /// The edges that are held, or none when all of the window is.
    edges: Option<Edges>,
    /// Where the corner of the window was from there.
    offset: (i32, i32),
    /// The mouse has gone far enough to move it.
    is_moved: bool,
    /// It is to answer a question.
    is_asked: bool,
}

impl Hold {
    /// Where the window would be with its edges at the mouse, which is at `at`.
    fn area<M: Memory>(&self, desk: &Desk<M>, at: (i32, i32)) -> Option<Rect> {
        let edges = self.edges.filter(|_| self.is_moved)?;
        let area = desk.window(self.window).ok()?.area;
        Some(edges.moved(&area, (at.0 - self.from.0, at.1 - self.from.1)))
    }
}

/// What is left to do with what the mouse did.
#[derive(PartialEq, Eq, Debug)]
pub(crate) enum Rest {
    Nothing,
    /// It is for the windows.
    Windows,
    /// This popup is to be removed.
    Remove(u32),
    /// This window is to be the highest and the current one.
    Raise(u32),
    /// This window gets this place.
    Place(u32, Rect),
    /// This window is to fill the screen, or to go back.
    Toggle(u32),
}

pub(crate) struct Hand {
    /// The mouse, and whether there is one.
    now: Pointer,
    has_mouse: bool,
    time: u32,
    grip: Grip,
    asked: [Asked; QUESTIONS.len()],
    /// The question that is asked now.
    asking: Option<Question>,
    /// Whether scripts can be started, and the tag of the read that waits for one.
    has_starter: bool,
    starter: Option<u16>,
    /// The number of the last press that a script is for.
    last_press: u32,
    /// The number of the last press that was dropped for a question.
    dropped: Option<u32>,
    /// The last click on a title.
    clicked: Option<Click>,
}

impl Hand {
    pub fn new() -> Hand {
        Hand {
            now: Pointer::default(),
            has_mouse: false,
            time: 0,
            grip: Grip::Free,
            asked: Default::default(),
            asking: None,
            has_starter: false,
            starter: None,
            last_press: 0,
            dropped: None,
            clicked: None,
        }
    }

    /// Have it be `time`, in milliseconds.
    pub fn set_time(&mut self, time: u32) {
        self.time = time;
        if let Grip::Kept { since, .. } = self.grip
            && time.wrapping_sub(since) >= KEEP_MS
        {
            self.let_go();
        }
    }

    /// Leave the mouse to the windows, from when all buttons are up.
    fn let_go(&mut self) {
        self.grip = if self.now.held() == 0 { Grip::Free } else { Grip::Spent };
    }

    /// Whether there is a mouse, and the windows have it.
    pub fn is_free(&self) -> bool {
        self.has_mouse && matches!(self.grip, Grip::Free) && self.asking.is_none()
    }

    pub fn start_mouse(&mut self) {
        self.has_mouse = true;
    }

    /// There is no mouse any more, so nobody can answer a question.
    pub fn end_mouse(&mut self, mut reply: impl FnMut(Reply)) {
        self.has_mouse = false;
        if !matches!(self.grip, Grip::Popup { .. }) {
            self.let_go();
        }
        while let Some(question) = self.asking {
            self.answer(question, String::new(), &mut reply);
        }
    }

    /// Have the mouse be as `now` says, which is on the screen.
    pub fn point<M: Memory>(
        &mut self,
        now: Pointer,
        desk: &mut Desk<M>,
        inputs: &mut Inputs,
        mut reply: impl FnMut(Reply),
    ) -> Rest {
        let is_press = self.now.held() == 0 && now.held() != 0;
        let clicked = self.clicked.take_if(|_| is_press);
        self.now = now;
        let (at, held) = ((now.x, now.y), now.held());
        let mut rest = Rest::Nothing;
        let mut reader = None;
        match &mut self.grip {
            Grip::Free if !is_press && self.asking.is_none() => return Rest::Windows,
            Grip::Free if !is_press => {}
            Grip::Free => match self.grasp(desk, inputs) {
                Some(grip) => {
                    if let Grip::Held(hold) = grip
                        && hold.button != RIGHT
                    {
                        rest = Rest::Raise(hold.window);
                        let click = Click { window: hold.window, at, ms: now.ms };
                        self.clicked = hold.edges.is_none().then_some(click);
                    }
                    self.grip = grip;
                    if let (Some(click), Some(last)) = (self.clicked, clicked)
                        && click.is_second(&last)
                    {
                        (self.grip, self.clicked) = (Grip::Spent, None);
                        rest = Rest::Toggle(click.window);
                    }
                }
                None if self.asking.is_none() => return Rest::Windows,
                None => {
                    self.grip = Grip::Spent;
                    self.give_up(&mut reply);
                }
            },
            Grip::Spent => {}
            Grip::Popup { window, unread } => {
                let is_in = desk.window(*window).is_ok_and(|popup| popup.area.has(at.0, at.1));
                if is_press && !is_in {
                    rest = Rest::Remove(*window);
                } else if let Some(unread) = unread {
                    unread.put(now);
                } else {
                    reader = Some(*window);
                }
            }
            Grip::Kept { kept, .. } => kept.put(now),
            Grip::Sweep(_) | Grip::Pick(_) | Grip::Held(Hold { is_asked: true, .. })
                if held & !RIGHT != 0 =>
            {
                self.grip = Grip::Spent;
                self.give_up(&mut reply);
            }
            Grip::Held(hold) => {
                hold.is_moved |= distance(at, hold.from) >= MOVED;
                let Hold { window, button, edges, offset, is_moved, is_asked, .. } = *hold;
                let area = hold.area(desk, at);
                if is_moved || held & !button != 0 {
                    self.clicked = None;
                }
                if edges.is_none() && is_moved {
                    let _ = desk.move_to(window, at.0 + offset.0, at.1 + offset.1);
                }
                if edges.is_some() && held & !button != 0 {
                    self.grip = Grip::Spent;
                } else if held & button == 0 {
                    self.let_go();
                    if is_asked {
                        self.answer(Question::Drag, format!("{window}\n"), &mut reply);
                    } else if let Some(area) = area
                        && desk.window(window).is_ok_and(|window| window.area != area)
                    {
                        rest = Rest::Place(window, area);
                    }
                }
            }
            &mut Grip::Sweep(from) if held == 0 => {
                self.grip = Grip::Free;
                let Rect { left, top, .. } = Rect::between(from, at);
                let (width, height) = ((from.0 - at.0).abs() + 1, (from.1 - at.1).abs() + 1);
                if width.min(height) >= SIDE_MIN {
                    let text = format!("{left} {top} {width} {height}\n");
                    self.answer(Question::Sweep, text, &mut reply);
                }
            }
            &mut Grip::Pick(window) if held == 0 => {
                self.grip = Grip::Free;
                if desk.window_at(at.0, at.1).is_some_and(|hit| hit.id == window) {
                    self.answer(Question::Pick, format!("{window}\n"), &mut reply);
                }
            }
            Grip::Sweep(_) | Grip::Pick(_) => {}
        }
        if held == 0 && matches!(self.grip, Grip::Spent) {
            self.grip = Grip::Free;
        }
        inputs.point(now, reader, |id| desk.window(id).ok().map(|window| window.area));
        rest
    }

    /// What the press that just came takes the mouse for, if it is for none of the windows and
    /// gives no question up.
    fn grasp<M: Memory>(&mut self, desk: &Desk<M>, inputs: &Inputs) -> Option<Grip> {
        let Pointer { x, y, .. } = self.now;
        let hit = desk.window_at(x, y);
        let held = self.now.held();
        let hold = |window, edges, corner: (i32, i32)| {
            Grip::Held(Hold {
                window,
                button: held,
                from: (x, y),
                edges,
                offset: (corner.0 - x, corner.1 - y),
                is_moved: held == RIGHT,
                is_asked: self.asking.is_some(),
            })
        };
        if let LEFT | MIDDLE = held
            && self.asking.is_none()
            && let Some((window, edges)) = desk.edges_at(x, y)
        {
            return Some(hold(window, Some(edges), (x, y)));
        }
        let button = match held {
            RIGHT => 3,
            MIDDLE => 2,
            LEFT if self.asking.is_none() => {
                let hit = hit.filter(|hit| !hit.area.has(x, y))?;
                return Some(hold(hit.id, None, (hit.area.left, hit.area.top)));
            }
            _ => return None,
        };
        match self.asking {
            Some(_) if button != 3 => return None,
            Some(Question::Sweep) => return Some(Grip::Sweep((x, y))),
            Some(Question::Pick) => return Some(hit.map_or(Grip::Spent, |hit| Grip::Pick(hit.id))),
            Some(Question::Drag) if hit.is_none() => return Some(Grip::Spent),
            Some(Question::Drag) | None => {}
        }
        if let Some(hit) = hit
            && (self.asking.is_some() || !hit.area.has(x, y))
        {
            return (button == 3).then(|| hold(hit.id, None, (hit.area.left, hit.area.top)));
        }
        if desk.has_bar_at(x, y) && !hit.is_some_and(|hit| inputs.has_mouse_open(hit.id)) {
            return None;
        }
        let button = if hit.is_some() && inputs.has_shift() { 2 } else { button };
        if button == 2 && hit.is_none() {
            return None;
        }
        if !self.has_starter || hit.is_some_and(|hit| inputs.has_mouse_open(hit.id)) {
            return None;
        }
        self.last_press = self.last_press.wrapping_add(1);
        let number = self.last_press;
        let text = match hit {
            Some(hit) => format!("{button} {number} {}\n", hit.id),
            None => format!("{button} {number}\n"),
        };
        let mut kept = new_queue(Pointer { buttons: 0, ..self.now });
        kept.put(self.now);
        Some(Grip::Kept { number, at: (x, y), since: self.time, text, is_told: false, kept })
    }

    /// Where the press was that a popup is for, if it is for one.  Its middle goes there, so that
    /// a quick click is in it wherever the mouse is by then.  While a press is kept, a popup
    /// with the `number` of another is an error: a script whose time is over must not get what
    /// is for the next.  So is one for a press that was dropped for the question that waits.
    pub fn press_place(&self, number: Option<u32>) -> Result<Option<(i32, i32)>, &'static str> {
        match self.grip {
            Grip::Kept { number: kept, .. } if number.is_some_and(|n| n != kept) => Err(ERR_PRESS),
            Grip::Kept { at, .. } => Ok(Some(at)),
            _ if self.asking.is_some() && number.is_some() && number == self.dropped => {
                Err(ERR_PRESS)
            }
            _ => Ok(None),
        }
    }

    /// Give the mouse to the popup `window`, which is new.
    pub fn start_popup(&mut self, window: u32, inputs: &mut Inputs) {
        let kept = match core::mem::replace(&mut self.grip, Grip::Free) {
            Grip::Kept { kept, .. } => kept,
            _ => {
                inputs.free_mouse();
                new_queue(self.now)
            }
        };
        self.grip = Grip::Popup { window, unread: Some(kept) };
    }

    /// A program has opened `mouse` of `window`, whose picture is at `area`.
    pub fn open_mouse(&mut self, window: u32, area: Rect, inputs: &mut Inputs) {
        if let Grip::Popup { window: popup, unread } = &mut self.grip
            && *popup == window
            && let Some(mut unread) = unread.take()
        {
            inputs.give_mouse(window, area, &mut unread);
        }
    }

    /// The window `window` is gone or hidden.
    pub fn forget(&mut self, window: u32) {
        self.clicked.take_if(|click| click.window == window);
        match self.grip {
            Grip::Popup { window: id, .. }
            | Grip::Held(Hold { window: id, .. })
            | Grip::Pick(id)
                if id == window =>
            {
                self.let_go()
            }
            _ => {}
        }
    }

    /// The window `window` has another size, so its edges are not where they were held.
    pub fn forget_edges(&mut self, window: u32) {
        if let Grip::Held(Hold { window: id, edges: Some(_), .. }) = self.grip
            && id == window
        {
            self.let_go();
        }
    }

    pub fn open(&mut self, question: Question) -> Result<(), &'static str> {
        let asked = &mut self.asked[question as usize];
        if asked.is_open {
            return Err(ERR_INUSE);
        }
        *asked = Asked { is_open: true, ..Asked::default() };
        Ok(())
    }

    pub fn close(&mut self, question: Question, mut reply: impl FnMut(Reply)) {
        if let Some(read) = &self.asked[question as usize].read {
            reply((read.tag, Err(ERR_CLOSED)));
        }
        self.stop_asking(question);
        self.asked[question as usize] = Asked::default();
    }

    /// Put up to `count` bytes of the answer to `question` from `offset` on in `data`, and
    /// return true, or have the read, whose tag is `tag`, wait for it.
    pub fn read(
        &mut self,
        question: Question,
        tag: u16,
        offset: u64,
        count: usize,
        data: &mut Vec<u8>,
    ) -> Result<bool, &'static str> {
        let asked = &mut self.asked[question as usize];
        if asked.read.is_some() {
            return Err(ERR_READING);
        }
        if count == 0 {
            return Ok(true);
        }
        if !self.has_mouse {
            asked.answer.get_or_insert_default();
        }
        if let Some(answer) = &asked.answer {
            data.extend_from_slice(part(answer, offset, count));
            return Ok(true);
        }
        asked.read = Some(Read { tag, offset, count });
        self.asking.get_or_insert(question);
        if let Grip::Kept { number, .. } = self.grip {
            self.dropped = Some(number);
            self.let_go();
        }
        Ok(false)
    }

    /// Answer the question that is asked with nothing.
    fn give_up(&mut self, reply: &mut impl FnMut(Reply)) {
        if let Some(question) = self.asking {
            self.answer(question, String::new(), reply);
        }
    }

    fn answer(&mut self, question: Question, answer: String, reply: &mut impl FnMut(Reply)) {
        if let Some(Read { tag, offset, count }) = self.stop_asking(question) {
            reply((tag, Ok(part(&answer, offset, count))));
        }
        self.asked[question as usize].answer = Some(answer);
    }

    /// Have no read of `question` wait, and return the one that did.  If another question
    /// waits it is asked next.
    fn stop_asking(&mut self, question: Question) -> Option<Read> {
        let read = self.asked[question as usize].read.take();
        if self.asking == Some(question) {
            let is_waiting = |other: &Question| self.asked[*other as usize].read.is_some();
            self.asking = QUESTIONS.into_iter().find(is_waiting);
            if let Grip::Sweep(_) | Grip::Pick(_) | Grip::Held(Hold { is_asked: true, .. }) =
                self.grip
            {
                self.let_go();
            }
        }
        read
    }

    /// Forget the read with `tag`, if it waits here.
    pub fn flush(&mut self, tag: u16) {
        self.starter.take_if(|starter| *starter == tag);
        for question in QUESTIONS {
            let read = &self.asked[question as usize].read;
            if read.as_ref().is_some_and(|read| read.tag == tag) {
                self.stop_asking(question);
            }
        }
    }

    /// Forget all reads.
    pub fn forget_reads(&mut self) {
        self.starter = None;
        for question in QUESTIONS {
            self.stop_asking(question);
        }
    }

    pub fn open_start(&mut self) -> Result<(), &'static str> {
        if self.has_starter {
            return Err(ERR_INUSE);
        }
        self.has_starter = true;
        Ok(())
    }

    /// Nobody starts scripts any more.
    pub fn close_start(&mut self, mut reply: impl FnMut(Reply)) {
        self.has_starter = false;
        if let Some(tag) = self.starter.take() {
            reply((tag, Err(ERR_CLOSED)));
        }
        if matches!(self.grip, Grip::Kept { .. }) {
            self.let_go();
        }
    }

    /// Have the read of `start` with `tag` wait for the next script.
    pub fn read_start(&mut self, tag: u16) -> Result<(), &'static str> {
        if self.starter.is_some() {
            return Err(ERR_READING);
        }
        self.starter = Some(tag);
        Ok(())
    }

    /// Take what the starter says: no popup comes for the last press that it was told of.
    pub fn write_start(&mut self, message: &[u8]) -> Result<(), &'static str> {
        if message.trim_ascii_end() != b"none" {
            return Err(ERR_BADARG);
        }
        if let Grip::Kept { is_told: true, .. } = self.grip {
            self.let_go();
        }
        Ok(())
    }

    /// Tell the starter of a press that a script is for, and show what the mouse is used for.
    pub fn settle<M: Memory>(&mut self, desk: &mut Desk<M>, mut reply: impl FnMut(Reply)) {
        if let Grip::Kept { text, is_told: is_told @ false, .. } = &mut self.grip
            && let Some(tag) = self.starter.take()
        {
            *is_told = true;
            reply((tag, Ok(text.as_bytes())));
        }
        let is_cross = self.asking.is_some() && !matches!(self.grip, Grip::Popup { .. });
        let at = (self.now.x, self.now.y);
        let outline = match &self.grip {
            Grip::Sweep(from) => Some(Rect::between(*from, at)),
            Grip::Held(hold) => hold.area(desk, at),
            _ => None,
        };
        desk.set_marks(if is_cross { Shape::Cross } else { Shape::Arrow }, outline);
    }
}

/// A queue that keeps what a mouse that is as `now` says does next.
fn new_queue(now: Pointer) -> Box<Mouse> {
    let mut queue = Box::<Mouse>::default();
    queue.put(now);
    let _ = queue.open();
    queue
}

/// Up to `count` bytes of `text` from `offset` on.
pub(crate) fn part(text: &str, offset: u64, count: usize) -> &[u8] {
    let start = usize::try_from(offset).unwrap_or(usize::MAX).min(text.len());
    &text.as_bytes()[start..text.len().min(start.saturating_add(count))]
}
