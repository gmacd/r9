//! The windows, from the lowest to the highest, and the picture of them.

use alloc::boxed::Box;
use alloc::format;
use alloc::string::String;
use alloc::vec::Vec;

use wintext::Terminal;

use crate::area::{Damage, Rect};
use crate::cursor::Shape;
use crate::edges::{Edges, REACH};
use crate::overlay::Overlay;
use crate::{Memory, PIXEL_LEN, Pictures};

/// The most windows there are at once, beside a popup.
pub const WINDOWS_MAX: usize = 24;

/// The most pixels of a window, each way, and how far from the screen's corner one goes.
pub(crate) const SIDE_MAX: i32 = 4096;
const FAR: i32 = 16384;

/// The least pixels of a place that the user gives a window, each way.
pub(crate) const SIDE_MIN: i32 = 8;

/// The bytes that a segment holds at most, for both pictures.
const MEMORY_MAX: usize = 64 * 1024 * 1024;

/// What a segment is a whole number of.
const PAGE: usize = 4096;

/// The columns or the rows of the screen that a popup leaves free at least, for a click that is
/// not in it.
const BESIDE_POPUP: i32 = 40;

/// The pixels around a window's own, and the rows of its title above them.
pub(crate) const BORDER: i32 = 2;
const TITLE: i32 = font::HEIGHT as i32 + 4;

/// How far each new window without a place is from the one before, and the number of
/// them after which they start again.
const STEP: i32 = 40;
const STEPS: u32 = 8;

const BACKGROUND: u32 = 0xff30_4050;
const CURRENT_FRAME: u32 = 0xff40_80d0;
const FRAME: u32 = 0xff70_7880;
const CURRENT_TEXT: u32 = 0xffff_ffff;
const TEXT: u32 = 0xffc8_ccd0;

pub(crate) const ERR_POPUP: &str = "there is a popup already";
pub(crate) const ERR_AREA: &str = "bad size or place for a window";
pub(crate) const ERR_TOOMANY: &str = "too many windows";
pub(crate) const ERR_GONE: &str = "window is gone";
pub(crate) const ERR_NOHIDDEN: &str = "no hidden buffer";
const ERR_HIDDEN: &str = "window is hidden";

/// Where the picture goes: rows of pixels that are written and never read.
pub trait Surface {
    /// Get ready for the next frame, whose rows may be in other memory.
    fn start(&mut self) {}

    /// The row `y`, which is on the screen.
    fn row(&mut self, y: usize) -> &mut [u32];
}

pub(crate) struct Window<P> {
    pub id: u32,
    /// The part of the screen that has the window's pictures.
    pub area: Rect,
    /// Where it was before it filled the screen, until it has another size.
    pub old_area: Option<Rect>,
    /// How often its size has changed.  It wraps around.
    pub sizes: u32,
    pub label: String,
    pub is_hidden: bool,
    /// It has no border and no title, is above all that are not one, and shows no text: until
    /// its program has drawn a picture nothing of it is on the screen.
    pub is_popup: bool,
    terminal: Box<Terminal>,
    /// A program draws, so its pictures are to be seen and not the text.  In a popup it has
    /// drawn one.
    is_drawn: bool,
    pub pictures: P,
    /// The picture that is shown, 0 or 1, and whether `fb` is the other one.
    shown: usize,
    pub double: bool,
}

impl<P: Pictures> Window<P> {
    pub fn pitch(&self) -> usize {
        self.area.width() as usize * PIXEL_LEN
    }

    pub fn picture_len(&self) -> usize {
        self.pitch() * self.area.height() as usize
    }

    /// Where the picture that `fb` is starts in the memory.
    pub fn start(&self) -> usize {
        self.start_of(if self.double { 1 - self.shown } else { self.shown })
    }

    fn start_of(&self, picture: usize) -> usize {
        picture * self.picture_len().next_multiple_of(PAGE)
    }

    /// Whether anything of the window is on the screen, if no other window is above it.
    fn is_seen(&self) -> bool {
        !self.is_hidden && (self.is_drawn || !self.is_popup)
    }

    /// Whether the text is to be seen.
    pub fn shows_text(&self) -> bool {
        !self.is_drawn && !self.is_popup
    }

    pub fn terminal(&self) -> &Terminal {
        &self.terminal
    }

    /// All that the window covers.
    fn outside(&self) -> Rect {
        if self.is_popup {
            return self.area;
        }
        let Rect { left, top, right, bottom } = self.area;
        Rect {
            left: left - BORDER,
            top: top - BORDER - TITLE,
            right: right + BORDER,
            bottom: bottom + BORDER,
        }
    }

    /// Put as much of the picture that is shown as fits in `to`, for a window at `area`.
    fn copy_shown(&self, to: &mut P, area: &Rect) {
        let both = self.area.moved(area.left - self.area.left, area.top - self.area.top).and(area);
        let (len, pitch) = (both.width() as usize * PIXEL_LEN, area.width() as usize * PIXEL_LEN);
        let start = self.start_of(self.shown);
        let mut piece = [0; PAGE];
        for y in 0..both.height() as usize {
            for x in (0..len).step_by(PAGE) {
                let piece = &mut piece[..PAGE.min(len - x)];
                self.pictures.read(start + y * self.pitch() + x, piece);
                to.write(y * pitch + x, piece);
            }
        }
    }

    /// Draw what is in `part`, which is in the window and on the screen.
    fn draw(&self, part: &Rect, is_current: bool, surface: &mut impl Surface) {
        let (frame, text) = if is_current { (CURRENT_FRAME, CURRENT_TEXT) } else { (FRAME, TEXT) };
        for y in part.top..part.bottom {
            let row = surface.row(y as usize);
            let inside = Rect { top: y, bottom: y + 1, ..*part }.and(&self.area);
            if inside.is_empty() {
                let title_y = y - (self.area.top - TITLE + (TITLE - font::HEIGHT as i32) / 2);
                for x in part.left..part.right {
                    let is_text = self.is_title(x - self.area.left, title_y);
                    row[x as usize] = if is_text { text } else { frame };
                }
                continue;
            }
            row[part.left as usize..inside.left as usize].fill(frame);
            let (x, down) = (inside.left - self.area.left, y - self.area.top);
            let to = &mut row[inside.left as usize..inside.right as usize];
            if self.is_drawn {
                let at = down as usize * self.pitch() + x as usize * PIXEL_LEN;
                self.pictures.pixels(self.start_of(self.shown) + at, to);
            } else {
                self.terminal.pixels(x as usize, down as usize, to);
            }
            row[inside.right as usize..part.right as usize].fill(frame);
        }
    }

    /// Whether the title has ink at `x`, `y` from its left end and the top of its text.
    fn is_title(&self, x: i32, y: i32) -> bool {
        let (Ok(x), Ok(y)) = (usize::try_from(x), usize::try_from(y)) else { return false };
        if y >= font::HEIGHT || x >= self.area.width() as usize {
            return false;
        }
        let c = self.label.chars().nth(x / font::WIDTH);
        c.is_some_and(|c| {
            let c = u8::try_from(c).unwrap_or(b'?');
            font::row(c, y) & (0x8000 >> (x % font::WIDTH)) != 0
        })
    }
}

/// The windows on a screen.
pub(crate) struct Desk<M: Memory> {
    screen: Rect,
    memory: M,
    /// The lowest first.
    windows: Vec<Window<M::Pictures>>,
    last_id: u32,
    /// The window that has the keyboard, which is one that can be seen, if any can.
    current: Option<u32>,
    /// What is above the windows, and what the last frame has there.
    overlay: Overlay,
    drawn_overlay: Overlay,
    /// What changed since the last frame, and in it: the buffer that is drawn in is two
    /// frames old.
    damage: Damage,
    last_damage: Damage,
}

impl<M: Memory> Desk<M> {
    pub fn new(memory: M, width: usize, height: usize) -> Desk<M> {
        let screen = Rect::new(0, 0, width as i32, height as i32);
        let mut damage = Damage::default();
        damage.add(screen);
        let last_damage = damage.clone();
        Desk {
            screen,
            memory,
            windows: Vec::new(),
            last_id: 0,
            current: None,
            overlay: Overlay::default(),
            drawn_overlay: Overlay::default(),
            damage,
            last_damage,
        }
    }

    pub fn windows(&self) -> &[Window<M::Pictures>] {
        &self.windows
    }

    pub fn screen(&self) -> Rect {
        self.screen
    }

    pub fn current(&self) -> Option<u32> {
        self.current
    }

    /// The highest window at `x`, `y` of the screen that is not hidden.
    pub fn window_at(&self, x: i32, y: i32) -> Option<&Window<M::Pictures>> {
        self.windows.iter().rfind(|window| !window.is_hidden && window.outside().has(x, y))
    }

    /// Whether the scroll bar of the current window is at `x`, `y`, and no other is above it.
    pub fn has_bar_at(&self, x: i32, y: i32) -> bool {
        self.window_at(x, y).is_some_and(|window| {
            self.current == Some(window.id)
                && window.shows_text()
                && window.area.has(x, y)
                && window.terminal.has_bar_at(x - window.area.left)
        })
    }

    /// The window that the mouse can hold by its edges at `x`, `y`, and which these are.  A window
    /// goes before those below it also just beside it.
    pub fn edges_at(&self, x: i32, y: i32) -> Option<(u32, Edges)> {
        let is_near = |window: &&Window<_>| {
            !window.is_hidden && !window.is_popup && window.outside().grown(REACH).has(x, y)
        };
        let window = self.windows.iter().rfind(is_near)?;
        Some((window.id, Edges::at(&window.outside(), x, y)?))
    }

    /// Where the picture of a window is that fills the screen, with its title and its border.
    pub fn whole(&self) -> Rect {
        let Rect { left, top, right, bottom } = self.screen.grown(-BORDER);
        Rect { left, top: top + TITLE, right, bottom }
    }

    /// Show the mouse at `at`, or not at all.
    pub fn set_cursor(&mut self, at: Option<(i32, i32)>) {
        self.overlay.cursor = at;
    }

    pub fn cursor(&self) -> Option<(i32, i32)> {
        self.overlay.cursor
    }

    /// Show the mouse as `shape`, and `outline` around a part of the screen.
    pub fn set_marks(&mut self, shape: Shape, outline: Option<Rect>) {
        (self.overlay.shape, self.overlay.outline) = (shape, outline);
    }

    /// The number and the label of each hidden window on a line, those made first first.
    pub fn hidden_list(&self) -> String {
        let mut hidden: Vec<_> = self.windows.iter().filter(|window| window.is_hidden).collect();
        hidden.sort_unstable_by_key(|window| window.id);
        hidden.iter().map(|window| format!("{} {}\n", window.id, window.label)).collect()
    }

    /// The number of windows that are no popup, which are the lowest.
    fn count(&self) -> usize {
        self.windows.len() - usize::from(self.windows.last().is_some_and(|last| last.is_popup))
    }

    fn position(&self, id: u32) -> Result<usize, &'static str> {
        self.windows.iter().position(|window| window.id == id).ok_or(ERR_GONE)
    }

    pub fn window(&self, id: u32) -> Result<&Window<M::Pictures>, &'static str> {
        Ok(&self.windows[self.position(id)?])
    }

    fn window_mut(&mut self, id: u32) -> Result<&mut Window<M::Pictures>, &'static str> {
        let at = self.position(id)?;
        Ok(&mut self.windows[at])
    }

    /// Make the window `label`, without text, the highest and the current one, at `area` or a
    /// place of its own, and return its number.
    pub fn make(&mut self, area: Option<Rect>, label: &str) -> Result<u32, &'static str> {
        if self.count() == WINDOWS_MAX {
            return Err(ERR_TOOMANY);
        }
        let area = area.unwrap_or_else(|| {
            let place = (self.last_id % STEPS + 1) as i32 * STEP;
            let (width, height) = (self.screen.width() / 2, self.screen.height() / 2);
            Rect::new(place, place, width.max(1), height.max(1))
        });
        let id = self.add(area, label, false)?;
        self.change_current(Some(id));
        Ok(id)
    }

    /// Make a popup with the label `label`, without a picture, of `size` or one of its own, and
    /// return its number.  Its middle is at `middle`, or as near as it can be with all of it on the
    /// screen.  There is one at a time.
    pub fn make_popup(
        &mut self,
        size: Option<(i32, i32)>,
        middle: (i32, i32),
        label: &str,
    ) -> Result<u32, &'static str> {
        if self.count() < self.windows.len() {
            return Err(ERR_POPUP);
        }
        let (width, height) = (self.screen.width(), self.screen.height());
        let size = size.unwrap_or(((width / 2).max(1), (height / 2).max(1)));
        let (beside, below) = (width - size.0, height - size.1);
        if beside.min(below) < 0 || beside.max(below) < BESIDE_POPUP {
            return Err(ERR_AREA);
        }
        let left = (middle.0 - size.0 / 2).clamp(0, beside);
        let top = (middle.1 - size.1 / 2).clamp(0, below);
        self.add(Rect::new(left, top, size.0, size.1), label, true)
    }

    /// Add a window above all others but a popup.
    fn add(&mut self, area: Rect, label: &str, is_popup: bool) -> Result<u32, &'static str> {
        check_area(&area)?;
        let pictures = self.new_pictures(area)?;
        let terminal = Terminal::new(area.width() as usize, area.height() as usize);
        self.last_id += 1;
        let window = Window {
            id: self.last_id,
            area,
            old_area: None,
            sizes: 0,
            label: label.into(),
            is_hidden: false,
            is_popup,
            terminal: Box::new(terminal),
            is_drawn: false,
            pictures,
            shown: 0,
            double: false,
        };
        if window.is_seen() {
            self.damage(window.outside());
        }
        self.windows.insert(self.count(), window);
        Ok(self.last_id)
    }

    /// Memory for the pictures of a window at `area`, all black.
    fn new_pictures(&mut self, area: Rect) -> Result<M::Pictures, &'static str> {
        let picture = area.width() as usize * PIXEL_LEN * area.height() as usize;
        let len = 2 * picture.next_multiple_of(PAGE);
        if len > MEMORY_MAX { Err(ERR_AREA) } else { self.memory.make(len) }
    }

    /// Make the window `id`, which can be seen, the current one.
    pub fn set_current(&mut self, id: u32) -> Result<(), &'static str> {
        if self.window(id)?.is_hidden {
            return Err(ERR_HIDDEN);
        }
        self.change_current(Some(id));
        Ok(())
    }

    fn change_current(&mut self, current: Option<u32>) {
        if self.current == current {
            return;
        }
        for id in [core::mem::replace(&mut self.current, current), current].into_iter().flatten() {
            if let Ok(outside) = self.window(id).map(Window::outside) {
                self.damage(outside);
            }
        }
    }

    /// When the current window cannot be seen any more, have the highest be the current one.
    fn settle_current(&mut self) {
        let is_seen = |id| self.window(id).is_ok_and(|window| !window.is_hidden);
        if !self.current.is_some_and(is_seen) {
            let top = self.windows[..self.count()].iter().rfind(|window| !window.is_hidden);
            self.change_current(top.map(|window| window.id));
        }
    }

    fn damage(&mut self, area: Rect) {
        self.damage.add(area.and(&self.screen));
    }

    /// Do `change` to the window `id`, and draw it again where it was and is.
    fn change(
        &mut self,
        id: u32,
        change: impl FnOnce(&mut Window<M::Pictures>),
    ) -> Result<(), &'static str> {
        let at = self.position(id)?;
        let window = &mut self.windows[at];
        let before = window.outside();
        change(window);
        let after = window.outside();
        self.damage(before);
        self.damage(after);
        Ok(())
    }

    pub fn remove(&mut self, id: u32) -> Result<(), &'static str> {
        let at = self.position(id)?;
        let window = self.windows.remove(at);
        if window.is_seen() {
            self.damage(window.outside());
        }
        self.settle_current();
        Ok(())
    }

    pub fn move_to(&mut self, id: u32, x: i32, y: i32) -> Result<(), &'static str> {
        if !is_near(x, y) {
            return Err(ERR_AREA);
        }
        self.change(id, |window| {
            window.area = window.area.moved(x - window.area.left, y - window.area.top)
        })
    }

    /// Have the picture of the window `id` be at `area`, and `old_area` be where it was before it
    /// filled the screen, if it does.  With another size it gets other memory, with as much of the
    /// picture that is shown as fits, and its text is wrapped anew.  Return whether that was so.
    pub fn place(
        &mut self,
        id: u32,
        area: Rect,
        old_area: Option<Rect>,
    ) -> Result<bool, &'static str> {
        check_area(&area)?;
        let window = self.window(id)?;
        let is_resized =
            (area.width(), area.height()) != (window.area.width(), window.area.height());
        let new = if is_resized {
            let mut new = self.new_pictures(area)?;
            self.window(id)?.copy_shown(&mut new, &area);
            Some(new)
        } else {
            None
        };
        self.change(id, |window| {
            (window.area, window.old_area) = (area, old_area);
            if let Some(new) = new {
                (window.pictures, window.shown, window.double) = (new, 0, false);
                window.sizes = window.sizes.wrapping_add(1);
                window.terminal.resize(area.width() as usize, area.height() as usize);
                let _ = window.terminal.take_change();
            }
        })?;
        Ok(is_resized)
    }

    pub fn set_hidden(&mut self, id: u32, is_hidden: bool) -> Result<(), &'static str> {
        self.change(id, |window| window.is_hidden = is_hidden)?;
        self.settle_current();
        Ok(())
    }

    pub fn set_label(&mut self, id: u32, label: &str) -> Result<(), &'static str> {
        let window = self.window_mut(id)?;
        window.label = label.into();
        let title = Rect { bottom: window.area.top, ..window.outside() };
        self.damage(title);
        Ok(())
    }

    /// Make the window `id`, which is no popup, the highest beside one, or the lowest.
    pub fn restack(&mut self, id: u32, is_top: bool) -> Result<(), &'static str> {
        let at = self.position(id)?;
        let to = if is_top { self.count() - 1 } else { 0 };
        if at != to {
            let window = self.windows.remove(at);
            self.damage(window.outside());
            self.windows.insert(to, window);
        }
        Ok(())
    }

    /// Give the window `id` other memory, with the picture that is shown.
    pub fn renew(&mut self, id: u32) -> Result<(), &'static str> {
        let mut new = self.new_pictures(self.window(id)?.area)?;
        let window = self.window_mut(id)?;
        window.copy_shown(&mut new, &window.area);
        (window.pictures, window.shown) = (new, 0);
        Ok(())
    }

    /// Have the pictures of the window `id` be seen, or its text.  Those of a popup are seen from
    /// the first one that is drawn from now on, or not at all.
    pub fn set_drawn(&mut self, id: u32, is_drawn: bool) -> Result<(), &'static str> {
        let window = self.window_mut(id)?;
        let is_drawn = is_drawn && !window.is_popup;
        if core::mem::replace(&mut window.is_drawn, is_drawn) != is_drawn {
            self.damage_inside(id, None)?;
        }
        Ok(())
    }

    /// Have `part` of the window `id`, whose picture has changed there, drawn again.  All of it is
    /// when nothing of it was seen before.
    fn show_change(&mut self, id: u32, part: Option<Rect>) -> Result<(), &'static str> {
        let was_drawn = core::mem::replace(&mut self.window_mut(id)?.is_drawn, true);
        self.damage_inside(id, part.filter(|_| was_drawn))
    }

    /// The terminal of the window `id`, for what changes nothing that is to be seen.
    pub fn terminal_mut(&mut self, id: u32) -> Result<&mut Terminal, &'static str> {
        Ok(&mut self.window_mut(id)?.terminal)
    }

    /// Do `change` to the terminal of the window `id`, and draw what it changed.
    pub fn change_terminal<X>(
        &mut self,
        id: u32,
        change: impl FnOnce(&mut Terminal) -> X,
    ) -> Result<X, &'static str> {
        let window = self.window_mut(id)?;
        let done = change(&mut window.terminal);
        let whole = Rect::new(0, 0, window.area.width(), window.area.height());
        if let Some(cells) = window.terminal.take_change()
            && window.shows_text()
        {
            let part = Rect {
                left: (cells.columns.start * font::WIDTH) as i32,
                top: (cells.rows.start * font::HEIGHT) as i32,
                right: (cells.columns.end * font::WIDTH) as i32,
                bottom: (cells.rows.end * font::HEIGHT) as i32,
            };
            self.damage_inside(id, Some(part.and(&whole)))?;
        }
        Ok(done)
    }

    /// Move the view of the text of the window `id` by `rows`, if the text is to be seen.
    pub fn scroll(&mut self, id: u32, rows: isize) -> Result<(), &'static str> {
        if !self.window(id)?.shows_text() {
            return Ok(());
        }
        self.change_terminal(id, |terminal| terminal.scroll(rows))
    }

    /// Have `fb` be the hidden picture of the window `id`, or again the one shown.
    pub fn set_double(&mut self, id: u32, double: bool) -> Result<(), &'static str> {
        let window = self.window_mut(id)?;
        window.double = double;
        if double {
            window.pictures.unname();
        }
        Ok(())
    }

    /// Show the hidden picture of the window `id`, which differs from the one shown in
    /// `part` of the window at most.
    pub fn flip(&mut self, id: u32, part: Option<Rect>) -> Result<(), &'static str> {
        let window = self.window_mut(id)?;
        if !window.double {
            return Err(ERR_NOHIDDEN);
        }
        window.shown = 1 - window.shown;
        self.show_change(id, part)
    }

    /// Write to `fb` of the window `id`, which `offset` is in, and return the bytes that
    /// it had room for.
    pub fn write(&mut self, id: u32, offset: usize, data: &[u8]) -> Result<usize, &'static str> {
        let window = self.window_mut(id)?;
        let len = data.len().min(window.picture_len().saturating_sub(offset));
        if len == 0 {
            return Ok(0);
        }
        window.pictures.write(window.start() + offset, &data[..len]);
        if window.double {
            return Ok(len);
        }
        let (width, pitch) = (window.area.width(), window.pitch());
        let (first, last) = (offset / pitch, (offset + len - 1) / pitch);
        let mut part = Rect::new(0, first as i32, width, (last - first + 1) as i32);
        if first == last {
            part.left = (offset % pitch / PIXEL_LEN) as i32;
            part.right = ((offset + len - 1) % pitch / PIXEL_LEN + 1) as i32;
        }
        self.show_change(id, Some(part))?;
        Ok(len)
    }

    /// Have `part` of what is inside the window `id` drawn again, or all of it.
    fn damage_inside(&mut self, id: u32, part: Option<Rect>) -> Result<(), &'static str> {
        let window = self.window(id)?;
        let area = window.area;
        if !window.is_hidden {
            self.damage(part.map_or(area, |part| part.moved(area.left, area.top)));
        }
        Ok(())
    }

    /// Whether a frame would change the screen.
    pub fn is_damaged(&self) -> bool {
        self.damage.iter().next().is_some() || self.overlay != self.drawn_overlay
    }

    /// Draw what changed in this frame and in the last one.
    pub fn compose(&mut self, surface: &mut impl Surface) {
        surface.start();
        let last = core::mem::replace(&mut self.drawn_overlay, self.overlay);
        if last != self.overlay {
            last.areas().chain(self.overlay.areas()).for_each(|area| self.damage(area));
        }
        let mut both = self.damage.clone();
        both.add_all(&self.last_damage);
        for part in both.iter() {
            self.draw(part, surface);
        }
        self.last_damage = core::mem::take(&mut self.damage);
    }

    /// Draw `part` of the screen, from the highest window that covers it all upwards, and
    /// the overlay on top of them.
    fn draw(&self, part: &Rect, surface: &mut impl Surface) {
        let seen = || self.windows.iter().filter(|window| window.is_seen());
        let covered = seen().rposition_of(|window| window.outside().holds(part));
        if covered.is_none() {
            for y in part.top..part.bottom {
                surface.row(y as usize)[part.left as usize..part.right as usize].fill(BACKGROUND);
            }
        }
        for window in seen().skip(covered.unwrap_or(0)) {
            let part = window.outside().and(part);
            if !part.is_empty() {
                window.draw(&part, self.current == Some(window.id), surface);
            }
        }
        self.overlay.draw(part, surface);
    }
}

/// The last place in an iterator, which need not know its length.
trait LastPosition: Iterator + Sized {
    fn rposition_of(self, is_it: impl Fn(Self::Item) -> bool) -> Option<usize> {
        self.enumerate().filter_map(|(at, item)| is_it(item).then_some(at)).last()
    }
}

impl<I: Iterator> LastPosition for I {}

/// Whether a window can have its picture at `area`.
fn check_area(area: &Rect) -> Result<(), &'static str> {
    let sides = 1..=SIDE_MAX;
    let is_right = sides.contains(&area.width()) && sides.contains(&area.height());
    if is_right && is_near(area.left, area.top) { Ok(()) } else { Err(ERR_AREA) }
}

/// Whether a window can be at `x`, `y`.
fn is_near(x: i32, y: i32) -> bool {
    (-FAR..=FAR).contains(&x) && (-FAR..=FAR).contains(&y)
}
