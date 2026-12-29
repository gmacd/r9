//! The columns and windows, and where they are on the screen.
//!
//! The screen has a tag at the top and under it the columns, side by side.  A column has a tag
//! and under it its windows, and a window has its tag above its body.  A tag has as many rows
//! as its text needs, but no more than a third of what it is in.  All that together covers the
//! screen, and no two parts have a pixel in common.
//!
//! Tags have a box at the left.  That of a window is filled when it has changes that aren't
//! saved, that of a column when windows of it are out of sight, and the one at the top is
//! only there when columns are.
//!
//! A window is out of sight when another has the column for itself, or when the tags of all
//! have no room.  Columns are when their least widths haven't.

use alloc::vec::Vec;

use edittext::NoMemory;
use font::{HEIGHT, WIDTH};

use crate::area::{Damage, Rect};
use crate::editor::{ColumnId, Error, TextId, WindowId, copied};
use crate::look::{self, BODY, MARGIN, RULE, TAG};
use crate::pane::Pane;
use crate::strip::Strip;
use crate::tag;
use crate::view::{BAR, Button, Surface};

/// The bytes that the history of a body and of a tag may have.  A body has [`TEXTS`] times its
/// length at first besides, so that all of it can be replaced and that undone.
const BODY_HISTORY: usize = 8 << 20;
const TAG_HISTORY: usize = 64 << 10;
const TEXTS: usize = 2;

/// The least width of a column.
const COLUMN_LEAST: i32 = MARGIN + 10 * WIDTH as i32;

/// The rows that a window grows by at a click, and those that it keeps at least when a new one
/// gets the blank rows under its text.
const FEW_ROWS: i32 = 5;

const ROW: i32 = HEIGHT as i32;

pub struct Window {
    pub id: WindowId,
    pub tag: Pane,
    pub body: Pane,
    pub area: Rect,
    is_marked: bool,
    /// Whether the text is to be saved.  When it is, no name that the window gets changes that.
    pub is_kept: bool,
    /// The name that it was opened or saved with last.
    file: Vec<u8>,
}

pub struct Column {
    pub id: ColumnId,
    pub tag: Pane,
    pub windows: Strip<Window>,
    pub area: Rect,
    /// The tag with its margin and the rule above it.
    pub head: Rect,
    /// What is under the tag when there are no windows.
    blank: Rect,
    is_marked: bool,
}

pub struct Desk {
    width: i32,
    height: i32,
    pub tag: Pane,
    pub columns: Strip<Column>,
    is_marked: bool,
    /// Whether something may have to be at another place.
    is_loose: bool,
    /// What changed since the last picture, and in it: the picture that is drawn in is two old.
    damage: Damage,
    last_damage: Damage,
    /// What is said over the end of the tag at the top.
    pub notice: Option<Pane>,
}

/// What has a box.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Boxed {
    Screen,
    Column(ColumnId),
    Window(WindowId),
}

/// What is at a point of the screen.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub enum Hit {
    Text(TextId),
    /// The scroll bar of a body.
    Bar(WindowId),
    Box(Boxed),
    Nothing,
}

impl Window {
    pub fn new(id: WindowId, name: &[u8], bytes: Vec<u8>) -> Result<Window, NoMemory> {
        let mut tag = Pane::new(tag::new(name)?, TAG, TAG_HISTORY)?;
        tag.set_fixed(name.len());
        let history = bytes.len().saturating_mul(TEXTS).saturating_add(BODY_HISTORY);
        let body = Pane::new(bytes, BODY, history)?;
        let (area, is_kept) = (Rect::default(), tag::is_kept(name));
        let file = copied([name, b""])?;
        Ok(Window { id, tag, body, area, is_marked: false, is_kept, file })
    }

    /// Have the text be one to be saved when the name is that of one.
    fn keep_named(&mut self) {
        let end = tag::name_end(&self.tag);
        self.is_kept = self.is_kept || tag::is_kept(self.tag.text_mut().bytes(0..end));
    }

    /// Take the name that the window has for that of its text.  Without memory for it the text
    /// has none.
    pub fn keep_name(&mut self) {
        let end = tag::name_end(&self.tag);
        self.file = copied(self.tag.text().slices(0..end)).unwrap_or_default();
    }

    /// Whether there are changes that would be lost with the window.
    pub fn is_unsaved(&self) -> bool {
        self.is_kept && self.body.text().is_changed()
    }

    /// Be in `area`, with the first `head` rows of it for the tag and its rule.
    fn lay(&mut self, area: Rect, head: i32, damage: &mut Damage) -> Result<(), NoMemory> {
        let top = area.bottom.min(area.top + RULE);
        let bottom = area.bottom.min(area.top + head);
        let tag = divided(Rect { top, bottom, ..area }).1;
        if (self.area, self.tag.area()) != (area, tag) {
            damage.add(area);
        }
        self.area = area;
        let result = self.tag.fit(tag);
        result.and(self.body.fit(Rect { top: bottom, ..area }))
    }

    fn draw(&self, part: &Rect, surface: &mut impl Surface) {
        if !self.area.and(part).is_empty() {
            let head = Rect { bottom: self.body.area().top, ..self.area };
            draw_head(head, &self.tag, self.is_marked, part, surface);
            draw_pane(&self.body, part, surface);
        }
    }
}

impl Column {
    pub fn new(id: ColumnId, text: &[u8]) -> Result<Column, NoMemory> {
        let (area, head, blank) = Default::default();
        let tag = Pane::new(copied([text, b""])?, TAG, TAG_HISTORY)?;
        Ok(Column { id, tag, windows: Strip::new(), area, head, blank, is_marked: false })
    }

    fn lay(&mut self, area: Rect, damage: &mut Damage) -> Result<(), NoMemory> {
        let mut set = |held: &mut Rect, area: Rect| {
            if core::mem::replace(held, area) != area {
                damage.add(area);
            }
        };
        set(&mut self.area, area);
        let left = if area.left > 0 { area.left + RULE } else { area.left };
        let inner = Rect { left: left.min(area.right), ..area };
        let width = inner.width().saturating_sub(MARGIN as usize);
        let head_rows =
            |tag: &Pane, height: usize| RULE + tag.rows_needed(width, most(height)) as i32 * ROW;
        let bottom = area.bottom.min(area.top + head_rows(&self.tag, area.height()));
        set(&mut self.head, Rect { bottom, ..inner });
        let region = Rect { top: bottom, ..inner };
        set(&mut self.blank, if self.windows.is_empty() { region } else { Rect::default() });

        let top = bottom.min(area.top + RULE);
        let mut result = self.tag.fit(divided(Rect { top, ..self.head }).1);
        for slot in self.windows.slots_mut() {
            slot.least = head_rows(&slot.thing.tag, region.height());
        }
        self.windows.fit(region.height() as i32);
        self.windows.for_each(|place, slot| {
            let area = place.map_or(Rect::default(), |place| Rect {
                top: region.top + place.start,
                bottom: region.top + place.end,
                ..region
            });
            result = result.and(slot.thing.lay(area, slot.least, damage));
        });
        result
    }

    fn draw(&self, part: &Rect, surface: &mut impl Surface) {
        if !self.area.and(part).is_empty() {
            look::draw_rule(Rect { right: self.head.left, ..self.area }, part, surface);
            draw_head(self.head, &self.tag, self.is_marked, part, surface);
            look::draw_blank(self.blank, part, surface);
            self.windows.iter().for_each(|window| window.draw(part, surface));
        }
    }

    /// Put `window` in where there is most room: the blank rows under a text, or the lower
    /// half of a window.
    fn add(&mut self, window: Window) {
        self.windows.divide(window, RULE + ROW, |slot| {
            let body = &slot.thing.body;
            let rows = body.area().height() / HEIGHT;
            let used = body.view().rows_needed(body.text(), body.area().width(), rows) as i32;
            let blank = slot.size - slot.least - used.max(FEW_ROWS) * ROW;
            blank.max(slot.size / 2)
        });
    }
}

impl Desk {
    pub fn new(text: &[u8]) -> Result<Desk, NoMemory> {
        Ok(Desk {
            width: 0,
            height: 0,
            tag: Pane::new(copied([text, b""])?, TAG, TAG_HISTORY)?,
            columns: Strip::new(),
            is_marked: false,
            is_loose: true,
            damage: Damage::default(),
            last_damage: Damage::default(),
            notice: None,
        })
    }

    pub fn resize(&mut self, width: usize, height: usize) {
        [self.width, self.height] = [width, height].map(|side| side.min(look::SIDE_MAX) as i32);
        self.damage = Damage::default();
        self.damage.add(self.screen());
        self.last_damage = self.damage;
        self.is_loose = true;
    }

    pub fn screen(&self) -> Rect {
        Rect { left: 0, top: 0, right: self.width, bottom: self.height }
    }

    /// The tag at the top with its margin.
    fn head(&self) -> Rect {
        Rect { bottom: self.tag.area().bottom, ..self.screen() }
    }

    fn under_head(&self) -> Rect {
        Rect { top: self.tag.area().bottom, ..self.screen() }
    }

    pub fn windows(&self) -> impl Iterator<Item = &Window> {
        self.columns.iter().flat_map(|column| column.windows.iter())
    }

    pub fn windows_mut(&mut self) -> impl Iterator<Item = &mut Window> {
        self.columns.iter_mut().flat_map(|column| column.windows.iter_mut())
    }

    fn panes_mut(&mut self) -> impl Iterator<Item = &mut Pane> {
        let of_columns = self.columns.iter_mut().flat_map(|column| {
            let of_windows = column.windows.iter_mut().flat_map(|w| [&mut w.tag, &mut w.body]);
            core::iter::once(&mut column.tag).chain(of_windows)
        });
        core::iter::once(&mut self.tag).chain(of_columns)
    }

    pub fn find_column(&self, id: ColumnId) -> Result<usize, Error> {
        self.columns.iter().position(|column| column.id == id).ok_or(Error::Gone)
    }

    /// The number of the column that a window is in, and its own there.
    fn find(&self, id: WindowId) -> Result<(usize, usize), Error> {
        let mut columns = self.columns.iter().enumerate();
        let place = columns.find_map(|(at, column)| {
            Some((at, column.windows.iter().position(|window| window.id == id)?))
        });
        place.ok_or(Error::Gone)
    }

    pub fn window(&self, id: WindowId) -> Result<&Window, Error> {
        let (column, at) = self.find(id)?;
        Ok(self.columns.get(column).windows.get(at))
    }

    pub fn window_mut(&mut self, id: WindowId) -> Result<&mut Window, Error> {
        let (column, at) = self.find(id)?;
        Ok(self.columns.get_mut(column).windows.get_mut(at))
    }

    pub fn pane(&self, id: TextId) -> Result<&Pane, Error> {
        Ok(match id {
            TextId::Screen => &self.tag,
            TextId::Column(id) => &self.columns.get(self.find_column(id)?).tag,
            TextId::Tag(id) => &self.window(id)?.tag,
            TextId::Body(id) => &self.window(id)?.body,
        })
    }

    pub fn pane_mut(&mut self, id: TextId) -> Result<&mut Pane, Error> {
        Ok(match id {
            TextId::Screen => &mut self.tag,
            TextId::Column(id) => {
                let at = self.find_column(id)?;
                &mut self.columns.get_mut(at).tag
            }
            TextId::Tag(id) => &mut self.window_mut(id)?.tag,
            TextId::Body(id) => &mut self.window_mut(id)?.body,
        })
    }

    /// The column that a text is in.
    pub fn column_of(&self, id: TextId) -> Option<ColumnId> {
        match id {
            TextId::Screen => None,
            TextId::Column(id) => Some(id),
            TextId::Tag(id) | TextId::Body(id) => Some(self.columns.get(self.find(id).ok()?.0).id),
        }
    }

    /// Have the text be in sight after the next [`settle`](Desk::settle), if there is room at
    /// all.
    pub fn reveal(&mut self, id: TextId) {
        if let TextId::Tag(id) | TextId::Body(id) = id
            && let Ok((column, at)) = self.find(id)
        {
            self.columns.get_mut(column).windows.want(at);
        }
        if let Some(at) = self.column_of(id).and_then(|id| self.find_column(id).ok()) {
            self.columns.want(at);
        }
        self.is_loose = true;
    }

    /// What is at a point of the screen.
    pub fn hit(&self, x: i32, y: i32) -> Hit {
        let of_tag = |tag: &Pane, id, boxed| match tag.area() {
            area if area.has(x, y) => Some(Hit::Text(id)),
            area if Rect { left: area.left - MARGIN, ..area }.has(x, y) => Some(Hit::Box(boxed)),
            _ => None,
        };
        let of_window = |window: &Window| match window.body.area() {
            area if !area.has(x, y) => {
                of_tag(&window.tag, TextId::Tag(window.id), Boxed::Window(window.id))
            }
            area if x < area.left + BAR as i32 => Some(Hit::Bar(window.id)),
            _ => Some(Hit::Text(TextId::Body(window.id))),
        };
        let of_column = |column: &Column| {
            of_tag(&column.tag, TextId::Column(column.id), Boxed::Column(column.id))
                .or_else(|| column.windows.iter().find_map(of_window))
        };
        of_tag(&self.tag, TextId::Screen, Boxed::Screen)
            .or_else(|| self.columns.iter().find_map(of_column))
            .unwrap_or(Hit::Nothing)
    }

    /// Put a new column in, next to the widest, which gives half of its width.
    pub fn add_column(&mut self, column: Column) -> Result<(), NoMemory> {
        self.columns.reserve()?;
        self.columns.divide(column, COLUMN_LEAST, |slot| slot.size / 2);
        self.is_loose = true;
        Ok(())
    }

    /// Put a new window in the column with the number `column`.
    pub fn add_window(&mut self, column: usize, window: Window) -> Result<(), NoMemory> {
        let column = self.columns.get_mut(column);
        column.windows.reserve()?;
        let id = window.id;
        column.add(window);
        self.reveal(TextId::Body(id));
        Ok(())
    }

    pub fn remove_window(&mut self, id: WindowId) -> Result<(), Error> {
        let (column, at) = self.find(id)?;
        self.columns.get_mut(column).windows.remove(at);
        self.is_loose = true;
        Ok(())
    }

    pub fn remove_column(&mut self, id: ColumnId) -> Result<(), Error> {
        let at = self.find_column(id)?;
        self.columns.remove(at);
        self.is_loose = true;
        Ok(())
    }

    /// Do what a click in a box means.
    pub fn click(&mut self, boxed: Boxed, button: Button) -> Result<(), Error> {
        self.is_loose = true;
        match boxed {
            Boxed::Screen => self.columns.turn(),
            Boxed::Column(id) => {
                let at = self.find_column(id)?;
                self.columns.get_mut(at).windows.turn();
            }
            Boxed::Window(id) => {
                let (column, at) = self.find(id)?;
                let windows = &mut self.columns.get_mut(column).windows;
                let was_alone = windows.is_alone();
                if button == Button::Right && !was_alone {
                    windows.set_alone(at);
                    return Ok(());
                }
                windows.show_all();
                match button {
                    Button::Middle => windows.grow(at, i32::MAX),
                    Button::Left if !was_alone => windows.grow(at, FEW_ROWS * ROW),
                    _ => (),
                }
                windows.want(at);
            }
        }
        Ok(())
    }

    /// Move what has the box to a point of the screen, as [`Strip::drop_at`] does.
    pub fn drop_at(&mut self, boxed: Boxed, x: i32, y: i32) -> Result<(), Error> {
        let x = x.clamp(0, (self.width - 1).max(0));
        match boxed {
            Boxed::Screen => (),
            Boxed::Column(id) => {
                let at = self.find_column(id)?;
                let column = self.columns.remove(at);
                self.columns.drop_at(x, column);
            }
            Boxed::Window(id) => {
                let (from, at) = self.find(id)?;
                let is_under = |c: &Column| (c.area.left..c.area.right).contains(&x);
                let to = self.columns.iter().position(is_under).unwrap_or(from);
                self.columns.get_mut(to).windows.reserve()?;
                let window = self.columns.get_mut(from).windows.remove(at);
                let to = self.columns.get_mut(to);
                to.windows.drop_at(y.saturating_sub(to.head.bottom), window);
            }
        }
        self.is_loose = true;
        Ok(())
    }

    /// Write what the editor writes in the tags of windows.
    pub fn repair_tags(&mut self) -> Result<(), NoMemory> {
        let repaired = self.windows_mut().map(|window| {
            window.keep_named();
            let file = window.is_kept.then_some(&window.file[..]);
            tag::repair(&mut window.tag, window.body.text(), file)
        });
        repaired.fold(Ok(()), Result::and)
    }

    /// Have everything in its place, and the views show the texts as they are.  `last` stays in
    /// sight when tags grow.  What there is no memory for is blank, until the next time.
    pub fn settle(&mut self, last: Option<TextId>) -> Result<(), NoMemory> {
        let is_stale = |column: &Column| {
            column.tag.is_stale() || column.windows.iter().any(|window| window.tag.is_stale())
        };
        if !self.is_loose && (self.tag.is_stale() || self.columns.iter().any(is_stale)) {
            self.is_loose = true;
            if let Some(last) = last.filter(|&last| self.pane(last).is_ok_and(Pane::is_seen)) {
                self.reveal(last);
            }
        }
        let result = if self.is_loose { self.lay() } else { Ok(()) };
        self.is_loose = result.is_err();
        self.panes_mut().for_each(Pane::update);
        self.mark();
        result
    }

    fn lay(&mut self) -> Result<(), NoMemory> {
        let screen = self.screen();
        let width = screen.width().saturating_sub(MARGIN as usize);
        let rows = self.tag.rows_needed(width, most(screen.height())) as i32;
        let bottom = screen.bottom.min(rows * ROW);
        if self.tag.area().bottom != bottom {
            self.damage.add(Rect { bottom, ..screen });
        }
        let mut result = self.tag.fit(divided(Rect { bottom, ..screen }).1);
        let under = self.under_head();
        if self.columns.is_empty() {
            self.damage.add(under);
        }
        self.columns.slots_mut().for_each(|slot| slot.least = COLUMN_LEAST);
        self.columns.fit(self.width);
        let damage = &mut self.damage;
        self.columns.for_each(|place, slot| {
            let area = place.map(|x| Rect { left: x.start, right: x.end, ..under });
            let area = area.filter(|area| !area.is_empty()).unwrap_or_default();
            result = result.and(slot.thing.lay(area, damage));
        });
        result
    }

    /// Fill the boxes that are to be, and empty the others.
    fn mark(&mut self) {
        let damage = &mut self.damage;
        let mut mark = |held: &mut bool, is_marked: bool, tag: &Pane| {
            if core::mem::replace(held, is_marked) != is_marked {
                damage.add(Rect { left: tag.area().left - MARGIN, ..tag.area() });
            }
        };
        mark(&mut self.is_marked, !self.columns.is_whole(), &self.tag);
        for column in self.columns.iter_mut() {
            mark(&mut column.is_marked, !column.windows.is_whole(), &column.tag);
            for window in column.windows.iter_mut() {
                let is_unsaved = window.is_unsaved();
                mark(&mut window.is_marked, is_unsaved, &window.tag);
            }
        }
    }

    /// Say `text` over the end of the tag at the top, or nothing more when it is empty.
    pub fn set_notice(&mut self, text: &str) -> Result<(), NoMemory> {
        if let Some(notice) = self.notice.take() {
            self.damage.add(notice.area());
        }
        if !text.is_empty() {
            let mut notice = Pane::new(copied([b" ", text.as_bytes()])?, look::NOTICE, 0)?;
            let Rect { right, .. } = self.screen();
            let left = right - ((text.chars().count() + 2) * WIDTH) as i32;
            notice.fit(Rect { left, top: 0, right, bottom: ROW }.and(&self.screen()))?;
            notice.update();
            self.damage.add(notice.area());
            self.notice = Some(notice);
        }
        Ok(())
    }

    /// Draw what changed in the last two pictures, this one and the one before, and return what
    /// changed in this one.  When that is nothing, nothing is drawn.
    pub fn draw(&mut self, surface: &mut impl Surface) -> Damage {
        let mut damage = core::mem::take(&mut self.damage);
        for pane in self.panes_mut().filter(|pane| pane.is_seen()) {
            pane.view_mut().damage().for_each(|area| damage.add(area));
        }
        if !damage.is_empty() {
            let mut all = core::mem::replace(&mut self.last_damage, damage);
            damage.areas().iter().for_each(|&area| all.add(area));
            all.areas().iter().for_each(|&area| self.draw_part(area, surface));
        }
        damage
    }

    /// Draw what is in `part`.
    pub fn draw_part(&self, part: Rect, surface: &mut impl Surface) {
        let part = part.and(&self.screen());
        let is_marked = self.is_marked.then_some(true);
        look::draw_margin(divided(self.head()).0, is_marked, &part, surface);
        draw_pane(&self.tag, &part, surface);
        if self.columns.is_empty() {
            look::draw_blank(self.under_head(), &part, surface);
        }
        self.columns.iter().for_each(|column| column.draw(&part, surface));
        if let Some(notice) = &self.notice {
            draw_pane(notice, &part, surface);
        }
    }

    /// The areas of all parts, some of which are empty, and the texts of those that have one.
    #[cfg(test)]
    pub fn areas(&self) -> Vec<(Option<TextId>, Rect)> {
        let mut areas = Vec::new();
        let mut tag = |id, head: Rect, tag: &Pane| {
            let area = tag.area();
            areas.push((None, Rect { bottom: area.top, ..head }));
            areas.push((None, Rect { right: area.left, top: area.top, ..head }));
            areas.push((Some(id), area));
        };
        tag(TextId::Screen, self.head(), &self.tag);
        for column in self.columns.iter() {
            tag(TextId::Column(column.id), column.head, &column.tag);
            for window in column.windows.iter() {
                let head = Rect { bottom: window.body.area().top, ..window.area };
                tag(TextId::Tag(window.id), head, &window.tag);
            }
        }
        for column in self.columns.iter() {
            areas.push((None, Rect { right: column.head.left, ..column.area }));
            areas.push((None, column.blank));
        }
        areas.extend(self.windows().map(|w| (Some(TextId::Body(w.id)), w.body.area())));
        if self.columns.is_empty() {
            areas.push((None, self.under_head()));
        }
        areas
    }
}

/// The most rows of a tag in something with this height.
fn most(height: usize) -> usize {
    (height / HEIGHT / 3).max(1)
}

/// The margin of a tag, and the rest, which has its text.
fn divided(tag: Rect) -> (Rect, Rect) {
    let middle = tag.right.min(tag.left + MARGIN);
    (Rect { right: middle, ..tag }, Rect { left: middle, ..tag })
}

/// Draw a tag that has a rule above it.
fn draw_head(area: Rect, tag: &Pane, is_marked: bool, part: &Rect, surface: &mut impl Surface) {
    let top = area.bottom.min(area.top + RULE);
    look::draw_rule(Rect { bottom: top, ..area }, part, surface);
    look::draw_margin(divided(Rect { top, ..area }).0, Some(is_marked), part, surface);
    draw_pane(tag, part, surface);
}

fn draw_pane(pane: &Pane, part: &Rect, surface: &mut impl Surface) {
    if pane.is_fit() {
        pane.view().draw(*part, surface);
    } else {
        look::draw_lost(pane.area(), pane.colours(), part, surface);
    }
}
