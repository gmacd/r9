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
use crate::body::{Bodies, Body};
use crate::editor::{ColumnId, Error, TextId, WindowId, copied};
use crate::look::{self, MARGIN, RULE, TAG};
use crate::pane::{Pane, Sheet};
use crate::strip::{Slot, Strip};
use crate::tag;
use crate::view::{BAR, Button, Surface};

/// The bytes that the history of a tag may have.
const TAG_HISTORY: usize = 64 << 10;

/// The least width of a column.
const COLUMN_LEAST: i32 = MARGIN + 10 * WIDTH as i32;

/// The rows that a window grows by at a click, and those that it keeps at least when a new one
/// gets the blank rows under its text.
const FEW_ROWS: i32 = 5;

const ROW: i32 = HEIGHT as i32;

/// A window, whose body is one of the [`Bodies`].
pub struct Window {
    pub id: WindowId,
    pub tag: Sheet,
    pub area: Rect,
    is_marked: bool,
    /// Whether `Undo`, `Redo` and `Put` are in the tag when they would do something, if a program
    /// said that.  Otherwise they are for a text that is to be saved.
    pub has_menu: Option<bool>,
    /// When it was used last, in uses of any window.
    pub used: u64,
    /// The command that makes the window again, instead of what is in it, after a `Load`, and the
    /// directory for that.
    pub remake: Vec<u8>,
    pub remake_dir: Vec<u8>,
}

pub struct Column {
    pub id: ColumnId,
    pub tag: Sheet,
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
    pub tag: Sheet,
    pub columns: Strip<Column>,
    pub bodies: Bodies,
    is_marked: bool,
    /// Whether something may have to be at another place.
    is_loose: bool,
    /// What changed since the last picture, and in it: the picture that is drawn in is two old.
    damage: Damage,
    last_damage: Damage,
    /// What is said over the end of the tag at the top.
    pub notice: Option<Sheet>,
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

/// A tag that says `text`.
fn new_tag(text: Vec<u8>) -> Result<Sheet, NoMemory> {
    Sheet::new(text, 0, TAG, TAG_HISTORY)
}

impl Window {
    /// A window with the tag `text`, of which the editor writes all before `fixed`.
    pub fn new(id: WindowId, text: Vec<u8>, fixed: usize) -> Result<Window, NoMemory> {
        let mut tag = new_tag(text)?;
        tag.pane_mut().set_fixed(fixed);
        Ok(Window {
            id,
            tag,
            area: Rect::default(),
            is_marked: false,
            has_menu: None,
            used: 0,
            remake: Vec::new(),
            remake_dir: Vec::new(),
        })
    }

    /// Give the window another name.
    fn set_name(&mut self, name: &[u8]) -> Result<(), NoMemory> {
        if self.name().into_iter().flatten().eq(name) {
            return Ok(());
        }
        let end = tag::name_end(&self.tag);
        let mut tag = self.tag.pane_mut();
        let fixed = tag.fixed() - end + name.len();
        tag.change(0..end, name)?;
        tag.set_fixed(fixed);
        Ok(())
    }

    /// The name that the tag has.
    pub fn name(&self) -> [&[u8]; 2] {
        self.tag.text().slices(0..tag::name_end(&self.tag))
    }

    /// Be in `area`, with the first `head` rows of it for the tag and its rule.
    fn lay(
        &mut self,
        area: Rect,
        head: i32,
        bodies: &mut Bodies,
        damage: &mut Damage,
    ) -> Result<(), NoMemory> {
        let top = area.bottom.min(area.top + RULE);
        let bottom = area.bottom.min(area.top + head);
        let tag = divided(Rect { top, bottom, ..area }).1;
        if (self.area, self.tag.pane().area()) != (area, tag) {
            damage.add(area);
        }
        self.area = area;
        let result = self.tag.pane_mut().fit(tag);
        let body = bodies.pane_mut(self.id);
        result.and(body.map_or(Ok(()), |mut body| body.fit(Rect { top: bottom, ..area })))
    }

    fn draw(&self, bodies: &Bodies, part: &Rect, surface: &mut impl Surface) {
        if !self.area.and(part).is_empty()
            && let Ok(body) = bodies.pane(self.id)
        {
            let head = Rect { bottom: body.area().top, ..self.area };
            draw_head(head, &self.tag, self.is_marked, part, surface);
            body.draw(part, surface);
        }
    }
}

impl Column {
    pub fn new(id: ColumnId, text: &[u8]) -> Result<Column, NoMemory> {
        let (area, head, blank) = Default::default();
        let tag = new_tag(copied([text, b""])?)?;
        Ok(Column { id, tag, windows: Strip::new(), area, head, blank, is_marked: false })
    }

    fn lay(
        &mut self,
        area: Rect,
        bodies: &mut Bodies,
        damage: &mut Damage,
    ) -> Result<(), NoMemory> {
        let mut set = |held: &mut Rect, area: Rect| {
            if core::mem::replace(held, area) != area {
                damage.add(area);
            }
        };
        set(&mut self.area, area);
        let left = if area.left > 0 { area.left + RULE } else { area.left };
        let inner = Rect { left: left.min(area.right), ..area };
        let width = inner.width().saturating_sub(MARGIN as usize);
        let head_rows = |tag: &Sheet, height: usize| {
            RULE + tag.pane().rows_needed(width, most(height)) as i32 * ROW
        };
        let bottom = area.bottom.min(area.top + head_rows(&self.tag, area.height()));
        set(&mut self.head, Rect { bottom, ..inner });
        let region = Rect { top: bottom, ..inner };
        set(&mut self.blank, if self.windows.is_empty() { region } else { Rect::default() });

        let top = bottom.min(area.top + RULE);
        let mut result = self.tag.pane_mut().fit(divided(Rect { top, ..self.head }).1);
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
            result = result.and(slot.thing.lay(area, slot.least, bodies, damage));
        });
        result
    }

    fn draw(&self, bodies: &Bodies, part: &Rect, surface: &mut impl Surface) {
        if !self.area.and(part).is_empty() {
            look::draw_rule(Rect { right: self.head.left, ..self.area }, part, surface);
            draw_head(self.head, &self.tag, self.is_marked, part, surface);
            look::draw_blank(self.blank, part, surface);
            self.windows.iter().for_each(|window| window.draw(bodies, part, surface));
        }
    }

    /// Put `window` in where there is most room: the blank rows under a text, or the lower
    /// half of a window.
    fn add(&mut self, window: Window, bodies: &Bodies) {
        self.windows.divide(window, RULE + ROW, |slot| {
            let used = bodies.pane(slot.thing.id).map_or(0, |body| {
                let rows = body.area().height() / HEIGHT;
                body.view().rows_needed(body.text(), body.area().width(), rows) as i32
            });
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
            tag: new_tag(copied([text, b""])?)?,
            columns: Strip::new(),
            bodies: Bodies::default(),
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
        self.notice = self.notice.take().and_then(|notice| self.placed(notice).ok());
    }

    pub fn screen(&self) -> Rect {
        Rect { left: 0, top: 0, right: self.width, bottom: self.height }
    }

    /// The tag at the top with its margin.
    fn head(&self) -> Rect {
        Rect { bottom: self.tag.pane().area().bottom, ..self.screen() }
    }

    fn under_head(&self) -> Rect {
        Rect { top: self.tag.pane().area().bottom, ..self.screen() }
    }

    pub fn windows(&self) -> impl Iterator<Item = &Window> {
        self.columns.iter().flat_map(|column| column.windows.iter())
    }

    fn sheets_mut(&mut self) -> impl Iterator<Item = &mut Sheet> {
        let of_columns = self.columns.iter_mut().flat_map(|column| {
            let of_windows = column.windows.iter_mut().map(|window| &mut window.tag);
            core::iter::once(&mut column.tag).chain(of_windows)
        });
        let bodies = self.bodies.iter_mut().map(|body| &mut body.sheet);
        core::iter::once(&mut self.tag).chain(of_columns).chain(bodies)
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

    pub fn pane(&self, id: TextId) -> Result<Pane<&Sheet>, Error> {
        Ok(match id {
            TextId::Screen => self.tag.pane(),
            TextId::Column(id) => self.columns.get(self.find_column(id)?).tag.pane(),
            TextId::Tag(id) => self.window(id)?.tag.pane(),
            TextId::Body(id) => self.bodies.pane(id)?,
        })
    }

    pub fn sheet_mut(&mut self, id: TextId) -> Result<&mut Sheet, Error> {
        Ok(match id {
            TextId::Screen => &mut self.tag,
            TextId::Column(id) => {
                let at = self.find_column(id)?;
                &mut self.columns.get_mut(at).tag
            }
            TextId::Tag(id) => &mut self.window_mut(id)?.tag,
            TextId::Body(id) => &mut self.bodies.of_mut(id)?.sheet,
        })
    }

    pub fn pane_mut(&mut self, id: TextId) -> Result<Pane<&mut Sheet>, Error> {
        match id {
            TextId::Body(id) => self.bodies.pane_mut(id),
            id => Ok(self.sheet_mut(id)?.pane_mut()),
        }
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
        let of_tag = |tag: &Sheet, id, boxed| match tag.pane().area() {
            area if area.has(x, y) => Some(Hit::Text(id)),
            area if Rect { left: area.left - MARGIN, ..area }.has(x, y) => Some(Hit::Box(boxed)),
            _ => None,
        };
        let body = |id| self.bodies.pane(id).map_or(Rect::default(), |body| body.area());
        let of_window = |window: &Window| match body(window.id) {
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
    pub fn add_window(
        &mut self,
        column: usize,
        window: Window,
        body: Body,
    ) -> Result<(), NoMemory> {
        self.columns.get_mut(column).windows.reserve()?;
        self.bodies.reserve()?;
        self.bodies.add(body);
        self.put_window(column, window);
        Ok(())
    }

    /// Put a window `new` in that shows the text of the window `id`, with a tag, a selection and a
    /// place like those, in the same column.
    pub fn add_twin(&mut self, new: WindowId, id: WindowId) -> Result<(), Error> {
        let (column, _) = self.find(id)?;
        let old = self.window(id)?;
        let (text, name) = (old.tag.text(), copied(old.name())?);
        let text = copied(text.slices(0..text.len()))?;
        let window = Window::new(new, text, old.tag.pane().fixed())?;
        self.columns.get_mut(column).windows.reserve()?;
        let body = self.bodies.of_mut(id)?;
        body.sheet.reserve_face()?;
        if body.windows().nth(1).is_none() {
            body.set_name(name);
        }
        body.sheet.add_face(new.0, id.0);
        self.put_window(column, window);
        Ok(())
    }

    /// Put a column after all others.
    pub fn push_column(&mut self, column: Column, width: i32) -> Result<(), NoMemory> {
        self.columns.push(Slot { thing: column, size: width, least: COLUMN_LEAST })
    }

    /// Put a window after all others of the last column, with a `body` of its own or that of the
    /// window `twin`.
    pub fn push_window(
        &mut self,
        window: Window,
        height: i32,
        body: Option<Body>,
        twin: Option<WindowId>,
    ) -> Result<(), NoMemory> {
        let (id, name) = (window.id, copied(window.name())?);
        let Some(last) = self.columns.len().checked_sub(1) else { return Ok(()) };
        self.bodies.reserve()?;
        if let Some(body) = body {
            self.bodies.add(body);
        } else if let Some((twin, body)) =
            twin.and_then(|id| Some((id, self.bodies.of_mut(id).ok()?)))
        {
            body.sheet.reserve_face()?;
            body.sheet.add_face(id.0, twin.0);
            body.set_name(name);
        }
        let slot = Slot { thing: window, size: height, least: RULE + ROW };
        self.columns.get_mut(last).windows.push(slot)
    }

    /// Have the window with the number `first` of a column be the first in sight, or the only one.
    pub fn show_from(&mut self, id: ColumnId, first: usize, is_alone: bool) {
        let Ok(at) = self.find_column(id) else { return };
        let windows = &mut self.columns.get_mut(at).windows;
        if is_alone {
            windows.set_alone(first);
        } else {
            windows.set_first(first);
        }
    }

    /// Put the windows of a column in the order of their names, and those with the same name in
    /// that of their numbers.
    pub fn sort_windows(&mut self, id: ColumnId) -> Result<(), Error> {
        let at = self.find_column(id)?;
        let windows = &mut self.columns.get_mut(at).windows;
        let alone = if windows.is_alone() { Some(windows.get(windows.first()).id) } else { None };
        windows.sort_by(|a, b| {
            let [one, other] = [a, b].map(|window| window.name().into_iter().flatten());
            one.cmp(other).then(a.id.0.cmp(&b.id.0))
        });
        let at = windows.iter().position(|window| Some(window.id) == alone);
        if let Some(at) = at {
            windows.set_alone(at);
        }
        self.is_loose = true;
        Ok(())
    }

    /// Put a window whose body is there already in a column that has room for one more.
    fn put_window(&mut self, column: usize, window: Window) {
        let id = window.id;
        self.columns.get_mut(column).add(window, &self.bodies);
        self.reveal(TextId::Body(id));
    }

    pub fn remove_window(&mut self, id: WindowId) -> Result<(), Error> {
        let (column, at) = self.find(id)?;
        self.columns.get_mut(column).windows.remove(at);
        self.bodies.leave(id);
        self.is_loose = true;
        Ok(())
    }

    pub fn remove_column(&mut self, id: ColumnId) -> Result<(), Error> {
        let at = self.find_column(id)?;
        let column = self.columns.remove(at).thing;
        column.windows.iter().for_each(|window| self.bodies.leave(window.id));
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

    /// Take the name that a window has for that of its text.  Without memory for it the text has
    /// none.
    pub fn keep_name(&mut self, id: WindowId) -> Result<(), Error> {
        let name = copied(self.window(id)?.name()).unwrap_or_default();
        self.bodies.of_mut(id)?.set_file(name);
        Ok(())
    }

    /// Have all windows of a text have the name that one of them got, which is `named` if that got
    /// one.
    pub fn share_names(&mut self, named: Option<WindowId>) -> Result<(), NoMemory> {
        let Desk { columns, bodies, .. } = self;
        for body in bodies.iter_mut().filter(|body| body.windows().nth(1).is_some()) {
            let is_of = |window: &Window| body.windows().any(|id| id == window.id);
            let is_named = |window: &Window| window.name().into_iter().flatten().eq(body.name());
            let renamed = columns
                .iter()
                .flat_map(|column| column.windows.iter())
                .filter(|window| is_of(window) && !is_named(window))
                .min_by_key(|window| Some(window.id) != named)
                .map(|window| copied(window.name()));
            let Some(name) = renamed.transpose()? else { continue };
            let windows = columns.iter_mut().flat_map(|column| column.windows.iter_mut());
            windows.filter(|window| is_of(window)).try_for_each(|window| window.set_name(&name))?;
            body.set_name(name);
        }
        Ok(())
    }

    /// Write what the editor writes in the tags of windows.
    pub fn repair_tags(&mut self) -> Result<(), NoMemory> {
        let shared = self.share_names(None);
        let Desk { columns, bodies, .. } = self;
        let windows = columns.iter_mut().flat_map(|column| column.windows.iter_mut());
        let repaired = windows.map(|window| {
            let Ok(body) = bodies.of_mut(window.id) else { return Ok(()) };
            let end = tag::name_end(&window.tag);
            body.is_kept = body.is_kept || tag::is_kept(window.tag.text_mut().bytes(0..end));
            let file = body.is_kept.then_some(body.file());
            let has_menu = window.has_menu.unwrap_or(body.is_kept);
            tag::repair(&mut window.tag, body.sheet.text(), file, has_menu)
        });
        repaired.fold(shared, Result::and)
    }

    /// Have everything in its place, and the views show the texts as they are.  `last` stays in
    /// sight when tags grow.  What there is no memory for is blank, until the next time.
    pub fn settle(&mut self, last: Option<TextId>) -> Result<(), NoMemory> {
        let is_new = |tag: &Sheet| tag.pane().is_stale();
        let is_stale = |column: &Column| {
            is_new(&column.tag) || column.windows.iter().any(|window| is_new(&window.tag))
        };
        if !self.is_loose && (is_new(&self.tag) || self.columns.iter().any(is_stale)) {
            self.is_loose = true;
            if let Some(last) =
                last.filter(|&last| self.pane(last).is_ok_and(|pane| pane.is_seen()))
            {
                self.reveal(last);
            }
        }
        let result = if self.is_loose { self.lay() } else { Ok(()) };
        self.is_loose = result.is_err();
        self.sheets_mut().for_each(Sheet::update);
        self.mark();
        result
    }

    fn lay(&mut self) -> Result<(), NoMemory> {
        let screen = self.screen();
        let width = screen.width().saturating_sub(MARGIN as usize);
        let rows = self.tag.pane().rows_needed(width, most(screen.height())) as i32;
        let bottom = screen.bottom.min(rows * ROW);
        if self.tag.pane().area().bottom != bottom {
            self.damage.add(Rect { bottom, ..screen });
        }
        let mut result = self.tag.pane_mut().fit(divided(Rect { bottom, ..screen }).1);
        let under = self.under_head();
        if self.columns.is_empty() {
            self.damage.add(under);
        }
        self.columns.slots_mut().for_each(|slot| slot.least = COLUMN_LEAST);
        self.columns.fit(self.width);
        let Desk { columns, bodies, damage, .. } = self;
        columns.for_each(|place, slot| {
            let area = place.map(|x| Rect { left: x.start, right: x.end, ..under });
            let area = area.filter(|area| !area.is_empty()).unwrap_or_default();
            result = result.and(slot.thing.lay(area, bodies, damage));
        });
        result
    }

    /// Fill the boxes that are to be, and empty the others.
    fn mark(&mut self) {
        let damage = &mut self.damage;
        let mut mark = |held: &mut bool, is_marked: bool, tag: &Sheet| {
            if core::mem::replace(held, is_marked) != is_marked {
                let area = tag.pane().area();
                damage.add(Rect { left: area.left - MARGIN, ..area });
            }
        };
        mark(&mut self.is_marked, !self.columns.is_whole(), &self.tag);
        for column in self.columns.iter_mut() {
            mark(&mut column.is_marked, !column.windows.is_whole(), &column.tag);
            for window in column.windows.iter_mut() {
                let is_unsaved = self.bodies.of(window.id).is_ok_and(Body::is_unsaved);
                mark(&mut window.is_marked, is_unsaved, &window.tag);
            }
        }
    }

    /// Say `text` over the end of the tag at the top, or nothing more when it is empty.
    pub fn set_notice(&mut self, text: &str) -> Result<(), NoMemory> {
        if let Some(notice) = self.notice.take() {
            self.damage.add(notice.pane().area());
        }
        if !text.is_empty() {
            let notice = Sheet::new(copied([b" ", text.as_bytes()])?, 0, look::NOTICE, 0)?;
            let notice = self.placed(notice)?;
            self.damage.add(notice.pane().area());
            self.notice = Some(notice);
        }
        Ok(())
    }

    /// A notice, whose characters have one byte each, at the end of the first row.
    fn placed(&self, mut notice: Sheet) -> Result<Sheet, NoMemory> {
        let Rect { right, .. } = self.screen();
        let left = right - ((notice.text().len() + 1) * WIDTH) as i32;
        notice.pane_mut().fit(Rect { left, top: 0, right, bottom: ROW }.and(&self.screen()))?;
        notice.update();
        Ok(notice)
    }

    /// Draw what changed in the last two pictures, this one and the one before, and return what
    /// changed in this one, all of it on the screen.  When that is nothing, nothing is drawn.
    pub fn draw(&mut self, surface: &mut impl Surface) -> Damage {
        let screen = self.screen();
        let mut damage = Damage::default();
        let mut add = |area: Rect| damage.add(area.and(&screen));
        core::mem::take(&mut self.damage).areas().iter().copied().for_each(&mut add);
        self.sheets_mut().for_each(|sheet| sheet.damage(&mut add));
        if !damage.is_empty() {
            let mut all = core::mem::replace(&mut self.last_damage, damage);
            damage.areas().iter().for_each(|&area| all.add(area));
            all.areas().iter().for_each(|&area| self.draw_part(area, surface));
        }
        damage
    }

    /// Draw what is in `part`.  The tag at the top draws whole characters, which may reach into the
    /// notice, so of that more is drawn.
    pub fn draw_part(&self, part: Rect, surface: &mut impl Surface) {
        let part = part.and(&self.screen());
        let is_marked = self.is_marked.then_some(true);
        look::draw_margin(divided(self.head()).0, is_marked, &part, surface);
        self.tag.pane().draw(&part, surface);
        if self.columns.is_empty() {
            look::draw_blank(self.under_head(), &part, surface);
        }
        self.columns.iter().for_each(|column| column.draw(&self.bodies, &part, surface));
        if let Some(notice) = &self.notice {
            let [left, right] = [part.left - WIDTH as i32, part.right + WIDTH as i32];
            notice.pane().draw(&Rect { left, right, ..part }, surface);
        }
    }

    /// The areas of all parts, some of which are empty, and the texts of those that have one.
    #[cfg(test)]
    pub fn areas(&self) -> Vec<(Option<TextId>, Rect)> {
        let mut areas = Vec::new();
        let body = |id| self.bodies.pane(id).unwrap().area();
        let mut tag = |id, head: Rect, tag: &Sheet| {
            let area = tag.pane().area();
            areas.push((None, Rect { bottom: area.top, ..head }));
            areas.push((None, Rect { right: area.left, top: area.top, ..head }));
            areas.push((Some(id), area));
        };
        tag(TextId::Screen, self.head(), &self.tag);
        for column in self.columns.iter() {
            tag(TextId::Column(column.id), column.head, &column.tag);
            for window in column.windows.iter() {
                let head = Rect { bottom: body(window.id).top, ..window.area };
                tag(TextId::Tag(window.id), head, &window.tag);
            }
        }
        for column in self.columns.iter() {
            areas.push((None, Rect { right: column.head.left, ..column.area }));
            areas.push((None, column.blank));
        }
        areas.extend(self.windows().map(|w| (Some(TextId::Body(w.id)), body(w.id))));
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
fn draw_head(area: Rect, tag: &Sheet, is_marked: bool, part: &Rect, surface: &mut impl Surface) {
    let top = area.bottom.min(area.top + RULE);
    look::draw_rule(Rect { bottom: top, ..area }, part, surface);
    look::draw_margin(divided(Rect { top, ..area }).0, Some(is_marked), part, surface);
    tag.pane().draw(part, surface);
}
