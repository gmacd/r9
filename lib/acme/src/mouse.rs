//! What the buttons of the mouse do.
//!
//! - **1** selects, from where it is pressed to where it is let go.  Pressed again at the same
//!   place within half a second it selects what [`Text::double_click`] says, and then moves
//!   don't change that.
//! - **1, then 2 or 3** while it is held cuts, or pastes.  The other one after that takes it
//!   back: 1-2-3 only copies, and 1-3-2 does nothing.  When the program changed the
//!   text or saved it in between, nothing can be taken back: then 3 pastes what 2 cut, and 2
//!   does nothing after 3.  The other one does nothing either when the first failed, nor does the
//!   same one again, unless it failed.  The selection doesn't follow the mouse any
//!   more.  What could be redone before a chord can't be after it, not even when the chord is
//!   taken back.
//! - **2 and 3** give the text they are swept over to be run or looked for.  A click means
//!   the selection that it is in, or else the name there, as [`Text::name_at`] says.
//! - **2, then 1** while it is held gives the command what button 1 pointed at last as an
//!   argument: the selection there, or the name that the caret is at.
//! - **Any other button** added to one that is held gives up what that was doing, and so does a
//!   key that is typed.  Then nothing happens until all are let go.
//!
//! Past an edge of a text a sweep scrolls, a row at a time or more when it is further out.
//!
//! In a scroll bar the buttons do what [`View::scrolled`] says, at once and, but for button 2,
//! again and again after a moment.  In a box, a click does this:
//!
//! | Button | Window |
//! |---|---|
//! | 1 | it grows by five rows |
//! | 2 | it grows as much as leaves the other tags |
//! | 3 | it has the column for itself, or not any more |
//!
//! When a window has the column for itself, 1 and 2 bring back the others too, and so does whatever
//! needs one of them.  A click in the box of a column, or in the one at the top, goes on to
//! the windows or columns that are out of sight.  Any button moves what has the box to
//! where it is let go outside of it, as [`Strip::drop_at`] describes.
//!
//! A turn of the wheel scrolls the body in the window under the mouse by three rows.
//!
//! In a window whose events a program reads, that gets to know what 2 and 3 pointed at, and nothing
//! is run or looked for: [`events`](crate::events).
//!
//! For a mouse with one button, Ctrl held when button 1 is pressed makes that button 2, and Alt
//! makes it button 3.
//!
//! What was pressed and let go is told by the difference of two messages, so one that is left
//! out between them does no harm.  Buttons that are let go come before those that are pressed,
//! and 1 before 2 before 3.
//!
//! [`Strip::drop_at`]: crate::strip::Strip::drop_at
//! [`Text::double_click`]: edittext::Text::double_click
//! [`Text::name_at`]: edittext::Text::name_at
//! [`View::scrolled`]: crate::view::View::scrolled

use core::mem::replace;

use input::Pointer;

use crate::desk::{Boxed, Hit};
use crate::editor::{Editor, Error, Piece, Shared, Task, TextId, WindowId};
use crate::look;
use crate::pane::Run;
use crate::view::Button;

/// The milliseconds from one call of [`Editor::tick`] to the next.
pub const TICK: u32 = 50;

/// The ticks before something that is held repeats.
pub(crate) const DELAY: u32 = 6;

/// The most milliseconds between the presses of a double click.
const DOUBLE_CLICK: u32 = 500;

/// The rows for a turn of the wheel.
const WHEEL_ROWS: isize = 3;

/// The bits of the buttons in a message.
const BUTTONS: [(u32, Button); 3] = [(1, Button::Left), (2, Button::Middle), (4, Button::Right)];
const WHEEL_UP: u32 = 8;
const WHEEL_DOWN: u32 = 16;

/// Where and when button 1 was pressed last.
#[derive(Clone, Copy)]
pub struct Click {
    text: TextId,
    at: usize,
    ms: u32,
}

/// What a button that was added to button 1 did, or failed to do.
#[derive(Clone, Copy)]
pub struct Chord {
    edit: Edit,
    is_done: bool,
}

/// What the buttons that are down do.
#[derive(Clone, Copy)]
pub enum Hold {
    /// None is.
    Free,
    /// Nothing more, until all are up.
    Spent,
    /// Button 1 selects.
    Select {
        text: TextId,
    },
    /// It has selected, and `last` is the cut or the paste if it was not taken back.
    Chord {
        text: TextId,
        last: Option<Chord>,
    },
    /// Button 2 or 3 is swept.
    Sweep {
        text: TextId,
        button: Button,
        has_argument: bool,
    },
    Scroll {
        window: WindowId,
        button: Button,
    },
    Box {
        boxed: Boxed,
        button: Button,
    },
}

impl Hold {
    /// The text that it is about.
    pub fn text(&self) -> Option<TextId> {
        match *self {
            Hold::Select { text } | Hold::Chord { text, .. } | Hold::Sweep { text, .. } => {
                Some(text)
            }
            Hold::Scroll { window, .. } | Hold::Box { boxed: Boxed::Window(window), .. } => {
                Some(TextId::Body(window))
            }
            Hold::Box { boxed: Boxed::Column(id), .. } => Some(TextId::Column(id)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, PartialEq, Eq)]
pub enum Edit {
    Cut,
    Paste,
}

impl Editor {
    /// Take a message of the mouse.  `shared` is called only when something is pasted.
    pub fn mouse(&mut self, message: Pointer, shared: Shared) -> Result<Option<Task>, Error> {
        let before = self.buttons;
        self.buttons = self.meant(message.held(), self.pointer.held());
        self.pointer = message;
        let mut result = self.turn_wheel(message.buttons).map(|()| None);
        let mut add = |next: Result<Option<Task>, Error>| {
            result = match (replace(&mut result, Ok(None)), next) {
                (Ok(Some(task)), _) | (_, Ok(Some(task))) => Ok(Some(task)),
                (Err(error), _) | (_, Err(error)) => Err(error),
                _ => Ok(None),
            };
        };
        if before != 0 {
            add(self.follow().map(|()| None));
        }
        for (bit, button) in BUTTONS {
            if before & !self.buttons & bit != 0 {
                add(self.release(button, shared));
            }
        }
        if before & self.buttons == 0 {
            self.give_up();
            self.hold = Hold::Free;
        }
        for (bit, button) in BUTTONS {
            if self.buttons & !before & bit != 0 {
                add(self.press(button, shared).map(|()| None));
            }
        }
        add(self.settle().map(|()| None));
        result
    }

    /// Whether [`tick`](Editor::tick) is to be called each [`TICK`] milliseconds, since
    /// something that is held repeats.
    pub fn is_repeating(&self) -> bool {
        self.keys.repeated().is_some()
            || match self.hold {
                Hold::Scroll { button, .. } => button != Button::Middle,
                Hold::Select { text } | Hold::Sweep { text, .. } => self.rows_outside(text) != 0,
                _ => false,
            }
    }

    /// Repeat what is held.
    pub fn tick(&mut self) -> Result<(), Error> {
        if !self.is_repeating() {
            return Ok(());
        }
        self.ticks = self.ticks.saturating_add(1);
        let is_due = self.ticks > DELAY;
        let result = match self.hold {
            Hold::Scroll { window, button } if is_due => self.scroll_bar(window, button),
            Hold::Select { text } | Hold::Sweep { text, .. } => {
                let rows = self.rows_outside(text);
                let mut pane = self.desk.pane_mut(text)?;
                if rows < 0 || (rows > 0 && !pane.is_end_seen()) {
                    pane.scroll(rows);
                }
                self.follow()
            }
            _ => Ok(()),
        };
        let result = if is_due { result.and(self.repeat_key()) } else { result };
        result.and(self.settle())
    }

    /// The buttons that are meant by those that are down.
    fn meant(&mut self, held: u32, before: u32) -> u32 {
        if held & 1 != 0 && before & 1 == 0 {
            self.left_is = match () {
                _ if held != 1 => 1,
                _ if self.keys.is_ctrl() => 2,
                _ if self.keys.is_alt() => 4,
                _ => 1,
            };
        }
        if held & 1 != 0 { held & !1 | self.left_is } else { held }
    }

    /// Leave what the buttons are doing undone.
    pub(crate) fn give_up(&mut self) {
        if let Hold::Sweep { text, button, .. } = replace(&mut self.hold, Hold::Spent)
            && let Ok(mut pane) = self.desk.pane_mut(text)
        {
            pane.sweep(None, look::swept(button));
        }
    }

    /// Have the selection of `text` not follow the mouse any more, as after a chord, and return
    /// whether button 1 is held there.
    pub(crate) fn end_sweep(&mut self, text: TextId) -> bool {
        if matches!(self.hold, Hold::Select { text: held } if held == text) {
            self.hold = Hold::Chord { text, last: None };
        }
        matches!(self.hold, Hold::Chord { text: held, .. } if held == text)
    }

    fn press(&mut self, button: Button, shared: Shared) -> Result<(), Error> {
        self.era += 1;
        let click = self.click.take();
        match (self.hold, button) {
            (Hold::Free, _) => self.start(button, click),
            (Hold::Select { text }, _) => self.chord(text, None, button, shared),
            (Hold::Chord { text, last }, _) => self.chord(text, last, button, shared),
            (Hold::Sweep { text, button: Button::Middle, .. }, Button::Left) => {
                self.hold = Hold::Sweep { text, button: Button::Middle, has_argument: true };
                Ok(())
            }
            _ => {
                self.give_up();
                Ok(())
            }
        }
    }

    /// Do what a button that is pressed alone begins.
    fn start(&mut self, button: Button, click: Option<Click>) -> Result<(), Error> {
        let Pointer { x, y, ms, .. } = self.pointer;
        self.ticks = 0;
        self.hold = Hold::Spent;
        match self.desk.hit(x, y) {
            Hit::Nothing => (),
            Hit::Box(boxed) => self.hold = Hold::Box { boxed, button },
            Hit::Bar(window) => {
                self.hold = Hold::Scroll { window, button };
                self.scroll_bar(window, button)?;
            }
            Hit::Text(text) if button != Button::Left => {
                let mut pane = self.desk.pane_mut(text)?;
                let at = pane.place(x, y);
                pane.set_anchor(at);
                self.hold = Hold::Sweep { text, button, has_argument: false };
            }
            Hit::Text(text) => {
                let mut pane = self.desk.pane_mut(text)?;
                let at = pane.place(x, y);
                let is_double = click.is_some_and(|click| {
                    (click.text, click.at) == (text, at)
                        && ms.wrapping_sub(click.ms) <= DOUBLE_CLICK
                });
                if is_double {
                    pane.select(pane.text().double_click(at));
                    self.hold = Hold::Chord { text, last: None };
                } else {
                    pane.set_anchor(at);
                    pane.select(at..at);
                    self.click = Some(Click { text, at, ms });
                    self.hold = Hold::Select { text };
                }
                self.enter(text);
            }
        }
        Ok(())
    }

    /// Cut or paste with button 1 held, or take back what the other button did.
    fn chord(
        &mut self,
        text: TextId,
        last: Option<Chord>,
        button: Button,
        shared: Shared,
    ) -> Result<(), Error> {
        let edit = if button == Button::Middle { Edit::Cut } else { Edit::Paste };
        if let Some(last) = last.filter(|last| last.is_done || last.edit != edit) {
            if !last.is_done || last.edit == edit {
                return Ok(());
            }
            if self.desk.pane_mut(text)?.take_back() {
                self.hold = Hold::Chord { text, last: None };
                return Ok(());
            }
            if edit == Edit::Cut {
                return Ok(());
            }
        }
        let result = match edit {
            Edit::Cut => self.cut(text, Run::Chord),
            Edit::Paste => self.paste(text, Run::Chord, shared),
        };
        let is_nothing = result == Ok(false);
        let last = Chord { edit, is_done: result.is_ok() };
        self.hold = Hold::Chord { text, last: (!is_nothing).then_some(last) };
        result.map(drop)
    }

    /// Have what is held follow the mouse.
    fn follow(&mut self) -> Result<(), Error> {
        let Pointer { x, y, .. } = self.pointer;
        match self.hold {
            Hold::Select { text } => {
                let mut pane = self.desk.pane_mut(text)?;
                let range = pane.swept(x, y);
                if pane.is_seen() && range != pane.selection() {
                    pane.select(range);
                }
            }
            Hold::Sweep { text, button, .. } => {
                let mut pane = self.desk.pane_mut(text)?;
                let range = pane.swept(x, y);
                pane.sweep(Some(range), look::swept(button));
            }
            Hold::Scroll { window, button: Button::Middle } => {
                self.scroll_bar(window, Button::Middle)?;
            }
            _ => (),
        }
        Ok(())
    }

    fn release(&mut self, button: Button, shared: Shared) -> Result<Option<Task>, Error> {
        let Pointer { x, y, .. } = self.pointer;
        match self.hold {
            Hold::Select { .. } | Hold::Chord { .. } if button == Button::Left => {
                self.hold = Hold::Spent;
            }
            Hold::Scroll { button: held, .. } if button == held => self.hold = Hold::Spent,
            Hold::Box { boxed, button: held } if button == held => {
                self.hold = Hold::Spent;
                if self.desk.hit(x, y) == Hit::Box(boxed) {
                    self.desk.click(boxed, button)?;
                } else {
                    self.desk.drop_at(boxed, x, y)?;
                }
            }
            Hold::Sweep { text, button: held, has_argument } if button == held => {
                self.give_up();
                return self.finish(text, button, has_argument, shared);
            }
            _ => (),
        }
        Ok(None)
    }

    /// Run or look for what was swept.
    fn finish(
        &mut self,
        text: TextId,
        button: Button,
        has_argument: bool,
        shared: Shared,
    ) -> Result<Option<Task>, Error> {
        let Pointer { x, y, .. } = self.pointer;
        let mut pane = self.desk.pane_mut(text)?;
        if !pane.is_seen() {
            return Ok(None);
        }
        let swept = pane.swept(x, y);
        let click = swept.is_empty().then_some(swept.start);
        let range = match click {
            Some(at) if pane.selection().contains(&at) => pane.selection(),
            Some(at) => pane.text().name_at(at),
            None => swept,
        };
        if text.window().is_some_and(|id| self.is_watched(id)) {
            let is_run = button == Button::Middle;
            if range.is_empty() && is_run {
                return Ok(None);
            }
            let argument = if has_argument { self.argument()? } else { None };
            let wanted = self.piece(text, range)?;
            return Ok(Some(Task::Tell { is_run, wanted, click, argument }));
        }
        if button == Button::Right {
            return Ok(Some(Task::Look { wanted: self.piece(text, range)?, click }));
        }
        if range.is_empty() {
            return Ok(None);
        }
        let command = self.piece(text, range)?;
        let argument = if has_argument { self.argument()? } else { None };
        self.run(command, argument, shared)
    }

    /// What button 1 pointed at last.
    fn argument(&self) -> Result<Option<Piece>, Error> {
        let Some(last) = self.last else { return Ok(None) };
        let pane = self.desk.pane(last)?;
        let selection = pane.selection();
        let range =
            if selection.is_empty() { pane.text().name_at(selection.start) } else { selection };
        Ok(if range.is_empty() { None } else { Some(self.piece(last, range)?) })
    }

    fn rows_outside(&self, text: TextId) -> isize {
        self.desk.pane(text).map_or(0, |pane| pane.rows_outside(self.pointer.y))
    }

    fn scroll_bar(&mut self, window: WindowId, button: Button) -> Result<(), Error> {
        let mut body = self.desk.pane_mut(TextId::Body(window))?;
        body.update();
        body.set_origin(body.view().scrolled(body.text(), button, self.pointer.y));
        Ok(())
    }

    fn turn_wheel(&mut self, buttons: u32) -> Result<(), Error> {
        let rows = match buttons & (WHEEL_UP | WHEEL_DOWN) {
            WHEEL_UP => -WHEEL_ROWS,
            WHEEL_DOWN => WHEEL_ROWS,
            _ => return Ok(()),
        };
        if let Some(window) = self.under_mouse().and_then(TextId::window) {
            self.desk.pane_mut(TextId::Body(window))?.scroll(rows);
        }
        Ok(())
    }

    /// The text that the mouse is in, or whose scroll bar or box it is in.
    pub(crate) fn under_mouse(&self) -> Option<TextId> {
        match self.desk.hit(self.pointer.x, self.pointer.y) {
            Hit::Text(text) => Some(text),
            Hit::Bar(window) => Some(TextId::Body(window)),
            Hit::Box(Boxed::Screen) => Some(TextId::Screen),
            Hit::Box(Boxed::Column(id)) => Some(TextId::Column(id)),
            Hit::Box(Boxed::Window(id)) => Some(TextId::Tag(id)),
            Hit::Nothing => None,
        }
    }
}
