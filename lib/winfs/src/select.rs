//! What the mouse does in the text of the current window while no program there reads it: it
//! selects text with the left button, and scrolls with any button in the scroll bar.
//!
//! - **Text**: the left button selects from where it goes down to where the mouse is.  Beyond the
//!   upper or the lower edge the text scrolls, faster further out.  Two clicks select a word or
//!   the like, as [`Terminal::select_around`](wintext::Terminal::select_around) says.
//! - **The bar**: the left button scrolls towards the start, by as many rows as there are down to
//!   the mouse, the right one as many towards the end, and both do so again and again until they
//!   are up.  The middle one goes to the part of the text that is as far down as the mouse.
//!
//! There is no timer for what goes on while the mouse rests.  A frame is due then as long as the
//! text can move, and it moves when a frame is composed and the time for that has come.

use input::Pointer;

use crate::Memory;
use crate::desk::Desk;
use crate::hand::{Click, LEFT, MIDDLE, RIGHT};
use crate::inputs::Inputs;

/// How long until the text scrolls again, in milliseconds: beyond an edge, and in the bar at first
/// and later.
pub(crate) const EDGE_MS: u32 = 40;
pub(crate) const FIRST_MS: u32 = 400;
pub(crate) const AGAIN_MS: u32 = 80;

/// What a button does until it is up.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Action {
    Select,
    ToStart,
    ToEnd,
    Jump,
    /// Two clicks have selected something.
    Done,
}

/// A button that is down.
#[derive(Clone, Copy)]
struct Hold {
    window: u32,
    button: u32,
    action: Action,
    /// Where the mouse is in the window.
    at: (i32, i32),
    /// When the text was scrolled last, and how long it is until it is again.
    since: u32,
    wait: u32,
}

impl Hold {
    /// The rows that the text is to be scrolled by next.
    fn rows<M: Memory>(&self, desk: &Desk<M>) -> isize {
        let Ok(window) = desk.window(self.window) else { return 0 };
        let row = window.terminal().row_at(self.at.1).max(1) as isize;
        let beyond = (self.at.1 - window.area.height() + 1).max(0) + self.at.1.min(0);
        match self.action {
            Action::ToStart => -row,
            Action::ToEnd => row,
            Action::Select => {
                let rows = beyond / font::HEIGHT as i32;
                (rows + beyond.signum()) as isize
            }
            Action::Jump | Action::Done => 0,
        }
    }
}

#[derive(Default)]
pub(crate) struct Selector {
    time: u32,
    hold: Option<Hold>,
    clicked: Option<Click>,
}

impl Selector {
    pub fn set_time(&mut self, time: u32) {
        self.time = time;
    }

    /// The button that is down, if the window still shows its text and has the mouse.
    fn held<M: Memory>(&self, desk: &Desk<M>, inputs: &Inputs) -> Option<Hold> {
        let is_there = |hold: &Hold| {
            inputs.unread_mouse() == Some(hold.window)
                && desk.window(hold.window).is_ok_and(|window| window.shows_text())
        };
        self.hold.filter(is_there)
    }

    /// The mouse is not the windows' any more, so nothing says when the button is let go.
    pub fn forget(&mut self) {
        self.hold = None;
    }

    /// The mouse is as `now` says, which `inputs` was told, and is the windows'.  `is_press` says
    /// that no button was down before.
    pub fn point<M: Memory>(
        &mut self,
        now: Pointer,
        is_press: bool,
        desk: &mut Desk<M>,
        inputs: &Inputs,
    ) {
        if is_press {
            self.hold = self.press(now, desk, inputs);
            return;
        }
        self.hold = self.held(desk, inputs);
        let Some(hold) = &mut self.hold else { return };
        let Ok(area) = desk.window(hold.window).map(|window| window.area) else { return };
        hold.at = (now.x - area.left, now.y - area.top);
        let Hold { window, button, action, at, .. } = *hold;
        let _ = match action {
            Action::Select => desk.change_terminal(window, |terminal| terminal.select_to(at)),
            Action::Jump => desk.change_terminal(window, |terminal| terminal.jump(at.1)),
            _ => Ok(()),
        };
        if now.held() & button == 0 {
            self.hold = None;
        }
    }

    /// Do what a button does that goes down, and return what it goes on with.
    fn press<M: Memory>(
        &mut self,
        now: Pointer,
        desk: &mut Desk<M>,
        inputs: &Inputs,
    ) -> Option<Hold> {
        let last = self.clicked.take();
        let id = inputs.unread_mouse()?;
        let window = desk.window(id).ok().filter(|window| window.shows_text())?;
        let at = (now.x - window.area.left, now.y - window.area.top);
        let action = match (window.terminal().has_bar_at(at.0), now.held()) {
            (true, LEFT) => Action::ToStart,
            (true, MIDDLE) => Action::Jump,
            (true, RIGHT) => Action::ToEnd,
            (false, LEFT) => Action::Select,
            _ => return None,
        };
        let since = self.time;
        let wait = if action == Action::Select { EDGE_MS } else { FIRST_MS };
        let mut hold = Hold { window: id, button: now.held(), action, at, since, wait };
        let rows = hold.rows(desk);
        let click = Click { window: id, at: (now.x, now.y), ms: now.ms };
        if action == Action::Select {
            if last.is_some_and(|last| click.is_second(&last)) {
                hold.action = Action::Done;
            } else {
                self.clicked = Some(click);
            }
        }
        let _ = desk.change_terminal(id, |terminal| match hold.action {
            Action::Select => terminal.start_selection(at),
            Action::Done => terminal.select_around(at),
            Action::Jump => terminal.jump(at.1),
            Action::ToStart | Action::ToEnd => terminal.scroll(rows),
        });
        Some(hold)
    }

    /// Whether the text goes on scrolling while the mouse rests.
    pub fn is_due<M: Memory>(&self, desk: &Desk<M>, inputs: &Inputs) -> bool {
        self.held(desk, inputs).is_some_and(|hold| {
            let rows = hold.rows(desk);
            desk.window(hold.window).is_ok_and(|window| window.terminal().can_scroll(rows))
        })
    }

    /// Scroll, if it is time for that.
    pub fn go_on<M: Memory>(&mut self, desk: &mut Desk<M>, inputs: &Inputs) {
        if !self.is_due(desk, inputs) {
            return;
        }
        let Some(hold) = &mut self.hold else { return };
        if self.time.wrapping_sub(hold.since) < hold.wait {
            return;
        }
        let rows = hold.rows(desk);
        hold.since = self.time;
        if hold.action != Action::Select {
            hold.wait = AGAIN_MS;
        }
        let Hold { window, action, at, .. } = *hold;
        let _ = desk.change_terminal(window, |terminal| {
            terminal.scroll(rows);
            if action == Action::Select {
                terminal.select_to(at);
            }
        });
    }
}
