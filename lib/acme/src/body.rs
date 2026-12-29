//! The bodies: the texts of the windows, each of which one window shows or several.
//!
//! Such windows have one text with one history, one name, and one state of being saved.  Each has
//! a selection, a place and a tag of its own.

use alloc::vec::Vec;

use edittext::NoMemory;

use crate::editor::{Error, WindowId, copied};
use crate::look::BODY;
use crate::pane::{Pane, Sheet};
use crate::tag;

/// The bytes that the history of a body may have.  It has [`TEXTS`] times its length at first
/// besides, so that all of it can be replaced and that undone.
const HISTORY: usize = 8 << 20;
const TEXTS: usize = 2;

/// The text of a window: the number of the one that it was opened in, so no other ever has it.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct BodyId(u64);

pub struct Body {
    pub id: BodyId,
    pub sheet: Sheet,
    /// Whether the text is to be saved.  When it is, no name that it gets changes that.
    pub is_kept: bool,
    /// Whether what it was when it was saved last, or opened, is in the file with that name, or in
    /// that directory.
    pub is_from_file: bool,
    /// The name that it was opened or saved with last.
    file: Vec<u8>,
    /// The name that its windows have, when there are several.
    name: Vec<u8>,
}

impl Body {
    /// The body of the window `id`, which gets this name.
    pub fn new(id: WindowId, name: &[u8], bytes: Vec<u8>) -> Result<Body, NoMemory> {
        let history = bytes.len().saturating_mul(TEXTS).saturating_add(HISTORY);
        Ok(Body {
            id: BodyId(id.0),
            sheet: Sheet::new(bytes, id.0, BODY, history)?,
            is_kept: tag::is_kept(name),
            is_from_file: false,
            file: copied([name, b""])?,
            name: Vec::new(),
        })
    }

    /// The windows that show it, the oldest first.
    pub fn windows(&self) -> impl Iterator<Item = WindowId> {
        self.sheet.keys().map(WindowId)
    }

    /// Whether there are changes that would be lost with its windows.
    pub fn is_unsaved(&self) -> bool {
        self.is_kept && self.sheet.text().is_changed()
    }

    pub fn file(&self) -> &[u8] {
        &self.file
    }

    pub fn set_file(&mut self, file: Vec<u8>) {
        self.file = file;
    }

    /// The name that all its windows had last, when there are several.
    pub fn name(&self) -> &[u8] {
        &self.name
    }

    pub fn set_name(&mut self, name: Vec<u8>) {
        self.name = name;
    }
}

/// All bodies.
#[derive(Default)]
pub struct Bodies(Vec<Body>);

impl Bodies {
    pub fn iter(&self) -> impl Iterator<Item = &Body> {
        self.0.iter()
    }

    pub fn iter_mut(&mut self) -> impl Iterator<Item = &mut Body> {
        self.0.iter_mut()
    }

    /// Have room for one more, so that [`add`](Bodies::add) works.
    pub fn reserve(&mut self) -> Result<(), NoMemory> {
        Ok(self.0.try_reserve(1)?)
    }

    pub fn add(&mut self, body: Body) {
        self.0.push(body);
    }

    /// The body of a window.
    pub fn of(&self, id: WindowId) -> Result<&Body, Error> {
        self.iter().find(|body| body.sheet.at_face(id.0).is_some()).ok_or(Error::Gone)
    }

    pub fn of_mut(&mut self, id: WindowId) -> Result<&mut Body, Error> {
        self.iter_mut().find(|body| body.sheet.at_face(id.0).is_some()).ok_or(Error::Gone)
    }

    /// The body as a window shows it.
    pub fn pane(&self, id: WindowId) -> Result<Pane<&Sheet>, Error> {
        self.iter().find_map(|body| body.sheet.at_face(id.0)).ok_or(Error::Gone)
    }

    pub fn pane_mut(&mut self, id: WindowId) -> Result<Pane<&mut Sheet>, Error> {
        self.iter_mut().find_map(|body| body.sheet.at_face_mut(id.0)).ok_or(Error::Gone)
    }

    /// Forget a window, and its body if no other shows that.
    pub fn leave(&mut self, id: WindowId) {
        let at = self.0.iter().position(|body| body.sheet.at_face(id.0).is_some());
        if let Some(at) = at.filter(|&at| self.0[at].sheet.remove_face(id.0)) {
            self.0.remove(at);
        }
    }
}
