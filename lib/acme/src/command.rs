//! The commands that only touch texts and windows, which are done here.  All others are for the
//! program.
//!
//! | Command | What |
//! |---|---|
//! | `Cut`, `Paste`, `Snarf` | with the text in which something was selected or typed last |
//! | `Undo`, `Redo` | in the body of the window, and what changed is selected there |
//! | `New` | a window without a name; with arguments it is for the program |
//! | `Newcol`, `Delcol` | |
//! | `Sort` | the windows of the column in the order of their names, from the top |
//! | `Del`, `Delete` | |
//!
//! The window or column is the one whose text the command is in.  In a tag that is no
//! window's, a command for a window is for the one where something was selected or typed
//! last, and so is one for a column.  `Del` and `Delcol` fail the first time when that would lose
//! changes, which it doesn't while another window has the text, and `Delete` doesn't care.  After a
//! window is closed in which something was selected or typed last, `Cut` and the like do nothing
//! until that is done in another.

use alloc::vec::Vec;

use crate::editor::{Editor, Error, Piece, Shared, Side, Task, TextId};
use crate::pane::Run;

/// The names of the commands that are done here.
pub(crate) const OWN: [&[u8]; 11] = [
    b"Cut", b"Paste", b"Snarf", b"Undo", b"Redo", b"New", b"Newcol", b"Delcol", b"Sort", b"Del",
    b"Delete",
];

impl Editor {
    /// Run `command`, or have the program do so.  `Paste` takes what `shared` gives.
    pub(crate) fn run(
        &mut self,
        command: Piece,
        argument: Option<Piece>,
        shared: Shared,
    ) -> Result<Option<Task>, Error> {
        let mut words = command.bytes.split(u8::is_ascii_whitespace).filter(|w| !w.is_empty());
        let Some(name) = words.next() else { return Ok(None) };
        let is_alone = words.next().is_none() && argument.is_none();
        let window = command.text.window().or(self.last.and_then(TextId::window));
        match name {
            b"Cut" | b"Paste" | b"Snarf" => {
                let Some(last) = self.last else { return Ok(None) };
                match name {
                    b"Cut" => drop(self.cut(last, Run::Single)?),
                    b"Paste" => drop(self.paste(last, Run::Single, shared)?),
                    _ => {
                        if let Some(bytes) = self.selected(last)? {
                            self.set_snarf(bytes);
                        }
                    }
                }
            }
            b"Undo" | b"Redo" => {
                if let Some(id) = window
                    && self.desk.pane_mut(TextId::Body(id))?.undo(name == b"Redo")
                {
                    self.last = Some(TextId::Body(id));
                }
            }
            b"New" if is_alone => {
                if let TextId::Column(id) = command.text {
                    self.activate(id);
                }
                self.open(b"", Vec::new(), Side::Active)?;
            }
            b"Newcol" => self.add_column()?,
            b"Delcol" => {
                if let Some(id) = self.desk.column_of(command.text) {
                    self.delete_column(id)?;
                }
            }
            b"Sort" => {
                let last = self.last.and_then(|last| self.desk.column_of(last));
                if let Some(id) = self.desk.column_of(command.text).or(last) {
                    self.sort_windows(id)?;
                }
            }
            b"Del" | b"Delete" => {
                if let Some(id) = window {
                    if name == b"Del" { self.delete(id)? } else { self.close(id)? }
                }
            }
            _ => return Ok(Some(Task::Run { command, argument })),
        }
        Ok(None)
    }
}
