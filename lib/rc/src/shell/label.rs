//! The label of the window that the shell is in, which names the program that it waits for.

use alloc::{string::String, vec::Vec};

use super::{Run, Shell, builtin::is_builtin};
use crate::{Command, Error, Mode, Word};

/// The file that has the label.  There is none on the machine's own console.
const LABEL: &[u8] = b"/dev/label";

/// The most bytes that a window takes for a label.
const LABEL_MAX: usize = 64;

impl Shell<'_> {
    /// Do `run`, which waits for the program called `name`, with that as the window's label.
    /// After it the label is again what it was, however `run` ends, unless somebody else has
    /// changed it meanwhile.  Only a shell that has the console's keys does this.
    pub(super) fn labelled<T>(
        &mut self,
        name: Option<&[u8]>,
        run: impl FnOnce(&mut Self) -> Run<T>,
    ) -> Run<T> {
        let label = name.and_then(label);
        let old = label.as_ref().and_then(|label| self.change_label(label.as_bytes(), None));
        let result = run(self);
        if let (Some(label), Some(old)) = (label, old) {
            self.change_label(&old, Some(label.as_bytes()));
        }
        result
    }

    /// Have the window's label name the program that this process is about to become.
    pub(super) fn label_for_good(&mut self, name: &[u8]) {
        if let Some(label) = label(name) {
            self.change_label(label.as_bytes(), None);
        }
    }

    /// Have the label be `new` if it is `expected`, or whatever it is when that is `None`, and
    /// return what it was.  What fails is left as it is, without a word.
    fn change_label(&mut self, new: &[u8], expected: Option<&[u8]>) -> Option<Vec<u8>> {
        if !self.state.has_keys {
            return None;
        }
        let file = until_done(|| self.machine.open(LABEL, Mode::ReadWrite))?;
        let mut text = [0; LABEL_MAX + 1];
        let old = until_done(|| self.machine.read(file, &mut text)).map(|len| {
            let old = &text[..len];
            old.strip_suffix(b"\n").unwrap_or(old)
        });
        if old.is_some_and(|old| expected.is_none_or(|expected| old == expected)) {
            until_done(|| self.machine.write(file, new));
        }
        let _ = self.machine.close(file);
        old.map(<[u8]>::to_vec)
    }

    /// The name of the program that a command run by children is known by: the last in a
    /// pipeline that is written out, and is no function and no built-in.
    pub(super) fn front<'a>(&self, command: &'a Command) -> Option<&'a [u8]> {
        match command {
            Command::Simple(simple) => match simple.words.first()? {
                Word::Literal(name) => {
                    let name = name.bytes();
                    let is_own = self.state.functions.contains_key(name) || is_builtin(name);
                    (!is_own).then_some(name)
                }
                _ => None,
            },
            Command::Block(list) => match &list.items[..] {
                [item] if !item.is_background => self.front(&item.command),
                _ => None,
            },
            Command::Pipeline(pipeline) => {
                let last = pipeline.rest.iter().rev().find_map(|(_, command)| self.front(command));
                last.or_else(|| self.front(&pipeline.first))
            }
            _ => None,
        }
    }
}

/// Do `call` until no note interrupts it, and return what it gives if it succeeds.  The notes
/// stay to be looked at.
fn until_done<T>(mut call: impl FnMut() -> Result<T, Error>) -> Option<T> {
    loop {
        match call() {
            Err(error) if error.message() == "interrupted" => {}
            result => return result.ok(),
        }
    }
}

/// The label for the program called `name`: the last part of its path, cut to what a window
/// takes, with `?` for what can't be printed.
fn label(name: &[u8]) -> Option<String> {
    let name = name.rsplit(|&byte| byte == b'/').next()?;
    let mut label = String::from_utf8_lossy(name).replace(char::is_control, "?");
    label.truncate(label.floor_char_boundary(LABEL_MAX));
    (!label.is_empty()).then_some(label)
}
