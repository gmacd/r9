//! How a line is printed.

use alloc::format;
use alloc::string::String;

use crate::World;
use crate::cursor::character_len;

/// The columns of a folded line, with the `\` that ends each part.
const WIDTH: usize = 72;

/// Where a tab stop is.
const TAB: usize = 8;

/// The letters `l` and `n`; with neither a line is printed as it is.
#[derive(Clone, Copy, Default)]
pub struct Format {
    pub is_listed: bool,
    pub is_numbered: bool,
}

impl Format {
    /// Print the line `text`, which is the line `number`.
    pub fn print(self, number: usize, text: &[u8], world: &mut dyn World) {
        if self.is_numbered {
            world.print(format!("{number}\t").as_bytes());
        }
        if self.is_listed {
            list(text, if self.is_numbered { TAB } else { 0 }, world);
        } else {
            world.print(text);
        }
        world.print(b"\n");
    }
}

/// Print `text` from the column `column` on so that every character shows.
fn list(mut text: &[u8], mut column: usize, world: &mut dyn World) {
    let ends_blank = text.ends_with(b" ");
    while !text.is_empty() {
        let (character, rest) = text.split_at(character_len(text));
        text = rest;
        let shown = show(character);
        let width = shown.chars().count();
        if column + width >= WIDTH {
            world.print(b"\\\n\t");
            column = TAB;
        }
        column += width;
        world.print(shown.as_bytes());
    }
    if ends_blank {
        world.print(b"\\n");
    }
}

fn show(character: &[u8]) -> String {
    match core::str::from_utf8(character) {
        Ok("\t") => "\\t".into(),
        Ok("\x08") => "\\b".into(),
        Ok("\\") => "\\\\".into(),
        Ok(text) => match text.chars().next() {
            Some(rune) if rune.is_control() => format!("\\x{:04x}", u32::from(rune)),
            _ => text.into(),
        },
        Err(_) => format!("\\x{:04x}", character[0]),
    }
}
