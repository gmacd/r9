//! The arguments of `sort`.

use core::iter::Peekable;

use alloc::vec::Vec;
use command::{ERR_NOMEM, Error};

use crate::order::{Key, Order, Position};

/// What the arguments of `sort` ask for, except for the files.
#[derive(Default, PartialEq, Debug)]
pub struct Command<'a> {
    pub order: Order,
    /// `-c`: only find out whether the input is in order.
    pub is_check: bool,
    /// `-u`: of the lines whose keys are equal, write the first.
    pub is_unique: bool,
    /// `-o`: the file to write.
    pub output: Option<&'a str>,
}

/// Why arguments are wrong.
#[derive(Clone, Copy, PartialEq, Debug)]
pub enum Fault<'a> {
    /// There is no such flag, or its value is missing.
    Usage,
    /// The argument is wrong for the reason given.
    Argument(&'a str, Error),
}

/// Take the flags and keys from `args`, which has no program name in it, and return what they
/// ask for and the arguments after them, which are files.
pub fn parse<'a, I: Iterator<Item = &'a str>>(
    args: I,
) -> Result<(Command<'a>, Peekable<I>), Fault<'a>> {
    let mut args = args.peekable();
    let mut command = Command::default();
    let mut keys: Vec<Parsed> = Vec::new();
    let mut globals = Parsed::default();
    while let Some(arg) = args.next_if(|arg| is_flag(arg) || is_place(arg, '+')) {
        if arg == "--" {
            break;
        }
        if is_place(arg, '+') {
            let mut parsed = Parsed::default();
            parsed.key.start = parsed.position(&arg[1..]).ok_or_else(|| bad_position(arg))?.into();
            if let Some(arg) = args.next_if(|arg| is_place(arg, '-')) {
                let end = parsed.position(&arg[1..]).ok_or_else(|| bad_position(arg))?;
                parsed.key.end = Some(end.into());
            }
            add(&mut keys, parsed)?;
            continue;
        }
        let mut letters = arg[1..].chars();
        while let Some(letter) = letters.next() {
            let mut value = || match core::mem::replace(&mut letters, "".chars()).as_str() {
                "" => args.next().ok_or(Fault::Usage),
                rest => Ok(rest),
            };
            match letter {
                'c' => command.is_check = true,
                'm' => {}
                'u' => command.is_unique = true,
                'o' => command.output = Some(value()?),
                'T' => drop(value()?),
                'k' => {
                    let value = value()?;
                    add(&mut keys, Parsed::posix(value).ok_or_else(|| bad_position(value))?)?;
                }
                't' => {
                    let value = value()?;
                    let mut characters = value.chars();
                    command.order.separator = characters.next();
                    if value.is_empty() || characters.next().is_some() {
                        return Err(Fault::Argument(value, "not one character".into()));
                    }
                }
                'b' => globals.key.start.skips_blanks = true,
                _ if globals.key.rules.set(letter) => {}
                _ => return Err(Fault::Usage),
            }
        }
    }
    if keys.is_empty() {
        add(&mut keys, Parsed::default())?;
    }
    let no_memory = |_| Fault::Argument("arguments", ERR_NOMEM.into());
    command.order.keys.try_reserve_exact(keys.len()).map_err(no_memory)?;
    command.order.keys.extend(keys.iter().map(|parsed| parsed.with(&globals.key)));
    command.order.reverse = globals.key.rules.reverse;
    Ok((command, args))
}

fn is_flag(arg: &str) -> bool {
    arg.len() > 1 && arg.starts_with('-')
}

/// Whether `arg` is `sign` and a digit, as the places of a key are and `uniq`'s numbers.
pub fn is_place(arg: &str, sign: char) -> bool {
    arg.strip_prefix(sign).is_some_and(|rest| rest.starts_with(|c: char| c.is_ascii_digit()))
}

fn bad_position(arg: &str) -> Fault<'_> {
    Fault::Argument(arg, "bad position".into())
}

fn add<'a>(keys: &mut Vec<Parsed>, parsed: Parsed) -> Result<(), Fault<'a>> {
    keys.try_reserve(1).map_err(|_| Fault::Argument("arguments", ERR_NOMEM.into()))?;
    keys.push(parsed);
    Ok(())
}

/// A key as it is given.
#[derive(Clone, Copy, Default)]
struct Parsed {
    key: Key,
    /// It has letters of its own, and the global ones don't count.
    has_rules: bool,
}

/// `m.n` as it is given, and whether a `b` follows it.
struct Place {
    field: usize,
    character: Option<usize>,
    skips_blanks: bool,
}

impl From<Place> for Position {
    /// The position in the notation `+pos1 -pos2`, which counts from 0.
    fn from(place: Place) -> Position {
        Position {
            fields: place.field,
            characters: place.character.unwrap_or(0),
            skips_blanks: place.skips_blanks,
        }
    }
}

impl Parsed {
    /// The key that the value of a `-k` is, which counts from 1.
    fn posix(value: &str) -> Option<Parsed> {
        let mut parsed = Parsed::default();
        let (start, end) = match value.split_once(',') {
            Some((start, end)) => (start, Some(end)),
            None => (value, None),
        };
        let start = parsed.position(start)?;
        parsed.key.start = Position {
            fields: start.field.checked_sub(1)?,
            characters: start.character.unwrap_or(1).checked_sub(1)?,
            skips_blanks: start.skips_blanks,
        };
        if let Some(end) = end {
            let end = parsed.position(end)?;
            let before = end.field.checked_sub(1)?;
            let characters = end.character.unwrap_or(0);
            let fields = if characters == 0 { end.field } else { before };
            parsed.key.end = Some(Position { fields, characters, skips_blanks: end.skips_blanks });
        }
        Some(parsed)
    }

    /// Read a place, and take the rules after it.
    fn position(&mut self, text: &str) -> Option<Place> {
        let number = |text: &str| {
            let digits = text.bytes().take_while(u8::is_ascii_digit).count();
            Some((text[..digits].parse().ok()?, digits))
        };
        let (field, len) = number(text)?;
        let mut letters = &text[len..];
        let mut character = None;
        if let Some(rest) = letters.strip_prefix('.') {
            let (number, len) = number(rest)?;
            (character, letters) = (Some(number), &rest[len..]);
        }
        let mut skips_blanks = false;
        for letter in letters.chars() {
            self.has_rules = true;
            if letter == 'b' {
                skips_blanks = true;
            } else if !self.key.rules.set(letter) {
                return None;
            }
        }
        Some(Place { field, character, skips_blanks })
    }

    /// The key with the rules of `globals` if it has none.
    fn with(&self, globals: &Key) -> Key {
        if self.has_rules {
            return self.key;
        }
        let skips_blanks = globals.start.skips_blanks;
        Key {
            start: Position { skips_blanks, ..self.key.start },
            end: self.key.end.map(|end| Position { skips_blanks, ..end }),
            rules: globals.rules,
        }
    }
}
