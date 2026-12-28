//! Patterns, matched against strings and against the names in directories.

use alloc::{vec, vec::Vec};

use crate::{Error, Text, rune};

/// The directories that patterns are expanded in.
pub trait Directories {
    /// The names in `directory`, in any order, or none if it can't be read.  An error
    /// ends the evaluation.
    fn names(&mut self, directory: &[u8]) -> Result<Vec<Vec<u8>>, Error>;

    /// Whether there is a file `path`, which must be a directory if it ends in `/`.
    fn exists(&mut self, path: &[u8]) -> Result<bool, Error>;
}

enum Element {
    Character(u32),
    /// `?`
    Any,
    /// `*`
    Sequence,
    /// `[...]`, as the first and last characters of its ranges.
    Class {
        is_complement: bool,
        ranges: Vec<(u32, u32)>,
    },
}

/// A pattern as `~` and `switch` match it: `/` and `.` are characters like any other.
pub struct Pattern {
    elements: Vec<Element>,
}

impl Pattern {
    /// A pattern with a `[` that isn't closed matches only the string it is.
    pub fn new(text: &Text) -> Pattern {
        let elements = elements(text.bytes(), text.marks()).unwrap_or_else(|| {
            rune::characters(text.bytes()).map(|(_, rune)| Element::Character(rune)).collect()
        });
        Pattern { elements }
    }

    /// Whether the pattern matches all of `string`.  Only the last `*` met is ever
    /// tried again, so the time is at most the product of the lengths.
    pub fn matches(&self, string: &[u8]) -> bool {
        let mut at = 0;
        let mut next = 0;
        let mut retry = None;
        loop {
            let character = rune::decode(&string[at..]);
            let is_match = match (self.elements.get(next), character) {
                (Some(Element::Sequence), _) => {
                    next += 1;
                    retry = Some((next, at));
                    continue;
                }
                (None, None) => return true,
                (Some(element), Some((character, _))) => element.matches(character),
                (None, Some(_)) => false,
                (Some(_), None) => return false,
            };
            if let (true, Some((_, len))) = (is_match, character) {
                next += 1;
                at += len;
                continue;
            }
            let Some((after, from)) = retry else { return false };
            let Some((_, len)) = rune::decode(&string[from..]) else { return false };
            next = after;
            at = from + len;
            retry = Some((after, at));
        }
    }

    /// Whether the pattern matches a name in a directory, where the `.` of `.` and `..`
    /// must be matched by one.
    fn matches_name(&self, name: &[u8]) -> bool {
        let is_dot = matches!(self.elements.first(), Some(Element::Character(DOT)));
        (is_dot || !matches!(name, b"." | b"..")) && self.matches(name)
    }

    fn is_literal(&self) -> bool {
        self.elements.iter().all(|element| matches!(element, Element::Character(_)))
    }
}

/// Whether an element of `subject` matches one of `patterns`, which is what `~` asks.  An
/// empty subject matches nothing.
pub fn matches_any(subject: &[Vec<u8>], patterns: &[Text]) -> bool {
    patterns.iter().any(|pattern| {
        let pattern = Pattern::new(pattern);
        subject.iter().any(|string| pattern.matches(string))
    })
}

const DOT: u32 = '.' as u32;

impl Element {
    fn matches(&self, character: u32) -> bool {
        match self {
            Element::Character(own) => *own == character,
            Element::Any | Element::Sequence => true,
            Element::Class { is_complement, ranges } => {
                let is_in = ranges.iter().any(|&(first, last)| (first..=last).contains(&character));
                is_in != *is_complement
            }
        }
    }
}

/// The elements of a pattern, or `None` if it has a `[` that isn't closed.
fn elements(bytes: &[u8], is_quoted: &[bool]) -> Option<Vec<Element>> {
    let mut characters = rune::characters(bytes)
        .map(|(at, character)| (character, char::from_u32(character).filter(|_| !is_quoted[at])))
        .peekable();
    let mut elements = Vec::new();
    while let Some((character, special)) = characters.next() {
        elements.push(match special {
            Some('*') => Element::Sequence,
            Some('?') => Element::Any,
            Some('[') => {
                let is_complement = characters.next_if(|next| next.1 == Some('~')).is_some();
                let mut ranges = Vec::new();
                loop {
                    let (first, special) = characters.next()?;
                    if special == Some(']') {
                        break;
                    }
                    let dash = characters.next_if(|next| next.1 == Some('-'));
                    let last = match (dash, characters.peek()) {
                        (Some(dash), Some((_, Some(']')))) => {
                            ranges.push((dash.0, dash.0));
                            first
                        }
                        (Some(_), _) => characters.next()?.0,
                        (None, _) => first,
                    };
                    ranges.push((first, last));
                }
                Element::Class { is_complement, ranges }
            }
            _ => Element::Character(character),
        });
    }
    Some(elements)
}

/// The patterns of the components of a path, or `None` if one has a `[` that isn't
/// closed in it.
fn components(text: &Text) -> Option<Vec<Pattern>> {
    let mut start = 0;
    let parts = text.bytes().split(|&byte| byte == b'/').map(|part| {
        let marks = &text.marks()[start..start + part.len()];
        start += part.len() + 1;
        elements(part, marks).map(|elements| Pattern { elements })
    });
    parts.collect()
}

/// Whether a pattern matches `path` as [`expand`] would: by components, as `/` is only
/// matched by itself.
pub fn matches_path(text: &Text, path: &[u8]) -> bool {
    let Some(components) = components(text) else { return text.bytes() == path };
    let mut names = path.split(|&byte| byte == b'/');
    components.iter().all(|component| names.next().is_some_and(|name| component.matches_name(name)))
        && names.next().is_none()
}

/// The names that a pattern matches, sorted and each once, or what it is itself when
/// it matches none or is no pattern.
pub fn expand(text: Text, directories: &mut dyn Directories) -> Result<Vec<Vec<u8>>, Error> {
    let components = if text.is_pattern() { components(&text) } else { None };
    let Some(components) = components else { return Ok(vec![text.into_bytes()]) };
    let mut paths = vec![Vec::new()];
    let parts = text.bytes().split(|&byte| byte == b'/');
    for (index, (part, component)) in parts.zip(&components).enumerate() {
        if index > 0 {
            paths.iter_mut().for_each(|path: &mut Vec<u8>| path.push(b'/'));
        }
        if component.is_literal() {
            paths.iter_mut().for_each(|path| path.extend_from_slice(part));
        } else {
            let mut found = Vec::new();
            for path in &paths {
                let mut names = directories.names(directory(path))?;
                names.retain(|name| component.matches_name(name));
                for name in names {
                    let mut longer = Vec::new();
                    longer.try_reserve_exact(path.len() + name.len())?;
                    longer.extend_from_slice(path);
                    longer.extend_from_slice(&name);
                    found.try_reserve(1)?;
                    found.push(longer);
                }
            }
            paths = found;
        }
    }
    if components.last().is_some_and(Pattern::is_literal) {
        let mut found = Vec::new();
        for path in paths {
            if directories.exists(&path)? {
                found.push(path);
            }
        }
        paths = found;
    }
    paths.sort_unstable();
    paths.dedup();
    if paths.is_empty() { Ok(vec![text.into_bytes()]) } else { Ok(paths) }
}

/// The directory whose names go after `prefix`.
fn directory(prefix: &[u8]) -> &[u8] {
    let len = prefix.iter().rposition(|&byte| byte != b'/').map_or(0, |last| last + 1);
    match prefix {
        [] => b".",
        _ if len == 0 => b"/",
        _ => &prefix[..len],
    }
}
