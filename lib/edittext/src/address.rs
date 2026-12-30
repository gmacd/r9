//! Addresses of places in a text, as `sam(1)` has them.
//!
//! | Address | What |
//! |---|---|
//! | `#n` | the empty string after character `n` |
//! | `n` | line `n`; `0` is the empty string at the start |
//! | `/re/`, `?re?` | the next match after dot, or the last before it, going round the end |
//! | `$`, `.`, `'` | the empty string at the end, dot, the mark |
//! | `a+b`, `a-b` | `b` from the end of `a` on, or back from its start |
//! | `a,b` | from the start of `a` to the end of `b` |
//! | `a;b` | the same, and `a` is dot for `b` |
//!
//! Left of a `+` or `-` dot may be left out, and right of it 1; left of a `,` or `;` 0, and right
//! of it `$`.  A `+` between two that can be told apart may be left out too, as in
//! `0/re/`.  An empty expression is the last one that was used.
//!
//! What the manual leaves open:
//!
//! - Lines are those of [`Text`], so there is an empty one after a last newline.
//! - One line back from the first is `0`.  One line on from a last line without a newline is the
//!   empty string at the end, and one back from that is the last line again.  So
//!   `-+` selects the line that dot starts in wherever that is, and `+-` the one that it ends
//!   in, which at the start of a line is the one before.
//! - A search that begins at dot or at a match passes over an empty match right there, so
//!   that `/^/` goes on from line to line.
//! - A delimiter in a class doesn't end an expression, as [`delimited`] says.  The last one may be
//!   left out, and the expression goes on to the end of the line then.
//! - `.`, `$` and `'` need the `+` before them.  They mean the same after it as alone.
//! - An address has no blanks but in expressions, and `"re"`, which names a file, is none.
//!
//! An [`Address`] is the text it was read from, and that is read again when it is looked for.  So
//! it needs no memory but for expressions.
//!
//! What it takes to look for one has a limit, as many or large expressions would hold up an
//! editor for minutes: with all its searches it may go over the text four times, and have
//! [`WORK`] besides, as [`Regexp::find_within`] counts it.

use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

use regexp::{Backward, Regexp};

use crate::Text;

/// The work for an address, besides that for the length of the text.
const WORK: u64 = 200_000_000;

/// How often an address may go over all of the text.
const PASSES: u64 = 4;

/// The work of finding a line or a character, which is 1 more for so many bytes of the text.
const STEP: u64 = 1000;
const PER_BYTES: u64 = 8192;

/// An address that is well formed, though there may be no such place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Address<'a> {
    source: &'a [u8],
    /// Where an expression starts whose last delimiter was left out.
    open: Option<usize>,
}

/// Why there is no such place.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum AddressError {
    NoLine,
    NoCharacter,
    NoMatch,
    /// There is no mark.
    NoMark,
    /// An empty expression, and none was used before.
    NoExpression,
    /// The second place ends before the first starts.
    Backwards,
    Expression(regexp::Error),
}

impl AddressError {
    pub const fn as_str(self) -> &'static str {
        match self {
            AddressError::NoLine => "no such line",
            AddressError::NoCharacter => "no such character",
            AddressError::NoMatch => "no match",
            AddressError::NoMark => "no mark",
            AddressError::NoExpression => "no expression was used before",
            AddressError::Backwards => "the second place is before the first",
            AddressError::Expression(error) => error.as_str(),
        }
    }
}

impl fmt::Display for AddressError {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        f.pad(self.as_str())
    }
}

impl From<regexp::Error> for AddressError {
    fn from(error: regexp::Error) -> AddressError {
        AddressError::Expression(error)
    }
}

/// The expression that was used last, compiled for each direction it was needed in.
#[derive(Default)]
pub struct Patterns {
    last: Vec<u8>,
    forward: Option<Regexp>,
    backward: Option<Backward>,
}

impl Patterns {
    /// Compile `pattern`, or take the last one for an empty one.  A wrong one doesn't become the
    /// last.
    pub fn forward(&mut self, pattern: &[u8]) -> Result<&Regexp, AddressError> {
        if self.is_new(pattern)? {
            let regexp = Regexp::new(pattern)?;
            self.keep(pattern)?;
            Ok(self.forward.insert(regexp))
        } else {
            let regexp = self.forward.take().map_or_else(|| Regexp::new(&self.last), Ok)?;
            Ok(self.forward.insert(regexp))
        }
    }

    /// Do as [`forward`](Patterns::forward) for a search from right to left.
    pub fn backward(&mut self, pattern: &[u8]) -> Result<&Backward, AddressError> {
        if self.is_new(pattern)? {
            let regexp = Backward::new(pattern)?;
            self.keep(pattern)?;
            Ok(self.backward.insert(regexp))
        } else {
            let regexp = self.backward.take().map_or_else(|| Backward::new(&self.last), Ok)?;
            Ok(self.backward.insert(regexp))
        }
    }

    /// The last expression, which is empty if there was none.
    pub fn last(&self) -> &[u8] {
        &self.last
    }

    /// Have `pattern` be the last expression.
    pub fn set_last(&mut self, pattern: &[u8]) -> Result<(), regexp::Error> {
        if pattern == self.last { Ok(()) } else { self.keep(pattern) }
    }

    fn is_new(&self, pattern: &[u8]) -> Result<bool, AddressError> {
        if pattern.is_empty() && self.last.is_empty() {
            return Err(AddressError::NoExpression);
        }
        Ok(!pattern.is_empty() && pattern != self.last)
    }

    fn keep(&mut self, pattern: &[u8]) -> Result<(), regexp::Error> {
        let mut last = Vec::new();
        last.try_reserve_exact(pattern.len()).map_err(|_| regexp::Error::NoMemory)?;
        last.extend_from_slice(pattern);
        *self = Patterns { last, forward: None, backward: None };
        Ok(())
    }
}

/// A simple address.
#[derive(Clone, Copy)]
enum Simple<'a> {
    Line(usize),
    Character(usize),
    Expression { pattern: &'a [u8], is_backward: bool, is_open: bool },
    End,
    Dot,
    Mark,
}

#[derive(Clone, Copy)]
enum Token<'a> {
    Simple(Simple<'a>),
    /// `+`, or `-` if that is true.
    Sign(bool),
    /// `,`, or `;` if that is true.
    Separator(bool),
}

/// A place that a part of an address stands for.
#[derive(Clone)]
struct Place {
    range: Range<usize>,
    /// It is dot or a match, and an empty match there is no news.
    is_found: bool,
    /// It is the empty line after a last one without a newline.
    is_beyond: bool,
}

impl Place {
    fn new(range: Range<usize>) -> Place {
        Place { range, is_found: false, is_beyond: false }
    }

    fn found(range: Range<usize>) -> Place {
        Place { range, is_found: true, is_beyond: false }
    }
}

impl<'a> Address<'a> {
    /// The address that `source` begins with, as long as it can be, if there is one.  Whatever is
    /// after it is the caller's.
    pub fn parse(source: &'a [u8]) -> Option<Address<'a>> {
        let mut last = None;
        let mut open = None;
        let mut len = 0;
        while let Some((token, end)) = token(source, len, last)
            && open.is_none()
        {
            if let Token::Simple(Simple::Expression { is_open: true, .. }) = token {
                open = Some(len);
            }
            last = Some(token);
            len = end;
        }
        (len > 0).then_some(Address { source: &source[..len], open })
    }

    pub fn as_bytes(&self) -> &'a [u8] {
        self.source
    }

    /// The expressions in it, without their delimiters.
    pub fn expressions(&self) -> impl Iterator<Item = &'a [u8]> + use<'a> {
        let source = self.source;
        let (mut at, mut last) = (0, None);
        core::iter::from_fn(move || {
            loop {
                let (token, end) = token(source, at, last)?;
                (at, last) = (end, Some(token));
                if let Token::Simple(Simple::Expression { pattern, .. }) = token {
                    return Some(pattern);
                }
            }
        })
    }

    /// Where the expression starts whose last delimiter was left out, if one was.
    pub fn open(&self) -> Option<usize> {
        self.open
    }
}

/// How long an expression is that `source` begins with and `delimiter` ends, and whether it does.
/// The expression is what [`regexp`] takes, with each `\` still in it.
///
/// A delimiter in a class is part of that, so `?[?]?` looks for a question mark: `sam(1)` wants that
/// written as a member of a class.  `ed` and `sed` end an expression there, and want a `\` before
/// it by `regexp(6)`.  With that, as in `?[\?]?`, it means the same here.
pub fn delimited(source: &[u8], delimiter: u8) -> (usize, bool) {
    let (mut at, mut is_class) = (0, false);
    while let Some(&byte) = source.get(at).filter(|&&byte| byte != b'\n') {
        match byte {
            b'\\' if source.get(at + 1).is_some_and(|&next| next != b'\n') => at += 1,
            _ if byte == delimiter && !is_class => return (at, true),
            b'[' => is_class = true,
            b']' => is_class = false,
            _ => (),
        }
        at += 1;
    }
    (at, false)
}

/// The token at `at` that may follow `last`, and where it ends.
fn token<'a>(source: &'a [u8], at: usize, last: Option<Token>) -> Option<(Token<'a>, usize)> {
    let first = *source.get(at)?;
    let rest = &source[at + 1..];
    let is_joined = matches!(last, Some(Token::Simple(_)));
    let number = |digits: &[u8]| {
        let count = digits.iter().take_while(|byte| byte.is_ascii_digit()).count();
        let add = |sum: usize, &digit: &u8| {
            sum.saturating_mul(10).saturating_add(usize::from(digit - b'0'))
        };
        (digits[..count].iter().fold(0, add), count)
    };
    let (simple, len) = match first {
        b'+' | b'-' => return Some((Token::Sign(first == b'-'), at + 1)),
        b',' | b';' => return Some((Token::Separator(first == b';'), at + 1)),
        b'0'..=b'9' => {
            let (n, count) = number(&source[at..]);
            (Simple::Line(n), count)
        }
        b'#' => match number(rest) {
            (_, 0) if matches!(last, Some(Token::Sign(_))) => (Simple::Character(1), 1),
            (_, 0) => return None,
            (n, count) => (Simple::Character(n), 1 + count),
        },
        b'/' | b'?' => {
            let (len, is_closed) = delimited(rest, first);
            let (pattern, is_backward) = (&rest[..len], first == b'?');
            let expression = Simple::Expression { pattern, is_backward, is_open: !is_closed };
            (expression, 1 + len + usize::from(is_closed))
        }
        b'$' if !is_joined => (Simple::End, 1),
        b'.' if !is_joined => (Simple::Dot, 1),
        b'\'' if !is_joined => (Simple::Mark, 1),
        _ => return None,
    };
    Some((Token::Simple(simple), at + len))
}

/// What an address is looked for with.
struct Seeker<'a> {
    text: &'a mut Text,
    dot: Place,
    mark: Option<Range<usize>>,
    /// The part of the text that a match is to be in.
    limit: Range<usize>,
    patterns: &'a mut Patterns,
    /// The work that may still be done.
    work: &'a mut u64,
}

impl Text {
    /// The place that `address` stands for, when `dot` is selected and `mark` is marked.
    ///
    /// An expression has the time and the bounds of [`regexp`], and moves the gap as
    /// [`bytes`](Text::bytes) does.
    pub fn find_address(
        &mut self,
        address: &Address,
        dot: Range<usize>,
        mark: Option<Range<usize>>,
        patterns: &mut Patterns,
    ) -> Result<Range<usize>, AddressError> {
        let mut work = WORK.saturating_add(PASSES.saturating_mul(self.len() as u64));
        self.find_address_within(address, dot, mark, patterns, &mut work)
    }

    /// Do as [`find_address`](Text::find_address) without a mark, but have every match of an
    /// expression be in `limit`, and the search go round at the ends of that.  Lines and characters
    /// are those of all of the text.  From right to left `^` also matches at the start of `limit`.
    pub fn find_address_in(
        &mut self,
        address: &Address,
        dot: Range<usize>,
        limit: Range<usize>,
        patterns: &mut Patterns,
    ) -> Result<Range<usize>, AddressError> {
        let mut work = WORK.saturating_add(PASSES.saturating_mul(self.len() as u64));
        let (dot, limit) = (Place::found(self.whole(dot)), self.whole(limit));
        Seeker { text: self, dot, mark: None, limit, patterns, work: &mut work }.find(address)
    }

    /// Do as [`find_address`](Text::find_address), but with `work` for the limit, and take from that
    /// what was done.
    pub fn find_address_within(
        &mut self,
        address: &Address,
        dot: Range<usize>,
        mark: Option<Range<usize>>,
        patterns: &mut Patterns,
        work: &mut u64,
    ) -> Result<Range<usize>, AddressError> {
        let dot = Place::found(self.whole(dot));
        let mark = mark.map(|mark| self.whole(mark));
        let limit = 0..self.len();
        Seeker { text: self, dot, mark, limit, patterns, work }.find(address)
    }
}

impl Seeker<'_> {
    fn find(&mut self, address: &Address) -> Result<Range<usize>, AddressError> {
        const ONE: Simple = Simple::Line(1);
        let mut start = None;
        let mut place: Option<Place> = None;
        let mut sign = None;
        let (mut at, mut last) = (0, None);
        while let Some((token, end)) = token(address.source, at, last) {
            let is_search = matches!(token, Token::Simple(Simple::Expression { .. }));
            let more = if is_search { 0 } else { self.text.len() as u64 / PER_BYTES };
            *self.work = self
                .work
                .checked_sub(STEP + more)
                .ok_or(AddressError::Expression(regexp::Error::TooSlow))?;
            if !matches!(token, Token::Simple(_))
                && let Some(is_back) = sign.take()
            {
                place = Some(self.relative(place, ONE, is_back)?);
            }
            match token {
                Token::Simple(simple) => {
                    place = Some(if sign.is_none() && place.is_none() {
                        self.absolute(simple)?
                    } else {
                        self.relative(place, simple, sign.take() == Some(true))?
                    });
                }
                Token::Sign(is_back) => sign = Some(is_back),
                Token::Separator(is_dot) => {
                    let left = place.take().unwrap_or(Place::new(0..0));
                    let left = joined(start, left)?;
                    start = Some(left.range.start);
                    if is_dot {
                        self.dot = Place { is_found: true, ..left };
                    }
                }
            }
            (at, last) = (end, Some(token));
        }
        if let Some(is_back) = sign {
            place = Some(self.relative(place, ONE, is_back)?);
        }
        let end = self.text.len();
        Ok(joined(start, place.unwrap_or(Place::new(end..end)))?.range)
    }

    fn absolute(&mut self, simple: Simple) -> Result<Place, AddressError> {
        let range = match simple {
            Simple::Line(0) => 0..0,
            Simple::Line(n) => self.text.line(n).ok_or(AddressError::NoLine)?,
            Simple::Character(n) => self.character(Some(n))?,
            Simple::Expression { .. } => return self.relative(None, simple, false),
            Simple::End => self.text.len()..self.text.len(),
            Simple::Dot => return Ok(self.dot.clone()),
            Simple::Mark => self.mark.clone().ok_or(AddressError::NoMark)?,
        };
        Ok(Place::new(range))
    }

    /// The place that `simple` is from `base`, or from dot.
    fn relative(
        &mut self,
        base: Option<Place>,
        simple: Simple,
        is_back: bool,
    ) -> Result<Place, AddressError> {
        let base = base.unwrap_or(self.dot.clone());
        let Range { start, end } = base.range;
        match simple {
            Simple::Line(n) if is_back => self.lines_back(start, n, base.is_beyond),
            Simple::Line(n) => self.lines_on(end, n, base.is_beyond),
            Simple::Character(n) => {
                let from = self.text.chars_before(if is_back { start } else { end });
                let to = if is_back { from.checked_sub(n) } else { from.checked_add(n) };
                Ok(Place::new(self.character(to)?))
            }
            Simple::Expression { pattern, is_backward, .. } => {
                let found = if is_back == is_backward {
                    self.search(pattern, end, base.is_found)
                } else {
                    self.search_back(pattern, start, base.is_found)
                };
                Ok(Place::found(found?))
            }
            Simple::End | Simple::Dot | Simple::Mark => self.absolute(simple),
        }
    }

    fn character(&self, n: Option<usize>) -> Result<Range<usize>, AddressError> {
        let place = n.and_then(|n| self.text.after_chars(n)).ok_or(AddressError::NoCharacter)?;
        Ok(place..place)
    }

    fn is_line_start(&self, at: usize) -> bool {
        self.text.char_before(at).is_none_or(|(c, _)| c == '\n')
    }

    /// The line `n` of those that start at `at` or after it, or for 0 what is before the first.
    fn lines_on(&self, at: usize, n: usize, is_beyond: bool) -> Result<Place, AddressError> {
        let (len, lines) = (self.text.len(), self.text.lines());
        let line = self.text.line_at(at) + usize::from(is_beyond);
        let is_start = is_beyond || self.is_line_start(at);
        if n == 0 {
            let rest = self.text.line(line).filter(|_| !is_start).map_or(at, |line| line.end);
            return Ok(Place { is_beyond, ..Place::new(at..rest) });
        }
        let wanted = line.checked_add(n - usize::from(is_start));
        let wanted = wanted.filter(|&wanted| wanted <= lines + 1).ok_or(AddressError::NoLine)?;
        match self.text.line(wanted) {
            Some(range) => Ok(Place::new(range)),
            None if self.is_line_start(len) => Err(AddressError::NoLine),
            None => Ok(Place { is_beyond: true, ..Place::new(len..len) }),
        }
    }

    /// The line `n` of those that end at `at` or before it, counted from there, or for 0 what is
    /// after the last.
    fn lines_back(&self, at: usize, n: usize, is_beyond: bool) -> Result<Place, AddressError> {
        let line = self.text.line_at(at);
        let before = if is_beyond { line } else { line - 1 };
        if n == 0 {
            let is_start = is_beyond || self.is_line_start(at);
            let start = self.text.line(line).filter(|_| !is_start).map_or(at, |line| line.start);
            return Ok(Place { is_beyond, ..Place::new(start..at) });
        }
        let wanted = (before + 1).checked_sub(n).ok_or(AddressError::NoLine)?;
        Ok(Place::new(self.text.line(wanted).unwrap_or(0..0)))
    }

    /// The first match from `from` on, or else from the start of the text.
    fn search(
        &mut self,
        pattern: &[u8],
        from: usize,
        is_found: bool,
    ) -> Result<Range<usize>, AddressError> {
        let regexp = self.patterns.forward(pattern)?;
        let Range { start, end } = self.limit;
        let from = from.clamp(start, end);
        let next = self.text.next(from);
        let text = self.text.bytes(0..self.text.len());
        let mut find = |from| {
            let found = regexp.find_in(text, from..end, self.work)?;
            Ok::<_, AddressError>(found.map(|found| found.range()))
        };
        let mut found = find(from)?;
        if is_found && found == Some(from..from) {
            found = if next > from { find(next)? } else { None };
        }
        let found = if found.is_some() { found } else { find(start)? };
        found.ok_or(AddressError::NoMatch)
    }

    /// The last match that ends at `to` or before it, or else in the text.
    fn search_back(
        &mut self,
        pattern: &[u8],
        to: usize,
        is_found: bool,
    ) -> Result<Range<usize>, AddressError> {
        let regexp = self.patterns.backward(pattern)?;
        let Range { start, end } = self.limit;
        let to = to.clamp(start, end);
        let previous = self.text.previous(to);
        let text = self.text.bytes(start..self.text.len());
        let mut find = |to: usize| {
            let found = regexp.find_within(text, to - start, self.work)?;
            let moved = |found: Range<usize>| found.start + start..found.end + start;
            Ok::<_, AddressError>(found.map(|found| moved(found.range())))
        };
        let mut found = find(to)?;
        if is_found && found == Some(to..to) {
            found = if start <= previous && previous < to { find(previous)? } else { None };
        }
        let found = if found.is_some() { found } else { find(end)? };
        found.ok_or(AddressError::NoMatch)
    }
}

/// From `start`, if there is a first place, to the end of `place`.
fn joined(start: Option<usize>, place: Place) -> Result<Place, AddressError> {
    let start = start.unwrap_or(place.range.start);
    if start > place.range.end {
        return Err(AddressError::Backwards);
    }
    Ok(Place { range: start..place.range.end, ..place })
}
