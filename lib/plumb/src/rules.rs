//! What is done with a message: sets of rules, as plumb(6) has them.
//!
//! The first set whose patterns all fit says where the message goes and what is started.  A set
//! works on a copy, so what one that doesn't fit has changed is gone.  Here nothing is opened or
//! started: [`Rules::apply`] asks a [`Host`] for the kinds of files, and returns what is to be
//! done.
//!
//! What Plan 9 drops or takes for something else without a word is an error here, told with file
//! and line.  Other differences:
//!
//! - A variable is put in when its rule is read, but for those that come from the message.
//! - With a click the data is the piece that was found, whatever fits after that.
//! - Text of the message is always one value: it brings no attribute, argument or program.
//! - `^` fits only where a line starts, and `\n` is a newline.
//! - A click is where the message says it when it comes, whatever a rule does to that attribute.

mod parse;
#[cfg(test)]
mod tests;
mod word;

use alloc::string::String;
use alloc::vec::Vec;
use core::fmt;
use core::ops::Range;

use command::path;
use regexp::{Match, Regexp};

use crate::attributes::check;
use crate::{ERR_LONG, ERR_NOMEM, MESSAGE_MAX, Message, add, copy, push};
pub use parse::FILES_MAX;
use word::{Special, Word, write_text};

pub const ERR_QUOTE: &str = "missing end quote";
pub const ERR_WORDS: &str = "more than one word";
pub const ERR_WORD: &str = "word too long";
pub const ERR_ARGUMENT: &str = "argument missing";
pub const ERR_RULE: &str = "neither a rule nor a variable";
pub const ERR_OBJECT: &str = "unknown object";
pub const ERR_VERB: &str = "unknown verb";
pub const ERR_NEVER: &str = "this object doesn't have this verb";
pub const ERR_VARIABLE: &str = "variable has no value here";
pub const ERR_PAIRS: &str = "not name=value";
pub const ERR_TWICE_ADDED: &str = "attribute twice";
pub const ERR_NAME: &str = "not the name of one attribute";
pub const ERR_NOT_LOOKED: &str = "$file needs an isfile, and $dir an isdir";
pub const ERR_PROGRAM: &str = "bad name of program";
pub const ERR_ARGS: &str = "too many arguments for the program";
pub const ERR_INCLUDE: &str = "include needs a name, or a path from /";
pub const ERR_DEEP: &str = "files included too deep";
pub const ERR_PORT: &str = "bad name of port";
pub const ERR_PORTS: &str = "too many ports";
pub const ERR_RULES: &str = "too many rules";
pub const ERR_NO_ACTION: &str = "set has no action";
pub const ERR_NO_PATTERN: &str = "set has no pattern";
pub const ERR_NO_PORT: &str = "client without a port";
pub const ERR_TWO_PORTS: &str = "set has two ports";
pub const ERR_TWO_PROGRAMS: &str = "set starts two programs";
pub const ERR_AFTER_SET: &str = "data matches after data set";

pub const ERR_CLICK: &str = "bad click in message";
pub const ERR_SLOW: &str = "text takes too long to match";
pub const ERR_NO_RULE: &str = "no rule for this message";
pub const ERR_NO_FIT: &str = "doesn't fit";
pub const ERR_OTHER_PORT: &str = "is for another port";
pub const ERR_RELATIVE: &str = "directory doesn't begin with /";
pub const ERR_NO_FILE: &str = "no such file";
pub const ERR_NO_DIR: &str = "no such directory";
pub const ERR_FILE_NAME: &str = "name can't be that of a file";

/// How far before a click a piece may begin, in bytes.
const BEFORE_MAX: usize = 4096;

/// How much work all searches for one message may be, in the units of [`Regexp::find_within`].
const WORK_MAX: u64 = 10_000_000;

/// The most arguments of a program, its name among them, and their bytes.
const ARGS_MAX: usize = 32;
const ARGS_LEN_MAX: usize = 8 << 10;

/// Where a rule or a set is: the number of the file, for [`Rules::file`], and the line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Place {
    file: usize,
    pub line: usize,
}

/// Why rules can't be read, and where.
#[derive(Debug, PartialEq, Eq)]
pub struct Fault {
    pub file: String,
    pub line: usize,
    pub why: &'static str,
}

impl fmt::Display for Fault {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        write!(f, "{}:{}: {}", self.file, self.line, self.why)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FileKind {
    /// Anything but a directory.
    File,
    Dir,
}

/// What rules want of the world.
pub trait Host {
    /// What is at `path`, which is whole and cleaned, or `None` if nothing is.
    fn kind(&mut self, path: &str) -> Option<FileKind>;

    /// Hear why the set or rule at `place` didn't take the message.
    fn missed(&mut self, place: Place, why: &'static str);
}

/// What is to be done with a message.
#[derive(Debug)]
pub struct Fit {
    /// The set that took it, or `None` if it goes unchanged where it says itself.
    pub place: Option<Place>,
    pub message: Message,
    pub start: Option<Start>,
}

/// A program to start if nobody has the port open.
#[derive(Debug)]
pub struct Start {
    /// Whether the message is kept for the program.
    pub is_client: bool,
    /// The program and its arguments, or why they can't be given.
    pub args: Result<Vec<Vec<u8>>, &'static str>,
}

/// Rules, with their variables and ports.
#[derive(Default)]
pub struct Rules {
    files: Vec<String>,
    variables: Vec<(Vec<u8>, Vec<u8>)>,
    ports: Vec<String>,
    sets: Vec<Set>,
    /// What is held, as [`parse`] counts it.
    len: usize,
}

struct Set {
    place: Place,
    patterns: Vec<Rule>,
    to: Option<Rule>,
    program: Option<Rule>,
    regexps: Vec<Regexp>,
}

struct Rule {
    place: Place,
    object: Object,
    verb: Verb,
    words: Vec<Word>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Object {
    Arg,
    Attr,
    Data,
    Dst,
    Src,
    Type,
    Wdir,
    Plumb,
}

enum Verb {
    Is,
    /// With the number of the pattern in its set.
    Matches(usize),
    IsFile,
    IsDir,
    Set,
    /// The names and values that are added.
    Add(Vec<(Vec<u8>, Word)>),
    Delete,
    To,
    Start,
    Client,
}

impl Object {
    fn name(self) -> &'static str {
        match self {
            Object::Arg => "arg",
            Object::Attr => "attr",
            Object::Data => "data",
            Object::Dst => "dst",
            Object::Src => "src",
            Object::Type => "type",
            Object::Wdir => "wdir",
            Object::Plumb => "plumb",
        }
    }
}

impl Verb {
    fn name(&self) -> &'static str {
        match self {
            Verb::Is => "is",
            Verb::Matches(_) => "matches",
            Verb::IsFile => "isfile",
            Verb::IsDir => "isdir",
            Verb::Set => "set",
            Verb::Add(_) => "add",
            Verb::Delete => "delete",
            Verb::To => "to",
            Verb::Start => "start",
            Verb::Client => "client",
        }
    }
}

impl Rules {
    /// The name of the file of `place`.
    pub fn file(&self, place: Place) -> &str {
        self.files.get(place.file).map_or("", |file| file)
    }

    /// The ports in the order in which they were named.
    pub fn ports(&self) -> impl Iterator<Item = &str> {
        self.ports.iter().map(|port| &port[..])
    }

    /// The rules as text that reads in as the same, first a set of all ports.
    pub fn to_text(&self) -> Result<Vec<u8>, &'static str> {
        let mut text = Vec::new();
        for port in &self.ports {
            add(&mut text, b"plumb to ")?;
            write_text(port.as_bytes(), &mut text)?;
            add(&mut text, b"\n")?;
        }
        add(&mut text, b"\n")?;
        for set in &self.sets {
            for rule in set.patterns.iter().chain(&set.to).chain(&set.program) {
                for part in [rule.object.name(), "\t", rule.verb.name(), "\t"] {
                    add(&mut text, part.as_bytes())?;
                }
                for (i, word) in rule.words.iter().enumerate() {
                    if i > 0 {
                        add(&mut text, b" ")?;
                    }
                    word.write(&mut text)?;
                }
                add(&mut text, b"\n")?;
            }
            add(&mut text, b"\n")?;
        }
        Ok(text)
    }

    /// No rules, but the same ports.
    pub fn only_ports(&self) -> Result<Rules, &'static str> {
        let mut rules = Rules::default();
        for port in &self.ports {
            push(&mut rules.ports, own(port)?)?;
        }
        Ok(rules)
    }

    /// What is to be done with `message`.
    pub fn apply(&self, message: &Message, host: &mut dyn Host) -> Result<Fit, &'static str> {
        let click = message.attributes.get(b"click").map(number).transpose()?;
        let click = click.map(|click| place_of(&message.data, click));
        message.pack()?;
        let mut work = WORK_MAX;
        for set in &self.sets {
            let port = set.port();
            if !message.dst.is_empty() && port.is_some_and(|port| port != message.dst) {
                host.missed(set.place, ERR_OTHER_PORT);
                continue;
            }
            let mut state = State::new(message, click, &set.regexps, &mut work)?;
            match set.run(&mut state, host) {
                Ok(start) => {
                    return Ok(Fit { place: Some(set.place), message: state.message, start });
                }
                Err((_, why)) if [ERR_NOMEM, ERR_SLOW].contains(&why) => return Err(why),
                Err((place, why)) => host.missed(place, why),
            }
        }
        if message.dst.is_empty() {
            return Err(ERR_NO_RULE);
        }
        Ok(Fit { place: None, message: message.try_clone()?, start: None })
    }
}

impl Set {
    fn port(&self) -> Option<&[u8]> {
        self.to.as_ref()?.words.first()?.as_text()
    }

    /// Change `state` as the set says and return what it starts, or fail with the rule that doesn't
    /// fit.
    fn run(
        &self,
        state: &mut State,
        host: &mut dyn Host,
    ) -> Result<Option<Start>, (Place, &'static str)> {
        for rule in &self.patterns {
            rule.fit(state, host).map_err(|why| (rule.place, why))?;
        }
        let at_set = |why| (self.place, why);
        if state.is_clicked {
            state.message.attributes.remove(b"click");
        }
        if let Some(piece) = state.piece.take() {
            state.message.data = copy(&state.message.data[piece]).map_err(at_set)?;
        }
        if let (true, Some(port)) = (state.message.dst.is_empty(), self.port()) {
            state.message.dst = copy(port).map_err(at_set)?;
        }
        state.message.pack().map_err(at_set)?;
        let Some(rule) = &self.program else { return Ok(None) };
        let args = match rule.args(state) {
            Err(ERR_NOMEM) => return Err((rule.place, ERR_NOMEM)),
            args => args,
        };
        Ok(Some(Start { is_client: matches!(rule.verb, Verb::Client), args }))
    }
}

impl Rule {
    /// Do what the pattern says, or fail if it doesn't fit.
    fn fit(&self, state: &mut State, host: &mut dyn Host) -> Result<(), &'static str> {
        let word = self.words.first().ok_or(ERR_ARGUMENT)?;
        let is_fit = match &self.verb {
            Verb::Is => word.as_text() == Some(state.field(self.object)),
            Verb::Matches(n) => state.matches(self.object, *n)?,
            Verb::IsFile | Verb::IsDir => {
                let is_dir = matches!(self.verb, Verb::IsDir);
                let named;
                let name = if self.object == Object::Arg {
                    named = word.expand(state, MESSAGE_MAX)?;
                    &named[..]
                } else {
                    state.field(self.object)
                };
                let path = file_name(&state.message.wdir, name)?;
                let wanted = if is_dir { FileKind::Dir } else { FileKind::File };
                if host.kind(&path) != Some(wanted) {
                    return Err(if is_dir { ERR_NO_DIR } else { ERR_NO_FILE });
                }
                *(if is_dir { &mut state.dir } else { &mut state.file }) = path;
                true
            }
            Verb::Set => {
                let value = word.expand(state, MESSAGE_MAX)?;
                state.set(self.object, value)?;
                true
            }
            Verb::Add(pairs) => {
                for (name, value) in pairs {
                    let value = value.expand(state, MESSAGE_MAX)?;
                    state.message.attributes.set(name, &value)?;
                    state.message.check_header()?;
                }
                true
            }
            Verb::Delete => {
                let name = word.expand(state, MESSAGE_MAX)?;
                state.message.attributes.remove(&name);
                true
            }
            Verb::To | Verb::Start | Verb::Client => true,
        };
        if is_fit { Ok(()) } else { Err(ERR_NO_FIT) }
    }

    /// The program and its arguments.
    fn args(&self, state: &State) -> Result<Vec<Vec<u8>>, &'static str> {
        let mut args = Vec::new();
        let mut left = ARGS_LEN_MAX;
        for word in &self.words {
            let arg = word.expand(state, left).map_err(|why| match why {
                ERR_LONG => ERR_ARGS,
                _ => why,
            })?;
            left -= arg.len();
            push(&mut args, arg)?;
        }
        Ok(args)
    }
}

/// A message while a set is tried on it.
struct State<'a> {
    message: Message,
    /// What the last pattern that matched has as `$0` to `$9`.
    groups: [Vec<u8>; 10],
    file: String,
    dir: String,
    /// The click, as an offset into the data.
    click: Option<usize>,
    /// Whether a pattern has used the click.
    is_clicked: bool,
    /// The piece that it found, unless the data was set since.
    piece: Option<Range<usize>>,
    regexps: &'a [Regexp],
    work: &'a mut u64,
}

impl<'a> State<'a> {
    fn new(
        message: &Message,
        click: Option<usize>,
        regexps: &'a [Regexp],
        work: &'a mut u64,
    ) -> Result<State<'a>, &'static str> {
        Ok(State {
            message: message.try_clone()?,
            groups: Default::default(),
            file: String::new(),
            dir: String::new(),
            click,
            is_clicked: false,
            piece: None,
            regexps,
            work,
        })
    }

    fn field(&self, object: Object) -> &[u8] {
        match object {
            Object::Data => &self.message.data,
            Object::Dst => &self.message.dst,
            Object::Src => &self.message.src,
            Object::Type => &self.message.kind,
            Object::Wdir => &self.message.wdir,
            Object::Arg | Object::Attr | Object::Plumb => b"",
        }
    }

    fn set(&mut self, object: Object, value: Vec<u8>) -> Result<(), &'static str> {
        if object != Object::Data {
            check(&value)?;
        }
        let field = match object {
            Object::Data => {
                self.piece = None;
                &mut self.message.data
            }
            Object::Wdir if !value.is_empty() && value[0] != b'/' => return Err(ERR_RELATIVE),
            Object::Wdir => &mut self.message.wdir,
            Object::Dst => &mut self.message.dst,
            Object::Src => &mut self.message.src,
            Object::Type => &mut self.message.kind,
            Object::Arg | Object::Attr | Object::Plumb => return Ok(()),
        };
        *field = value;
        self.message.check_header()
    }

    /// Whether the pattern `n` fits the field, and for data with a click a piece around that.
    fn matches(&mut self, object: Object, n: usize) -> Result<bool, &'static str> {
        let click = self.click.filter(|_| object == Object::Data);
        let regexp = &self.regexps[n];
        let mut left = *self.work;
        let text = self.field(object);
        let found = match click {
            Some(click) => find_around(regexp, text, click, &mut left),
            None => regexp
                .find_within(text, 0, &mut left)
                .map(|found| found.filter(|found| found.range() == (0..text.len()))),
        };
        let found = found.map_err(|err| match err {
            regexp::Error::TooSlow => ERR_SLOW,
            _ => err.as_str(),
        });
        let Some(found) = found? else {
            *self.work = left;
            return Ok(false);
        };
        let mut groups: [Vec<u8>; 10] = Default::default();
        for (n, group) in groups.iter_mut().enumerate() {
            *group = copy(found.group(n).map_or(b"", |range| &text[range]))?;
        }
        *self.work = left;
        if click.is_some() {
            if self.piece.as_ref().is_some_and(|piece| *piece != found.range()) {
                return Ok(false);
            }
            self.is_clicked = true;
            self.piece = Some(found.range());
        }
        self.groups = groups;
        Ok(true)
    }

    /// Add the value of `special` to `to`.
    fn write(&self, special: Special, to: &mut Vec<u8>) -> Result<(), &'static str> {
        match special {
            Special::Group(n) => add(to, &self.groups[n]),
            Special::Field(object) => add(to, self.field(object)),
            Special::Attributes => self.message.attributes.write(to),
            Special::File => add(to, self.file.as_bytes()),
            Special::Dir => add(to, self.dir.as_bytes()),
        }
    }
}

/// The number of a click.  One too large for any text is the largest.
fn number(digits: &[u8]) -> Result<usize, &'static str> {
    if digits.is_empty() || !digits.iter().all(u8::is_ascii_digit) {
        return Err(ERR_CLICK);
    }
    let digit = |byte: u8| usize::from(byte - b'0');
    Ok(digits
        .iter()
        .fold(0, |all: usize, &byte| all.saturating_mul(10).saturating_add(digit(byte))))
}

/// Where the character with the number `click` begins, or the end of `text`.
fn place_of(text: &[u8], click: usize) -> usize {
    let mut at = 0;
    for _ in 0..click {
        match regexp::decode(&text[at..]) {
            Some((_, len)) => at += len,
            None => break,
        }
    }
    at
}

/// The first match that contains or touches `place`.  The search begins at most [`BEFORE_MAX`]
/// bytes before that, and goes on where a match ends that doesn't reach it.
fn find_around(
    regexp: &Regexp,
    text: &[u8],
    place: usize,
    work: &mut u64,
) -> Result<Option<Match>, regexp::Error> {
    let after = |at: usize| at + regexp::decode(&text[at..]).map_or(1, |(_, len)| len);
    let mut start = 0;
    while start + BEFORE_MAX < place {
        start = after(start);
    }
    while start <= place {
        let Some(found) = regexp.find_within(text, start, work)? else { break };
        if found.start() > place {
            break;
        }
        if found.end() >= place {
            return Ok(Some(found));
        }
        start = after(start).max(found.end());
    }
    Ok(None)
}

/// The whole path that `name` means in the directory `wdir`.
fn file_name(wdir: &[u8], name: &[u8]) -> Result<String, &'static str> {
    let text = |bytes| core::str::from_utf8(bytes).map_err(|_| ERR_FILE_NAME);
    let name = text(name)?;
    if name.is_empty() || name.starts_with('#') {
        return Err(ERR_FILE_NAME);
    }
    let (mut joined, mut cleaned) = ([0; 4 * path::PATH_MAX], [0; path::PATH_MAX]);
    let dir = if name.starts_with('/') { "" } else { text(wdir)? };
    let path = path::join(dir, name, &mut joined).map_err(|_| ERR_FILE_NAME)?;
    if !path.starts_with('/') || !path.chars().all(is_shown) {
        return Err(ERR_FILE_NAME);
    }
    own(path::clean(path, &mut cleaned).map_err(|_| ERR_FILE_NAME)?)
}

/// Whether `c` neither controls a terminal nor changes the direction in which text is shown.
pub fn is_shown(c: char) -> bool {
    let turns = matches!(
        c,
        '\u{61c}'
            | '\u{200e}'
            | '\u{200f}'
            | '\u{202a}'..='\u{202e}'
            | '\u{2066}'..='\u{2069}'
    );
    !c.is_control() && !turns
}

fn own(text: &str) -> Result<String, &'static str> {
    let mut own = String::new();
    own.try_reserve_exact(text.len()).map_err(|_| ERR_NOMEM)?;
    own.push_str(text);
    Ok(own)
}
