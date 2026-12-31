//! Reads rules.

use alloc::string::String;
use alloc::vec::Vec;

use regexp::Regexp;

use super::word::{Known, Special, Word, is_done};
use super::*;
use crate::attributes::skip_blanks;
use crate::{ERR_ZERO, copy, push};

/// The most bytes of all words that are held, and [`WORD`] for each.  Those of ports aren't
/// counted.
const RULES_MAX: usize = 128 << 10;

/// No less than what a line of rules has besides its words.
const WORD: usize = 16;

/// The most bytes of all files that are read at once, one that is included again counted again.  It
/// is enough for all that [`Rules::to_text`] gives.
pub const FILES_MAX: usize = 2 * RULES_MAX + (16 << 10);

/// How deep files may be nested below the first.
const DEPTH_MAX: usize = 10;

const PORTS_MAX: usize = 64;

/// The most bytes in the name of a port.
const PORT_MAX: usize = 64;

/// The files that the plumber has itself, whose names no port can have.
const TAKEN: [&str; 7] = ["send", "rules", "log", "trial", "one", ".", ".."];

/// Where files are that are included by name.
const DIR: &str = "/lib/plumb/";

/// Reads the file with a path that begins with `/`.
type Include<'a> = &'a mut dyn FnMut(&str) -> Result<Vec<u8>, &'static str>;

impl Rules {
    /// Add the rules in `text`, which is the file `name` from the line `line` on, after those that
    /// are there.  With an error all stays as it was.  `include` reads the files that are named in
    /// it.
    pub fn add(
        &mut self,
        name: &str,
        line: usize,
        text: &[u8],
        include: Include,
    ) -> Result<(), Fault> {
        let before = [self.files.len(), self.ports.len(), self.sets.len(), self.len];
        let mut variables = Vec::new();
        let copied = self.variables.iter().try_for_each(|(name, value)| {
            let variable = (copy(name)?, copy(value)?);
            push(&mut variables, variable)
        });
        let start = Place { file: self.files.len(), line };
        let mut parser =
            Parser { rules: self, set: Vec::new(), regexps: Vec::new(), left: FILES_MAX, include };
        let result = copied
            .map_err(|why| (start, why))
            .and_then(|()| parser.file(name, text, start, line, 0))
            .and_then(|()| parser.end());
        let Err((place, why)) = result else { return Ok(()) };
        let file = own(self.file(place)).unwrap_or_default();
        let [files, ports, sets, len] = before;
        self.files.truncate(files);
        self.ports.truncate(ports);
        self.sets.truncate(sets);
        self.len = len;
        if copied.is_ok() {
            self.variables = variables;
        }
        Err(Fault { file, line: place.line, why })
    }
}

type Result<T, E = (Place, &'static str)> = core::result::Result<T, E>;

struct Parser<'a> {
    rules: &'a mut Rules,
    /// The rules of the set that is being read.
    set: Vec<Rule>,
    regexps: Vec<Regexp>,
    /// How many bytes of files can still be read.
    left: usize,
    include: Include<'a>,
}

impl Parser<'_> {
    /// Read `text`, the file `name` from the line `first` on, which is included at `from`.
    fn file(
        &mut self,
        name: &str,
        text: &[u8],
        from: Place,
        first: usize,
        depth: usize,
    ) -> Result<()> {
        let left = self.left.checked_sub(name.len() + text.len()).ok_or((from, ERR_RULES))?;
        self.left = left;
        let file = self.rules.files.len();
        own(name).and_then(|name| push(&mut self.rules.files, name)).map_err(|why| (from, why))?;
        if text.is_empty() {
            return Ok(());
        }
        let text = text.strip_suffix(b"\n").unwrap_or(text);
        for (i, line) in text.split(|&byte| byte == b'\n').enumerate() {
            let place = Place { file, line: first + i };
            self.line(line, place, depth)?;
        }
        Ok(())
    }

    fn line(&mut self, line: &[u8], place: Place, depth: usize) -> Result<()> {
        let at = |why| (place, why);
        if line.contains(&0) {
            return Err(at(ERR_ZERO));
        }
        let line = skip_blanks(line);
        if is_done(line) {
            return self.end();
        }
        if let Some(rest) = line.strip_prefix(b"include") {
            let path = included(rest).map_err(at)?;
            if depth == DEPTH_MAX {
                return Err(at(ERR_DEEP));
            }
            let text = (self.include)(&path).map_err(at)?;
            return self.file(&path, &text, place, 1, depth + 1);
        }
        if let Some((name, value)) = assignment(line) {
            self.end()?;
            return self.assign(name, value).map_err(at);
        }
        let rule = self.rule(line, place).map_err(at)?;
        push(&mut self.set, rule).map_err(at)
    }

    fn assign(&mut self, name: &[u8], value: &[u8]) -> Result<(), &'static str> {
        let (word, rest) = Word::read(value, Known::Own(&self.rules.variables))?;
        if !is_done(rest) {
            return Err(ERR_WORDS);
        }
        self.count(&word)?;
        let value = copy(word.as_text().unwrap_or(b""))?;
        let variables = &mut self.rules.variables;
        if let Some((_, old)) = variables.iter_mut().find(|(known, _)| known == name) {
            self.rules.len -= old.len() + WORD;
            *old = value;
            return Ok(());
        }
        push(variables, (copy(name)?, value))
    }

    /// Count `word` to the limit of all.
    fn count(&mut self, word: &Word) -> Result<(), &'static str> {
        self.rules.len += word.len() + WORD;
        if self.rules.len > RULES_MAX { Err(ERR_RULES) } else { Ok(()) }
    }

    fn rule(&mut self, line: &[u8], place: Place) -> Result<Rule, &'static str> {
        let (object, rest) = split_word(line);
        let (verb, rest) = split_word(rest);
        if verb.is_empty() {
            return Err(ERR_RULE);
        }
        let object = object_named(object).ok_or(ERR_OBJECT)?;
        let has_verb = match verb {
            b"is" | b"matches" => !matches!(object, Object::Arg | Object::Attr | Object::Plumb),
            b"isfile" | b"isdir" => matches!(object, Object::Arg | Object::Data | Object::Wdir),
            b"set" => !matches!(object, Object::Arg | Object::Attr | Object::Plumb),
            b"add" | b"delete" => object == Object::Attr,
            b"to" | b"start" | b"client" => object == Object::Plumb,
            _ => return Err(ERR_VERB),
        };
        if !has_verb {
            return Err(ERR_NEVER);
        }
        if rest.is_empty() {
            return Err(ERR_ARGUMENT);
        }
        let words = self.words(verb, rest)?;
        let word = words.first().ok_or(ERR_ARGUMENT)?;
        let verb = self.verb(object, verb, word)?;
        if object != Object::Plumb && !self.has_looked(&words) {
            return Err(ERR_NOT_LOOKED);
        }
        Ok(Rule { place, object, verb, words })
    }

    /// The argument of `verb`, or all of them for one that starts a program.
    fn words(&mut self, verb: &[u8], mut rest: &[u8]) -> Result<Vec<Word>, &'static str> {
        let has_many = matches!(verb, b"start" | b"client");
        let mut words = Vec::new();
        while !rest.is_empty() {
            let own = &self.rules.variables;
            let known = match verb {
                b"is" | b"matches" | b"to" => Known::Own(own),
                _ => Known::All(own),
            };
            let (word, after) = Word::read(rest, known)?;
            if verb != b"to" {
                self.count(&word)?;
            }
            push(&mut words, word)?;
            rest = skip_blanks(after);
            if has_many && words.len() > ARGS_MAX {
                return Err(ERR_ARGS);
            }
            if !has_many && !is_done(rest) {
                return Err(ERR_WORDS);
            }
            if !has_many {
                break;
            }
        }
        Ok(words)
    }

    fn verb(&mut self, object: Object, verb: &[u8], word: &Word) -> Result<Verb, &'static str> {
        let text = word.as_text();
        Ok(match verb {
            b"is" => Verb::Is,
            b"matches" => {
                let is_set = |rule: &Rule| rule.object == object && matches!(rule.verb, Verb::Set);
                if object == Object::Data && self.set.iter().any(is_set) {
                    return Err(ERR_AFTER_SET);
                }
                let regexp = Regexp::new(text.unwrap_or(b"")).map_err(regexp::Error::as_str)?;
                push(&mut self.regexps, regexp)?;
                Verb::Matches(self.regexps.len() - 1)
            }
            b"isfile" => Verb::IsFile,
            b"isdir" => Verb::IsDir,
            b"set" => Verb::Set,
            b"add" => Verb::Add(word.pairs()?),
            b"delete" => {
                let is_name = |text: &[u8]| {
                    !text.is_empty() && !text.iter().any(|byte| b" \t'=".contains(byte))
                };
                if text.is_some_and(|text| !is_name(text)) {
                    return Err(ERR_NAME);
                }
                Verb::Delete
            }
            b"to" => {
                self.port(text.unwrap_or(b""))?;
                Verb::To
            }
            _ => {
                let name = text.and_then(|name| core::str::from_utf8(name).ok());
                name.filter(|name| is_path(name)).ok_or(ERR_PROGRAM)?;
                if verb == b"start" { Verb::Start } else { Verb::Client }
            }
        })
    }

    /// Whether the set has looked for the files whose names `words` have.
    fn has_looked(&self, words: &[Word]) -> bool {
        let has = |special| words.iter().any(|word| word.has(special));
        let is_file = |rule: &Rule| matches!(rule.verb, Verb::IsFile);
        let is_dir = |rule: &Rule| matches!(rule.verb, Verb::IsDir);
        (!has(Special::File) || self.set.iter().any(is_file))
            && (!has(Special::Dir) || self.set.iter().any(is_dir))
    }

    /// Take the port `name` among those that there are.
    fn port(&mut self, name: &[u8]) -> Result<(), &'static str> {
        let name = core::str::from_utf8(name).map_err(|_| ERR_PORT)?;
        let is_good = |c| is_shown(c) && c != '/' && c != ' ';
        if name.is_empty()
            || name.len() > PORT_MAX
            || TAKEN.contains(&name)
            || !name.chars().all(is_good)
        {
            return Err(ERR_PORT);
        }
        let ports = &mut self.rules.ports;
        if ports.iter().any(|port| port == name) {
            return Ok(());
        }
        if ports.len() == PORTS_MAX {
            return Err(ERR_PORTS);
        }
        push(ports, own(name)?)
    }

    /// End the set that is being read.
    fn end(&mut self) -> Result<()> {
        let Some(place) = self.set.first().map(|rule| rule.place) else { return Ok(()) };
        let at = |why| (place, why);
        for rule in &self.set {
            if rule.object == Object::Plumb && !self.has_looked(&rule.words) {
                return Err((rule.place, ERR_NOT_LOOKED));
            }
        }
        let regexps = core::mem::take(&mut self.regexps);
        let mut set = Set { place, patterns: Vec::new(), to: None, program: None, regexps };
        let (mut ports, mut programs) = (0, 0);
        for rule in core::mem::take(&mut self.set) {
            match rule.verb {
                Verb::To => {
                    ports += 1;
                    set.to = Some(rule);
                }
                Verb::Start | Verb::Client => {
                    programs += 1;
                    set.program = Some(rule);
                }
                _ => push(&mut set.patterns, rule).map_err(at)?,
            }
        }
        let is_client = set.program.as_ref().is_some_and(|rule| matches!(rule.verb, Verb::Client));
        let why = match (set.patterns.is_empty(), ports, programs) {
            (true, _, 0) => return Ok(()),
            (true, ..) => ERR_NO_PATTERN,
            (false, 0, 0) => ERR_NO_ACTION,
            (false, 2.., _) => ERR_TWO_PORTS,
            (false, _, 2..) => ERR_TWO_PROGRAMS,
            (false, 0, _) if is_client => ERR_NO_PORT,
            _ => return push(&mut self.rules.sets, set).map_err(at),
        };
        Err(at(why))
    }
}

fn object_named(name: &[u8]) -> Option<Object> {
    Some(match name {
        b"arg" => Object::Arg,
        b"attr" => Object::Attr,
        b"data" => Object::Data,
        b"dst" => Object::Dst,
        b"src" => Object::Src,
        b"type" | b"kind" => Object::Type,
        b"wdir" => Object::Wdir,
        b"plumb" => Object::Plumb,
        _ => return None,
    })
}

/// What is before the first blank, and what is after all that follow it.
fn split_word(line: &[u8]) -> (&[u8], &[u8]) {
    let len = line.iter().take_while(|byte| !b" \t".contains(byte)).count();
    (&line[..len], skip_blanks(&line[len..]))
}

/// The name of the variable that `line` sets, and what is after the `=`.
fn assignment(line: &[u8]) -> Option<(&[u8], &[u8])> {
    let len = line.iter().take_while(|byte| byte.is_ascii_alphanumeric()).count();
    let value = skip_blanks(&line[len..]).strip_prefix(b"=")?;
    line[0].is_ascii_alphabetic().then(|| (&line[..len], skip_blanks(value)))
}

/// Whether `name` is a path from `/`, or a name without one.
fn is_path(name: &str) -> bool {
    let is_named = name.starts_with('/') || !name.contains('/');
    is_named && !name.is_empty() && !name.starts_with('#') && name.chars().all(is_shown)
}

/// The path of the file that a line names after `include`.
fn included(rest: &[u8]) -> Result<String, &'static str> {
    let name = skip_blanks(rest);
    if name.len() == rest.len() || is_done(name) {
        return Err(ERR_INCLUDE);
    }
    let (word, rest) = Word::read(name, Known::Nothing)?;
    if !is_done(rest) {
        return Err(ERR_WORDS);
    }
    let name = core::str::from_utf8(word.as_text().unwrap_or(b"")).map_err(|_| ERR_INCLUDE)?;
    if !is_path(name) {
        return Err(ERR_INCLUDE);
    }
    let dir = if name.starts_with('/') { "" } else { DIR };
    let mut path = String::new();
    path.try_reserve_exact(dir.len() + name.len()).map_err(|_| ERR_NOMEM)?;
    path.push_str(dir);
    path.push_str(name);
    Ok(path)
}
