//! Running commands.

use alloc::{format, vec::Vec};

use super::{Condition, Job, MAX_RUNNING, OWN, Run, Shell, Stop, Task};
use crate::{
    AndOr, Assignment, Case, Command, Connective, Error, List, Literal, Pipeline, Redirection,
    Simple, Word, World, arguments, here_document, matches_any, patterns, print_assignment,
    print_words,
};

/// The value of a variable.
type Value = Vec<Vec<u8>>;

/// What a command changed that ends with it.
struct Scope {
    /// How many descriptors were put aside before.
    saved: usize,
    /// The variables it assigned, and what they were if they had been assigned before.
    variables: Vec<(Vec<u8>, Option<Value>)>,
}

impl Shell<'_> {
    pub(super) fn list(&mut self, list: &List) -> Run {
        for item in &list.items {
            if item.is_background {
                self.background(&item.command)?;
            } else {
                self.command(&item.command, false)?;
            }
        }
        self.check_note()
    }

    fn background(&mut self, command: &Command) -> Run {
        self.check_note()?;
        self.state.last_if = Condition::Missing;
        let job = Job { task: Task::Command(command), copies: Vec::new(), is_background: true };
        let started = self.start_job(&job);
        let pid = self.require(b"", started)?;
        self.expect(pid, true);
        self.set_private(b"apid", Vec::from([format!("{pid}").into_bytes()]));
        Ok(())
    }

    /// Run a command.  When `is_last` is set the process has nothing to do after it, and
    /// may become the program that it is.
    pub(super) fn command(&mut self, command: &Command, is_last: bool) -> Run {
        self.check_note()?;
        if self.state.depth == MAX_RUNNING {
            return Err(self.give_up(b"", &Error::new("commands nested too deeply")));
        }
        self.state.depth += 1;
        let names = self.state.names.len();
        let outer_names = core::mem::replace(&mut self.state.outer_names, names);
        let result = self.command_of_any_kind(command, is_last);
        self.close_names(names);
        self.state.outer_names = outer_names;
        self.state.depth -= 1;
        if !matches!(command, Command::If { .. } | Command::IfNot(_)) {
            self.state.last_if = Condition::Missing;
        }
        result
    }

    fn command_of_any_kind(&mut self, command: &Command, is_last: bool) -> Run {
        match command {
            Command::Simple(simple) => {
                self.simple(simple, is_last)?;
                self.check_failure()
            }
            Command::Match { subject, patterns: words } => {
                self.matching(core::slice::from_ref(subject), words)?;
                self.check_failure()
            }
            Command::Block(list) => self.list_or_nothing(list),
            Command::Scoped(scoped) => {
                let mut scope = self.open_scope();
                let result = self
                    .assign(&mut scope, &scoped.assignments)
                    .and_then(|()| self.redirect(&scoped.redirections))
                    .and_then(|()| self.command(&scoped.command, false));
                self.close_scope(scope);
                result
            }
            Command::Pipeline(pipeline) => {
                self.labelled(self.front(command), |shell| shell.pipeline(pipeline))?;
                self.check_failure()
            }
            Command::AndOr(and_or) => self.and_or(and_or),
            Command::Not(command) => {
                self.condition(|shell| shell.command(command, false))?;
                let status: &[u8] = if self.is_true() { b"false" } else { b"" };
                self.set_status(status);
                Ok(())
            }
            Command::Subshell(command) => {
                let status = self.labelled(self.front(command), |shell| {
                    let started = shell.start(Task::Command(command), &[]);
                    let pid = shell.require(b"", started)?;
                    shell.expect(pid, false);
                    shell.wait_for(pid, false)
                })?;
                self.set_status(&status);
                self.check_failure()
            }
            Command::If { condition, body } => {
                self.condition(|shell| shell.list_or_nothing(condition))?;
                let is_true = self.is_true();
                let result = if is_true { self.command(body, false) } else { Ok(()) };
                self.state.last_if = if is_true {
                    Condition::True
                } else {
                    let status = self.status();
                    self.set_status(b"");
                    Condition::False(status)
                };
                result
            }
            Command::IfNot(body) => match core::mem::take(&mut self.state.last_if) {
                Condition::Missing => {
                    Err(self.give_up(b"", &Error::new("if not does not follow if")))
                }
                Condition::True => {
                    self.state.last_if = Condition::True;
                    Ok(())
                }
                Condition::False(status) => {
                    self.set_status(&status);
                    self.command(body, false)
                }
            },
            Command::For { name, words, body } => {
                let values = match words {
                    Some(words) => self.arguments(words)?,
                    None => self.variable(b"*").to_vec(),
                };
                if values.is_empty() {
                    self.set_status(b"");
                }
                for value in values {
                    self.set(name, Vec::from([value]));
                    self.command(body, false)?;
                }
                Ok(())
            }
            Command::While { condition, body } => {
                let mut status = Vec::new();
                loop {
                    self.check_note()?;
                    self.condition(|shell| shell.list_or_nothing(condition))?;
                    if !self.is_true() {
                        break;
                    }
                    self.command(body, false)?;
                    status = self.status();
                }
                self.set_status(&status);
                Ok(())
            }
            Command::Switch { subject, cases } => self.switch(subject, cases),
            Command::Function { names, body } => {
                self.set_status(b"");
                for name in names {
                    self.set_function(name, Some(body.clone()));
                }
                Ok(())
            }
            Command::RemoveFunction { names } => {
                self.set_status(b"");
                for name in names {
                    self.set_function(name, None);
                }
                Ok(())
            }
        }
    }

    /// Run what `-e` and `-s` don't look at.
    fn condition(&mut self, run: impl FnOnce(&mut Self) -> Run) -> Run {
        self.state.conditions += 1;
        let result = run(self);
        self.state.conditions -= 1;
        result
    }

    /// Do what `-e` and `-s` ask for after a command that may have failed.  A note that
    /// gives commands up comes first, as it may be why this one failed.
    fn check_failure(&mut self) -> Run {
        if self.state.conditions > 0 || self.is_true() {
            return Ok(());
        }
        if self.is_given_up() {
            return self.check_note();
        }
        if self.has_flag(b's') {
            let line = [&self.status()[..], b"\n"].concat();
            let _ = self.machine.write(2, &line);
        }
        if self.has_flag(b'e') { Err(Stop::Exit) } else { Ok(()) }
    }

    fn and_or(&mut self, and_or: &AndOr) -> Run {
        let last = and_or.rest.len();
        for index in 0..=last {
            let command = match index.checked_sub(1).map(|index| &and_or.rest[index]) {
                None => &*and_or.first,
                Some((connective, _)) if self.is_true() != (*connective == Connective::And) => {
                    continue;
                }
                Some((_, command)) => command,
            };
            if index == last {
                return self.command(command, false);
            }
            self.condition(|shell| shell.command(command, false))?;
        }
        Ok(())
    }

    /// Start every command, and wait for them all.
    fn pipeline(&mut self, pipeline: &Pipeline) -> Run {
        let commands =
            core::iter::once(&*pipeline.first).chain(pipeline.rest.iter().map(|next| &next.1));
        let mut pipes = pipeline.rest.iter().map(|next| next.0);
        let mut pids = Vec::new();
        let mut input = None;
        let mut failure = None;
        for command in commands {
            let mut copies: Vec<(u32, u32)> = input.into_iter().collect();
            let mut writer = None;
            input = None;
            if let Some(pipe) = pipes.next() {
                match self.pipe() {
                    Ok((ours, theirs)) => {
                        copies.push((theirs, pipe.output));
                        input = Some((ours, pipe.input));
                        writer = Some(theirs);
                    }
                    Err(error) => failure = Some(error),
                }
            }
            let is_own = copies.iter().any(|copy| OWN.contains(&copy.1) || copy.1 >= OWN.end);
            if is_own {
                failure = Some(Error::new("descriptor too large"));
            }
            if failure.is_none() {
                match self.start(Task::Command(command), &copies) {
                    Ok(pid) => {
                        self.expect(pid, false);
                        pids.push(pid);
                    }
                    Err(error) => failure = Some(error),
                }
            }
            let reader = copies.first().filter(|copy| Some(copy.0) != writer).map(|copy| copy.0);
            for end in reader.into_iter().chain(writer) {
                self.close_pipe(end);
            }
            if failure.is_some() {
                break;
            }
        }
        if let Some((reader, _)) = input {
            self.close_pipe(reader);
        }
        let mut statuses = Vec::new();
        for pid in pids {
            statuses.push(self.wait_for(pid, false)?);
        }
        match failure {
            Some(error) => Err(self.give_up(b"", &error)),
            None => {
                self.set_status(&statuses.join(&b'|'));
                Ok(())
            }
        }
    }

    fn switch(&mut self, subject: &Word, cases: &[Case]) -> Run {
        let subject = self.arguments(core::slice::from_ref(subject))?;
        for case in cases {
            let patterns = patterns(&case.patterns, self);
            let patterns = self.require(b"", patterns)?;
            if matches_any(&subject, &patterns) {
                return self.list_or_nothing(&case.body);
            }
        }
        self.set_status(b"");
        Ok(())
    }

    /// `~`, with the subject as a list of one word, or none if it is missing.
    fn matching(&mut self, subject: &[Word], words: &[Word]) -> Run {
        let subject = self.arguments(subject)?;
        let patterns = patterns(words, self);
        let patterns = self.require(b"", patterns)?;
        if self.has_flag(b'x') {
            let mut line = Vec::from([b"~".to_vec()]);
            line.extend(subject.iter().cloned());
            line.extend(patterns.iter().map(|pattern| pattern.bytes().to_vec()));
            let line = print_words(&line);
            let line = line.strip_prefix(b"'~'").unwrap_or(&line);
            let _ = self.machine.write(2, &[b"~", line].concat());
        }
        let is_match = matches_any(&subject, &patterns);
        self.set_status(if is_match { b"" } else { b"no match" });
        Ok(())
    }

    /// The arguments that words come to.
    pub(super) fn arguments(&mut self, words: &[Word]) -> Run<Vec<Vec<u8>>> {
        let values = arguments(words, self).and_then(|values| {
            if values.iter().any(|value| value.contains(&0)) {
                return Err(Error::new("null in argument"));
            }
            Ok(values)
        });
        self.require(b"", values)
    }

    fn simple(&mut self, simple: &Simple, is_last: bool) -> Run {
        let mut scope = self.open_scope();
        let mut is_kept = false;
        let result = if simple.words.is_empty() {
            self.settle(&mut scope, simple)
        } else {
            self.simple_with_words(&mut scope, simple, is_last, &mut is_kept)
        };
        if is_kept {
            self.keep_scope(scope);
        } else {
            self.close_scope(scope);
        }
        result
    }

    /// Do a command of only assignments, which stay if nothing fails, and redirections,
    /// which don't.
    fn settle(&mut self, scope: &mut Scope, simple: &Simple) -> Run {
        self.state.output_status.clear();
        self.assign(scope, &simple.assignments)?;
        self.redirect(&simple.redirections)?;
        scope.variables.clear();
        if !simple.assignments.iter().any(|assignment| assignment.name == b"status") {
            let status = core::mem::take(&mut self.state.output_status);
            self.set_status(&status);
        }
        Ok(())
    }

    fn simple_with_words(
        &mut self,
        scope: &mut Scope,
        simple: &Simple,
        is_last: bool,
        is_kept: &mut bool,
    ) -> Run {
        self.assign(scope, &simple.assignments)?;
        if let [first, second, rest @ ..] = &simple.words[..]
            && is_unquoted(first, b"builtin")
            && is_unquoted(second, b"~")
        {
            self.redirect(&simple.redirections)?;
            let (subject, words) = rest.split_at(rest.len().min(1));
            return self.matching(subject, words);
        }
        let words = self.arguments(&simple.words)?;
        if self.has_flag(b'x') {
            self.trace(&words);
        }
        self.redirect(&simple.redirections)?;
        match words.split_first() {
            Some((name, arguments)) => self.call_by_name(name, arguments, is_last, is_kept),
            None => {
                self.set_status(b"");
                Ok(())
            }
        }
    }

    fn call_by_name(
        &mut self,
        name: &[u8],
        arguments: &[Vec<u8>],
        is_last: bool,
        is_kept: &mut bool,
    ) -> Run {
        match self.state.functions.get(name).cloned() {
            Some(body) => self.call(&body, arguments.to_vec()),
            None => self.builtin_or_program(name, arguments, is_last, is_kept),
        }
    }

    /// Run the body of a function with `$*` set to `arguments`.
    pub(super) fn call(&mut self, body: &List, arguments: Vec<Vec<u8>>) -> Run {
        let old = self.variable(b"*").to_vec();
        self.set_private(b"*", arguments);
        let result = self.list_or_nothing(body);
        self.set_private(b"*", old);
        result
    }

    /// Run the program called `name`.
    pub(super) fn program(&mut self, name: &[u8], arguments: &[Vec<u8>], is_last: bool) -> Run {
        let found = self.find(name);
        let is_program = !name.contains(&b'/')
            || found.as_ref().is_some_and(|path| self.machine.is_program(path));
        let Some(path) = found.filter(|_| is_program) else {
            let error = self.why_no_program(name);
            self.fail(name, &error);
            return Ok(());
        };
        if is_last {
            return self.become_program(name, &path, arguments);
        }
        let status = self.labelled(Some(name), |shell| {
            let started = shell.start(Task::Program { name, path: &path, arguments }, &[]);
            let pid = shell.require(name, started)?;
            shell.expect(pid, false);
            shell.wait_for(pid, false)
        })?;
        self.set_status(&status);
        Ok(())
    }

    /// The path of the program called `name`.
    pub(super) fn find(&mut self, name: &[u8]) -> Option<Vec<u8>> {
        if name.contains(&b'/') {
            return Some(name.to_vec());
        }
        let directories = self.variable(b"path").to_vec();
        directories
            .iter()
            .map(|directory| path_in(directory, name))
            .find(|path| self.machine.is_program(path))
    }

    /// Why `name` can't be run: there is no such file, or only one without the permission.
    pub(super) fn why_no_program(&mut self, name: &[u8]) -> Error {
        let paths = if name.contains(&b'/') {
            [name.to_vec()].into()
        } else {
            let directories = self.variable(b"path").iter();
            directories.map(|directory| path_in(directory, name)).collect::<Vec<_>>()
        };
        let is_there =
            !name.is_empty() && paths.iter().any(|path| self.machine.exists(path).unwrap_or(false));
        Error::new(if is_there { "file is not executable" } else { "file does not exist" })
    }

    /// Print a command for `-x`.
    fn trace(&mut self, words: &[Vec<u8>]) {
        let _ = self.machine.write(2, &print_words(words));
    }

    fn open_scope(&self) -> Scope {
        Scope { saved: self.state.saved.len(), variables: Vec::new() }
    }

    /// Put back all that changed since the scope was opened.
    fn close_scope(&mut self, scope: Scope) {
        while self.state.saved.len() > scope.saved
            && let Some((descriptor, copy)) = self.state.saved.pop()
        {
            let _ = match copy {
                Some(copy) => self.machine.copy(copy, descriptor).and(self.machine.close(copy)),
                None => self.machine.close(descriptor),
            };
        }
        for (name, value) in scope.variables.into_iter().rev() {
            if name != b"status" {
                self.restore(&name, value);
            }
        }
    }

    /// Leave things as they are now.
    fn keep_scope(&mut self, scope: Scope) {
        for (_, copy) in self.state.saved.split_off(scope.saved) {
            let _ = copy.map(|copy| self.machine.close(copy));
        }
    }

    /// Close the pipes that got names since there were `count`.
    fn close_names(&mut self, count: usize) {
        for name in self.state.names.split_off(count) {
            let _ = self.machine.close(name);
        }
    }

    /// Make assignments, in order.
    fn assign(&mut self, scope: &mut Scope, assignments: &[Assignment]) -> Run {
        assignments.iter().try_for_each(|Assignment { name, value }| {
            let value = self.arguments(core::slice::from_ref(value))?;
            if self.has_flag(b'x') {
                let _ = self.machine.write(2, &print_assignment(name, &value));
            }
            scope.variables.push((name.clone(), self.state.variables.get(name).cloned()));
            self.set(name, value);
            Ok(())
        })
    }

    /// Make redirections, in order.
    fn redirect(&mut self, redirections: &[Redirection]) -> Run {
        redirections.iter().try_for_each(|redirection| {
            let mut what = Vec::new();
            let result = self.redirect_one(redirection, &mut what);
            self.require(&what, result)
        })
    }

    /// Make a redirection.  If it fails `what` is what it failed on.
    fn redirect_one(&mut self, redirection: &Redirection, what: &mut Vec<u8>) -> Result<(), Error> {
        match redirection {
            Redirection::File { mode, descriptor, file } => {
                let mut files = arguments(core::slice::from_ref(file), self)?;
                let (Some(file), true) = (files.pop(), files.is_empty()) else {
                    return Err(Error::new("redirection needs one file name"));
                };
                if file.contains(&0) {
                    return Err(Error::new("null in argument"));
                }
                *what = file;
                let opened = self.uninterrupted(|shell| shell.machine.open(what, *mode))?;
                self.redirect_to(opened, *descriptor)
            }
            Redirection::Here { descriptor, document } => {
                *what = b"here document".to_vec();
                let text = here_document(document, self)?;
                let (reader, writer) = self.pipe()?;
                let started = self.start(Task::Write(&text), &[(writer, 1)]);
                self.close_pipe(writer);
                let result = started
                    .and_then(|_| self.put_aside(*descriptor))
                    .and_then(|()| self.machine.copy(reader, *descriptor));
                self.close_pipe(reader);
                result
            }
            Redirection::Copy { descriptor, of } => {
                *what = format!("{of}").into_bytes();
                if OWN.contains(of) {
                    return Err(Error::new("descriptor too large"));
                }
                self.put_aside(*descriptor)?;
                self.machine.copy(*of, *descriptor)
            }
            Redirection::Close { descriptor } => {
                self.put_aside(*descriptor)?;
                let _ = self.machine.close(*descriptor);
                Ok(())
            }
        }
    }

    /// Have `descriptor` be the file that was just opened as `opened`.
    fn redirect_to(&mut self, opened: u32, descriptor: u32) -> Result<(), Error> {
        if opened == descriptor {
            self.state.saved.push((descriptor, None));
            return Ok(());
        }
        let result =
            self.put_aside(descriptor).and_then(|()| self.machine.copy(opened, descriptor));
        let _ = self.machine.close(opened);
        result
    }

    /// Keep what `descriptor` is, to be put back when the scope is closed.
    fn put_aside(&mut self, descriptor: u32) -> Result<(), Error> {
        if descriptor >= OWN.start {
            return Err(Error::new("descriptor too large"));
        }
        let own = self.free_own()?;
        let is_open = self.machine.copy(descriptor, own).is_ok();
        self.state.saved.push((descriptor, is_open.then_some(own)));
        Ok(())
    }
}

/// Whether a word is written as `text`.
fn is_unquoted(word: &Word, text: &[u8]) -> bool {
    Literal::unquoted(text).is_some_and(|text| *word == Word::Literal(text))
}

/// The path of `name` in `directory`, where nothing and `.` are the current one.
pub(super) fn path_in(directory: &[u8], name: &[u8]) -> Vec<u8> {
    match directory {
        b"" | b"." => name.to_vec(),
        _ if directory.ends_with(b"/") => [directory, name].concat(),
        _ => [directory, b"/", name].concat(),
    }
}
