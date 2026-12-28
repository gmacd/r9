//! The tree of a command line.

use alloc::{boxed::Box, rc::Rc, vec::Vec};

use crate::scan;

/// Commands to run in order.  An empty list succeeds.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct List {
    pub items: Vec<Item>,
}

/// A command of a list.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Item {
    pub command: Command,
    /// It ends in `&`: it isn't waited for.
    pub is_background: bool,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Command {
    Simple(Simple),
    /// `~ subject patterns`: true if any element of the subject matches any pattern, so
    /// never for an empty subject.  The subject is for [`arguments`](crate::arguments),
    /// the patterns are for [`patterns`](crate::patterns), and what they come to is for
    /// [`matches_any`](crate::matches_any).
    Match {
        subject: Word,
        patterns: Vec<Word>,
    },
    /// `{list}`
    Block(List),
    /// Assignments and redirections that last as long as a command that isn't simple.
    Scoped(Scoped),
    Pipeline(Pipeline),
    AndOr(AndOr),
    /// `! command`
    Not(Box<Command>),
    /// `@ command`
    Subshell(Box<Command>),
    /// `if(condition) body`
    If {
        condition: List,
        body: Box<Command>,
    },
    /// `if not body`.  Whoever runs it pairs it with the `if` that ran before it, which
    /// may have been on another line of commands; that there was one isn't checked.
    IfNot(Box<Command>),
    /// `for(name in words) body`, or `for(name) body` over `$*` when there are no words.
    For {
        name: Vec<u8>,
        words: Option<Vec<Word>>,
        body: Box<Command>,
    },
    /// `while(condition) body`
    While {
        condition: List,
        body: Box<Command>,
    },
    /// `switch(subject){...}`: the first case that matches runs.  Its subject and patterns
    /// are evaluated and matched as those of [`Command::Match`].
    Switch {
        subject: Word,
        cases: Vec<Case>,
    },
    /// `fn name ... {body}`
    Function {
        names: Vec<Vec<u8>>,
        body: Rc<List>,
    },
    /// `fn name ...`
    RemoveFunction {
        names: Vec<Vec<u8>>,
    },
}

/// A command with its arguments.  The assignments are made in order, then the
/// redirections, and then the words are evaluated, so `x=1 echo $x` writes 1.  With no
/// words the first two stay after the command.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Simple {
    pub assignments: Vec<Assignment>,
    pub words: Vec<Word>,
    pub redirections: Vec<Redirection>,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Scoped {
    pub assignments: Vec<Assignment>,
    pub redirections: Vec<Redirection>,
    pub command: Box<Command>,
}

/// `name=value`.  The value is for [`arguments`](crate::arguments), so its patterns are
/// replaced by names when it is assigned and not when it is used.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Assignment {
    pub name: Vec<u8>,
    pub value: Word,
}

/// Commands joined by pipes, from left to right.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Pipeline {
    pub first: Box<Command>,
    pub rest: Vec<(Pipe, Command)>,
}

/// The descriptors a pipe joins: 1 to 0 for `|`, `output` to 0 for `|[output]`, and
/// `|[input=output]`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Pipe {
    /// The descriptor of the command on the left.
    pub output: u32,
    /// The descriptor of the command on the right.
    pub input: u32,
}

/// Commands joined by `&&` and `||`, which group from the left.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AndOr {
    pub first: Box<Command>,
    pub rest: Vec<(Connective, Command)>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Connective {
    /// `&&`: the command runs if the status so far is null.
    And,
    /// `||`: the command runs if the status so far isn't null.
    Or,
}

/// `case patterns` and the commands up to the next.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Case {
    pub patterns: Vec<Word>,
    pub body: List,
}

#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Redirection {
    /// `>[descriptor]file` and its like.  The file is an argument, which may turn out
    /// not to be one name.
    File { mode: Mode, descriptor: u32, file: Word },
    /// `<<[descriptor]marker`
    Here { descriptor: u32, document: HereDocument },
    /// `>[descriptor=of]`: make `descriptor` a copy of `of`.
    Copy { descriptor: u32, of: u32 },
    /// `>[descriptor=]`
    Close { descriptor: u32 },
}

/// How a redirection opens its file.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Mode {
    /// `<`
    Read,
    /// `>`
    Write,
    /// `>>`
    Append,
    /// `<>`
    ReadWrite,
}

impl Mode {
    /// The descriptor that is redirected when none is named.
    pub fn descriptor(self) -> u32 {
        match self {
            Mode::Read | Mode::ReadWrite => 0,
            Mode::Write | Mode::Append => 1,
        }
    }
}

/// The text of a here document, which [`here_document`](crate::here_document) makes
/// the input from.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct HereDocument {
    pub marker: Vec<u8>,
    /// The marker was quoted: nothing is substituted.
    pub is_quoted: bool,
    /// Whole lines, none of which is the marker.
    pub body: Vec<u8>,
}

/// An argument.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Word {
    Literal(Literal),
    /// `$name`, or `$name(subscripts)`.  The name is a word that says it.
    Variable {
        name: Box<Word>,
        subscripts: Option<Vec<Word>>,
    },
    /// `$#name`
    Count(Box<Word>),
    /// `$"name`
    Joined(Box<Word>),
    /// `` `{list} ``
    Backquote(List),
    /// `<{list}` or `>{list}`
    PipeName(End, List),
    /// Words with a `^` between them, written or not, joined from left to right.
    Concatenation(Vec<Word>),
    /// `(words)`
    List(Vec<Word>),
}

/// What the commands of a [`Word::PipeName`] have on the pipe.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum End {
    /// Their standard output, as in `<{list}`: the name is for reading.
    Output,
    /// Their standard input, as in `>{list}`: the name is for writing.
    Input,
}

/// Bytes that were written in quotes, or that need none.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Literal {
    bytes: Vec<u8>,
    is_quoted: bool,
}

impl Literal {
    pub fn quoted(bytes: impl Into<Vec<u8>>) -> Literal {
        Literal { bytes: bytes.into(), is_quoted: true }
    }

    /// An unquoted word, or `None` when the bytes can't be one.
    pub fn unquoted(bytes: impl Into<Vec<u8>>) -> Option<Literal> {
        let bytes = bytes.into();
        scan::is_unquoted(&bytes).then_some(Literal { bytes, is_quoted: false })
    }

    pub fn bytes(&self) -> &[u8] {
        &self.bytes
    }

    pub fn is_quoted(&self) -> bool {
        self.is_quoted
    }
}
