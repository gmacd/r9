//! What a program is made into: instructions for a machine with a stack of values.

use alloc::vec::Vec;

use regexp::Regexp;

use crate::scan::{Arithmetic, Builtin, Comparison};
use crate::value::Text;

/// A variable: one of the program's, or a parameter of the function that runs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variable {
    Global(u32),
    Local(u32),
}

/// Something that has a value and can be given one.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Place {
    Variable(Variable),
    /// The element of this array whose subscript is on the stack.
    Element(Variable),
    /// The field whose number is on the stack.
    Field,
}

/// Where a line is read from.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Source {
    /// The operands of the command line.
    Operands,
    /// The file whose name is on the stack.
    File,
    /// The command that is on the stack, below the place's subscript.
    Command,
}

/// Where output goes that has its own place, whose name is on the stack.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Target {
    File,
    Append,
    Command,
}

/// What separates the fields that `split` makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum SplitBy {
    Fields,
    Value,
    Regexp(u32),
}

/// An instruction.  It takes what it needs off the stack, the last operand first, and puts there what
/// it gives.  Jumps count from the instruction after them, so code can be moved.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Op {
    Unset,
    Number(f64),
    Text(u32),
    Get(Place),
    /// Give the place the value that is below what the place itself has on the stack, and leave it.
    Set(Place),
    Modify(Place, Arithmetic),
    /// Add 1 or -1, and leave the new value or the old one as a number.
    Step {
        place: Place,
        by: i8,
        is_old: bool,
    },
    /// A name alone as an argument.  What it is shows only when all of the program is read.
    Argument(Variable),
    Array(Variable),
    /// The length of what a name stands for, as for `Argument`.
    LengthOf(Variable),
    Elements(Variable),
    Arithmetic(Arithmetic),
    Negate,
    Plus,
    Not,
    Truth,
    Concatenate,
    /// Make one subscript of this many values.
    Subscript(u32),
    Compare(Comparison),
    /// Whether the string matches the expression that is on top.
    Matches {
        is_negated: bool,
    },
    MatchesRegexp {
        regexp: u32,
        is_negated: bool,
    },
    RecordMatches(u32),
    In(Variable),
    Jump(i32),
    JumpIfFalse(i32),
    Call {
        function: u32,
        count: u32,
    },
    Builtin {
        builtin: Builtin,
        count: u32,
    },
    /// `match`, whose expression is on the stack if it isn't given.
    Find(Option<u32>),
    Split(Variable, SplitBy),
    /// `sub` or `gsub`.  Below the place are the expression, if it isn't given, and the replacement.
    Substitute {
        place: Place,
        regexp: Option<u32>,
        is_global: bool,
    },
    Getline(Source, Option<Place>),
    Print {
        count: u32,
        target: Option<Target>,
    },
    Printf {
        count: u32,
        target: Option<Target>,
    },
    /// Begin to go over the subscripts of an array.
    Keys(Variable),
    /// Set the variable to the next of them, or jump if there is none.
    NextKey(Variable, i32),
    EndKeys,
    Delete(Variable),
    DeleteAll(Variable),
    /// Jump if this range of records has begun.
    JumpInRange(u32, i32),
    SetRange(u32, bool),
    Pop,
    Return,
    Next,
    NextFile,
    /// End the program, with the status on the stack if there is one.
    Exit {
        has_status: bool,
    },
}

/// An instruction and the line it is from.
#[derive(Clone, Copy, Debug)]
pub struct Instruction {
    pub op: Op,
    pub line: u32,
}

pub type Code = Vec<Instruction>;

pub struct Function {
    pub code: Code,
    /// Whether each parameter is an array.
    pub parameters: Vec<bool>,
}

/// A variable of the program.
pub struct Global {
    pub name: Vec<u8>,
    pub is_array: bool,
}

/// A program that has been read.
pub struct Program {
    pub begin: Code,
    pub rules: Code,
    pub end: Code,
    pub functions: Vec<Function>,
    pub globals: Vec<Global>,
    pub texts: Vec<Text>,
    pub regexps: Vec<Regexp>,
    pub ranges: usize,
}

/// The variables that mean something to every program, in the order of their numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Special {
    Argc,
    Argv,
    Convfmt,
    Environ,
    Filename,
    Fnr,
    Fs,
    Nf,
    Nr,
    Ofmt,
    Ofs,
    Ors,
    Rlength,
    Rs,
    Rstart,
    Subsep,
}

/// Their names, and whether they are arrays.
pub const SPECIALS: [(&[u8], bool); 16] = [
    (b"ARGC", false),
    (b"ARGV", true),
    (b"CONVFMT", false),
    (b"ENVIRON", true),
    (b"FILENAME", false),
    (b"FNR", false),
    (b"FS", false),
    (b"NF", false),
    (b"NR", false),
    (b"OFMT", false),
    (b"OFS", false),
    (b"ORS", false),
    (b"RLENGTH", false),
    (b"RS", false),
    (b"RSTART", false),
    (b"SUBSEP", false),
];
