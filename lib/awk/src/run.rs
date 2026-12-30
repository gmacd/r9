//! The machine that runs a program.

use alloc::collections::BTreeMap;
use alloc::format;
use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::{IntoIter, Vec};

use regexp::Regexp;

use crate::code::{Instruction, Op, Place, Program, Source, Special, SplitBy, Target, Variable};
use crate::scan::{Arithmetic, Builtin, assignment, unescape};
use crate::stream::{Ending, Reader, Sink, Writer, find};
use crate::text::{
    Separator, change_case, compile, count, offset, push_rune, rune, split, substitute,
};
use crate::value::{Text, Value, compare, print, whole};
use crate::{Error, Function, System, record::Record};

/// How many calls of functions can be within each other.
pub const MAX_CALLS: usize = 100_000;

/// How many expressions that are made while the program runs are kept compiled.
const COMPILED: usize = 20;

/// The most that the exponent of a power is for multiplying.
const EXPONENT_MAX: f64 = 1024.0;

type Array = BTreeMap<Text, Value>;

/// How a stretch of code ended.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Outcome {
    Done,
    Next,
    NextFile,
    Exit,
}

/// Where a call goes on when it returns, and what there was before it.
struct Call<'p> {
    code: &'p [Instruction],
    at: usize,
    base: usize,
    arrays: usize,
    keys: usize,
}

/// A place that is known, with its array and subscript or its number.
enum Slot {
    Variable(Variable),
    Element(usize, Text),
    Field(usize),
}

/// A file or command the program has open.
struct Stream<S: System> {
    name: Text,
    is_command: bool,
    end: End<S>,
}

enum End<S: System> {
    /// The reader is away while more is read.
    Input(Option<Reader<S::Input>>),
    Output(Writer<S::Output>),
}

/// The operand that is being read.
enum Current<S: System> {
    None,
    Stdin,
    File(Reader<S::Input>, Text),
}

/// A program as it runs.
pub struct Runner<'p, S: System> {
    program: &'p Program,
    system: S,
    /// The variables.  Those that are arrays have theirs in `arrays`, at the same number.
    globals: Vec<Value>,
    /// The arrays of the program, and then those of the functions that run.
    arrays: Vec<Array>,
    stack: Vec<Value>,
    calls: Vec<Call<'p>>,
    code: &'p [Instruction],
    at: usize,
    /// Where the parameters of the function that runs start on the stack.
    base: usize,
    /// The loops over arrays: the array, and the subscripts to come.
    keys: Vec<(usize, IntoIter<Text>)>,
    ranges: Vec<bool>,
    record: Record,
    /// The separators that were last asked for, and what they were made of.
    separator: (Text, bool, Rc<Separator>),
    ending: (Text, Ending),
    compiled: Vec<(Text, Rc<Regexp>)>,
    stdin: Option<Reader<S::Input>>,
    current: Current<S>,
    next_operand: usize,
    has_file: bool,
    stdout: Writer<S::Output>,
    stderr: Writer<S::Output>,
    streams: Vec<Stream<S>>,
    seed: f64,
    random: u64,
    status: i32,
}

impl<'p, S: System> Runner<'p, S> {
    /// `program` before its start, with `operands` for `ARGV`, the first being its name.
    pub fn new(program: &'p Program, mut system: S, operands: &[&[u8]]) -> Runner<'p, S> {
        let stdin = Some(Reader::new(system.stdin()));
        let mut globals: Vec<Value> = program.globals.iter().map(|_| Value::Unset).collect();
        let mut arrays: Vec<Array> = program.globals.iter().map(|_| Array::new()).collect();
        for (special, text) in [
            (Special::Convfmt, "%.6g"),
            (Special::Ofmt, "%.6g"),
            (Special::Filename, ""),
            (Special::Fs, " "),
            (Special::Ofs, " "),
            (Special::Ors, "\n"),
            (Special::Rs, "\n"),
            (Special::Subsep, "\x1c"),
        ] {
            globals[special as usize] = Value::text(text.as_bytes());
        }
        for special in [Special::Nr, Special::Fnr, Special::Rstart, Special::Rlength] {
            globals[special as usize] = Value::Number(0.0);
        }
        globals[Special::Argc as usize] = Value::Number(operands.len() as f64);
        for (number, operand) in operands.iter().enumerate() {
            arrays[Special::Argv as usize].insert(key(number), Value::Input((*operand).into()));
        }
        Runner {
            program,
            system,
            globals,
            arrays,
            stack: Vec::new(),
            calls: Vec::new(),
            code: &[],
            at: 0,
            base: 0,
            keys: Vec::new(),
            ranges: program_ranges(program),
            record: Record::new(),
            separator: (Text::from(&b" "[..]), false, Rc::new(Separator::Blanks)),
            ending: (Text::from(&b"\n"[..]), Ending::new(b"\n")),
            compiled: Vec::new(),
            stdin,
            current: Current::None,
            next_operand: 1,
            has_file: false,
            stdout: Writer::new(Sink::Stdout),
            stderr: Writer::new(Sink::Stderr),
            streams: Vec::new(),
            seed: 1.0,
            random: 1.0f64.to_bits(),
            status: 0,
        }
    }

    /// Add a variable to `ENVIRON`.
    pub fn set_environment(&mut self, name: &[u8], value: &[u8]) {
        self.arrays[Special::Environ as usize].insert(name.into(), Value::Input(value.into()));
    }

    /// Do an assignment of the command line, whose value can have escapes.  A name that the program
    /// doesn't have is passed over.
    pub fn assign(&mut self, name: &[u8], value: &[u8]) -> Result<(), Error> {
        self.set_by_name(name, value).map_err(|message| Error { line: None, message })
    }

    fn set_by_name(&mut self, name: &[u8], value: &[u8]) -> Result<(), String> {
        let mut globals = self.program.globals.iter();
        let Some(number) = globals.position(|global| global.name == name) else { return Ok(()) };
        if self.program.globals[number].is_array {
            return Err(format!("{} is an array", String::from_utf8_lossy(name)));
        }
        let value = Value::Input(unescape(value).into());
        self.set(Slot::Variable(Variable::Global(number as u32)), value)
    }

    /// Run the program, close all that it has open, and return the system and the status it asks for.
    pub fn run(mut self) -> (S, Result<i32, Error>) {
        let result = self.run_parts();
        let closed = self.close_all();
        let result = match (result, closed) {
            (Ok(()), closed) => closed.map_err(|message| Error { line: None, message }),
            (failed, Ok(())) => failed,
            (failed, Err(err)) => {
                self.system.warn(&err);
                failed
            }
        };
        (self.system, result.map(|()| self.status))
    }

    fn run_parts(&mut self) -> Result<(), Error> {
        let program = self.program;
        let mut outcome = self.execute(&program.begin)?;
        if !program.rules.is_empty() || !program.end.is_empty() {
            while outcome != Outcome::Exit {
                if outcome == Outcome::NextFile {
                    self.leave_file();
                }
                let record = self.next_operand_record();
                let record = record.map_err(|message| Error { line: None, message })?;
                let Some(record) = record else { break };
                self.set_record(record).map_err(|message| Error { line: None, message })?;
                outcome = self.execute(&program.rules)?;
            }
        }
        self.execute(&program.end)?;
        Ok(())
    }

    fn execute(&mut self, code: &'p [Instruction]) -> Result<Outcome, Error> {
        self.stack.clear();
        self.calls.clear();
        self.keys.clear();
        self.arrays.truncate(self.program.globals.len());
        (self.code, self.at, self.base) = (code, 0, 0);
        while let Some(&Instruction { op, line }) = self.code.get(self.at) {
            self.at += 1;
            match self.operate(op) {
                Ok(Outcome::Done) => {}
                Ok(outcome) => return Ok(outcome),
                Err(message) => return Err(Error { line: Some(line), message }),
            }
        }
        Ok(Outcome::Done)
    }
}

/// Values and places.
impl<S: System> Runner<'_, S> {
    fn push(&mut self, value: Value) {
        self.stack.push(value);
    }

    fn pop(&mut self) -> Value {
        self.stack.pop().unwrap_or(Value::Unset)
    }

    /// Take the last `count` values, in their order.
    fn pop_many(&mut self, count: u32) -> Vec<Value> {
        self.stack.split_off(self.stack.len() - count as usize)
    }

    fn pop_text(&mut self) -> Result<Text, String> {
        let value = self.pop();
        self.text_of(&value)
    }

    fn pop_number(&mut self) -> f64 {
        self.pop().number()
    }

    fn text_of(&self, value: &Value) -> Result<Text, String> {
        match value {
            Value::Text(text) | Value::Input(text) => Ok(text.clone()),
            _ => value.string(&self.special(Special::Convfmt)),
        }
    }

    /// The string that a variable with a meaning has.
    fn special(&self, special: Special) -> Text {
        match &self.globals[special as usize] {
            Value::Text(text) | Value::Input(text) => text.clone(),
            other => other.string(&Text::from(&b"%.6g"[..])).unwrap_or_default(),
        }
    }

    fn array(&self, variable: Variable) -> usize {
        match variable {
            Variable::Global(number) => number as usize,
            Variable::Local(number) => match self.stack[self.base + number as usize] {
                Value::Array(array) => array,
                _ => unreachable!("the parser settled what is an array"),
            },
        }
    }

    /// Take what `place` has on the stack.
    fn slot(&mut self, place: Place) -> Result<Slot, String> {
        Ok(match place {
            Place::Variable(variable) => Slot::Variable(variable),
            Place::Element(array) => {
                let key = self.pop_text()?;
                Slot::Element(self.array(array), key)
            }
            Place::Field => {
                let value = self.pop();
                let number = whole(value.number());
                if number == 0.0 && value.as_number().is_none() {
                    let text = self.text_of(&value)?;
                    let starts_as_number = cformat::number::double(&text).1 > 0;
                    if !starts_as_number {
                        return Err(format!("no field ${}", String::from_utf8_lossy(&text)));
                    }
                }
                if !(0.0..=f64::from(u32::MAX)).contains(&number) {
                    return Err(format!("no field ${number}"));
                }
                Slot::Field(number as usize)
            }
        })
    }

    fn get(&mut self, slot: &Slot) -> Result<Value, String> {
        Ok(match slot {
            Slot::Variable(Variable::Global(number)) if *number == Special::Nf as u32 => {
                let format = self.special(Special::Convfmt);
                Value::Number(self.record.count(&format)? as f64)
            }
            Slot::Variable(Variable::Global(number)) => self.globals[*number as usize].clone(),
            Slot::Variable(Variable::Local(number)) => {
                self.stack[self.base + *number as usize].clone()
            }
            Slot::Element(array, key) => match self.arrays[*array].get(key) {
                Some(value) => value.clone(),
                None => {
                    self.arrays[*array].insert(key.clone(), Value::Unset);
                    Value::Unset
                }
            },
            Slot::Field(0) => self.whole_record()?,
            Slot::Field(number) => {
                let format = self.special(Special::Convfmt);
                self.record.field(*number, &format)?
            }
        })
    }

    fn whole_record(&mut self) -> Result<Value, String> {
        let format = self.special(Special::Convfmt);
        let between = self.special(Special::Ofs);
        self.record.whole(&format, &between).cloned()
    }

    fn set(&mut self, slot: Slot, value: Value) -> Result<(), String> {
        match slot {
            Slot::Variable(Variable::Global(number)) if number == Special::Nf as u32 => {
                let count = whole(value.number());
                if count < 0.0 {
                    return Err("NF can't be negative".into());
                }
                let format = self.special(Special::Convfmt);
                self.record.set_count(count as usize, &format)?;
            }
            Slot::Variable(Variable::Global(number)) => self.globals[number as usize] = value,
            Slot::Variable(Variable::Local(number)) => {
                self.stack[self.base + number as usize] = value;
            }
            Slot::Element(array, key) => {
                self.arrays[array].insert(key, value);
            }
            Slot::Field(0) => {
                let separator = self.field_separator()?;
                self.record.set(value, separator);
            }
            Slot::Field(number) => {
                let format = self.special(Special::Convfmt);
                self.record.set_field(number, value, &format)?;
            }
        }
        Ok(())
    }

    fn set_record(&mut self, record: Text) -> Result<(), String> {
        self.set(Slot::Field(0), Value::Input(record))
    }

    /// What separates fields now.
    fn field_separator(&mut self) -> Result<Rc<Separator>, String> {
        let text = self.special(Special::Fs);
        let has_lines = self.special(Special::Rs).is_empty();
        if (&self.separator.0, self.separator.1) != (&text, has_lines) {
            let separator = Separator::new(&text, has_lines)
                .map_err(|err| format!("{} in FS", err.as_str()))?;
            self.separator = (text, has_lines, Rc::new(separator));
        }
        Ok(self.separator.2.clone())
    }

    /// The expression that `text` is.
    fn compiled(&mut self, text: Text) -> Result<Rc<Regexp>, String> {
        if let Some(at) = self.compiled.iter().position(|(known, _)| *known == text) {
            self.compiled[..=at].rotate_right(1);
            return Ok(self.compiled[0].1.clone());
        }
        let regexp = compile(&text).map_err(|err| {
            format!("{} in the expression {}", err.as_str(), String::from_utf8_lossy(&text))
        })?;
        let regexp = Rc::new(regexp);
        self.compiled.truncate(COMPILED - 1);
        self.compiled.insert(0, (text, regexp.clone()));
        Ok(regexp)
    }

    /// Whether `text` matches the expression on the stack, or the one of the program.
    fn is_match(&mut self, regexp: Option<u32>, text: &[u8]) -> Result<bool, String> {
        Ok(match regexp {
            Some(regexp) => self.program.regexps[regexp as usize].find(text).is_some(),
            None => {
                let pattern = self.pop_text()?;
                self.compiled(pattern)?.find(text).is_some()
            }
        })
    }

    fn arithmetic(&mut self, operator: Arithmetic, x: f64, y: f64) -> Result<f64, String> {
        Ok(match operator {
            Arithmetic::Add => x + y,
            Arithmetic::Subtract => x - y,
            Arithmetic::Multiply => x * y,
            Arithmetic::Divide | Arithmetic::Remainder if y == 0.0 => {
                return Err("division by zero".into());
            }
            Arithmetic::Divide => x / y,
            Arithmetic::Remainder => x % y,
            Arithmetic::Power if (0.0..=EXPONENT_MAX).contains(&y) && y % 1.0 == 0.0 => {
                let (mut result, mut factor, mut left) = (1.0, x, y as u32);
                while left > 0 {
                    if left % 2 == 1 {
                        result *= factor;
                    }
                    factor *= factor;
                    left /= 2;
                }
                result
            }
            Arithmetic::Power => self.compute(Function::Power, x, y),
        })
    }

    /// Compute `function`, and warn if that has no result for numbers that are some.
    fn compute(&mut self, function: Function, x: f64, y: f64) -> f64 {
        let result = self.system.compute(function, x, y);
        if !result.is_finite() && x.is_finite() && y.is_finite() {
            let name = match function {
                Function::Exp => "exp",
                Function::Log => "log",
                Function::Power => "a power",
                Function::Sqrt => "sqrt",
                _ => return result,
            };
            self.system.warn(&format!("{name} is out of range"));
        }
        result
    }
}

/// The instructions.
impl<S: System> Runner<'_, S> {
    fn jump(&mut self, by: i32) {
        self.at = self.at.wrapping_add_signed(by as isize);
    }

    fn operate(&mut self, op: Op) -> Result<Outcome, String> {
        match op {
            Op::Unset => self.push(Value::Unset),
            Op::Number(number) => self.push(Value::Number(number)),
            Op::Text(number) => {
                self.push(Value::Text(self.program.texts[number as usize].clone()));
            }
            Op::Get(place) => {
                let slot = self.slot(place)?;
                let value = self.get(&slot)?;
                self.push(value);
            }
            Op::Set(place) => {
                let slot = self.slot(place)?;
                let value = self.pop();
                self.set(slot, value.clone())?;
                self.push(value);
            }
            Op::Modify(place, operator) => {
                let slot = self.slot(place)?;
                let right = self.pop_number();
                let left = self.get(&slot)?.number();
                let value = Value::Number(self.arithmetic(operator, left, right)?);
                self.set(slot, value.clone())?;
                self.push(value);
            }
            Op::Step { place, by, is_old } => {
                let slot = self.slot(place)?;
                let old = self.get(&slot)?.number();
                let new = old + f64::from(by);
                self.set(slot, Value::Number(new))?;
                self.push(Value::Number(if is_old { old } else { new }));
            }
            Op::Array(variable) => self.push(Value::Array(self.array(variable))),
            Op::Elements(variable) => {
                self.push(Value::Number(self.arrays[self.array(variable)].len() as f64));
            }
            Op::Argument(variable) => {
                let value = self.get(&Slot::Variable(variable))?;
                self.push(value);
            }
            Op::LengthOf(variable) => {
                let value = self.get(&Slot::Variable(variable))?;
                let length = count(&self.text_of(&value)?);
                self.push(Value::Number(length as f64));
            }
            Op::Arithmetic(operator) => {
                let right = self.pop_number();
                let left = self.pop_number();
                let result = self.arithmetic(operator, left, right)?;
                self.push(Value::Number(result));
            }
            Op::Negate => {
                let number = self.pop_number();
                self.push(Value::Number(-number));
            }
            Op::Plus => {
                let number = self.pop_number();
                self.push(Value::Number(number));
            }
            Op::Not => {
                let is_true = self.pop().is_true();
                self.push(Value::truth(!is_true));
            }
            Op::Truth => {
                let is_true = self.pop().is_true();
                self.push(Value::truth(is_true));
            }
            Op::Concatenate => {
                let right = self.pop_text()?;
                let left = self.pop_text()?;
                self.push(Value::text([&left[..], &right[..]].concat()));
            }
            Op::Subscript(count) => self.subscript(count)?,
            Op::Compare(comparison) => {
                let right = self.pop();
                let left = self.pop();
                let format = self.special(Special::Convfmt);
                self.push(Value::truth(compare(comparison, &left, &right, &format)?));
            }
            Op::Matches { is_negated } => {
                let pattern = self.pop();
                let text = self.pop_text()?;
                self.push(pattern);
                let is_match = self.is_match(None, &text)?;
                self.push(Value::truth(is_match != is_negated));
            }
            Op::MatchesRegexp { regexp, is_negated } => {
                let text = self.pop_text()?;
                let is_match = self.is_match(Some(regexp), &text)?;
                self.push(Value::truth(is_match != is_negated));
            }
            Op::RecordMatches(regexp) => {
                let record = self.whole_record()?;
                let text = self.text_of(&record)?;
                let is_match = self.is_match(Some(regexp), &text)?;
                self.push(Value::truth(is_match));
            }
            Op::In(array) => {
                let key = self.pop_text()?;
                let is_in = self.arrays[self.array(array)].contains_key(&key);
                self.push(Value::truth(is_in));
            }
            Op::Jump(by) => self.jump(by),
            Op::JumpIfFalse(by) => {
                if !self.pop().is_true() {
                    self.jump(by);
                }
            }
            Op::Call { function, count } => self.call(function as usize, count as usize)?,
            Op::Builtin { builtin, count } => self.builtin(builtin, count)?,
            Op::Find(regexp) => self.find(regexp)?,
            Op::Split(array, by) => self.split(array, by)?,
            Op::Substitute { place, regexp, is_global } => {
                self.substitute(place, regexp, is_global)?;
            }
            Op::Getline(source, place) => {
                let result = self.getline(source, place)?;
                self.push(Value::Number(result));
            }
            Op::Print { count, target } => {
                let target = target.map(|kind| Ok::<_, String>((kind, self.pop_text()?)));
                let values = self.pop_many(count);
                let line = self.line(&values)?;
                self.write(target.transpose()?, &line)?;
            }
            Op::Printf { count, target } => {
                let target = target.map(|kind| Ok::<_, String>((kind, self.pop_text()?)));
                let values = self.pop_many(count);
                let text = self.format(&values)?;
                self.write(target.transpose()?, &text)?;
            }
            Op::Keys(array) => {
                let array = self.array(array);
                let keys: Vec<Text> = self.arrays[array].keys().cloned().collect();
                self.keys.push((array, keys.into_iter()));
            }
            Op::NextKey(variable, by) => {
                let (array, keys) = self.keys.last_mut().ok_or("no loop over an array")?;
                let array = &self.arrays[*array];
                match keys.find(|key| array.contains_key(key)) {
                    Some(key) => self.set(Slot::Variable(variable), Value::Text(key))?,
                    None => self.jump(by),
                }
            }
            Op::EndKeys => {
                self.keys.pop();
            }
            Op::Delete(array) => {
                let key = self.pop_text()?;
                let array = self.array(array);
                self.arrays[array].remove(&key);
            }
            Op::DeleteAll(array) => {
                let array = self.array(array);
                self.arrays[array].clear();
            }
            Op::JumpInRange(range, by) => {
                if self.ranges[range as usize] {
                    self.jump(by);
                }
            }
            Op::SetRange(range, has_begun) => self.ranges[range as usize] = has_begun,
            Op::Pop => {
                self.pop();
            }
            Op::Return => self.return_from()?,
            Op::Next => return Ok(Outcome::Next),
            Op::NextFile => return Ok(Outcome::NextFile),
            Op::Exit { has_status } => {
                if has_status {
                    self.status = self.pop_number() as i32;
                }
                return Ok(Outcome::Exit);
            }
        }
        Ok(Outcome::Done)
    }

    fn subscript(&mut self, count: u32) -> Result<(), String> {
        if count == 1 {
            let text = self.pop_text()?;
            self.push(Value::Text(text));
            return Ok(());
        }
        let between = self.special(Special::Subsep);
        let mut joined = Vec::new();
        for (number, value) in self.pop_many(count).iter().enumerate() {
            if number > 0 {
                joined.extend_from_slice(&between);
            }
            joined.extend_from_slice(&self.text_of(value)?);
        }
        self.push(Value::text(joined));
        Ok(())
    }

    fn call(&mut self, function: usize, count: usize) -> Result<(), String> {
        if self.calls.len() == MAX_CALLS {
            return Err("too many calls within each other".into());
        }
        let function = &self.program.functions[function];
        self.calls.push(Call {
            code: self.code,
            at: self.at,
            base: self.base,
            arrays: self.arrays.len(),
            keys: self.keys.len(),
        });
        self.base = self.stack.len() - count;
        for &is_array in &function.parameters[count..] {
            if is_array {
                self.stack.push(Value::Array(self.arrays.len()));
                self.arrays.push(Array::new());
            } else {
                self.stack.push(Value::Unset);
            }
        }
        (self.code, self.at) = (&function.code, 0);
        Ok(())
    }

    fn return_from(&mut self) -> Result<(), String> {
        let value = self.pop();
        let call = self.calls.pop().ok_or("return outside a function")?;
        self.stack.truncate(self.base);
        self.arrays.truncate(call.arrays);
        self.keys.truncate(call.keys);
        (self.code, self.at, self.base) = (call.code, call.at, call.base);
        self.push(value);
        Ok(())
    }

    fn builtin(&mut self, builtin: Builtin, count: u32) -> Result<(), String> {
        let value = match builtin {
            Builtin::Length => {
                let value = if count == 0 { self.whole_record()? } else { self.pop() };
                Value::Number(crate::text::count(&self.text_of(&value)?) as f64)
            }
            Builtin::Index => {
                let wanted = self.pop_text()?;
                let text = self.pop_text()?;
                let at = find(&text, &wanted).filter(|_| !text.is_empty());
                Value::Number(at.map_or(0, |at| crate::text::count(&text[..at]) + 1) as f64)
            }
            Builtin::Substr => self.substr(count == 3)?,
            Builtin::Sprintf => {
                let values = self.pop_many(count);
                Value::text(self.format(&values)?)
            }
            Builtin::ToLower => Value::text(change_case(&self.pop_text()?, char::to_lowercase)),
            Builtin::ToUpper => Value::text(change_case(&self.pop_text()?, char::to_uppercase)),
            Builtin::Utf => {
                let mut text = Vec::new();
                push_rune(&mut text, rune(self.pop_number() as u32));
                Value::text(text)
            }
            Builtin::Close => {
                let name = self.pop_text()?;
                Value::Number(self.close(&name))
            }
            Builtin::Fflush => {
                let name = if count == 0 { Text::default() } else { self.pop_text()? };
                Value::Number(self.fflush(&name)?)
            }
            Builtin::System => {
                let command = self.pop_text()?;
                self.flush()?;
                Value::Number(self.system.run(&command)?)
            }
            Builtin::Srand => {
                let seed = if count == 0 { self.system.time() } else { self.pop_number() };
                self.random = seed.to_bits();
                Value::Number(core::mem::replace(&mut self.seed, seed))
            }
            Builtin::Rand => Value::Number(self.next_random()),
            Builtin::Atan2 => {
                let x = self.pop_number();
                let y = self.pop_number();
                Value::Number(self.compute(Function::Atan2, y, x))
            }
            Builtin::Int => Value::Number(whole(self.pop_number())),
            Builtin::Cos | Builtin::Exp | Builtin::Log | Builtin::Sin | Builtin::Sqrt => {
                let function = match builtin {
                    Builtin::Cos => Function::Cos,
                    Builtin::Exp => Function::Exp,
                    Builtin::Log => Function::Log,
                    Builtin::Sin => Function::Sin,
                    _ => Function::Sqrt,
                };
                let x = self.pop_number();
                Value::Number(self.compute(function, x, 0.0))
            }
            Builtin::Gsub | Builtin::Match | Builtin::Split | Builtin::Sub => {
                return Err("a function that has an instruction of its own".into());
            }
        };
        self.push(value);
        Ok(())
    }

    /// The splitmix64 generator, for a number above 0 and below 1.
    fn next_random(&mut self) -> f64 {
        self.random = self.random.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.random;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^= z >> 31;
        ((z >> 12) as f64 + 0.5) / (1u64 << 52) as f64
    }

    fn substr(&mut self, has_length: bool) -> Result<Value, String> {
        let length = if has_length { whole(self.pop_number()) } else { f64::INFINITY };
        let start = whole(self.pop_number()).max(1.0) as usize - 1;
        let text = self.pop_text()?;
        let from = offset(&text, start);
        let rest = &text[from..];
        Ok(Value::text(&rest[..offset(rest, length.max(0.0) as usize)]))
    }

    fn find(&mut self, regexp: Option<u32>) -> Result<(), String> {
        let found = match regexp {
            Some(regexp) => {
                let text = self.pop_text()?;
                self.program.regexps[regexp as usize].find(&text).map(|found| (text, found))
            }
            None => {
                let pattern = self.pop_text()?;
                let text = self.pop_text()?;
                self.compiled(pattern)?.find(&text).map(|found| (text, found))
            }
        };
        let (start, length) = found.map_or((0.0, -1.0), |(text, found)| {
            let start = count(&text[..found.start()]) + 1;
            (start as f64, count(&text[found.range()]) as f64)
        });
        self.globals[Special::Rstart as usize] = Value::Number(start);
        self.globals[Special::Rlength as usize] = Value::Number(length);
        self.push(Value::Number(start));
        Ok(())
    }

    fn split(&mut self, array: Variable, by: SplitBy) -> Result<(), String> {
        let separator = match by {
            SplitBy::Fields => Some(self.special(Special::Fs)),
            SplitBy::Value => Some(self.pop_text()?),
            SplitBy::Regexp(_) => None,
        };
        let text = self.pop_text()?;
        let mut elements = Array::new();
        let mut add = |part: &[u8]| {
            elements.insert(key(elements.len() + 1), Value::Input(part.into()));
        };
        match (by, separator) {
            (SplitBy::Regexp(regexp), _) => {
                split(&self.program.regexps[regexp as usize], &text, &mut add);
            }
            (_, Some(separator)) if count(&separator) > 1 => {
                split(&*self.compiled(separator)?, &text, &mut add);
            }
            (_, separator) => {
                let separator = Separator::new(&separator.unwrap_or_default(), false);
                separator.map_err(|err| String::from(err.as_str()))?.split(&text, &mut add);
            }
        }
        let count = elements.len();
        let array = self.array(array);
        self.arrays[array] = elements;
        self.push(Value::Number(count as f64));
        Ok(())
    }

    fn substitute(
        &mut self,
        place: Place,
        regexp: Option<u32>,
        is_global: bool,
    ) -> Result<(), String> {
        let slot = self.slot(place)?;
        let replacement = self.pop_text()?;
        let old = self.get(&slot)?;
        let old = self.text_of(&old)?;
        let (new, count) = match regexp {
            Some(regexp) => {
                let regexp = &self.program.regexps[regexp as usize];
                substitute(regexp, &replacement, &old, is_global)
            }
            None => {
                let pattern = self.pop_text()?;
                substitute(&*self.compiled(pattern)?, &replacement, &old, is_global)
            }
        };
        if count > 0 {
            self.set(slot, Value::text(new))?;
        }
        self.push(Value::Number(count as f64));
        Ok(())
    }

    /// `values` as `print` writes them.
    fn line(&self, values: &[Value]) -> Result<Vec<u8>, String> {
        let format = self.special(Special::Ofmt);
        let between = self.special(Special::Ofs);
        let mut line = Vec::new();
        for (number, value) in values.iter().enumerate() {
            if number > 0 {
                line.extend_from_slice(&between);
            }
            line.extend_from_slice(&value.string(&format)?);
        }
        line.extend_from_slice(&self.special(Special::Ors));
        Ok(line)
    }

    /// `values` as the first of them says.
    fn format(&self, values: &[Value]) -> Result<Vec<u8>, String> {
        let (format, values) = values.split_first().ok_or("no format")?;
        print(&self.text_of(format)?, values, Some(&self.special(Special::Convfmt)))
    }
}

/// The next record, none at the end, or why it can't be read.
type Read = Result<Option<Text>, String>;

/// Input and output.
impl<S: System> Runner<'_, S> {
    /// The next record of the operands, which is counted.
    fn next_operand_record(&mut self) -> Result<Option<Text>, String> {
        loop {
            let record = match core::mem::replace(&mut self.current, Current::None) {
                Current::None if self.open_operand()? => continue,
                Current::None => return Ok(None),
                Current::Stdin => {
                    let record = self.stdin_record();
                    self.current = Current::Stdin;
                    record?.map_err(|err| format!("stdin: {err}"))?
                }
                Current::File(mut reader, name) => {
                    let record = self.record_of(&mut reader);
                    let shown = String::from_utf8_lossy(&name).into_owned();
                    self.current = Current::File(reader, name);
                    record?.map_err(|err| format!("{shown}: {err}"))?
                }
            };
            if record.is_some() {
                for special in [Special::Nr, Special::Fnr] {
                    let number = self.globals[special as usize].number() + 1.0;
                    self.globals[special as usize] = Value::Number(number);
                }
                return Ok(record);
            }
            self.leave_file();
        }
    }

    fn leave_file(&mut self) {
        if let Current::File(reader, _) = core::mem::replace(&mut self.current, Current::None) {
            self.system.close_input(reader.into_input());
        }
    }

    /// Go on to the next operand that is a file, doing the assignments before it, or to standard
    /// input if there is none at all.  Say whether there was one.
    fn open_operand(&mut self) -> Result<bool, String> {
        while (self.next_operand as f64) < self.globals[Special::Argc as usize].number() {
            let operand = self.arrays[Special::Argv as usize].get(&key(self.next_operand));
            let operand = operand.cloned().unwrap_or(Value::Unset);
            self.next_operand += 1;
            let name = self.text_of(&operand)?;
            if name.is_empty() {
                continue;
            }
            if let Some((name, value)) = assignment(&name) {
                self.set_by_name(name, value)?;
                continue;
            }
            self.current = if *name == *b"-" {
                Current::Stdin
            } else {
                let input = self.system.open(&name);
                let input =
                    input.map_err(|err| format!("{}: {err}", String::from_utf8_lossy(&name)));
                Current::File(Reader::new(input?), name.clone())
            };
            self.globals[Special::Filename as usize] = Value::Input(name);
            self.globals[Special::Fnr as usize] = Value::Number(0.0);
            self.has_file = true;
            return Ok(true);
        }
        if self.has_file {
            return Ok(false);
        }
        self.has_file = true;
        self.current = Current::Stdin;
        Ok(true)
    }

    fn stdin_record(&mut self) -> Result<Read, String> {
        let mut stdin = self.stdin.take().ok_or("in use")?;
        let record = self.record_of(&mut stdin);
        self.stdin = Some(stdin);
        record
    }

    /// The next record of `reader`.  All output is written before more input is read, and the outer
    /// error is one of that.
    fn record_of(&mut self, reader: &mut Reader<S::Input>) -> Result<Read, String> {
        let separator = self.special(Special::Rs);
        if self.ending.0 != separator {
            self.ending = (separator.clone(), Ending::new(&separator));
        }
        let ending = self.ending.1.clone();
        let mut flushed = Ok(());
        let record = reader.record(&ending, |input, bytes| {
            flushed = self.flush();
            flushed.clone()?;
            self.system.read(input, bytes)
        });
        flushed.map(|()| record)
    }

    fn getline(&mut self, source: Source, place: Option<Place>) -> Result<f64, String> {
        let (record, slot) = match source {
            Source::Operands => {
                let slot = place.map(|place| self.slot(place)).transpose()?;
                (Ok(self.next_operand_record()?), slot)
            }
            Source::File => {
                let name = self.pop_text()?;
                let slot = place.map(|place| self.slot(place)).transpose()?;
                (self.stream_record(name, false)?, slot)
            }
            Source::Command => {
                let slot = place.map(|place| self.slot(place)).transpose()?;
                let command = self.pop_text()?;
                (self.stream_record(command, true)?, slot)
            }
        };
        Ok(match record {
            Err(_) => -1.0,
            Ok(None) => 0.0,
            Ok(Some(record)) => {
                self.set(slot.unwrap_or(Slot::Field(0)), Value::Input(record))?;
                1.0
            }
        })
    }

    /// The next record of a file or command, which is opened if it isn't open.
    fn stream_record(&mut self, name: Text, is_command: bool) -> Result<Read, String> {
        refuse_empty(&name)?;
        if !is_command && matches!(&name[..], b"-" | b"/dev/stdin") {
            return self.stdin_record();
        }
        let is_it = |stream: &Stream<S>| {
            stream.name == name
                && stream.is_command == is_command
                && matches!(stream.end, End::Input(_))
        };
        let at = match self.streams.iter().position(is_it) {
            Some(at) => at,
            None => {
                self.flush()?;
                let input =
                    if is_command { self.system.read_from(&name) } else { self.system.open(&name) };
                let input = match input {
                    Ok(input) => input,
                    Err(err) => return Ok(Err(err)),
                };
                let end = End::Input(Some(Reader::new(input)));
                self.streams.push(Stream { name, is_command, end });
                self.streams.len() - 1
            }
        };
        let End::Input(reader) = &mut self.streams[at].end else { return Err("no input".into()) };
        let mut reader = reader.take().ok_or("in use")?;
        let record = self.record_of(&mut reader);
        self.streams[at].end = End::Input(Some(reader));
        record
    }

    /// Write `bytes` to standard output or to `target`, which is opened if it isn't open.
    fn write(&mut self, target: Option<(Target, Text)>, bytes: &[u8]) -> Result<(), String> {
        let Some((kind, name)) = target else {
            return self.stdout.write(&mut self.system, bytes).map_err(of_stdout);
        };
        refuse_empty(&name)?;
        let is_command = kind == Target::Command;
        match &name[..] {
            b"/dev/stdout" if !is_command => {
                return self.stdout.write(&mut self.system, bytes).map_err(of_stdout);
            }
            b"/dev/stderr" if !is_command => return self.stderr.write(&mut self.system, bytes),
            _ => {}
        }
        let is_it = |stream: &Stream<S>| {
            stream.name == name
                && stream.is_command == is_command
                && matches!(stream.end, End::Output(_))
        };
        let of_name = |err: String| format!("{}: {err}", String::from_utf8_lossy(&name));
        let at = match self.streams.iter().position(is_it) {
            Some(at) => at,
            None => {
                self.flush()?;
                let output = match kind {
                    Target::Command => self.system.write_to(&name),
                    _ => self.system.create(&name, kind == Target::Append),
                };
                let end = End::Output(Writer::new(Sink::Output(output.map_err(of_name)?)));
                self.streams.push(Stream { name: name.clone(), is_command, end });
                self.streams.len() - 1
            }
        };
        let End::Output(writer) = &mut self.streams[at].end else { return Err("no output".into()) };
        writer.write(&mut self.system, bytes).map_err(of_name)
    }

    /// Write all output that was kept back.
    fn flush(&mut self) -> Result<(), String> {
        self.stdout.flush(&mut self.system).map_err(of_stdout)?;
        for stream in &mut self.streams {
            if let End::Output(writer) = &mut stream.end {
                writer
                    .flush(&mut self.system)
                    .map_err(|err| format!("{}: {err}", String::from_utf8_lossy(&stream.name)))?;
            }
        }
        Ok(())
    }

    /// Write what was kept back for `name`, or everything if that is empty.  The result is -1 if
    /// nothing has that name.
    fn fflush(&mut self, name: &Text) -> Result<f64, String> {
        if name.is_empty() {
            self.flush()?;
            return Ok(0.0);
        }
        let mut result = -1.0;
        if **name == *b"/dev/stdout" {
            self.stdout.flush(&mut self.system).map_err(of_stdout)?;
            result = 0.0;
        }
        for stream in self.streams.iter_mut().filter(|stream| stream.name == *name) {
            if let End::Output(writer) = &mut stream.end {
                let flushed = writer.flush(&mut self.system);
                flushed.map_err(|err| format!("{}: {err}", String::from_utf8_lossy(name)))?;
                result = 0.0;
            }
        }
        Ok(result)
    }

    /// Close all that has this name, and return the status of the last, or -1 if output to one of
    /// them failed or nothing has the name.
    fn close(&mut self, name: &Text) -> f64 {
        let mut status = -1.0;
        let mut has_failed = false;
        while let Some(at) = self.streams.iter().position(|stream| stream.name == *name) {
            let stream = self.streams.remove(at);
            match self.end(stream) {
                Ok(ended) => status = ended,
                Err(err) => {
                    self.system.warn(&err);
                    has_failed = true;
                }
            }
        }
        if has_failed { -1.0 } else { status }
    }

    /// Close `stream`, and return the status of its command.
    fn end(&mut self, stream: Stream<S>) -> Result<f64, String> {
        match stream.end {
            End::Input(reader) => {
                Ok(reader.map_or(0.0, |reader| self.system.close_input(reader.into_input())))
            }
            End::Output(mut writer) => {
                let flushed = writer.flush(&mut self.system);
                let Sink::Output(output) = writer.sink else { return Ok(0.0) };
                let status = self.system.close_output(output);
                flushed
                    .map(|()| status)
                    .map_err(|err| format!("{}: {err}", String::from_utf8_lossy(&stream.name)))
            }
        }
    }

    /// Close all, and return the first error of writing.  The others are only warnings.
    fn close_all(&mut self) -> Result<(), String> {
        let mut flushed = self.stdout.flush(&mut self.system).map_err(of_stdout);
        self.leave_file();
        for stream in core::mem::take(&mut self.streams) {
            let ended = self.end(stream).map(drop);
            match (&flushed, ended) {
                (Ok(()), ended) => flushed = ended,
                (Err(_), Err(err)) => self.system.warn(&err),
                _ => {}
            }
        }
        flushed
    }
}

fn of_stdout(err: String) -> String {
    format!("stdout: {err}")
}

fn refuse_empty(name: &[u8]) -> Result<(), String> {
    if name.is_empty() { Err("an empty name for a file or command".into()) } else { Ok(()) }
}

/// The subscript for a number.
fn key(number: usize) -> Text {
    format!("{number}").into_bytes().into()
}

fn program_ranges(program: &Program) -> Vec<bool> {
    let mut ranges = Vec::new();
    ranges.resize(program.ranges, false);
    ranges
}
