//! The record and its fields, each made from the other only when it is needed.

use alloc::rc::Rc;
use alloc::string::String;
use alloc::vec::Vec;

use crate::text::Separator;
use crate::value::{Text, Value};

/// The most fields a record can be given.
const FIELDS_MAX: usize = 1 << 24;

pub struct Record {
    whole: Value,
    fields: Vec<Value>,
    /// Whether `whole` is what the fields make.
    is_whole: bool,
    /// Whether `fields` are those of `whole`.
    is_split: bool,
    separator: Rc<Separator>,
}

impl Record {
    pub fn new() -> Record {
        Record {
            whole: Value::Input(Text::default()),
            fields: Vec::new(),
            is_whole: true,
            is_split: true,
            separator: Rc::new(Separator::Blanks),
        }
    }

    /// Have `whole` be the record, whose fields `separator` separates.
    pub fn set(&mut self, whole: Value, separator: Rc<Separator>) {
        self.whole = whole;
        self.separator = separator;
        self.is_whole = true;
        self.is_split = false;
    }

    /// The record.  If a field was set it is made anew, with `between` between the fields.
    pub fn whole(&mut self, format: &Text, between: &Text) -> Result<&Value, String> {
        if !self.is_whole {
            let mut whole = Vec::new();
            for (number, field) in self.fields.iter().enumerate() {
                if number > 0 {
                    whole.extend_from_slice(between);
                }
                whole.extend_from_slice(&field.string(format)?);
            }
            self.whole = Value::Input(whole.into());
            self.is_whole = true;
        }
        Ok(&self.whole)
    }

    fn split(&mut self, format: &Text) -> Result<(), String> {
        if !self.is_split {
            self.fields.clear();
            let whole = self.whole.string(format)?;
            let fields = &mut self.fields;
            self.separator.split(&whole, &mut |field| fields.push(Value::Input(field.into())));
            self.is_split = true;
        }
        Ok(())
    }

    /// How many fields there are.
    pub fn count(&mut self, format: &Text) -> Result<usize, String> {
        self.split(format)?;
        Ok(self.fields.len())
    }

    /// The field `number`, from 1.
    pub fn field(&mut self, number: usize, format: &Text) -> Result<Value, String> {
        self.split(format)?;
        Ok(self.fields.get(number - 1).cloned().unwrap_or(Value::Input(Text::default())))
    }

    pub fn set_field(&mut self, number: usize, value: Value, format: &Text) -> Result<(), String> {
        self.split(format)?;
        if number > self.fields.len() {
            self.set_count(number, format)?;
        }
        self.fields[number - 1] = value;
        self.is_whole = false;
        Ok(())
    }

    /// Cut the fields to `count`, or add empty ones.
    pub fn set_count(&mut self, count: usize, format: &Text) -> Result<(), String> {
        self.split(format)?;
        if count > FIELDS_MAX {
            return Err("too many fields".into());
        }
        self.fields.resize(count, Value::Input(Text::default()));
        self.is_whole = false;
        Ok(())
    }
}
