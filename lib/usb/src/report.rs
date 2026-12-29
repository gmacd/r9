//! Report descriptors, and the reports that they describe.
//!
//! A descriptor is read once, into a list of the fields that keyboards and mice need.
//! Fields of any other use are passed over, but take their place in the report.

use crate::keyboard::KeySet;
use crate::{Error, Result};

/// The most bytes of a report descriptor.
pub const REPORT_DESCRIPTOR_MAX: usize = 4096;

/// The most bytes of a report, with its ID: a packet at high speed.
pub const REPORT_MAX: usize = 1024;

/// The most fields that a [`ReportMap`] holds.
pub const FIELDS_MAX: usize = 32;

/// The most reports of one interface that have keys.
pub const KEY_REPORTS_MAX: usize = 4;

/// The most Push items that wait for their Pop.
pub const STACK_MAX: usize = 8;

/// The most runs of consecutive usages that belong to one main item.
pub const USAGES_MAX: usize = 64;

/// The buttons that a [`Pointer`] has room for.
pub const BUTTONS_MAX: usize = 32;

const PAGE_DESKTOP: u16 = 0x01;
const PAGE_KEYBOARD: u16 = 0x07;
const PAGE_BUTTON: u16 = 0x09;

const DESKTOP_POINTER: u16 = 0x01;
const DESKTOP_MOUSE: u16 = 0x02;
const DESKTOP_KEYBOARD: u16 = 0x06;
const DESKTOP_KEYPAD: u16 = 0x07;
const DESKTOP_X: u16 = 0x30;
const DESKTOP_Y: u16 = 0x31;
const DESKTOP_WHEEL: u16 = 0x38;

const LONG_ITEM: u8 = 0xfe;

const COLLECTION_APPLICATION: u32 = 1;
const COLLECTION_VENDOR: u32 = 0x80;

const INPUT_CONSTANT: u32 = 1 << 0;
const INPUT_VARIABLE: u32 = 1 << 1;
const INPUT_RELATIVE: u32 = 1 << 2;

/// What a field of a report holds.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
enum FieldKind {
    Key,
    Button,
    X,
    Y,
    Wheel,
}

/// Controls of one kind, side by side in a report.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
struct Field {
    kind: FieldKind,
    /// The ID of its report, or 0.
    report: u8,
    /// Whether each value is the number of a control that is on, and not its state.
    is_array: bool,
    is_relative: bool,
    /// Whether its values have a sign.
    is_signed: bool,
    /// The bits of each value, 1 to 32.
    size: u8,
    count: u16,
    /// The bit of the report where the first begins, after that report's ID.
    offset: u16,
    /// The usages.  In an array `first` is that of the value `min`.  Else each control has
    /// the next, and those after the last have the last.
    first: u16,
    last: u16,
    /// The values that mean something.
    min: i32,
    max: i32,
}

impl Field {
    const NONE: Self = Self {
        kind: FieldKind::Key,
        report: 0,
        is_array: false,
        is_relative: false,
        is_signed: false,
        size: 1,
        count: 0,
        offset: 0,
        first: 0,
        last: 0,
        min: 0,
        max: 0,
    };

    /// The values in range, each with its place in the field.  A value out of range says
    /// nothing.
    fn values<'a>(&'a self, report: &'a [u8]) -> impl Iterator<Item = Result<(u16, i32)>> + 'a {
        (0..self.count).filter_map(move |index| {
            let at = usize::from(self.offset) + usize::from(index) * usize::from(self.size);
            let Some(bits) = bits(report, at, self.size) else {
                return Some(Err(Error::Truncated));
            };
            let unused = 64 - u32::from(self.size);
            let value =
                if self.is_signed { (bits << unused) as i64 >> unused } else { bits as i64 };
            let value = i32::try_from(value).ok()?;
            (self.min..=self.max).contains(&value).then_some(Ok((index, value)))
        })
    }

    /// The usages of the controls that are on.
    fn usages_on<'a>(&'a self, report: &'a [u8]) -> impl Iterator<Item = Result<u32>> + 'a {
        self.values(report).filter_map(move |value| {
            let (index, value) = match value {
                Ok(value) => value,
                Err(err) => return Some(Err(err)),
            };
            if self.is_array {
                Some(Ok(u32::from(self.first) + value.abs_diff(self.min)))
            } else {
                let usage = u32::from(self.first) + u32::from(index);
                (value != 0).then_some(Ok(usage.min(self.last.into())))
            }
        })
    }

    /// What `before` becomes with its values: a sum that stops at the ends of its type, or
    /// the last value if they are absolute.
    fn axis(&self, report: &[u8], before: Axis) -> Result<Axis> {
        self.values(report).try_fold(before, |before, value| {
            let (_, value) = value?;
            Ok(match before {
                _ if !self.is_relative => Axis::Absolute { value, min: self.min, max: self.max },
                Axis::Relative(sum) => Axis::Relative(sum.saturating_add(value)),
                _ => Axis::Relative(value),
            })
        })
    }
}

/// The `size` bits, at most 32, from the bit `at` on.
fn bits(report: &[u8], at: usize, size: u8) -> Option<u64> {
    let end = at + usize::from(size);
    let bytes = report.get(at / 8..end.div_ceil(8))?;
    let all = bytes.iter().rev().fold(0, |all, &byte| all << 8 | u64::from(byte));
    Some(all >> (at % 8) & ((1 << size) - 1))
}

/// Where a pointer has gone along one axis.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub enum Axis {
    /// The report doesn't say.
    #[default]
    Unchanged,
    /// So far from where it was.
    Relative(i32),
    /// To a place between `min` and `max`.
    Absolute { value: i32, min: i32, max: i32 },
}

/// What a report says of a mouse.
#[derive(Clone, Copy, Debug, Default, Eq, PartialEq)]
pub struct Pointer {
    /// The buttons that are down, if the report has any.  Bit 0 is button 1, the primary;
    /// bit 1 the secondary, on the right; and bit 2 the one in the middle.
    pub buttons: Option<u32>,
    /// Grows to the right.
    pub x: Axis,
    /// Grows down, towards the user.
    pub y: Axis,
    /// How far the wheel was turned; it grows away from the user.
    pub wheel: i32,
}

/// The keys that a report says are down.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct KeyReport {
    /// Which of the reports with keys it is, below [`KEY_REPORTS_MAX`].
    pub index: usize,
    pub keys: KeySet,
    /// Whether the keyboard can't tell which keys are down.  Its modifiers are right.
    pub is_error: bool,
}

/// Where a device's reports have keys, buttons and movement.
#[derive(Clone, Debug, Eq, PartialEq)]
pub struct ReportMap {
    fields: [Field; FIELDS_MAX],
    fields_len: usize,
    key_reports: [u8; KEY_REPORTS_MAX],
    key_reports_len: usize,
    has_ids: bool,
    /// The bits of each input report, with its ID, by the ID.
    lengths: [u16; 256],
}

impl ReportMap {
    const EMPTY: Self = Self {
        fields: [Field::NONE; FIELDS_MAX],
        fields_len: 0,
        key_reports: [0; KEY_REPORTS_MAX],
        key_reports_len: 0,
        has_ids: false,
        lengths: [0; 256],
    };

    /// Read a report descriptor.  One that describes neither keyboard nor mouse gives a map
    /// with neither.
    pub fn parse(descriptor: &[u8]) -> Result<Self> {
        if descriptor.len() > REPORT_DESCRIPTOR_MAX {
            return Err(Error::TooLarge);
        }
        let mut parser = Parser::new();
        let mut rest = descriptor;
        while let Some((&prefix, after)) = rest.split_first() {
            if prefix == LONG_ITEM {
                let &[len, _tag, ref data @ ..] = after else { return Err(Error::Truncated) };
                rest = data.get(usize::from(len)..).ok_or(Error::Truncated)?;
                continue;
            }
            let len = [0, 1, 2, 4][usize::from(prefix & 3)];
            let (data, after) = after.split_at_checked(len).ok_or(Error::Truncated)?;
            rest = after;
            parser.item(prefix >> 2 & 3, prefix >> 4, Data::new(data))?;
        }
        parser.finish()
    }

    /// The reports of a keyboard in the boot protocol.
    pub fn boot_keyboard() -> Self {
        let mut map = Self { key_reports_len: 1, fields_len: 2, ..Self::EMPTY };
        map.lengths[0] = 64;
        map.fields[0] = Field { count: 8, first: 0xe0, last: 0xe7, max: 1, ..Field::NONE };
        map.fields[1] = Field {
            is_array: true,
            size: 8,
            count: 6,
            offset: 16,
            last: 0xff,
            max: 0xff,
            ..Field::NONE
        };
        map
    }

    /// The reports of a mouse in the boot protocol, which have no wheel.
    pub fn boot_mouse() -> Self {
        let axis = Field { size: 8, count: 1, min: -127, max: 127, ..Field::NONE };
        let axis = Field { is_relative: true, is_signed: true, ..axis };
        let (x, y) = (DESKTOP_X, DESKTOP_Y);
        let mut map = Self { fields_len: 3, ..Self::EMPTY };
        map.lengths[0] = 24;
        map.fields[0] =
            Field { kind: FieldKind::Button, count: 3, first: 1, last: 3, max: 1, ..Field::NONE };
        map.fields[1] = Field { kind: FieldKind::X, offset: 8, first: x, last: x, ..axis };
        map.fields[2] = Field { kind: FieldKind::Y, offset: 16, first: y, last: y, ..axis };
        map
    }

    pub fn has_keys(&self) -> bool {
        self.key_reports_len > 0
    }

    pub fn has_pointer(&self) -> bool {
        self.fields().iter().any(|field| matches!(field.kind, FieldKind::X | FieldKind::Y))
    }

    /// The bytes of the longest report that is described, with its ID.  A device may send
    /// more, as a mouse in the boot protocol may after its first 3 bytes, so a read should
    /// have room for a packet of the endpoint at least.
    pub fn report_len(&self) -> usize {
        usize::from(self.lengths.iter().copied().max().unwrap_or(0)).div_ceil(8)
    }

    /// The bytes of the report that begins with `start`, with its ID, or 0 if it isn't described.
    pub(crate) fn len_of(&self, start: &[u8]) -> usize {
        let id = start.first().filter(|_| self.has_ids).map_or(0, |&id| id);
        usize::from(self.lengths[usize::from(id)]).div_ceil(8)
    }

    fn fields(&self) -> &[Field] {
        &self.fields[..self.fields_len]
    }

    /// The fields that `report` has.
    fn fields_of(&self, report: &[u8]) -> Result<(u8, impl Iterator<Item = &Field>)> {
        let id = match report.first() {
            Some(&id) if self.has_ids => id,
            Some(_) => 0,
            None => return Err(Error::Truncated),
        };
        Ok((id, self.fields().iter().filter(move |field| field.report == id)))
    }

    /// The keys that are down in `report`, if it is one with keys.
    pub(crate) fn keys(&self, report: &[u8]) -> Result<Option<KeyReport>> {
        let (id, fields) = self.fields_of(report)?;
        let ids = &self.key_reports[..self.key_reports_len];
        let Some(index) = ids.iter().position(|&with_keys| with_keys == id) else {
            return Ok(None);
        };
        let mut found = KeyReport { index, keys: KeySet::EMPTY, is_error: false };
        for field in fields.filter(|field| field.kind == FieldKind::Key) {
            for usage in field.usages_on(report) {
                let usage = usage?;
                found.is_error |= field.is_array && KeySet::ERRORS.contains(&usage);
                found.keys.insert(usage);
            }
        }
        Ok(Some(found))
    }

    /// What `report` says of the pointer, if it is one with buttons or movement.
    pub fn pointer(&self, report: &[u8]) -> Result<Option<Pointer>> {
        let mut found = None;
        for field in self.fields_of(report)?.1 {
            if field.kind == FieldKind::Key {
                continue;
            }
            let pointer = found.get_or_insert_with(Pointer::default);
            match field.kind {
                FieldKind::Key => {}
                FieldKind::X => pointer.x = field.axis(report, pointer.x)?,
                FieldKind::Y => pointer.y = field.axis(report, pointer.y)?,
                FieldKind::Wheel => {
                    if let Axis::Relative(sum) =
                        field.axis(report, Axis::Relative(pointer.wheel))?
                    {
                        pointer.wheel = sum;
                    }
                }
                FieldKind::Button => {
                    let buttons = pointer.buttons.get_or_insert_default();
                    for usage in field.usages_on(report) {
                        let bit = usage?.checked_sub(1).and_then(|bit| 1u32.checked_shl(bit));
                        *buttons |= bit.unwrap_or(0);
                    }
                }
            }
        }
        Ok(found)
    }
}

/// The data of an item.
#[derive(Clone, Copy)]
struct Data {
    /// Without a sign.
    value: u32,
    /// With one, from the highest bit that the item has.
    signed: i32,
    is_long: bool,
}

impl Data {
    const ZERO: Self = Self { value: 0, signed: 0, is_long: false };

    /// The data in `bytes`, at most four.
    fn new(bytes: &[u8]) -> Self {
        let mut all = [0; 4];
        all[..bytes.len()].copy_from_slice(bytes);
        let value = u32::from_le_bytes(all);
        let unused = 32 - 8 * bytes.len() as u32;
        let signed = value.checked_shl(unused).map_or(0, |high| high as i32 >> unused);
        Self { value, signed, is_long: bytes.len() == 4 }
    }

    /// As a usage, with its page if it has one of its own.
    fn usage(self) -> (Option<u16>, u16) {
        (self.is_long.then_some((self.value >> 16) as u16), self.value as u16)
    }
}

/// The items that stay until they are changed.
#[derive(Clone, Copy)]
struct Globals {
    page: u16,
    min: i32,
    max: Data,
    size: u32,
    count: u32,
    report: u8,
}

impl Globals {
    /// The greatest value.  One that only makes sense without a sign has none.
    fn max(&self) -> i32 {
        if self.min >= 0 && self.max.signed < 0 {
            i32::try_from(self.max.value).unwrap_or(i32::MAX)
        } else {
            self.max.signed
        }
    }
}

/// Consecutive usages.
#[derive(Clone, Copy)]
struct Usages {
    /// Their page, or none for the one in force at the main item.
    page: Option<u16>,
    first: u16,
    last: u16,
}

/// The items that end with the next main item.
struct Locals {
    usages: [Usages; USAGES_MAX],
    len: usize,
    /// Whether there were more usages than fit.  All after the first of those are left out.
    is_cut: bool,
    /// Whether a range had ends that don't go together.
    is_bad: bool,
    min: Option<(Option<u16>, u16)>,
    max: Option<(Option<u16>, u16)>,
    /// Whether a set of names for one control is open, and has its first.
    in_set: bool,
    set_is_named: bool,
}

impl Locals {
    const EMPTY: Self = Self {
        usages: [Usages { page: None, first: 0, last: 0 }; USAGES_MAX],
        len: 0,
        is_cut: false,
        is_bad: false,
        min: None,
        max: None,
        in_set: false,
        set_is_named: false,
    };

    fn clear(&mut self) {
        self.len = 0;
        (self.is_cut, self.is_bad) = (false, false);
        (self.min, self.max) = (None, None);
        (self.in_set, self.set_is_named) = (false, false);
    }

    fn usages(&self) -> &[Usages] {
        &self.usages[..self.len]
    }

    fn add(&mut self, usages: Usages) {
        let is_other_name = self.in_set && core::mem::replace(&mut self.set_is_named, true);
        if is_other_name || self.is_cut {
            return;
        }
        if let Some(before) = self.usages[..self.len].last_mut()
            && before.page == usages.page
            && before.last.checked_add(1) == Some(usages.first)
        {
            before.last = usages.last;
        } else if let Some(free) = self.usages.get_mut(self.len) {
            *free = usages;
            self.len += 1;
        } else {
            self.is_cut = true;
        }
    }

    /// Take a range once both of its ends are known.
    fn add_range(&mut self) {
        let (Some((page, first)), Some((last_page, last))) = (self.min, self.max) else {
            return;
        };
        (self.min, self.max) = (None, None);
        if page != last_page || first > last {
            self.is_bad = true;
        } else {
            self.add(Usages { page, first, last });
        }
    }
}

/// What the outermost collection is for.
#[derive(Clone, Copy, Eq, PartialEq)]
enum Application {
    Keyboard,
    Pointer,
    Other,
}

struct Parser {
    map: ReportMap,
    globals: Globals,
    stack: [Globals; STACK_MAX],
    stack_len: usize,
    locals: Locals,
    application: Application,
    /// The collections that are open.
    depth: usize,
    /// The depth of the outermost one whose meaning only its vendor knows, or 0.
    vendor_depth: usize,
}

impl Parser {
    fn new() -> Self {
        let max = Data::ZERO;
        let globals = Globals { page: 0, min: 0, max, size: 0, count: 0, report: 0 };
        Self {
            map: ReportMap::EMPTY,
            globals,
            stack: [globals; STACK_MAX],
            stack_len: 0,
            locals: Locals::EMPTY,
            application: Application::Other,
            depth: 0,
            vendor_depth: 0,
        }
    }

    fn item(&mut self, class: u8, tag: u8, data: Data) -> Result<()> {
        match class {
            0 => {
                match tag {
                    0x8 => self.input(data.value)?,
                    0xa => self.open(data.value),
                    0xc => self.close()?,
                    _ => {}
                }
                self.locals.clear();
                Ok(())
            }
            1 => self.global(tag, data),
            2 => {
                self.local(tag, data);
                Ok(())
            }
            _ => Ok(()),
        }
    }

    fn global(&mut self, tag: u8, data: Data) -> Result<()> {
        match tag {
            0x0 => self.globals.page = u16::try_from(data.value).map_err(|_| Error::BadValue)?,
            0x1 => self.globals.min = data.signed,
            0x2 => self.globals.max = data,
            0x7 => self.globals.size = data.value,
            0x8 => {
                let id = u8::try_from(data.value).map_err(|_| Error::BadValue)?;
                if id == 0 || self.map.lengths[0] != 0 {
                    return Err(Error::BadValue);
                }
                self.globals.report = id;
                self.map.has_ids = true;
            }
            0x9 => self.globals.count = data.value,
            0xa => {
                *self.stack.get_mut(self.stack_len).ok_or(Error::TooLarge)? = self.globals;
                self.stack_len += 1;
            }
            0xb => {
                self.stack_len = self.stack_len.checked_sub(1).ok_or(Error::Unbalanced)?;
                self.globals = self.stack[self.stack_len];
            }
            _ => {}
        }
        Ok(())
    }

    fn local(&mut self, tag: u8, data: Data) {
        match tag {
            0x0 => {
                let (page, first) = data.usage();
                self.locals.add(Usages { page, first, last: first });
            }
            0x1 => {
                self.locals.min = Some(data.usage());
                self.locals.add_range();
            }
            0x2 => {
                self.locals.max = Some(data.usage());
                self.locals.add_range();
            }
            0xa => {
                self.locals.in_set = data.value == 1;
                self.locals.set_is_named = false;
            }
            _ => {}
        }
    }

    fn open(&mut self, kind: u32) {
        if self.depth == 0 {
            let usage = self.locals.usages().first();
            let usage = usage.map(|usage| (usage.page.unwrap_or(self.globals.page), usage.first));
            self.application = match usage {
                _ if kind != COLLECTION_APPLICATION => Application::Other,
                Some((PAGE_DESKTOP, DESKTOP_KEYBOARD | DESKTOP_KEYPAD)) => Application::Keyboard,
                Some((PAGE_DESKTOP, DESKTOP_MOUSE | DESKTOP_POINTER)) => Application::Pointer,
                _ => Application::Other,
            };
        }
        self.depth += 1;
        if kind >= COLLECTION_VENDOR && self.vendor_depth == 0 {
            self.vendor_depth = self.depth;
        }
    }

    fn close(&mut self) -> Result<()> {
        if self.vendor_depth == self.depth {
            self.vendor_depth = 0;
        }
        self.depth = self.depth.checked_sub(1).ok_or(Error::Unbalanced)?;
        if self.depth == 0 {
            self.application = Application::Other;
        }
        Ok(())
    }

    fn input(&mut self, flags: u32) -> Result<()> {
        let Globals { size, count, report, .. } = self.globals;
        if self.map.has_ids && report == 0 {
            return Err(Error::BadValue);
        }
        let bits = u64::from(size) * u64::from(count);
        if bits == 0 {
            return Ok(());
        }
        let length = &mut self.map.lengths[usize::from(report)];
        let offset = if self.map.has_ids { (*length).max(8) } else { *length };
        let end = u64::from(offset) + bits;
        if end > 8 * REPORT_MAX as u64 {
            return Err(Error::TooLarge);
        }
        *length = end as u16;

        let is_known = self.application != Application::Other && self.vendor_depth == 0;
        if flags & INPUT_CONSTANT != 0 || !is_known || size > 32 {
            return Ok(());
        }
        if self.locals.is_bad {
            return Err(Error::BadValue);
        }
        let field = Field {
            report,
            is_array: flags & INPUT_VARIABLE == 0,
            is_relative: flags & INPUT_RELATIVE != 0,
            is_signed: self.globals.min < 0,
            size: size as u8,
            count: count as u16,
            offset,
            min: self.globals.min,
            max: self.globals.max(),
            ..Field::NONE
        };
        if field.is_array { self.array(field) } else { self.variables(field) }
    }

    /// Add the fields of an array, one for each run of usages.
    fn array(&mut self, all: Field) -> Result<()> {
        let mut min = i64::from(all.min);
        for at in 0..self.locals.len {
            let usages = self.locals.usages[at];
            let max = min + i64::from(usages.last - usages.first);
            let kind = match (self.application, usages.page.unwrap_or(self.globals.page)) {
                (Application::Keyboard, PAGE_KEYBOARD) => Some(FieldKind::Key),
                (Application::Pointer, PAGE_BUTTON) => Some(FieldKind::Button),
                _ => None,
            };
            if min > i64::from(all.max) {
                break;
            }
            if let Some(kind) = kind {
                let max = max.min(all.max.into());
                let Usages { first, last, .. } = usages;
                let (min, max) = (min as i32, max as i32);
                self.add(Field { kind, first, last, min, max, ..all })?;
            }
            min = max + 1;
        }
        Ok(())
    }

    /// Add the fields of controls with a value each, one for each run of usages.
    fn variables(&mut self, all: Field) -> Result<()> {
        let mut done = 0;
        for at in 0..self.locals.len {
            let left = all.count - done;
            if left == 0 {
                break;
            }
            let Usages { page, first, last } = self.locals.usages[at];
            let is_last = at + 1 == self.locals.len && !self.locals.is_cut;
            let count = if is_last { left } else { left.min((last - first).saturating_add(1)) };
            let offset = all.offset + done * u16::from(all.size);
            let run = Field { count, offset, first, last, ..all };
            match (self.application, page.unwrap_or(self.globals.page)) {
                (Application::Keyboard, PAGE_KEYBOARD) => {
                    self.add(Field { kind: FieldKind::Key, ..run })?;
                }
                (Application::Pointer, PAGE_BUTTON) => {
                    self.add(Field { kind: FieldKind::Button, ..run })?;
                }
                (Application::Pointer, PAGE_DESKTOP) => self.axes(run)?,
                _ => {}
            }
            done += count;
        }
        Ok(())
    }

    /// Add those of a run of generic desktop controls that move a pointer.
    fn axes(&mut self, run: Field) -> Result<()> {
        let axes = [
            (FieldKind::X, DESKTOP_X),
            (FieldKind::Y, DESKTOP_Y),
            (FieldKind::Wheel, DESKTOP_WHEEL),
        ];
        for (kind, usage) in axes {
            if !(run.first..=run.last).contains(&usage) || usage - run.first >= run.count {
                continue;
            }
            let before = usage - run.first;
            let count = if usage == run.last { run.count - before } else { 1 };
            let offset = run.offset + before * u16::from(run.size);
            if kind != FieldKind::Wheel || run.is_relative {
                self.add(Field { kind, count, offset, first: usage, last: usage, ..run })?;
            }
        }
        Ok(())
    }

    fn add(&mut self, field: Field) -> Result<()> {
        if field.min > field.max {
            return Err(Error::BadValue);
        }
        let map = &mut self.map;
        *map.fields.get_mut(map.fields_len).ok_or(Error::TooLarge)? = field;
        map.fields_len += 1;
        let known = &map.key_reports[..map.key_reports_len];
        if field.kind == FieldKind::Key && !known.contains(&field.report) {
            *map.key_reports.get_mut(map.key_reports_len).ok_or(Error::TooLarge)? = field.report;
            map.key_reports_len += 1;
        }
        Ok(())
    }

    fn finish(self) -> Result<ReportMap> {
        if self.depth == 0 { Ok(self.map) } else { Err(Error::Unbalanced) }
    }
}
