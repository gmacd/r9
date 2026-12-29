//! A second reader of reports, slow and plain, to compare the crate's with: it makes a
//! list of all controls, one by one, and looks up each value in lists of usages.

use std::collections::{BTreeMap, BTreeSet};
use std::vec::Vec;

use crate::USAGES_MAX;

/// What a report says, by the model or by the crate.
#[derive(Debug, Default, Eq, PartialEq)]
pub struct Said {
    /// The usages of the keys, if the report has fields for keys.
    pub keys: Option<BTreeSet<u8>>,
    pub is_error: bool,
    pub buttons: Option<u32>,
    pub x: Moved,
    pub y: Moved,
    pub wheel: i64,
    pub is_pointer: bool,
}

/// A movement: whether it is relative, and how far or to where.
pub type Moved = Option<(bool, i64)>;

struct Control {
    report: u8,
    at: usize,
    size: usize,
    is_array: bool,
    is_relative: bool,
    /// The usage of a control, or those that an array chooses from.
    usages: Vec<u32>,
    min: i64,
    max: i64,
    application: u32,
}

pub struct Model {
    controls: Vec<Control>,
    has_ids: bool,
}

#[derive(Clone, Default)]
struct Globals {
    page: u32,
    min: i64,
    max: i64,
    max_unsigned: i64,
    size: usize,
    count: usize,
    report: u8,
}

const KEYBOARDS: [u32; 2] = [0x1_0006, 0x1_0007];
const POINTERS: [u32; 2] = [0x1_0001, 0x1_0002];

impl Model {
    /// Read a descriptor that the crate has accepted.
    pub fn new(descriptor: &[u8]) -> Self {
        let mut model = Self { controls: Vec::new(), has_ids: false };
        let mut globals = Globals::default();
        let mut stack = Vec::new();
        let mut usages: Vec<(bool, u32)> = Vec::new();
        let (mut min, mut max) = (None, None);
        let mut is_named = None;
        let (mut runs, mut is_cut) = (0, false);
        let mut collections: Vec<(u32, u32)> = Vec::new();
        let mut ends = BTreeMap::new();
        let mut at = 0;
        while at < descriptor.len() {
            let prefix = descriptor[at];
            if prefix == 0xfe {
                at += 3 + descriptor[at + 1] as usize;
                continue;
            }
            let len = (1 << (prefix & 3)) >> 1;
            let len = if prefix & 3 == 3 { 4 } else { len };
            let data = &descriptor[at + 1..at + 1 + len];
            at += 1 + len;
            let value = data.iter().rev().fold(0u32, |all, &byte| all << 8 | byte as u32);
            let is_negative = data.last().is_some_and(|&byte| byte >= 128);
            let signed = value as i64 - if is_negative { 1 << (8 * len) } else { 0 };
            let usage = (len == 4, value);
            let mut found = None;
            match prefix & 0xfc {
                0x04 => globals.page = value,
                0x14 => globals.min = signed,
                0x24 => (globals.max, globals.max_unsigned) = (signed, value as i64),
                0x74 => globals.size = value as usize,
                0x84 => (globals.report, model.has_ids) = (value as u8, true),
                0x94 => globals.count = value as usize,
                0xa4 => stack.push(globals.clone()),
                0xb4 => globals = stack.pop().unwrap(),
                0x08 => found = Some((len == 4, value, value)),
                0x18 => min = Some(usage),
                0x28 => max = Some(usage),
                0xa8 => is_named = (value == 1).then_some(false),
                _ => {}
            }
            if let (Some((is_long, first)), Some((last_is_long, last))) = (min, max) {
                let is_page = !is_long || first >> 16 == last >> 16;
                if is_long == last_is_long && is_page && first <= last {
                    found = Some((is_long, first, last));
                }
                (min, max) = (None, None);
            }
            if let Some((is_long, first, last)) = found {
                let is_next = usages.last().is_some_and(|&(before_is_long, before)| {
                    before_is_long == is_long && before & 0xffff != 0xffff && before + 1 == first
                });
                if is_named != Some(true) && !is_cut {
                    is_cut = !is_next && runs == USAGES_MAX;
                    runs += usize::from(!is_next);
                    if !is_cut {
                        usages.extend((first..=last).map(|usage| (is_long, usage)));
                    }
                }
                is_named = is_named.map(|_| true);
            }
            if prefix & 0x0c != 0 {
                continue;
            }
            let page = globals.page << 16;
            let full: Vec<u32> = usages
                .iter()
                .map(|&(is_long, usage)| if is_long { usage } else { page | usage })
                .collect();
            match prefix & 0xfc {
                0xa0 => collections.push((value, full.first().copied().unwrap_or(0))),
                0xc0 => drop(collections.pop().unwrap()),
                0x80 => {
                    let end = ends.entry(globals.report).or_insert(0);
                    let first = *end + if model.has_ids { 8 } else { 0 };
                    if globals.size == 0 || globals.count == 0 {
                        (min, max, is_named) = (None, None, None);
                        (runs, is_cut) = (0, false);
                        usages.clear();
                        continue;
                    }
                    *end += globals.size * globals.count;
                    let is_vendor = collections.iter().any(|&(kind, _)| kind >= 0x80);
                    let application = match collections.first() {
                        Some(&(1, usage)) if !is_vendor => usage,
                        _ => 0,
                    };
                    let is_unsigned = globals.min >= 0 && globals.max < 0;
                    let most = if is_unsigned { globals.max_unsigned } else { globals.max };
                    let is_array = value & 2 == 0;
                    let is_kept = value & 1 == 0 && globals.size <= 32 && !full.is_empty();
                    for index in 0..if is_kept { globals.count } else { 0 } {
                        if is_cut && !is_array && index >= full.len() {
                            break;
                        }
                        let own = full[index.min(full.len() - 1)];
                        model.controls.push(Control {
                            report: globals.report,
                            at: first + index * globals.size,
                            size: globals.size,
                            is_array,
                            is_relative: value & 4 != 0,
                            usages: if is_array { full.clone() } else { [own].to_vec() },
                            min: globals.min,
                            max: most.min(i32::MAX as i64),
                            application,
                        });
                    }
                }
                _ => {}
            }
            usages.clear();
            (min, max, is_named) = (None, None, None);
            (runs, is_cut) = (0, false);
        }
        model
    }

    /// What `report` says, or nothing if it is too short.
    pub fn read(&self, report: &[u8]) -> Option<Said> {
        let id = if self.has_ids { *report.first()? } else { 0 };
        report.first()?;
        let mut said = Said::default();
        for control in self.controls.iter().filter(|control| control.report == id) {
            let is_keyboard = KEYBOARDS.contains(&control.application);
            let is_pointer = POINTERS.contains(&control.application);
            let reachable = (control.max - control.min + 1).max(0) as usize;
            let known = &control.usages
                [..if control.is_array { reachable.min(control.usages.len()) } else { 1 }];
            let axis = |usage: u32| {
                let is_wheel = usage == 0x1_0038;
                !control.is_array
                    && ([0x1_0030, 0x1_0031].contains(&usage) || is_wheel && control.is_relative)
            };
            let has_keys = is_keyboard && known.iter().any(|usage| usage >> 16 == 7);
            let has_buttons = is_pointer && known.iter().any(|usage| usage >> 16 == 9);
            let has_axis = is_pointer && known.first().is_some_and(|&usage| axis(usage));
            if !(has_keys || has_buttons || has_axis) {
                continue;
            }
            let mut value = 0i64;
            for bit in 0..control.size {
                let at = control.at + bit;
                let set = report.get(at / 8)? >> (at % 8) & 1;
                value |= (set as i64) << bit;
            }
            if control.min < 0 && value >> (control.size - 1) & 1 != 0 {
                value -= 1 << control.size;
            }
            if has_keys {
                said.keys.get_or_insert_default();
            }
            if has_buttons {
                said.buttons.get_or_insert_default();
            }
            said.is_pointer |= has_buttons || has_axis;
            if value < control.min || value > control.max {
                continue;
            }
            let on = if control.is_array {
                control.usages.get((value - control.min) as usize).copied()
            } else {
                (value != 0 || has_axis).then_some(control.usages[0])
            };
            let Some(usage) = on else { continue };
            match (usage >> 16, usage & 0xffff) {
                (7, 1..=3) if has_keys => said.is_error |= control.is_array,
                (7, key @ 4..=0xe7) if has_keys => {
                    said.keys.get_or_insert_default().insert(key as u8);
                }
                (9, button @ 1..=32) if has_buttons => {
                    *said.buttons.get_or_insert_default() |= 1 << (button - 1);
                }
                (1, 0x30 | 0x31) if has_axis => {
                    let to = if usage & 1 == 0 { &mut said.x } else { &mut said.y };
                    *to = match *to {
                        Some((true, sum)) if control.is_relative => {
                            let sum = sum + value;
                            Some((true, sum.clamp(i32::MIN.into(), i32::MAX.into())))
                        }
                        _ => Some((control.is_relative, value)),
                    };
                }
                (1, 0x38) if has_axis => {
                    said.wheel = (said.wheel + value).clamp(i32::MIN.into(), i32::MAX.into());
                }
                _ => {}
            }
        }
        Some(said)
    }
}
