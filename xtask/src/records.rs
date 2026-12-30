//! The check that the stack of a program or of the kernel can be walked: a function that calls another has
//! put a frame record, the caller's x29 and the return address, on its stack first and has
//! x29 point to it, and no function uses x29 for anything else.
//!
//! It reads the disassembly in the order of the addresses, so a call that comes before the frame
//! record there is an error even if it is never made without one.  A function that calls
//! nothing may do without a record: x29 is then still that of its caller.
//!
//! Some faults that only assembly can have are not found: a call after the record was taken down
//! again, one that is made of other instructions than `bl` and `blr`, a record that is overwritten,
//! and an x29 that is restored from another place.

use crate::{Result, frames::constant};

/// The most functions that an error names.
const NAMED: usize = 10;

/// The functions of the kernel that may break the rule, all written by hand: the start, the entry
/// of an exception, whose record is in the registers that it saves, the context switch, and the
/// ways into user mode, which set its x29.
pub const KERNEL: [&str; 6] = [
    "first_core",
    "higher_half",
    "aarch64::trap::entry::trap_entry",
    "aarch64::swtch::swtch",
    "aarch64::trap::enter_user_frame",
    "arch_enter_user_args",
];

/// Fail, naming the functions, when some of the disassembly `text` break the rule, or one of
/// `excepted` isn't there or keeps it.
pub fn check(text: &str, excepted: &[&str]) -> Result<()> {
    let mut function = None;
    let mut count = 0;
    let mut found = vec![false; excepted.len()];
    let mut wrong: Vec<String> = Vec::new();
    for line in text.lines() {
        if let Some((_, name)) = line.strip_suffix(">:").and_then(|line| line.split_once('<')) {
            function = Some((name, Record::None));
            count += 1;
        } else if let Some((name, record)) = &mut function {
            let code = line.split("//").next().unwrap_or("");
            let code = code.split_whitespace().collect::<Vec<_>>().join(" ");
            if let Err(why) = record.follow(&code) {
                match excepted.iter().position(|except| except == name) {
                    Some(index) => found[index] = true,
                    None => wrong.push(format!("  {name}: `{code}` {why}")),
                }
                function = None;
            }
        }
    }
    if count == 0 {
        return Err("no functions in the disassembly".into());
    }
    if let Some((name, _)) = excepted.iter().zip(&found).find(|(_, found)| !**found) {
        return Err(format!("{name} breaks no rule and needs no exception").into());
    }
    if wrong.is_empty() {
        return Ok(());
    }
    let more = wrong.len().saturating_sub(NAMED);
    wrong.truncate(NAMED);
    if more > 0 {
        wrong.push(format!("  and {more} more"));
    }
    Err(format!("functions that hide their callers:\n{}", wrong.join("\n")).into())
}

/// How far a function is with its frame record.
#[derive(Clone, Copy, PartialEq)]
enum Record {
    None,
    /// It is this many bytes above the stack pointer, or `None` when that isn't known.
    Stored(Option<i64>),
    Set,
}

impl Record {
    /// Go on past the instruction `code`, or say what is wrong with it.
    fn follow(&mut self, code: &str) -> std::result::Result<(), &'static str> {
        let (name, operands) = code.split_once(' ').unwrap_or((code, ""));
        if name == "bl" || name.starts_with("blr") {
            return if *self == Record::Set { Ok(()) } else { Err("comes before x29 is set") };
        }
        if let Record::Stored(above) = self {
            *above = above.zip(lowered(name, operands)).map(|(above, by)| above + by);
        }
        let mut words = operands.split(|c: char| !c.is_ascii_alphanumeric());
        if !words.any(|word| word == "x29" || word == "w29") {
            return Ok(());
        }
        if name == "stp" && operands.starts_with("x29, x30, [sp") {
            *self = Record::Stored(stored_at(operands));
        } else if (name, operands) == ("mov", "x29, sp")
            || name == "add" && operands.starts_with("x29, sp, #")
        {
            let above = operands.strip_prefix("x29, sp, #").map_or(Some(0), signed);
            if above.is_none() || *self != Record::Stored(above) {
                return Err("points x29 to no frame record");
            }
            *self = Record::Set;
        } else if !(name == "ldp" && operands.starts_with("x29, x30, [sp")
            || is_read_of_address(name, operands))
        {
            return Err("uses x29 for something else");
        }
        Ok(())
    }
}

/// How far above the stack pointer `stp` leaves the record, by its operands.
fn stored_at(operands: &str) -> Option<i64> {
    match operands.strip_prefix("x29, x30, [sp")? {
        "]" => Some(0),
        place if place.ends_with("]!") => Some(0),
        place => signed(place.strip_prefix(", #")?.strip_suffix(']')?),
    }
}

/// By how much the instruction lowers the stack pointer, or `None` when it can't be told.
fn lowered(name: &str, operands: &str) -> Option<i64> {
    if let Some((_, by)) = operands.split_once("[sp], ") {
        return signed(by.strip_prefix('#')?).map(|by| -by);
    }
    if let Some((_, by)) = operands.split_once("[sp, ")
        && let Some(by) = by.strip_suffix("]!")
    {
        return signed(by.strip_prefix('#')?).map(|by| -by);
    }
    match (name, operands.split_once(", ")) {
        ("sub", Some(("sp", from))) => signed(from.strip_prefix("sp, #")?),
        ("add", Some(("sp", from))) => signed(from.strip_prefix("sp, #")?).map(|by| -by),
        ("cmp" | "cmn", _) => Some(0),
        (_, Some(("sp" | "wsp", _))) => None,
        _ => Some(0),
    }
}

/// The value of an immediate that may be negative.
fn signed(text: &str) -> Option<i64> {
    match text.strip_prefix('-') {
        Some(text) => constant(text)?.try_into().ok().map(|by: i64| -by),
        None => constant(text)?.try_into().ok(),
    }
}

/// Whether the instruction only takes an address from x29: that of memory it reads or writes, one
/// that it works out, or the stack pointer's when the function returns.
fn is_read_of_address(name: &str, operands: &str) -> bool {
    let (to, from) = operands.split_once(", ").unwrap_or((operands, ""));
    let is_x29 = |operand: &str| matches!(operand.trim(), "x29" | "w29");
    match name {
        "mov" | "add" | "sub" => !is_x29(to) && from.split(", ").next() == Some("x29"),
        _ => operands.split_once("[x29").is_some_and(|(registers, address)| {
            !registers.split(',').any(is_x29) && !address.contains("]!") && address.ends_with(']')
        }),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// The text of a function `name` made of the lines `code`.
    fn function(name: &str, code: &[&str]) -> String {
        format!("0000000000010000 <{name}>:\n      \t{}\n\n", code.join("\n      \t"))
    }

    const ENTER: [&str; 2] = ["stp\tx29, x30, [sp, #-0x20]!", "mov\tx29, sp"];

    #[test]
    fn functions_with_records_and_leaves_are_right() {
        let whole = [
            "sub\tsp, sp, #0x50",
            "stp\tx29, x30, [sp, #0x40]",
            "add\tx29, sp, #0x40",
            "bl\t0x10000 <other>",
            "blr\tx8",
            "ldur\tx0, [x29, #-0x8]",
            "sub\tx9, x29, #0x18",
            "mov\tsp, x29",
            "ldp\tx29, x30, [sp, #0x40]",
            "add\tsp, sp, #0x50",
            "ret",
        ];
        let leaf = ["ldr\tx0, [x0]", "b.eq\t0x10010 <leaf+0x10>", "b\t0x10000 <other>"];
        check(&(function("whole", &whole) + &function("leaf", &leaf)), &[]).unwrap();
    }

    #[test]
    fn a_call_without_a_record_is_an_error() {
        for code in [
            &["bl\t0x10000 <other>"][..],
            &["str\tx30, [sp, #-0x10]!", "blr\tx8"],
            &["stp\tx29, x30, [sp, #-0x10]!", "bl\t0x10000 <other>", "mov\tx29, sp"],
        ] {
            let text = function("whole", &ENTER) + &function("<a::B>::hides", code);
            let said = check(&text, &[]).unwrap_err().to_string();
            assert!(said.contains("<a::B>::hides") && !said.contains("whole"), "{said}");
        }
    }

    #[test]
    fn x29_must_point_to_the_record() {
        const CALL: &str = "bl\t0x10000 <other>";
        for code in [
            &["stp\tx29, x30, [sp, #0x40]", "add\tx29, sp, #0x30"][..],
            &["stp\tx29, x30, [sp, #0x40]", "mov\tx29, sp"],
            &["stp\tx29, x30, [sp, #-0x10]!", "sub\tsp, sp, #0x20", "mov\tx29, sp"],
            &["stp\tx29, x30, [sp, #-0x10]!", "str\tx19, [sp, #-0x10]!", "mov\tx29, sp"],
            &["stp\tx29, x30, [sp, #-0x10]!", "ldr\tx19, [sp], #0x10", "mov\tx29, sp"],
            &["stp\tx29, x30, [sp, #-0x10]!", "mov\tsp, x9", "mov\tx29, sp"],
            &["stp\tx29, x30, [sp], #0x10", "mov\tx29, sp"],
        ] {
            assert!(check(&function("odd", &[code, &[CALL]].concat()), &[]).is_err(), "{code:?}");
        }
        for code in [
            &["stp\tx29, x30, [sp]", "mov\tx29, sp"][..],
            &["stp\tx29, x30, [sp, #-0x10]!", "sub\tsp, sp, #0x20", "add\tx29, sp, #0x20"],
            &["stp\tx29, x30, [sp, #-0x10]!", "str\tx0, [sp, #-0x10]!", "add\tx29, sp, #0x10"],
            &[
                "stp\tx29, x30, [sp, #0x1010]",
                "sub\tsp, sp, #0x1, lsl #12   // =0x1000",
                "add\tsp, sp, #0x2, lsl #12   // =0x2000",
                "add\tx29, sp, #0x10",
            ],
        ] {
            check(&function("right", &[code, &[CALL]].concat()), &[]).unwrap();
        }
    }

    #[test]
    fn another_use_of_x29_is_an_error() {
        for code in [
            "mov\tx29, x0",
            "mov\tw29, wzr",
            "ldr\tx29, [x0]",
            "ldr\tx29, [x29]",
            "ldr\tx0, [x29, #0x8]!",
            "ldr\tx0, [x29], #0x8",
            "add\tx29, x29, #0x1",
            "add\tx0, x1, x29",
            "str\tx29, [sp, #0x8]",
            "ldp\tx28, x29, [sp, #0x8]",
            "madd\tx0, x1, x2, x29",
        ] {
            let text = function("odd", &[&ENTER[..], &[code]].concat());
            assert!(check(&text, &[]).is_err(), "{code}");
        }
        assert!(check(&function("no_record", &["mov\tx29, sp"]), &[]).is_err());
    }

    #[test]
    fn an_exception_is_for_one_that_breaks_the_rule() {
        let text = function("entry", &["bl\tx"]) + &function("right", &ENTER);
        check(&text, &["entry"]).unwrap();
        for excepted in [&["entry", "right"][..], &["entry", "gone"]] {
            assert!(check(&text, excepted).unwrap_err().to_string().contains(excepted[1]));
        }
        assert!(check(&(text + &function("other", &["bl\tx"])), &["entry"]).is_err());
    }

    #[test]
    fn many_functions_are_counted_and_none_is_an_error() {
        let text: String = (0..NAMED + 3).map(|i| function(&format!("f{i}"), &["bl\tx"])).collect();
        let said = check(&text, &[]).unwrap_err().to_string();
        assert!(said.contains("f9: ") && !said.contains("f10: "), "{said}");
        assert!(said.ends_with("and 3 more"), "{said}");
        assert!(check("", &[]).is_err());
    }
}
