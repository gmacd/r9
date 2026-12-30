//! The check that no function of the kernel takes too much of a kernel
//! stack, which is 16 KiB and holds a whole system call.
//!
//! A frame's size is read from the disassembly, as the sum of what each
//! instruction of the function takes off the stack pointer, so for
//! hand-written code with several entries it is the sum of them all.  A
//! function that holds something aligned to more than 16 bytes rounds its stack
//! pointer down, and is counted at the worst: the stack pointer is always a
//! multiple of 16, so rounding to `align` takes up to `align - 16` more.  What
//! the check does not know how to count is an error, not a zero.
//!
//! The limits are for the debug profile, whose kernel is the one the gate boots.

use crate::{Result, llvm_tool};
use std::{
    path::Path,
    process::{Command, Stdio},
};

/// The most bytes a frame takes.
const LIMIT: u64 = 2048;

/// A function that may take more than [`LIMIT`], and the most it may take.
struct Allowance {
    name: &'static str,
    limit: u64,
}

/// The functions that may take more than [`LIMIT`].  A name is that of the
/// disassembly without a `.llvm` suffix, and must be there and need its allowance.
///
/// - The vector table is sixteen entries of one 304-byte trap frame each, of
///   which an exception takes one.
/// - The page allocator and the PCIe link are each set up once, as the kernel
///   starts and before any process runs, near the top of its stack.
const ALLOWED: [Allowance; 3] = [
    Allowance { name: "aarch64::trap::entry::exception_vectors", limit: 5120 },
    Allowance {
        name: "aarch64::pagealloc::init_page_allocator::<core::array::iter::IntoIter<port::mem::PhysRange, 4>>",
        limit: 2560,
    },
    Allowance { name: "aarch64::pcie::init", limit: 2560 },
];

/// The hand-written functions that set the stack pointer in ways of their own,
/// of which only the constants are counted: the vector table, which looks for an
/// overflow with arithmetic on the stack pointer, the two stages of the boot, the
/// entry to the first kernel stack, the context switch, and the entry to user mode.
const HAND_WRITTEN: [&str; 6] = [
    "first_core",
    "higher_half",
    "aarch64::trap::entry::exception_vectors",
    "aarch64::kstack::enter",
    "aarch64::swtch::swtch",
    "arch_enter_user_args",
];

/// Fail, naming each function and its frame, when a function of the aarch64
/// kernel at `kernel` takes more than its limit, or no more than [`LIMIT`] when it
/// has an allowance.
pub fn check(kernel: &Path, verbose: bool) -> Result<()> {
    let text = disassembly(kernel, verbose)?;
    let frames = frames(&text)?;
    let known = ALLOWED.iter().map(|allowed| allowed.name).chain(HAND_WRITTEN);
    check_present(&frames, known)?;
    check_needed(&frames)?;
    let large = too_large(&frames);
    if large.is_empty() {
        return Ok(());
    }
    let lines: Vec<String> =
        large.iter().map(|(name, size)| format!("  {size} bytes: {name}")).collect();
    Err(format!("stack frames over the limit of {LIMIT} bytes:\n{}", lines.join("\n")).into())
}

/// The disassembly of the ELF file `elf`: for each function a line `<name>:`, and then its
/// instructions, without their addresses.
pub fn disassembly(elf: &Path, verbose: bool) -> Result<String> {
    let mut cmd = Command::new(llvm_tool("OBJDUMP", "llvm-objdump"));
    cmd.args(["-d", "--demangle", "--no-show-raw-insn", "--no-leading-addr"]);
    cmd.arg(elf);
    if verbose {
        println!("Executing {cmd:?}");
    }
    let output = cmd
        .stderr(Stdio::inherit())
        .output()
        .map_err(|e| format!("{}: {e}", cmd.get_program().to_string_lossy()))?;
    if !output.status.success() {
        return Err("objdump failed".into());
    }
    Ok(String::from_utf8_lossy(&output.stdout).into_owned())
}

/// Fail when one of `names` is not a function of `frames`.
fn check_present(frames: &[(&str, u64)], names: impl Iterator<Item = &'static str>) -> Result<()> {
    for name in names {
        if !frames.iter().any(|frame| frame.0 == name) {
            return Err(format!("no function {name} in the disassembly").into());
        }
    }
    Ok(())
}

/// Fail when a function of `frames` that has an allowance does without it.
fn check_needed(frames: &[(&str, u64)]) -> Result<()> {
    for (name, size) in frames {
        if *size <= LIMIT && ALLOWED.iter().any(|allowed| allowed.name == *name) {
            return Err(format!("{name} takes {size} bytes and needs no allowance").into());
        }
    }
    Ok(())
}

/// The functions of `frames` over their limits, the largest first.
fn too_large<'a>(frames: &[(&'a str, u64)]) -> Vec<(&'a str, u64)> {
    let limit = |name| ALLOWED.iter().find(|a| a.name == name).map_or(LIMIT, |a| a.limit);
    let mut large: Vec<_> =
        frames.iter().copied().filter(|&(name, size)| size > limit(name)).collect();
    large.sort_by_key(|&(_, size)| std::cmp::Reverse(size));
    large
}

/// Each function of the disassembly `text`, without the `.llvm` suffix of its
/// name, and the size of its frame.
fn frames(text: &str) -> Result<Vec<(&str, u64)>> {
    let mut frames = Vec::new();
    let mut lowered = Lowered::default();
    for line in text.lines() {
        if let Some((_, name)) = line.strip_suffix(">:").and_then(|line| line.split_once('<')) {
            frames.push((name.split(" (.llvm.").next().unwrap_or(name), 0));
            lowered = Lowered::default();
        } else if let Some((name, size)) = frames.last_mut() {
            let code = line.split("//").next().unwrap_or("");
            let code = code.split_whitespace().collect::<Vec<_>>().join(" ");
            match taken(&code, &mut lowered) {
                Some(taken) => *size += taken,
                None if HAND_WRITTEN.contains(name) => {}
                None => return Err(format!("cannot tell what `{code}` takes in {name}").into()),
            }
        }
    }
    Ok(frames)
}

/// The register that holds the stack pointer less a constant, and the constant,
/// while a function works out a stack pointer to round down.
#[derive(Default)]
struct Lowered(Option<(String, u64)>);

/// The bytes the instruction `code` takes off the stack pointer: 0 when it
/// takes none or gives some back, and `None` when it writes the stack pointer in
/// a way that is not known or has an operand that cannot be read.  What it does
/// to a lowered copy of the stack pointer is kept in `lowered`, which any use
/// that is not known empties, so that rounding the copy down is an error.
fn taken(code: &str, lowered: &mut Lowered) -> Option<u64> {
    let (name, operands) = code.split_once(' ').unwrap_or((code, ""));
    if let Some((_, by)) = operands.split_once("[sp, ").and_then(|(_, by)| by.split_once(']'))
        && by.starts_with('!')
    {
        let store = operands.split_once("[sp, #-")?.1;
        return number(store.strip_suffix("]!")?);
    }
    if let Some((_, by)) = operands.split_once("[sp], ") {
        return number(by.strip_prefix('#')?).map(|_| 0);
    }
    let (to, from) = operands.split_once(", ").unwrap_or((operands, ""));
    let copy = lowered.0.take();
    match (name, to) {
        ("cmp" | "cmn" | "ccmp" | "ccmn" | "tst", _) => {}
        ("sub", "sp") => return constant(from.strip_prefix("sp, #")?),
        ("add", "sp") => return constant(from.strip_prefix("sp, #")?).map(|_| 0),
        ("mov", "sp") => return (from == "x29").then_some(0),
        ("and", "sp") => {
            let (register, by) = copy?;
            let mask = number(from.strip_prefix(&register)?.strip_prefix(", #")?)?;
            let align = mask.wrapping_neg();
            return (align.is_power_of_two() && align >= 16).then(|| by + align - 16);
        }
        (_, "sp" | "wsp") => return None,
        ("sub", _) => {
            if let Some(by) = from.strip_prefix("sp, #") {
                lowered.0 = Some((to.into(), constant(by)?));
                return Some(0);
            }
            if let Some((register, taken)) = &copy
                && to == register
                && let Some(by) = from.strip_prefix(to).and_then(|by| by.strip_prefix(", #"))
            {
                lowered.0 = Some((to.into(), taken + constant(by)?));
                return Some(0);
            }
        }
        _ => {}
    }
    lowered.0 = copy.filter(|(register, _)| {
        !operands.split(|c: char| !c.is_alphanumeric()).any(|operand| operand == register)
    });
    Some(0)
}

/// The value of an immediate, shifted or not, or `None` when it is not one.
fn constant(text: &str) -> Option<u64> {
    let (n, shift) = text.split_once(", lsl #").unwrap_or((text, "0"));
    number(n)?.checked_shl(number(shift)?.try_into().ok()?)
}

/// The value of a number, in hex after `0x` or in decimal.
fn number(text: &str) -> Option<u64> {
    match text.strip_prefix("0x") {
        Some(hex) => u64::from_str_radix(hex, 16).ok(),
        None => text.parse().ok(),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    const TEXT: &str = "\
<port::large>:
      \tstp\tx29, x30, [sp, #-0x50]!
      \tsub\tsp, sp, #0x1, lsl #12   // =0x1000
      \tsub\tsp, sp, #0x640
      \tstr\tx0, [sp, #0x10]
      \tadd\tsp, sp, #0x640
      \tmov\tsp, x29
      \tldp\tx29, x30, [sp], #0x50

<<port::Small>::call::<(), u8>>:
      \tsub\tsp, sp, #32
      \tsub\tx0, x1, #0x800
      \tret

<<port::Lock>::with (.llvm.1572582205522087766)>:
      \tstp\tx29, x30, [sp, #-0x40]!
      \tsub\tx9, sp, #0x840
      \tstp\tx22, x21, [sp, #0x20]
      \tmov\tx29, sp
      \tand\tsp, x9, #0xffffffffffffffc0
      \tsub\tx8, sp, #0x10

<port::two_steps>:
      \tstr\tx30, [sp, #-0x10]!
      \tsub\tx9, sp, #0x2, lsl #12  // =0x2000
      \tsub\tx9, x9, #0x80
      \tand\tsp, x9, #0xffffffffffffff80
";

    /// The sizes of the frames of a function made of the lines `code`.
    fn size(name: &str, code: &[&str]) -> Result<u64> {
        let text = format!("<{name}>:\n\t{}\n", code.join("\n\t"));
        Ok(frames(&text)?[0].1)
    }

    #[test]
    fn a_frame_is_all_its_prologue_takes() {
        let want = [
            ("port::large", 5776),
            ("<port::Small>::call::<(), u8>", 32),
            ("<port::Lock>::with", 64 + 2112 + 48),
            ("port::two_steps", 16 + 8192 + 128 + 112),
        ];
        assert_eq!(frames(TEXT).unwrap(), want);
    }

    #[test]
    fn a_function_over_its_limit_is_named() {
        let frames = frames(TEXT).unwrap();
        let large =
            [("port::two_steps", 8448), ("port::large", 5776), ("<port::Lock>::with", 2224)];
        assert_eq!(too_large(&frames), large);
        let Allowance { name, limit } = ALLOWED[0];
        assert_eq!(too_large(&[("exact", LIMIT), (name, limit)]), []);
        assert_eq!(too_large(&[(name, limit + 1)]), [(name, limit + 1)]);
    }

    #[test]
    fn an_allowance_that_is_not_needed_is_an_error() {
        let name = ALLOWED[0].name;
        assert!(check_needed(&[(name, LIMIT + 1), ("port::small", 16)]).is_ok());
        assert!(check_needed(&[(name, LIMIT)]).is_err());
        assert!(check_needed(&[("port::small", 16), (name, 0)]).is_err());
    }

    #[test]
    fn what_cannot_be_counted_is_an_error() {
        for code in [
            &["sub sp, sp, #what"][..],
            &["sub sp, sp, #1, lsl #what"],
            &["sub sp, sp, x9"],
            &["stp x29, x30, [sp, #-what]!"],
            &["stp x29, x30, [sp, #16]!"],
            &["ldr x0, [sp], x1"],
            &["mov sp, x9"],
            &["add sp, x29, #16"],
            &["orr sp, x9, #16"],
            &["and sp, x9, #0xffffffffffffffc0"],
            &["sub x9, sp, #64", "mov x9, x0", "and sp, x9, #0xffffffffffffffc0"],
            &["sub x9, sp, #64", "sub x9, x0, #8", "and sp, x9, #0xffffffffffffffc0"],
            &["sub x9, sp, #64", "and sp, x9, #0xf0"],
        ] {
            assert!(size("port::odd", code).is_err(), "{code:?}");
        }
        let code = ["sub sp, sp, #32", "mov sp, x9"];
        assert_eq!(size(HAND_WRITTEN[0], &code).unwrap(), 32);
        assert_eq!(size("port::plain", &["cmp sp, x9", "add x0, sp, #8"]).unwrap(), 0);
    }

    #[test]
    fn a_name_that_is_not_there_is_an_error() {
        let frames = frames(TEXT).unwrap();
        assert!(check_present(&frames, ["port::large", "<port::Lock>::with"].into_iter()).is_ok());
        assert!(check_present(&frames, ["port::large", "port::gone"].into_iter()).is_err());
    }
}
