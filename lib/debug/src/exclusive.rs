//! Sequences of instructions that a step in their middle would keep from ever being done.
//!
//! A load-exclusive marks an address, and the store-exclusive after it fails when the processor
//! took an exception between the two.  A program then tries again, and with a step after each
//! instruction it does so for ever.  So a debugger runs such a sequence as a whole, to breakpoints
//! at each place that it can lead to.

/// How many instructions after the load the store is looked for in.
pub const REACH: usize = 16;

/// The most places that a sequence leads to: one for each of its branches, and the one behind it.
pub const ENDS_MAX: usize = REACH;

/// What a step of an instruction is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Step {
    /// It is an instruction like others.
    Single,
    /// It starts a sequence that leads to these places, as many as the number says.
    Whole([u64; ENDS_MAX], usize),
    /// It starts a sequence whose end isn't found.
    Unknown,
}

/// What a step of the first of `words` is, which are the instructions from `pc` on.
pub fn step(pc: u64, words: &[u32]) -> Step {
    if !words.first().is_some_and(|&word| is_exclusive(word, true)) {
        return Step::Single;
    }
    let reach = &words[..words.len().min(REACH + 1)];
    let Some(store) = reach.iter().position(|&word| is_exclusive(word, false)) else {
        return Step::Unknown;
    };
    let address = |index: usize| pc.wrapping_add(4 * index as u64);
    let (mut ends, mut count) = ([0; ENDS_MAX], 1);
    ends[0] = address(store + 1);
    for (index, &word) in words[..store].iter().enumerate() {
        let target = match branch(word) {
            Branch::None => continue,
            Branch::Elsewhere => return Step::Unknown,
            Branch::By(offset) => address(index).wrapping_add_signed(offset),
        };
        let is_inside = target.wrapping_sub(pc) <= 4 * store as u64;
        if !is_inside && !ends[..count].contains(&target) {
            ends[count] = target;
            count += 1;
        }
    }
    Step::Whole(ends, count)
}

/// Whether `word` is a load-exclusive or, if not `is_load`, a store-exclusive: of the class of both
/// (Arm ARM DDI 0487 C.a, C4.1.4), with the bit for an ordered access without exclusion clear.  A
/// pair of 32 bits or less is a compare and swap instead.
fn is_exclusive(word: u32, is_load: bool) -> bool {
    let is_swap = word >> 31 == 0 && word & 1 << 21 != 0;
    word & 0x3f80_0000 == 0x0800_0000 && !is_swap && (word & 1 << 22 != 0) == is_load
}

/// Where an instruction leads to but for the next one.
enum Branch {
    None,
    By(i64),
    /// A place that isn't in the instruction, or another exception level.
    Elsewhere,
}

fn branch(word: u32) -> Branch {
    let offset = |low: u32, bits: u32| {
        let field = i64::from(word >> low) << (64 - bits) >> (64 - bits);
        Branch::By(field * 4)
    };
    match word {
        _ if word & 0xfc00_0000 == 0x1400_0000 => offset(0, 26),
        _ if word & 0xff00_0000 == 0x5400_0000 => offset(5, 19),
        _ if word & 0x7e00_0000 == 0x3400_0000 => offset(5, 19),
        _ if word & 0x7e00_0000 == 0x3600_0000 => offset(5, 14),
        _ if word & 0xfc00_0000 == 0x9400_0000 => Branch::Elsewhere,
        _ if word & 0xfe00_0000 == 0xd600_0000 => Branch::Elsewhere,
        _ if word & 0xff00_0000 == 0xd400_0000 => Branch::Elsewhere,
        _ => Branch::None,
    }
}

#[cfg(test)]
mod tests;
