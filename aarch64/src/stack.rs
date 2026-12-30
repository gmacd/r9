//! The kernel's own stack, as a panic prints it: the names of the functions that were called to
//! get there, the newest first, and the file and line of each call.
//!
//! Each function of the kernel that calls another has a frame record, two words that x29 points to:
//! the caller's x29 and the return address.  An x29 of 0 ends the chain.  `cargo xtask dist`
//! checks that, and puts the table of names and lines, whose format `lib/debug` has, behind the
//! constants of the kernel.  A function that calls nothing has no record, so if it faults, its
//! caller is only in x30, and is printed as `perhaps`.
//!
//! A panic may come of a stack that is damaged, so a record is read only where a kernel stack can
//! be, and only if the page is mapped.  In one stack each record must be above the last.  A chain
//! may go on in another stack, as after an overflow, and is cut after [`DEPTH`] records.  Nothing
//! here takes a lock or allocates.
//!
//! An exception that the kernel took is in the chain with the registers that it saved.  Those have
//! a record too, by which the walk finds them and goes on with what was interrupted.

use core::fmt;

use debug::{Lines, Names};

/// The most return addresses that are printed.
const DEPTH: usize = 32;

/// Where a CPU was.
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Place {
    pub pc: u64,
    /// x30, which may have the address of the caller, or an old one.
    pub lr: u64,
    /// x29, which points to the newest record.
    pub fp: u64,
}

/// What the walk needs of the machine.
trait Machine {
    /// The word at `address`, if that is in a kernel stack and mapped.
    fn read(&self, address: u64) -> Option<u64>;

    /// Whether `address` is where the handler of an exception returns to, whose record is that of
    /// the saved registers.
    fn is_from_trap(&self, address: u64) -> bool;

    /// What the exception interrupted whose saved registers have the record at `record`, or `None`
    /// if that was a program.
    fn interrupted(&self, record: u64) -> Option<Place>;

    /// The number of the stack that has `address`.
    fn stack(&self, address: u64) -> u64;
}

/// The return addresses of a chain, up to the first exception in it.
struct Walk<M> {
    machine: M,
    /// Where the next record is, or 0 after the last.
    fp: u64,
    left: usize,
    /// Whether the next record is that of the registers which an exception saved.
    is_trap: bool,
    /// Whether the last record points to itself or to one below it in the same stack.
    goes_back: bool,
}

impl<M: Machine> Iterator for Walk<M> {
    type Item = u64;

    /// The outermost function has nothing to return to, so what its record says is left out.
    fn next(&mut self) -> Option<u64> {
        if self.is_trap || self.goes_back || self.left == 0 {
            return None;
        }
        let fp = self.fp;
        let (up, address) = (self.machine.read(fp)?, self.machine.read(fp.checked_add(8)?)?);
        self.fp = up;
        if up == 0 {
            return None;
        }
        self.left -= 1;
        self.is_trap = self.machine.is_from_trap(address);
        self.goes_back = up <= fp && self.machine.stack(up) == self.machine.stack(fp);
        Some(address)
    }
}

impl<M: Machine> Walk<M> {
    /// What the exception that the walk has come to interrupted.  The chain ends at one that
    /// interrupted a program, but not at one whose registers can't be read.
    fn interrupted(&mut self) -> Option<Place> {
        if self.goes_back || !core::mem::take(&mut self.is_trap) {
            return None;
        }
        let place = self.machine.interrupted(self.fp);
        if place.is_some() || self.machine.read(self.fp).is_some() {
            self.fp = place.map_or(0, |place| place.fp);
        }
        place
    }
}

/// Write the stack that leads to `place`, or whose newest record is at `fp`, to `out`.
fn write(
    out: &mut dyn fmt::Write,
    machine: impl Machine,
    names: Result<&Names, &str>,
    follows_call: &dyn Fn(u64) -> bool,
    start: Result<Place, u64>,
) -> fmt::Result {
    let fp = start.map_or_else(|fp| fp, |place| place.fp);
    let mut walk = Walk { machine, fp, left: DEPTH, is_trap: false, goes_back: false };
    writeln!(out, "stack:")?;
    if let Err(why) = names {
        writeln!(out, "    no names: {why}")?;
    }
    let mut lines = Lines::new(out, names.ok(), follows_call);
    match start {
        Ok(place) => lines.chain(place.pc, place.lr, walk.by_ref())?,
        Err(_) => lines.returns(walk.by_ref())?,
    }
    while let Some(place) = walk.interrupted() {
        writeln!(lines.out(), "  in an exception, which interrupted")?;
        lines.chain(place.pc, place.lr, walk.by_ref())?;
    }
    match walk.fp {
        0 => Ok(()),
        fp if walk.goes_back => {
            writeln!(lines.out(), "    the stack is damaged: it goes back to {fp:#x}")
        }
        fp if walk.left == 0 => writeln!(lines.out(), "    and more, from {fp:#x}"),
        fp => writeln!(lines.out(), "    the stack is damaged: no record at {fp:#x}"),
    }
}

#[cfg(not(test))]
pub use here::{print, print_from_here};

#[cfg(not(test))]
mod here {
    use core::arch::asm;
    use core::fmt;

    use debug::Names;
    use port::print;

    use super::{Machine, Place};
    use crate::{kmem, kstack, trap};

    /// This CPU, whose interrupts are masked.
    struct Cpu;

    impl Machine for Cpu {
        fn read(&self, address: u64) -> Option<u64> {
            let at = usize::try_from(address).ok()?;
            if !at.is_multiple_of(8) || !kstack::is_in_stack(at) || !is_mapped(address) {
                return None;
            }
            // SAFETY: the word is aligned and in a stack, whose page is mapped.
            Some(unsafe { core::ptr::with_exposed_provenance::<u64>(at).read_volatile() })
        }

        fn is_from_trap(&self, address: u64) -> bool {
            trap::is_from_trap(address)
        }

        fn interrupted(&self, record: u64) -> Option<Place> {
            trap::interrupted(|offset| self.read(record.checked_add_signed(offset)?))
        }

        fn stack(&self, address: u64) -> u64 {
            address / kstack::SLOT_SIZE as u64
        }
    }

    /// Whether the kernel can read the page of `address` (Arm ARM DDI 0487, "AT S1E1R" and
    /// "PAR_EL1, Physical Address Register": bit 0 is 1 if the translation failed).
    fn is_mapped(address: u64) -> bool {
        let par: u64;
        // SAFETY: this translates an address and reads nothing there.
        unsafe {
            asm!(
                "at s1e1r, {address}",
                "isb",
                "mrs {par}, par_el1",
                address = in(reg) address,
                par = out(reg) par,
                options(nostack, preserves_flags)
            )
        };
        par & 1 == 0
    }

    /// Whether the instruction of the kernel before `address` is a call.
    fn follows_call(address: u64) -> bool {
        let text = kmem::text();
        let call = usize::try_from(address).ok().and_then(|at| at.checked_sub(4));
        call.filter(|at| at.is_multiple_of(4) && text.contains(*at)).is_some_and(|at| {
            // SAFETY: the word is aligned and in the text.
            debug::is_call(unsafe { core::ptr::with_exposed_provenance::<u32>(at).read_volatile() })
        })
    }

    /// Prints what is written to it.
    struct Console;

    impl fmt::Write for Console {
        fn write_str(&mut self, s: &str) -> fmt::Result {
            print!("{s}");
            Ok(())
        }
    }

    /// Print the stack that leads to `place`.  Interrupts must be masked.
    pub fn print(place: Place) {
        print_start(Ok(place));
    }

    /// Print the stack that leads to the caller.  Interrupts must be masked.
    #[inline(never)]
    pub fn print_from_here() {
        let fp: u64;
        // SAFETY: this reads x29.
        unsafe { asm!("mov {}, x29", out(reg) fp, options(nomem, nostack, preserves_flags)) };
        print_start(Err(fp));
    }

    #[inline(never)]
    fn print_start(start: Result<Place, u64>) {
        let names = Names::parse_first(kmem::names());
        let names = names.as_ref().map_err(|_| "the kernel's table is missing or damaged");
        let _ = super::write(&mut Console, Cpu, names, &follows_call, start);
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use std::collections::BTreeMap;
    use std::string::String;

    const SLOT: u64 = 0x8000;
    /// Where the handler of an exception returns to.
    const TRAP: u64 = 0x999;

    /// Records by their addresses, and what was interrupted by those of saved registers.
    #[derive(Clone, Default)]
    struct Made {
        words: BTreeMap<u64, u64>,
        interrupted: BTreeMap<u64, Place>,
    }

    impl Made {
        fn record(mut self, at: u64, up: u64, address: u64) -> Made {
            self.words.extend([(at, up), (at + 8, address)]);
            self
        }

        /// What is written from the record at `fp` on, without the first line.
        fn from(self, fp: u64) -> String {
            self.written(Err(fp))
        }

        fn written(self, start: Result<Place, u64>) -> String {
            let mut out = String::new();
            write(&mut out, self, Err("none"), &|_| true, start).unwrap();
            out.strip_prefix("stack:\n    no names: none\n").unwrap().into()
        }
    }

    impl Machine for Made {
        fn read(&self, address: u64) -> Option<u64> {
            self.words.get(&address).copied()
        }

        fn is_from_trap(&self, address: u64) -> bool {
            address == TRAP
        }

        fn interrupted(&self, record: u64) -> Option<Place> {
            self.interrupted.get(&record).copied()
        }

        fn stack(&self, address: u64) -> u64 {
            address / SLOT
        }
    }

    #[test]
    fn a_chain_ends_at_the_outermost_function() {
        let made = Made::default()
            .record(0x100, 0x140, 0x10)
            .record(0x140, 0x180, 0x20)
            .record(0x180, 0, 0x30);
        assert_eq!(made.clone().from(0x100), "    0x10\n    0x20\n");
        let place = Place { pc: 0x5, lr: 0x10, fp: 0x100 };
        assert_eq!(made.clone().written(Ok(place)), "    0x5\n    0x10\n    0x20\n");
        let place = Place { lr: 0x7, ..place };
        assert_eq!(made.written(Ok(place)), "    0x5\n    0x7 perhaps\n    0x10\n    0x20\n");
        assert_eq!(Made::default().from(0), "");
    }

    #[test]
    fn a_damaged_chain_ends_where_it_is_damaged() {
        let made = Made::default().record(0x100, 0x7777, 0x10);
        let want = "    0x10\n    the stack is damaged: no record at 0x7777\n";
        assert_eq!(made.from(0x100), want);
        for fp in [0x8, u64::MAX, u64::MAX - 7] {
            let want = format!("    the stack is damaged: no record at {fp:#x}\n");
            assert_eq!(Made::default().from(fp), want);
        }
    }

    #[test]
    fn a_circle_ends() {
        let down = Made::default().record(0x100, 0x140, 0x10).record(0x140, 0x100, 0x20);
        assert_eq!(
            down.from(0x100),
            "    0x10\n    0x20\n    the stack is damaged: it goes back to 0x100\n"
        );
        let itself = Made::default().record(0x100, 0x100, 0x10);
        assert_eq!(
            itself.from(0x100),
            "    0x10\n    the stack is damaged: it goes back to 0x100\n"
        );
        let two = Made::default().record(0x100, SLOT, 0x10).record(SLOT, 0x100, 0x20);
        let said = two.from(0x100);
        assert_eq!(said.lines().count(), DEPTH + 1, "{said}");
        assert!(said.ends_with("    and more, from 0x100\n"), "{said}");
    }

    #[test]
    fn a_chain_goes_on_in_another_stack() {
        let made = Made::default().record(SLOT + 0x100, 0x100, 0x10).record(0x100, 0, 0x20);
        assert_eq!(made.from(SLOT + 0x100), "    0x10\n");
    }

    #[test]
    fn what_an_exception_interrupted_follows_it() {
        let mut made = Made::default()
            .record(0x100, 0x200, TRAP)
            .record(0x200, 0x300, 0x50)
            .record(0x300, 0x340, 0x60)
            .record(0x340, 0, 0x70);
        assert_eq!(made.clone().from(0x100), "    0x999\n");
        let lost = Made::default().record(0x100, 0x200, TRAP);
        let want = "    0x999\n    the stack is damaged: no record at 0x200\n";
        assert_eq!(lost.from(0x100), want);
        made.interrupted.insert(0x200, Place { pc: 0x44, lr: 0x50, fp: 0x300 });
        let want = "    0x999\n  in an exception, which interrupted\n    0x44\n    0x50 perhaps\n    0x60\n";
        assert_eq!(made.from(0x100), want);
    }
}
