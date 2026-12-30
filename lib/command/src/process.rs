//! What `/proc` says of a process.

use alloc::string::String;

/// A process as it was when its `status` was read.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Process {
    pub pid: u64,
    /// The pid of the process that made it.
    pub parent: u64,
    pub name: String,
    /// The user that it belongs to.
    pub owner: String,
    pub state: String,
    /// The milliseconds that it ran in user mode, that it ran in the kernel, and that there has
    /// been the process.
    pub user: u64,
    pub system: u64,
    pub real: u64,
    /// The first two for the children it has waited for, and theirs.
    pub children_user: u64,
    pub children_system: u64,
}

impl Process {
    /// Whether a fault ended it, and the kernel keeps what is left of it for a debugger.
    pub fn is_broken(&self) -> bool {
        self.state == "Broken"
    }

    /// The process a `status` line describes, or `None` when it is not one.  The
    /// name and the user fill 27 bytes each and the state 11, each followed by a space, and then
    /// come numbers: the pid, the parent's and the times.
    pub fn from_status(line: &[u8]) -> Option<Process> {
        let line = core::str::from_utf8(line).ok()?;
        let mut numbers = line.get(68..)?.split_ascii_whitespace();
        let mut number = || numbers.next()?.parse().ok();
        Some(Process {
            pid: number()?,
            parent: number()?,
            user: number()?,
            system: number()?,
            real: number()?,
            children_user: number()?,
            children_system: number()?,
            name: line.get(..27)?.trim_end_matches(' ').into(),
            owner: line.get(28..55)?.trim_end_matches(' ').into(),
            state: line.get(56..67)?.trim_end_matches(' ').into(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;

    #[test]
    fn a_status_line_is_taken_apart_by_position() {
        let numbers = [12, 3, 4, 5, 6, 7, 8, 9].map(|number| format!("{number:>11}")).join(" ");
        let line = format!("{:<27} {:<27} {:<11} {numbers}\n", "my cat", "ann", "Sleeping");
        let (name, state) = ("my cat".into(), "Sleeping".into());
        let (user, system, real, children_user, children_system) = (4, 5, 6, 7, 8);
        let want = Process {
            pid: 12,
            parent: 3,
            name,
            owner: "ann".into(),
            state,
            user,
            system,
            real,
            children_user,
            children_system,
        };
        assert_eq!(Process::from_status(line.as_bytes()), Some(want));
    }

    #[test]
    fn a_line_cut_short_is_no_process() {
        let line =
            format!("{:<27} {:<27} {:<11}{}", "cat", "ann", "Running", "           1".repeat(7));
        for len in 0..=68 + 6 * 12 {
            assert_eq!(Process::from_status(&line.as_bytes()[..len]), None, "{len}");
        }
        assert_eq!(Process::from_status(&[0xff; 80]), None);
    }
}
