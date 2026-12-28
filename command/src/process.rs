//! What `/proc` says of a process.

use alloc::string::String;

/// A process as it was when its `status` was read.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Process {
    pub pid: u64,
    /// The pid of the process that made it.
    pub parent: u64,
    pub name: String,
    pub state: String,
}

impl Process {
    /// The process a `status` line describes, or `None` when it is not one.  The
    /// name fills 27 bytes and the state 11, each followed by a space, and then
    /// come numbers, the first two the pid and the parent's.
    pub fn from_status(line: &[u8]) -> Option<Process> {
        let line = core::str::from_utf8(line).ok()?;
        let mut numbers = line.get(40..)?.split_ascii_whitespace();
        Some(Process {
            pid: numbers.next()?.parse().ok()?,
            parent: numbers.next()?.parse().ok()?,
            name: line.get(..27)?.trim_end_matches(' ').into(),
            state: line.get(28..39)?.trim_end_matches(' ').into(),
        })
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;

    #[test]
    fn a_status_line_is_taken_apart_by_position() {
        let line = format!("{:<27} {:<11} {:>11} {:>11} {:>11}\n", "my cat", "Sleeping", 12, 3, 0);
        let (name, state) = ("my cat".into(), "Sleeping".into());
        let want = Process { pid: 12, parent: 3, name, state };
        assert_eq!(Process::from_status(line.as_bytes()), Some(want));
    }

    #[test]
    fn a_line_cut_short_is_no_process() {
        let line = format!("{:<27} {:<11} {:>11} {:>11}", "cat", "Running", 12, 3);
        for len in 0..=40 + 11 {
            assert_eq!(Process::from_status(&line.as_bytes()[..len]), None, "{len}");
        }
        assert_eq!(Process::from_status(&[0xff; 80]), None);
    }
}
