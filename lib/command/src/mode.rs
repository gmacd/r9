//! A file's mode as text.

use core::fmt;

use ninep::{DMAPPEND, DMDIR, DMEXCL};

/// The mode of a stat record, which prints as the 11 characters of `ls -l`: `d` for
/// a directory, `a` for an append-only file or `-`; `l` for a file one at a time may
/// have open or `-`; and `rwx` for the owner, the group and the others, with `-` for
/// what is not allowed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Mode(pub u32);

impl fmt::Display for Mode {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        const TRIPLETS: [&str; 8] = ["---", "--x", "-w-", "-wx", "r--", "r-x", "rw-", "rwx"];
        let has = |bit| self.0 & bit != 0;
        let kind = if has(DMDIR) {
            'd'
        } else if has(DMAPPEND) {
            'a'
        } else {
            '-'
        };
        let exclusive = if has(DMEXCL) { 'l' } else { '-' };
        let [owner, group, others] = [6, 3, 0].map(|at| TRIPLETS[(self.0 >> at & 7) as usize]);
        write!(f, "{kind}{exclusive}{owner}{group}{others}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::{String, ToString};

    #[test]
    fn every_permission_has_its_place() {
        for perm in 0..=0o777 {
            let letters = "rwxrwxrwx".chars().zip((0..9).rev());
            let want: String = letters
                .map(|(letter, bit)| if perm >> bit & 1 == 1 { letter } else { '-' })
                .collect();
            assert_eq!(Mode(perm).to_string(), String::from("--") + &want, "{perm:o}");
        }
    }

    #[test]
    fn the_first_two_characters_are_the_kind_and_exclusive_use() {
        for (bits, text) in [
            (DMDIR, "d-rwxr-x--x"),
            (DMAPPEND, "a-rwxr-x--x"),
            (DMEXCL, "-lrwxr-x--x"),
            (DMAPPEND | DMEXCL, "alrwxr-x--x"),
            (DMDIR | DMAPPEND | DMEXCL, "dlrwxr-x--x"),
            (ninep::DMTMP | ninep::DMAUTH | 0o7000, "--rwxr-x--x"),
        ] {
            assert_eq!(Mode(bits | 0o751).to_string(), text, "{bits:x}");
        }
    }
}
