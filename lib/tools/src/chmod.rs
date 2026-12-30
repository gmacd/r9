//! `chmod`: changes to a file's mode.

use ninep::{DMAPPEND, DMEXCL, DMTMP};

/// The permissions of the owner, the group and the others.
const PERMISSIONS: u32 = 0o777;

/// The bits that nobody has for himself.
const KINDS: u32 = DMAPPEND | DMEXCL | DMTMP;

/// A change to a mode.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Change {
    clear: u32,
    set: u32,
}

impl Change {
    /// The change that `text` describes: up to `777` in octal, or as in `go-w`.
    pub fn parse(text: &str) -> Option<Change> {
        if !text.is_empty() && text.bytes().all(|byte| matches!(byte, b'0'..=b'7')) {
            let set = u32::from_str_radix(text, 8).ok().filter(|&set| set <= PERMISSIONS)?;
            return Some(Change { clear: PERMISSIONS, set });
        }
        let (who, rest) = text.split_at(text.find(['+', '-', '='])?);
        let mut whose = 0;
        for letter in who.chars() {
            whose |= match letter {
                'u' => 0o700,
                'g' => 0o070,
                'o' => 0o007,
                'a' => PERMISSIONS,
                _ => return None,
            };
        }
        let whose = KINDS | if who.is_empty() { PERMISSIONS } else { whose };
        let mut bits = 0;
        for letter in rest[1..].chars() {
            bits |= match letter {
                'r' => 0o444,
                'w' => 0o222,
                'x' => 0o111,
                'a' => DMAPPEND,
                'l' => DMEXCL,
                't' => DMTMP,
                _ => return None,
            };
        }
        let bits = bits & whose;
        Some(match rest.as_bytes()[0] {
            b'+' => Change { clear: 0, set: bits },
            b'-' => Change { clear: bits, set: 0 },
            _ => Change { clear: whose, set: bits },
        })
    }

    /// `mode` with the change.
    pub fn apply(self, mode: u32) -> u32 {
        mode & !self.clear | self.set
    }
}
