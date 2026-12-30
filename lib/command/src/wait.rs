//! The message of the `await` call.

/// What a wait message says of a child that has ended.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Waited<'a> {
    pub pid: u64,
    /// The time that the child, and the children it waited for, ran in user mode, in milliseconds.
    pub user: u64,
    /// The same in the kernel.
    pub system: u64,
    /// The time from the start of the child to its end.
    pub real: u64,
    /// The exit string, which may be no text.
    pub status: &'a [u8],
}

impl Waited<'_> {
    /// Take `message` apart, or give `None` when it is no wait message: the pid and the three
    /// times, each with a space after it, and the exit string in quotes, with those in it
    /// doubled.  The string is made plain where it is.
    pub fn from_message(message: &mut [u8]) -> Option<Waited<'_>> {
        let mut fields = message.splitn_mut(5, |&byte| byte == b' ');
        let mut number = || core::str::from_utf8(fields.next()?).ok()?.parse().ok();
        let (pid, user, system, real) = (number()?, number()?, number()?, number()?);
        let status = unquote(fields.next()?)?;
        Some(Waited { pid, user, system, real, status })
    }
}

/// What `quoted` has between its quotes, or `None` when it isn't quoted as a whole.
fn unquote(quoted: &mut [u8]) -> Option<&[u8]> {
    let end = quoted.len().checked_sub(1).filter(|&end| end > 0)?;
    if quoted[0] != b'\'' || quoted[end] != b'\'' {
        return None;
    }
    let (mut from, mut to) = (1, 0);
    while from < end {
        if quoted[from] == b'\'' {
            from += 1;
            if from == end || quoted[from] != b'\'' {
                return None;
            }
        }
        quoted[to] = quoted[from];
        (from, to) = (from + 1, to + 1);
    }
    Some(&quoted[..to])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn status(message: &str) -> Option<alloc::vec::Vec<u8>> {
        let mut message = alloc::vec::Vec::from(message);
        Waited::from_message(&mut message).map(|waited| waited.status.into())
    }

    #[test]
    fn a_wait_message_is_taken_apart() {
        let mut message = *b"12 340 5 6789 'rc 7: it''s '' over'";
        let want =
            Waited { pid: 12, user: 340, system: 5, real: 6789, status: b"rc 7: it's ' over" };
        assert_eq!(Waited::from_message(&mut message), Some(want));
        assert_eq!(status("1 0 0 0 ''").as_deref(), Some(&b""[..]));
        assert_eq!(status("1 0 0 0 ''''").as_deref(), Some(&b"'"[..]));
    }

    #[test]
    fn what_is_no_wait_message_is_refused() {
        let wrong = [
            "",
            "1",
            "1 2 3 4",
            "1 2 3 4 ",
            "1 2 3 4 '",
            "1 2 3 4 x",
            "1 2 3 4 'x",
            "1 2 3 4 '''",
            "1 2 3 4 'a'b'",
            "1 2 3 'x'",
            "x 2 3 4 ''",
            "1 -2 3 4 ''",
        ];
        for message in wrong {
            assert_eq!(status(message), None, "{message}");
        }
    }
}
