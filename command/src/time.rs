//! Times and lengths of time, read from text.

const SECOND: u64 = 1_000_000_000;

/// The longest time [`nanoseconds`] gives, about 292 years: the most whole milliseconds
/// that the kernel's clock can wait for.
pub const LONGEST: u64 = i64::MAX as u64 / 1_000_000 * 1_000_000;

/// The nanoseconds in `text`, a decimal number of seconds that may have a fraction, such as
/// `2`, `0.25` or `.5`.  What is under a nanosecond counts as a whole one, so that a time
/// is never shorter than it says.  `None` when `text` is anything else, a sign and an
/// exponent among them, or is over [`LONGEST`], which is 9223372036.854 seconds.
pub fn nanoseconds(text: &str) -> Option<u64> {
    let (whole, fraction) = text.split_once('.').unwrap_or((text, ""));
    let is_digits = |text: &str| text.bytes().all(|byte| byte.is_ascii_digit());
    if whole.len() + fraction.len() == 0 || !is_digits(whole) || !is_digits(fraction) {
        return None;
    }
    let seconds = if whole.is_empty() { 0 } else { whole.parse::<u64>().ok()? };
    let (mut rest, mut unit, mut is_cut) = (0, SECOND, false);
    for digit in fraction.bytes().map(|byte| u64::from(byte - b'0')) {
        unit /= 10;
        rest += digit * unit;
        is_cut |= unit == 0 && digit > 0;
    }
    let total = seconds.checked_mul(SECOND)?.checked_add(rest + u64::from(is_cut))?;
    (total <= LONGEST).then_some(total)
}

/// The time a file is set to by `text`, decimal seconds since the start of 1970.  The last
/// that a stat holds is 4294967294, for the one after it means no change.
pub fn file_time(text: &str) -> Option<u32> {
    let is_digits = text.bytes().all(|byte| byte.is_ascii_digit());
    text.parse().ok().filter(|&time| is_digits && time != u32::MAX)
}

/// The moment that `text` names, in seconds since the start of 1970, when it is `now`.  It
/// is such a number itself, or spans to go back from now, each a number and a letter, as in
/// `3d12h`: `y` is 365 days, `M` 30 days, `d` a day, `h` an hour, `m` a minute and `s` a
/// second.  `None` when it is neither, or too large.
pub fn moment(text: &str, now: i64) -> Option<i64> {
    let mut rest = text;
    let mut back: i64 = 0;
    while !rest.is_empty() {
        let len = rest.bytes().take_while(u8::is_ascii_digit).count();
        let number: i64 = rest[..len].parse().ok()?;
        let mut letters = rest[len..].chars();
        let unit = match letters.next() {
            None if len == text.len() => return Some(number),
            Some('y') => 365 * 24 * 60 * 60,
            Some('M') => 30 * 24 * 60 * 60,
            Some('d') => 24 * 60 * 60,
            Some('h') => 60 * 60,
            Some('m') => 60,
            Some('s') => 1,
            _ => return None,
        };
        back = back.checked_add(number.checked_mul(unit)?)?;
        rest = letters.as_str();
    }
    if text.is_empty() { None } else { now.checked_sub(back) }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn seconds_may_have_a_fraction() {
        for (text, want) in [
            ("0", 0),
            ("1", SECOND),
            ("007", 7 * SECOND),
            ("1.", SECOND),
            ("0.5", SECOND / 2),
            (".5", SECOND / 2),
            ("0.05", SECOND / 20),
            ("1.25", SECOND + SECOND / 4),
            ("0.000000001", 1),
            ("0.123456789", 123_456_789),
            ("0.1234567890", 123_456_789),
            ("0.12345678900001", 123_456_790),
            ("0.0000000019", 2),
            ("0.9999999999", SECOND),
            ("9223372036.854", LONGEST),
        ] {
            assert_eq!(nanoseconds(text), Some(want), "{text:?}");
        }
    }

    #[test]
    fn what_is_no_time_is_refused() {
        for text in [
            "",
            ".",
            "-1",
            "+1",
            "1s",
            " 1",
            "1 ",
            "1.2.3",
            "1.x",
            "1.-2",
            "1e3",
            "0x1",
            "é",
            "٣",
            "9223372036.8540000001",
            "9223372036.855",
            "18446744074",
            "18446744073709551616",
        ] {
            assert_eq!(nanoseconds(text), None, "{text:?}");
        }
        let long = "0".repeat(1000) + "." + &"0".repeat(1000);
        assert_eq!(nanoseconds(&long), Some(0));
    }

    /// The longest time is a whole number of milliseconds, and one more is past what the
    /// kernel tells from a time that is over.
    #[test]
    fn the_longest_time_is_whole_milliseconds() {
        assert_eq!(LONGEST % 1_000_000, 0);
        assert!(LONGEST + 1_000_000 > i64::MAX as u64);
    }

    #[test]
    fn a_file_time_is_what_a_stat_holds() {
        for (text, want) in [
            ("0", Some(0)),
            ("240598232", Some(240_598_232)),
            ("4294967294", Some(4_294_967_294)),
            ("4294967295", None),
            ("4294967296", None),
            ("", None),
            ("-1", None),
            ("+1", None),
            ("1.5", None),
            ("1d", None),
        ] {
            assert_eq!(file_time(text), want, "{text:?}");
        }
    }

    #[test]
    fn a_moment_is_absolute_or_spans_back() {
        const NOW: i64 = 1_000_000_000;
        for (text, want) in [
            ("0", Some(0)),
            ("999", Some(999)),
            ("2000000000", Some(2_000_000_000)),
            ("0s", Some(NOW)),
            ("1s", Some(NOW - 1)),
            ("2m", Some(NOW - 120)),
            ("1h", Some(NOW - 3600)),
            ("1d", Some(NOW - 86_400)),
            ("1M", Some(NOW - 30 * 86_400)),
            ("1y", Some(NOW - 365 * 86_400)),
            ("3d12h", Some(NOW - 302_400)),
            ("12h3d", Some(NOW - 302_400)),
            ("1y1M1d1h1m1s", Some(NOW - 34_218_061)),
            ("100y", Some(NOW - 3_153_600_000)),
            ("", None),
            ("d", None),
            ("3d12", None),
            ("3D", None),
            ("3é", None),
            ("-3d", None),
            ("+3", None),
            ("3 d", None),
            ("3d ", None),
            ("9223372036854775808", None),
            ("9223372036854775807s", Some(NOW - i64::MAX)),
            ("9223372036854775807y", None),
            ("9223372036854775807s1s", None),
        ] {
            assert_eq!(moment(text, NOW), want, "{text:?}");
        }
    }
}
