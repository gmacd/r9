//! Dates.

use core::fmt;

const MINUTE: i64 = 60;
const HOUR: i64 = 60 * MINUTE;
const DAY: i64 = 24 * HOUR;

/// The days from 1 March of the year 0 to 1 January 1970.
const EPOCH: i64 = 719_468;

/// The days in 400 years, after which the calendar repeats.
const ERA: i64 = 400 * 365 + 97;

const WEEKDAYS: [&str; 7] = ["Sun", "Mon", "Tue", "Wed", "Thu", "Fri", "Sat"];

const MONTHS: [&str; 12] =
    ["Jan", "Feb", "Mar", "Apr", "May", "Jun", "Jul", "Aug", "Sep", "Oct", "Nov", "Dec"];

/// A moment in UTC, in the Gregorian calendar, which is taken to go back for
/// ever.  It prints as Plan 9's `date` does: `Thu Jan  1 00:00:00 GMT 1970`.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Date {
    /// The year, in which 0 is the year before 1.
    pub year: i64,
    /// From 1 to 12.
    pub month: u8,
    /// From 1.
    pub day: u8,
    pub hour: u8,
    pub minute: u8,
    pub second: u8,
    /// The days since Sunday.
    pub weekday: u8,
}

impl Date {
    /// The date `seconds` after the start of 1970, or before it when negative.
    ///
    /// The year is counted from 1 March while it is worked out, so that a leap
    /// day is the last of its year.
    pub fn from_seconds(seconds: i64) -> Date {
        let days = seconds.div_euclid(DAY);
        let time = seconds.rem_euclid(DAY);
        let since = days + EPOCH;
        let day_of_era = since.rem_euclid(ERA);
        let leap_days = day_of_era / 1460 - day_of_era / 36524 + day_of_era / (ERA - 1);
        let year_of_era = (day_of_era - leap_days) / 365;
        let day_of_year = day_of_era - (365 * year_of_era + year_of_era / 4 - year_of_era / 100);
        let month = (5 * day_of_year + 2) / 153;
        let is_next_year = month >= 10;
        Date {
            year: since.div_euclid(ERA) * 400 + year_of_era + i64::from(is_next_year),
            month: (if is_next_year { month - 9 } else { month + 3 }) as u8,
            day: (day_of_year - (153 * month + 2) / 5 + 1) as u8,
            hour: (time / HOUR) as u8,
            minute: (time % HOUR / MINUTE) as u8,
            second: (time % MINUTE) as u8,
            weekday: (days + 4).rem_euclid(7) as u8,
        }
    }

    /// The first three letters of the month.
    pub fn month_name(&self) -> &'static str {
        MONTHS[usize::from(self.month - 1)]
    }

    /// The first three letters of the day of the week.
    pub fn weekday_name(&self) -> &'static str {
        WEEKDAYS[usize::from(self.weekday)]
    }
}

impl fmt::Display for Date {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let Date { year, day, hour, minute, second, .. } = self;
        let (weekday, month) = (self.weekday_name(), self.month_name());
        write!(f, "{weekday} {month} {day:2} {hour:02}:{minute:02}:{second:02} GMT {year}")
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::string::ToString;

    #[test]
    fn known_dates_come_out() {
        for (seconds, text) in [
            (0, "Thu Jan  1 00:00:00 GMT 1970"),
            (-1, "Wed Dec 31 23:59:59 GMT 1969"),
            (951_782_399, "Mon Feb 28 23:59:59 GMT 2000"),
            (951_782_400, "Tue Feb 29 00:00:00 GMT 2000"),
            (951_868_800, "Wed Mar  1 00:00:00 GMT 2000"),
            (1_000_000_000, "Sun Sep  9 01:46:40 GMT 2001"),
            (1_709_164_800, "Thu Feb 29 00:00:00 GMT 2024"),
            (1_735_689_599, "Tue Dec 31 23:59:59 GMT 2024"),
            (2_147_483_647, "Tue Jan 19 03:14:07 GMT 2038"),
            (2_147_483_648, "Tue Jan 19 03:14:08 GMT 2038"),
            (4_107_542_399, "Sun Feb 28 23:59:59 GMT 2100"),
            (4_107_542_400, "Mon Mar  1 00:00:00 GMT 2100"),
            (4_294_967_295, "Sun Feb  7 06:28:15 GMT 2106"),
            (253_402_300_799, "Fri Dec 31 23:59:59 GMT 9999"),
            (-62_135_596_800, "Mon Jan  1 00:00:00 GMT 1"),
        ] {
            assert_eq!(Date::from_seconds(seconds).to_string(), text, "{seconds}");
        }
    }

    /// Each day is the one after the day before it, by a calendar kept by hand,
    /// from 1970 past the last day a `u32` of seconds reaches.
    #[test]
    fn every_day_follows_the_last() {
        let (mut year, mut month, mut day) = (1970, 1, 1);
        for days in 0..=i64::from(u32::MAX) / DAY + 1000 {
            let date = Date::from_seconds(days * DAY + DAY - 1);
            assert_eq!((date.year, date.month, date.day), (year, month, day));
            assert_eq!((date.hour, date.minute, date.second), (23, 59, 59));
            assert_eq!(i64::from(date.weekday), (days + 4) % 7);
            let is_leap = year % 4 == 0 && (year % 100 != 0 || year % 400 == 0);
            let last = match month {
                2 => 28 + u8::from(is_leap),
                4 | 6 | 9 | 11 => 30,
                _ => 31,
            };
            day += 1;
            if day > last {
                (month, day) = (month + 1, 1);
            }
            if month > 12 {
                (year, month) = (year + 1, 1);
            }
        }
    }

    #[test]
    fn the_furthest_seconds_have_a_date() {
        assert_eq!(Date::from_seconds(i64::MAX).year, 292_277_026_596);
        assert_eq!(Date::from_seconds(i64::MIN).year, -292_277_022_657);
    }
}
