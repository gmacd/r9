//! `cal`: the calendar of England, which left out the days from 3 to 13 September 1752.

use alloc::string::String;
use core::fmt::{self, Write as _};

use command::Flags;

/// The months, whose first three letters are enough.
const MONTHS: [&str; 12] = [
    "January",
    "February",
    "March",
    "April",
    "May",
    "June",
    "July",
    "August",
    "September",
    "October",
    "November",
    "December",
];

/// The days of the week, from Sunday on.
const WEEKDAYS: [&str; 7] = [" S", " M", "Tu", " W", "Th", " F", " S"];

/// The year and the month in which days were left out, the last day before them and how many
/// they were.
const CHANGE: (u32, u32) = (1752, 9);
const LAST_JULIAN: u32 = 2;
const LEFT_OUT: u32 = 11;

/// The most weeks that a month is part of.
const WEEKS: u32 = 6;

/// The months next to one another in a year.
const ABREAST: usize = 3;

/// The last year there is.
const LAST_YEAR: u32 = 9999;

/// What is printed.
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
pub struct Calendar {
    pub year: u32,
    /// From 1 to 12, or the whole year.
    pub month: Option<u32>,
    /// The first day of the week, counted from Sunday.
    pub first: u32,
}

impl Calendar {
    /// What the command line `args` asks for in the month and year `now`, or `None` when it
    /// is wrong.
    pub fn parse<'a>(
        args: impl Iterator<Item = &'a str>,
        now: impl FnOnce() -> (u32, u32),
    ) -> Option<Calendar> {
        let mut flags = Flags::new(args);
        let mut first = 0;
        while let Some(flag) = flags.next_flag() {
            let day = flags.value().filter(|_| flag == 's')?.parse::<u32>().ok()?;
            first = (1..=7).contains(&day).then_some(day % 7)?;
        }
        let mut operands = flags.operands();
        let (year, month) = match (operands.next(), operands.next(), operands.next()) {
            (None, ..) => {
                let (month, year) = now();
                (year, Some(month))
            }
            (Some(one), None, _) => match month(one) {
                Some(month) => (now().1, Some(month)),
                None => (year(one)?, None),
            },
            (Some(one), Some(two), None) => (year(two)?, Some(month(one)?)),
            _ => return None,
        };
        Some(Calendar { year, month, first })
    }

    /// Add the `week` of `month`, counted from 0, with blanks for the days that aren't in it.
    fn week(&self, line: &mut String, month: u32, week: u32) -> fmt::Result {
        let before = (weekday(self.year, month) + 7 - self.first) % 7;
        for place in 0..7 {
            let nth = (7 * week + place + 1).checked_sub(before).filter(|&nth| nth > 0);
            match nth.and_then(|nth| nth_day(self.year, month, nth)) {
                Some(day) => write!(line, "{day:2} ")?,
                None => line.push_str("   "),
            }
        }
        Ok(())
    }

    fn weekdays(&self, line: &mut String) {
        for place in 0..7 {
            line.push_str(WEEKDAYS[((self.first + place) % 7) as usize]);
            line.push(' ');
        }
    }
}

/// The calendar in lines, without a week that has no day.
impl fmt::Display for Calendar {
    fn fmt(&self, f: &mut fmt::Formatter) -> fmt::Result {
        let quarters = match self.month {
            Some(month) => {
                writeln!(f, "   {} {}", short_name(month), self.year)?;
                month..month + 1
            }
            None => {
                writeln!(f, "{:32}{}", "", self.year)?;
                1..13
            }
        };
        for first in quarters.step_by(ABREAST) {
            let months = first..first + if self.month.is_some() { 1 } else { ABREAST as u32 };
            if self.month.is_none() {
                let names = months.clone().map(short_name);
                let mut line = String::new();
                names.for_each(|name| line.extend(["         ", name, "           "]));
                write!(f, "\n{}\n", line.trim_end())?;
            }
            let mut line = String::new();
            for _ in months.clone() {
                self.weekdays(&mut line);
                line.push_str("  ");
            }
            writeln!(f, "{}", line.trim_end())?;
            for week in 0..WEEKS {
                line.clear();
                for month in months.clone() {
                    self.week(&mut line, month, week)?;
                    line.push_str("  ");
                }
                if !line.trim_end().is_empty() {
                    writeln!(f, "{}", line.trim_end())?;
                }
            }
        }
        Ok(())
    }
}

fn short_name(month: u32) -> &'static str {
    &MONTHS[month as usize - 1][..3]
}

/// The month that `text` is the number or the name of.
fn month(text: &str) -> Option<u32> {
    if let Some(number) = number(text) {
        return (1..=12).contains(&number).then_some(number);
    }
    let is_it = |name: &str| {
        let is_short = name[..3].eq_ignore_ascii_case(text);
        is_short
            || name.eq_ignore_ascii_case(text)
            || name == "September" && text.eq_ignore_ascii_case("sept")
    };
    MONTHS.iter().position(|name| is_it(name)).map(|at| at as u32 + 1)
}

fn year(text: &str) -> Option<u32> {
    number(text).filter(|year| (1..=LAST_YEAR).contains(year))
}

fn number(text: &str) -> Option<u32> {
    text.bytes().all(|byte| byte.is_ascii_digit()).then(|| text.parse().ok())?
}

fn is_leap(year: u32) -> bool {
    year.is_multiple_of(4)
        && (year <= CHANGE.0 || !year.is_multiple_of(100) || year.is_multiple_of(400))
}

/// The number of the `n`th day of a month, counted from 1, if it has so many.
fn nth_day(year: u32, month: u32, n: u32) -> Option<u32> {
    let len = match month {
        2 => 28 + u32::from(is_leap(year)),
        4 | 6 | 9 | 11 => 30,
        _ => 31,
    };
    let is_after = (year, month) == CHANGE && n > LAST_JULIAN;
    let day = if is_after { n + LEFT_OUT } else { n };
    (day <= len).then_some(day)
}

/// The day of the week, counted from Sunday, of the first day of a month.  The first of January of
/// the year 1 was a Saturday.
fn weekday(year: u32, month: u32) -> u32 {
    let past = year - 1;
    let mut days = 365 * past + past / 4;
    if year > CHANGE.0 {
        days = days + past / 400 + 2 - past / 100;
    }
    let earlier = (1..month).map(|month| (1..=31).filter_map(|n| nth_day(year, month, n)).count());
    (days + earlier.sum::<usize>() as u32 + 6) % 7
}
