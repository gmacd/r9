//! What the first argument asks for.

use crate::Format;

/// What is done.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Verb {
    /// Write an archive.
    Create,
    /// Write at the end of one.
    Append,
    /// Print what is in one.
    List,
    /// Make the files that are in one.
    Extract,
}

/// The options of the command.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Options<'a> {
    pub verb: Verb,
    /// The path of the archive, or `None` for standard input or output.
    pub archive: Option<&'a str>,
    pub format: Format,
    pub is_verbose: bool,
    /// Whether files that are there stay as they are.
    pub is_keeping: bool,
    /// Whether the time, the mode and the owners are set too.
    pub sets_times: bool,
    /// Whether a member goes where its name says, wherever that is.
    pub is_free: bool,
    pub ignores_errors: bool,
    /// Whether the next good header is looked for after a bad one.
    pub skips_damage: bool,
    pub is_compressed: bool,
}

/// The largest number of a user or a group that a header has room for.
const NUMBER_MAX: u32 = 0o7777777;

/// The ends of names of archives that are compressed.
const COMPRESSED: [&str; 8] =
    [".tar.gz", ".tgz", ".tar.Z", ".tz", ".tar.bz", ".tbz", ".tar.bz2", ".tbz2"];

impl<'a> Options<'a> {
    /// The options of `args`, of which it takes the first, the letters, and one more for each of
    /// these that has a value, in their order.  `None` when they are wrong.
    pub fn parse(args: &mut impl Iterator<Item = &'a str>) -> Option<Options<'a>> {
        let letters = args.next()?;
        let mut verb = None;
        let mut options = Options {
            verb: Verb::List,
            archive: None,
            format: Format { is_posix: true, user_number: 0, group_number: 0 },
            is_verbose: false,
            is_keeping: false,
            sets_times: false,
            is_free: false,
            ignores_errors: false,
            skips_damage: false,
            is_compressed: false,
        };
        let number = |text: &str| text.parse().ok().filter(|&number| number <= NUMBER_MAX);
        for letter in letters.strip_prefix('-').unwrap_or(letters).chars() {
            let asked = match letter {
                'c' => Some(Verb::Create),
                'r' => Some(Verb::Append),
                't' => Some(Verb::List),
                'x' => Some(Verb::Extract),
                _ => None,
            };
            if asked.is_some() {
                let is_create = verb == Some(Verb::Create) || asked == Some(Verb::Create);
                let is_both = is_create && [verb, asked].contains(&Some(Verb::Append));
                if verb.is_some() && verb != asked && !is_both {
                    return None;
                }
                verb = if is_both { Some(Verb::Create) } else { asked };
                continue;
            }
            match letter {
                'f' => options.archive = Some(args.next()?),
                'g' => options.format.group_number = number(args.next()?)?,
                'u' => options.format.user_number = number(args.next()?)?,
                'i' => options.ignores_errors = true,
                'k' => options.is_keeping = true,
                'm' => options.sets_times = false,
                'p' => options.format.is_posix = true,
                'P' => options.format.is_posix = false,
                'R' => options.is_free = true,
                's' => options.skips_damage = true,
                'T' => options.sets_times = true,
                'v' => options.is_verbose = true,
                'z' => options.is_compressed = true,
                _ => return None,
            }
        }
        options.verb = verb?;
        let is_read = matches!(options.verb, Verb::List | Verb::Extract);
        let is_named = |end: &&str| options.archive.is_some_and(|name| name.ends_with(*end));
        options.is_compressed |= is_read && COMPRESSED.iter().any(is_named);
        Some(options)
    }
}
