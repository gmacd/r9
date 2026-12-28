//! Words set in columns.

/// Give `out` the text of `words` in columns, which go down and then across, in as few
/// lines as stay under `width` characters.  Every column is as wide as the longest word and
/// a space, no line ends with a space, and a word that is wider than a line has its own.
pub fn columns(words: &[impl AsRef<str>], width: usize, mut out: impl FnMut(&str)) {
    let len = |word: &str| word.chars().count();
    let longest = words.iter().map(|word| len(word.as_ref())).max().unwrap_or(0);
    let lines = words.len().div_ceil((width / (longest + 1)).max(1));
    for line in 0..lines {
        let mut room = 0;
        for word in words[line..].iter().step_by(lines).map(AsRef::as_ref) {
            (0..room).for_each(|_| out(" "));
            out(word);
            room = longest + 1 - len(word);
        }
        out("\n");
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use alloc::format;
    use alloc::string::String;
    use alloc::vec::Vec;

    fn set(words: &[&str], width: usize) -> String {
        let mut text = String::new();
        columns(words, width, |part| text.push_str(part));
        text
    }

    #[test]
    fn columns_go_down_and_then_across() {
        for (words, width, want) in [
            (&[][..], 80, ""),
            (&["a"], 80, "a\n"),
            (&["a", "b", "c"], 80, "a b c\n"),
            (&["a", "b", "c", "d", "e"], 6, "a c e\nb d\n"),
            (&["a", "b", "c", "d", "e"], 5, "a d\nb e\nc\n"),
            (&["one", "two", "three", "four"], 12, "one   three\ntwo   four\n"),
            (&["one", "two", "three", "four"], 11, "one\ntwo\nthree\nfour\n"),
            (&["too long", "a"], 3, "too long\na\n"),
            (&["é", "bb", "c"], 6, "é  c\nbb\n"),
            (&["", ""], 80, " \n"),
            (&["a", "b"], 0, "a\nb\n"),
        ] {
            assert_eq!(set(words, width), want, "{words:?} {width}");
        }
    }

    /// No line is longer than it may be, each word is there once, and one line fewer would
    /// not hold them.
    #[test]
    fn the_lines_are_as_few_as_fit() {
        for count in 1..200_usize {
            let words: Vec<String> = (0..count).map(|at| format!("{at:07}")).collect();
            let words: Vec<&str> = words.iter().map(String::as_str).collect();
            let text = set(&words, 80);
            assert!(text.lines().all(|line| line.len() < 80), "{count}");
            assert_eq!(text.lines().count(), count.div_ceil(10), "{count}");
            let mut found: Vec<&str> = text.split_whitespace().collect();
            found.sort_unstable();
            assert_eq!(found, words);
        }
    }
}
