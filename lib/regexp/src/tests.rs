extern crate std;

use super::*;
use alloc::boxed::Box;
use alloc::format;
use alloc::string::{String, ToString};
use alloc::vec;

/// The match of `regexp` in `text`: its range, then those of the subexpressions up to
/// the last that has one, with `-` for each that has none.
fn show(found: Option<Match>) -> String {
    let Some(found) = found else { return "none".into() };
    let groups = (0..=MAX_GROUPS).map(|n| found.group(n));
    let shown: Vec<_> = groups
        .map(|group| group.map_or("-".into(), |range| format!("{},{}", range.start, range.end)))
        .collect();
    shown.join(" ").trim_end_matches([' ', '-']).into()
}

#[track_caller]
fn check(options: Options, rows: &[(&str, &[u8], &str)]) {
    let mut wrong = String::new();
    for (pattern, text, expected) in rows {
        let found = match Regexp::with_options(pattern, options) {
            Ok(regexp) => show(regexp.find(text)),
            Err(err) => err.to_string(),
        };
        if found != *expected {
            wrong += &format!("{pattern:?} on {text:?}: {found}, not {expected}\n");
        }
    }
    assert!(wrong.is_empty(), "\n{wrong}");
}

const PLAIN: Options =
    Options { dot_newline: false, fold_case: false, one_line: false, may_be_empty: false };

#[test]
fn literals_and_escapes() {
    check(
        PLAIN,
        &[
            ("a", b"a", "0,1"),
            ("a", b"", "none"),
            ("a", b"b", "none"),
            ("a", b"ba", "1,2"),
            ("a", b"aa", "0,1"),
            ("a", b"A", "none"),
            ("abc", b"abc", "0,3"),
            ("abc", b"xabcx", "1,4"),
            ("abc", b"ababc", "2,5"),
            ("abc", b"ab", "none"),
            ("aab", b"aaab", "1,4"),
            ("a b", b"a b", "0,3"),
            (r"\.", b"a.", "1,2"),
            (r"\*\+\?", b"*+?", "0,3"),
            (r"\[\]", b"[]", "0,2"),
            (r"\(\)", b"()", "0,2"),
            (r"\|", b"|", "0,1"),
            (r"\\", b"\\", "0,1"),
            (r"\^\$", b"^$", "0,2"),
            (r"a\/b", b"a/b", "0,3"),
            (r"\a\d", b"ad", "0,2"),
            (r"\n", b"a\nb", "1,2"),
            (r"\n", b"n", "none"),
            (r"a\nb", b"a\nb", "0,3"),
            ("a\nb", b"a\nb", "0,3"),
            (r"\\n", b"\\n", "0,2"),
            (r"\*", b"\\*", "1,2"),
            (r"\é", "é".as_bytes(), "0,2"),
            ("-", b"a-b", "1,2"),
            (",{}", b",{}", "0,3"),
            ("a{2}", b"aa{2}", "1,5"),
            (r"\1", b"1", "0,1"),
        ],
    );
}

#[test]
fn any_character() {
    check(
        PLAIN,
        &[
            (".", b"a", "0,1"),
            (".", b"", "none"),
            (".", b"\n", "none"),
            (".", b"\na", "1,2"),
            ("a.c", b"abc", "0,3"),
            ("a.c", b"a\nc", "none"),
            ("a.c", b"ac", "none"),
            (".*", b"ab\ncd", "0,2"),
            (".*", b"\ncd", "0,0"),
            ("a.*b", b"xaabbab", "1,7"),
            (".+", b"\n\nab", "2,4"),
            (".", b"\0", "0,1"),
            ("a.b", "aéb".as_bytes(), "0,4"),
        ],
    );
}

#[test]
fn classes() {
    check(
        PLAIN,
        &[
            ("[a]", b"a", "0,1"),
            ("[a]", b"b", "none"),
            ("[abc]", b"xc", "1,2"),
            ("[abc]+", b"xcabx", "1,4"),
            ("[a-c]+", b"dabcd", "1,4"),
            ("[a-a]", b"a", "0,1"),
            ("[a-cx-z]+", b"wabcxyzw", "1,7"),
            ("[ab-c]+", b"-abc", "1,4"),
            ("[a-zA-Z0-9]+", b"-aZ5-", "1,4"),
            ("[^a]", b"ab", "1,2"),
            ("[^a]", b"a", "none"),
            ("[^a]", b"", "none"),
            ("[^a]", b"a\n", "none"),
            ("[^a]", b"a\nb", "2,3"),
            ("[^a-c]+", b"abxyc", "2,4"),
            ("[^a-c]", b"\0", "0,1"),
            ("[^^]", b"^a", "1,2"),
            ("[a^]+", b"b^a", "1,3"),
            (r"[\^a]+", b"b^a", "1,3"),
            (r"[\]]", b"]", "0,1"),
            (r"[^\]]", b"]a", "1,2"),
            (r"[a\-c]+", b"b-ac", "1,4"),
            (r"[\-]", b"-", "0,1"),
            (r"[+\--]", b"-", "misplaced - in class"),
            (r"[+-\-]+", b"*+,-.", "1,4"),
            (r"[\\]", b"\\", "0,1"),
            (r"[\n]", b"a\nb", "1,2"),
            ("[\n]", b"a\nb", "1,2"),
            (r"[\n]", b"n\\", "none"),
            (r"[^\n]", b"\na", "1,2"),
            (r"[\t-a]", b"t", "descending range"),
            (r"[\/]", b"/", "0,1"),
            ("[.*+?()|$[]+", b"a.*+?()|$[b", "1,10"),
            ("[.]", b"a", "none"),
            ("[$]", b"a", "none"),
            ("[ab]c", b"acbc", "0,2"),
            ("[ab]*c", b"abac", "0,4"),
            ("[a][b][c]", b"abc", "0,3"),
            (r"[ -~]+", b"\x1fab~\x7f", "1,4"),
            (r"[\^-a]+", b"]^_`ab", "1,5"),
            ("[a-c-e]", b"a", "misplaced - in class"),
        ],
    );
}

#[test]
fn anchors() {
    check(
        PLAIN,
        &[
            ("^a", b"ab", "0,1"),
            ("^a", b"ba", "none"),
            ("^a", b"b\na", "2,3"),
            ("a$", b"ba", "1,2"),
            ("a$", b"ab", "none"),
            ("a$", b"a\nb", "0,1"),
            ("a$", b"a\n", "0,1"),
            ("^a$", b"a", "0,1"),
            ("^a$", b"aa", "none"),
            ("^", b"", "0,0"),
            ("^", b"abc", "0,0"),
            ("$", b"", "0,0"),
            ("$", b"abc", "3,3"),
            ("^$", b"", "0,0"),
            ("^$", b"a", "none"),
            ("^$", b"\n", "0,0"),
            ("^^a$$", b"a", "0,1"),
            ("a^b", b"ab", "none"),
            ("a$b", b"ab", "none"),
            ("^*a", b"ba", "1,2"),
            ("(^a|b)c", b"acbc", "0,2 0,1"),
            ("(^a|b)c", b"xacbc", "3,5 3,4"),
            ("(a|b$)", b"cb", "1,2 1,2"),
            ("(^|x)a", b"bxa", "1,3 1,2"),
            ("a($|x)", b"aba", "2,3 3,3"),
            (".*$", b"ab\ncd", "0,2"),
            ("^b", b"a\nb", "2,3"),
            ("^$", b"a\n\nb", "2,2"),
            ("^$", b"a\n", "2,2"),
            ("^$", b"a\nb", "none"),
            (r"a$\nb", b"a\nb", "0,3"),
            (r"a\n^b", b"a\nb", "0,3"),
            (r"a$\n^$\n^b", b"a\n\nb", "0,4"),
            ("a$b", b"a\nb", "none"),
            ("^b$", b"a\nb\nc", "2,3"),
            ("(^b|c$)", b"cb\nac\nb", "4,5 4,5"),
            ("a$", b"a\r\n", "none"),
        ],
    );
}

#[test]
fn repetitions() {
    check(
        PLAIN,
        &[
            ("a*", b"", "0,0"),
            ("a*", b"b", "0,0"),
            ("a*", b"aaa", "0,3"),
            ("a*", b"baa", "0,0"),
            ("a+", b"", "none"),
            ("a+", b"baa", "1,3"),
            ("a+", b"aaba", "0,2"),
            ("a?", b"", "0,0"),
            ("a?", b"aa", "0,1"),
            ("ab*", b"abbb", "0,4"),
            ("ab*", b"a", "0,1"),
            ("ab+", b"aabb", "1,4"),
            ("ab?c", b"ac", "0,2"),
            ("ab?c", b"abc", "0,3"),
            ("ab?c", b"abbc", "none"),
            ("a**", b"aaa", "0,3"),
            ("a*+", b"aaa", "0,3"),
            ("a+*", b"b", "0,0"),
            ("a+?", b"aaa", "0,3"),
            ("a??", b"aa", "0,1"),
            ("a?*", b"aaa", "0,3"),
            ("(ab)*", b"ababa", "0,4 2,4"),
            ("(ab)+", b"xabab", "1,5 3,5"),
            ("(ab)?", b"abab", "0,2 0,2"),
            ("(ab)?", b"b", "0,0"),
            ("a*a", b"aaa", "0,3"),
            ("a?a", b"a", "0,1"),
            ("a*ab", b"aaab", "0,4"),
            (".*a.*", b"bab", "0,3"),
        ],
    );
}

#[test]
fn alternatives() {
    check(
        PLAIN,
        &[
            ("a|b", b"b", "0,1"),
            ("a|b", b"ca", "1,2"),
            ("a|b|c", b"xc", "1,2"),
            ("a|b|c", b"xd", "none"),
            ("a|ab", b"ab", "0,2"),
            ("ab|a", b"ab", "0,2"),
            ("ab|bcde", b"abcde", "0,2"),
            ("bcde|a", b"abcde", "0,1"),
            ("a|b*", b"bb", "0,2"),
            ("ab|cd", b"acd", "1,3"),
            ("a(b|c)d", b"acd", "0,3 1,2"),
            ("(a|b)|c", b"c", "0,1"),
            ("^a|b$", b"cb", "1,2"),
            ("a|a|a", b"a", "0,1"),
            ("a||b", b"a", "empty alternative"),
            ("(a|b)(c|d)", b"xbd", "1,3 1,2 2,3"),
            ("x*|b", b"b", "0,1"),
            ("one|two|three", b"a three", "2,7"),
        ],
    );
}

#[test]
fn subexpressions() {
    check(
        PLAIN,
        &[
            ("(a)", b"ba", "1,2 1,2"),
            ("((a))", b"a", "0,1 0,1 0,1"),
            ("((a)(b))(c)", b"abc", "0,3 0,2 0,1 1,2 2,3"),
            ("(((a)b)c)d", b"abcd", "0,4 0,3 0,2 0,1"),
            ("(a)|(b)", b"b", "0,1 - 0,1"),
            ("(a)|(b)", b"a", "0,1 0,1"),
            ("(a)?b", b"b", "0,1"),
            ("(a)?(b)", b"b", "0,1 - 0,1"),
            ("(a*)", b"b", "0,0 0,0"),
            ("(a|b)*", b"abba", "0,4 3,4"),
            ("(a|b)*c|(a|ab)*c", b"abc", "0,3 1,2"),
            ("(.*)=(.*)", b"k=v=w", "0,5 0,3 4,5"),
            (
                "(.)(.)(.)(.)(.)(.)(.)(.)(.)",
                b"abcdefghi",
                "0,9 0,1 1,2 2,3 3,4 4,5 5,6 6,7 7,8 8,9",
            ),
            (
                "(.)(.)(.)(.)(.)(.)(.)(.)(.)(.)(.)",
                b"abcdefghijk",
                "0,11 0,1 1,2 2,3 3,4 4,5 5,6 6,7 7,8 8,9",
            ),
            ("((((((((((a))))))))))", b"a", "0,1 0,1 0,1 0,1 0,1 0,1 0,1 0,1 0,1 0,1"),
        ],
    );
}

/// The rows of the crate's documentation are the first seven.
#[test]
fn the_machine_prefers_length_then_order() {
    check(
        PLAIN,
        &[
            ("b+|abc?", b"xabcbbb", "1,4"),
            ("(a|ab)(c|bcd)?", b"abcd", "0,4 0,1 1,4"),
            ("(a|ab)(bc|c)", b"abc", "0,3 0,1 1,3"),
            ("(a*)(a*)", b"aa", "0,2 0,2 2,2"),
            ("((a)|b)*", b"ab", "0,2 1,2 0,1"),
            ("(a*|b)+.*", b"bb", "0,2 0,0"),
            ("(a*|b)*.*", b"bb", "0,2 1,2"),
            ("(ab|a)(bc|c)", b"abc", "0,3 0,2 2,3"),
            ("(a|ab)(c|bcd)(d*)", b"abcd", "0,4 0,1 1,4 4,4"),
            ("(a?)(ab)?", b"ab", "0,2 0,0 0,2"),
            ("(a+)(a+)", b"aaaa", "0,4 0,3 3,4"),
            ("(a?)(a?)", b"a", "0,1 0,1 1,1"),
            ("(a)|(a)", b"a", "0,1 0,1"),
            ("(a*)*", b"b", "0,0"),
            ("(a*)+", b"b", "0,0 0,0"),
            ("(a*)*", b"aa", "0,2 0,2"),
            ("(a*)+", b"aa", "0,2 0,2"),
            ("(a|b*)*", b"abb", "0,3 1,3"),
            ("(b*|a)*", b"ab", "0,2 1,2"),
            ("(a*|b)*", b"aab", "0,3 2,3"),
            ("((a|c)*([bc]a|(a)?|.))+", b"abcab", "0,5 2,5 3,4 4,5"),
            ("(^)*a", b"a", "0,1"),
            ("(^)+a", b"a", "0,1 0,0"),
            ("(a*)?", b"b", "0,0 0,0"),
            ("xa|b|xabc", b"xabc", "0,4"),
        ],
    );
}

#[test]
fn runes_broken_bytes_and_nul() {
    check(
        PLAIN,
        &[
            ("é", "aé".as_bytes(), "1,3"),
            ("é*", "ééa".as_bytes(), "0,4"),
            ("[é]", "é".as_bytes(), "0,2"),
            ("[é]", b"\xc3", "none"),
            ("[α-ω]+", "aβγz".as_bytes(), "1,5"),
            ("[^α]", "α世".as_bytes(), "2,5"),
            ("世界", "hello 世界".as_bytes(), "6,12"),
            (".", "😀a".as_bytes(), "0,4"),
            ("😀", "a😀".as_bytes(), "1,5"),
            ("^..$", b"\xe2\x82", "0,2"),
            ("^.$", b"\xe2\x82\xac", "0,3"),
            ("^...$", b"\xe2\x82a", "0,3"),
            ("^.$", b"\xff", "0,1"),
            ("^..$", b"\xc0\x80", "0,2"),
            ("^...$", b"\xed\xa0\x80", "0,3"),
            ("^....$", b"\xf5\x80\x80\x80", "0,4"),
            ("[^a]", b"a\xff", "1,2"),
            ("[a-z]", b"\xff", "none"),
            ("ÿ", b"\xff", "none"),
            ("a", b"\xc3a", "1,2"),
            ("a\0b", b"xa\0b", "1,4"),
            ("[\0]+", b"a\0\0", "1,3"),
            ("\0", b"0", "none"),
        ],
    );
    let raw = Regexp::new(b"[\x80-\xff]+").unwrap();
    assert_eq!(show(raw.find(b"a\x80\xff\xc3\xa9")), "1,3");
    let raw = Regexp::new(b"\xff\xfe*").unwrap();
    assert_eq!(show(raw.find("ÿ".as_bytes())), "none");
    assert_eq!(show(raw.find(b"\xfe\xff\xfe\xfe")), "1,4");
}

#[test]
fn dot_newline() {
    check(
        Options { dot_newline: true, ..PLAIN },
        &[
            (".", b"\n", "0,1"),
            (".*", b"a\nb", "0,3"),
            ("a.b", b"a\nb", "0,3"),
            ("[^a]", b"\n", "none"),
            ("^b", b"a\nb", "2,3"),
            ("^.*$", b"a\nb", "0,3"),
        ],
    );
}

#[test]
fn one_line() {
    let options = Options { one_line: true, ..PLAIN };
    check(
        options,
        &[
            (".*", b"a\nb", "0,3"),
            ("[^a]", b"a\n", "1,2"),
            ("^b", b"a\nb", "none"),
            ("^a", b"a\nb", "0,1"),
            ("a$", b"a\nb", "none"),
            ("b$", b"b\nb", "2,3"),
            ("$", b"a\n", "2,2"),
            ("^\n", b"\n\n", "0,1"),
            ("a\nb", b"a\nb", "0,3"),
        ],
    );
    for (pattern, text, range, expected) in [
        ("^b", "a\nb", 2..3, "none"),
        ("a$", "a\nb", 0..1, "none"),
        ("b$", "a\nb", 2..3, "2,3"),
        ("x|a$", "a\nb", 0..2, "none"),
    ] {
        let regexp = Regexp::with_options(pattern, options).unwrap();
        let found = regexp.find_in(text.as_bytes(), range, &mut { u64::MAX }).unwrap();
        assert_eq!(show(found), expected, "{pattern}");
    }
}

#[test]
fn nothing_can_be_a_pattern() {
    check(
        Options { may_be_empty: true, ..PLAIN },
        &[
            ("", b"ab", "0,0"),
            ("()", b"ab", "0,0 0,0"),
            ("a()b", b"xab", "1,3 2,2"),
            ("ab|", b"ab", "0,2"),
            ("|ab", b"xab", "0,0"),
            ("x(a||b)*y", b"xabay", "0,5 3,4"),
            ("(|)+c", b"abc", "2,3 2,2"),
            ("()*", b"ab", "0,0"),
        ],
    );
    let regexp = Regexp::with_options("|".repeat(1000), Options { may_be_empty: true, ..PLAIN });
    assert_eq!(show(regexp.unwrap().find(b"a")), "0,0");
}

#[test]
fn folding_case() {
    check(
        Options { fold_case: true, ..PLAIN },
        &[
            ("abc", b"xABc", "1,4"),
            ("ABC", b"abc", "0,3"),
            ("[a-c]+", b"xABCD", "1,4"),
            ("[A-C]+", b"xabcd", "1,4"),
            ("[ABC]+", b"xabcD", "1,4"),
            ("[^a-c]", b"ABCd", "3,4"),
            ("[^A]", b"a", "none"),
            ("[Z-a]", b"Z", "0,1"),
            ("[Z-a]", b"b", "none"),
            ("É", "é".as_bytes(), "0,2"),
            ("[à-ý]", "É".as_bytes(), "0,2"),
            ("Σ", "ς".as_bytes(), "none"),
            ("ß", "SS".as_bytes(), "none"),
            ("İ", "i".as_bytes(), "none"),
            ("İ", "İ".as_bytes(), "0,2"),
            ("k", "\u{212a}".as_bytes(), "0,3"),
            ("[\u{212a}]", b"K", "0,1"),
            ("[S-T]", "ſ".as_bytes(), "none"),
            ("s", "ſ".as_bytes(), "none"),
            ("1_@", b"1_@", "0,3"),
            ("@", b"`", "none"),
            (r"\N", b"n", "0,1"),
            (r"\n", b"\n", "0,1"),
        ],
    );
}

#[test]
fn every_error_of_a_pattern() {
    for (pattern, error) in [
        ("", "empty pattern"),
        ("|", "empty alternative"),
        ("a|", "empty alternative"),
        ("|a", "empty alternative"),
        ("()", "empty alternative"),
        ("(a|)", "empty alternative"),
        ("(|a)", "empty alternative"),
        ("a()b", "empty alternative"),
        ("*", "missing operand"),
        ("+a", "missing operand"),
        ("?", "missing operand"),
        ("(*a)", "missing operand"),
        ("a|*b", "missing operand"),
        ("(", "unmatched ("),
        ("(a", "unmatched ("),
        ("((a)", "unmatched ("),
        ("(a|", "unmatched ("),
        (")", "unmatched )"),
        ("a)", "unmatched )"),
        ("(a))", "unmatched )"),
        ("[", "unmatched ["),
        ("[^", "unmatched ["),
        ("[a", "unmatched ["),
        ("[a-", "unmatched ["),
        (r"[a\]", "unmatched ["),
        ("]", "unmatched ]"),
        ("a]", "unmatched ]"),
        ("[a]]", "unmatched ]"),
        ("[]", "empty class"),
        ("[^]", "empty class"),
        ("[]a]", "empty class"),
        ("[-a]", "misplaced - in class"),
        ("[a-]", "misplaced - in class"),
        ("[^-a]", "misplaced - in class"),
        ("[a--]", "misplaced - in class"),
        ("[b-a]", "descending range"),
        (r"[a-\n]", "descending range"),
        ("\\", "trailing \\"),
        ("a\\", "trailing \\"),
        ("[\\", "trailing \\"),
    ] {
        assert_eq!(Regexp::new(pattern).err().map(Error::as_str), Some(error), "{pattern}");
    }
    assert_eq!(Regexp::literal("").err(), Some(Error::EmptyPattern));
    assert_eq!(Builder::new(PLAIN).build().err(), Some(Error::EmptyPattern));
}

#[test]
fn limits_are_errors() {
    let error = |pattern: &str| Regexp::new(pattern).err();
    assert_eq!(error(&"a".repeat(MAX_PATTERN + 1)), Some(Error::PatternTooLong));
    assert_eq!(error(&"a".repeat(MAX_PATTERN)), Some(Error::ProgramTooLarge));
    assert_eq!(error(&"a".repeat(MAX_INSTRUCTIONS - 3)), None);
    assert_eq!(error(&"a|".repeat(MAX_PATTERN / 2)), Some(Error::ProgramTooLarge));
    let nested = |depth| ["(".repeat(depth), "a".into(), ")".repeat(depth)].concat();
    assert_eq!(error(&nested(MAX_DEPTH)), None);
    assert_eq!(error(&nested(MAX_DEPTH + 1)), Some(Error::TooDeep));

    let mut builder = Builder::new(PLAIN);
    assert_eq!(builder.add(["[", &"a".repeat(MAX_PATTERN - 3), "]"].concat()), Ok(()));
    assert_eq!(builder.add("aa"), Err(Error::PatternTooLong));
}

/// The bound the documentation gives, on the patterns that need most for their length.
#[test]
fn a_program_has_at_most_two_instructions_for_a_byte() {
    for pattern in ["a", "a?", "a??????", "a|b|c|d", "(a|b)?", "((((a))))", "[a]", "a|b?"] {
        let program = Regexp::new(pattern).unwrap().program;
        assert!(program.code.len() <= 2 * pattern.len() + 2, "{pattern}: {}", program.code.len());
    }
}

#[test]
fn a_literal_pattern_has_no_notation() {
    let literal = |pattern: &str, text: &str| {
        show(Regexp::literal(pattern).expect("a literal pattern").find(text.as_bytes()))
    };
    assert_eq!(literal("*a.[", "b*a.["), "1,5");
    assert_eq!(literal(r"\n(", r"x\n("), "1,4");
    assert_eq!(literal("a.", "ab"), "none");
}

#[test]
fn the_patterns_of_a_builder_are_alternatives() {
    let mut builder = Builder::new(PLAIN);
    builder.add("(a)b|x").unwrap();
    builder.add_literal("*(").unwrap();
    assert_eq!(builder.add("(c"), Err(Error::UnmatchedOpen));
    builder.add("(c)d").unwrap();
    let regexp = builder.build().unwrap();
    for (text, expected) in
        [("ab", "0,2 0,1"), ("*(", "0,2"), ("cd", "0,2 - - 0,1"), ("yx", "1,2"), ("c", "none")]
    {
        assert_eq!(show(regexp.find(text.as_bytes())), expected, "{text}");
    }
}

#[test]
fn a_search_may_start_within_the_text() {
    let find_at = |pattern, text: &[u8], start| {
        show(Regexp::new(pattern).expect("a pattern").find_at(text, start))
    };
    assert_eq!(find_at("a", b"aba", 1), "2,3");
    assert_eq!(find_at("a", b"aba", 2), "2,3");
    assert_eq!(find_at("^a", b"aa", 1), "none");
    assert_eq!(find_at("^a|b", b"aab", 1), "2,3");
    assert_eq!(find_at("a$", b"aa", 1), "1,2");
    assert_eq!(find_at("^a", b"b\na", 2), "2,3");
    assert_eq!(find_at("^", b"ab\nc", 1), "3,3");
    assert_eq!(find_at("$", b"a\nb", 1), "1,1");
    assert_eq!(find_at("$", b"a\nb", 2), "3,3");
    assert_eq!(find_at("(a)*", b"aa", 1), "1,2 1,2");
    assert_eq!(find_at("$", b"aa", 2), "2,2");
    assert_eq!(find_at("a*", b"aa", 3), "none");
    assert_eq!(find_at("a*", b"aa", usize::MAX), "none");
    assert_eq!(find_at("..", "éa".as_bytes(), 1), "1,3");
}

#[test]
fn a_program_is_as_new_for_each_search() {
    let regexp = Regexp::new("(a+)(b)?").unwrap();
    for _ in 0..3 {
        assert_eq!(show(regexp.find(b"xaab")), "1,4 1,3 3,4");
        assert_eq!(show(regexp.find(b"x")), "none");
        assert_eq!(show(regexp.find(b"a")), "0,1 0,1");
    }
}

/// `text` with every match of `pattern` replaced.
fn replace_all(pattern: &str, replacement: &str, text: &str) -> String {
    let regexp = Regexp::new(pattern).expect("a pattern");
    let mut out = Vec::new();
    let mut copied = 0;
    for found in regexp.find_all(text.as_bytes()) {
        out.extend_from_slice(&text.as_bytes()[copied..found.start()]);
        substitute(replacement.as_bytes(), &found, text.as_bytes(), &mut out).expect("it fits");
        copied = found.end();
    }
    out.extend_from_slice(&text.as_bytes()[copied..]);
    String::from_utf8(out).expect("whole characters")
}

#[test]
fn every_match_can_be_replaced() {
    for (pattern, replacement, text, expected) in [
        ("a", "b", "banana", "bbnbnb"),
        ("a*", "x", "baac", "xbxcx"),
        ("a*", "x", "", "x"),
        ("b*", "-", "éa", "-é-a-"),
        ("^a", "b", "aaa", "baa"),
        ("$", "!", "ab", "ab!"),
        ("^", "> ", "a\n\nb", "> a\n> \n> b"),
        ("$", "!", "a\n\nb", "a!\n!\nb!"),
        ("^", "> ", "a\n", "> a\n> "),
        ("^.*$", "<&>", "a\n\nb", "<a>\n<>\n<b>"),
        ("(.)(.)", r"\2\1", "abcde", "badce"),
        ("x", "y", "abc", "abc"),
        ("a|b*", "x", "abb", "xx"),
    ] {
        assert_eq!(replace_all(pattern, replacement, text), expected, "{pattern} {text}");
    }
}

#[test]
fn substitution() {
    let text = b"xkey=valuex";
    let found = Regexp::new("(key)=(value)(z)?").unwrap().find(text).unwrap();
    for (replacement, expected) in [
        ("", ""),
        ("plain", "plain"),
        ("&", "key=value"),
        ("<&&>", "<key=valuekey=value>"),
        (r"\2=\1", "value=key"),
        (r"\0", "key=value"),
        (r"\3|\4|\9", "||"),
        (r"\12", "key2"),
        (r"\&", "&"),
        (r"\\", r"\"),
        (r"\\1", r"\1"),
        (r"\/\n", "/n"),
        ("a\\\nb", "a\nb"),
        (r"\é", "é"),
    ] {
        let mut out = b"> ".to_vec();
        assert_eq!(substitute(replacement.as_bytes(), &found, text, &mut out), Ok(()));
        assert_eq!(String::from_utf8(out).unwrap(), format!("> {expected}"), "{replacement}");
    }
    let mut out = b"> ".to_vec();
    assert_eq!(substitute(b"ab&\\", &found, text, &mut out), Err(Error::TrailingBackslash));
    assert_eq!(out, b"> ");
    assert_eq!(substitute(b"[&]", &found, b"short", &mut out), Ok(()));
    assert_eq!(out, b"> []");
}

/// The time is not measured: a backtracking matcher would not end.
#[test]
fn no_pattern_explodes() {
    let len = if cfg!(miri) { 100 } else { 10_000 };
    let text = vec![b'a'; len];
    for pattern in ["(a*)*b", "(a+)+b", "(a|a)*b", "(a?)*b", "((a*)*)*b", "(.*)(.*)(.*)(.*)b"] {
        assert_eq!(Regexp::new(pattern).unwrap().find(&text), None);
    }
    let many = ["a?".repeat(100), "a".repeat(100)].concat();
    assert_eq!(show(Regexp::new(many).unwrap().find(&text[..100])), "0,100");
}

/// The splitmix64 generator.
struct Random(u64);

impl Random {
    fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    fn below(&mut self, bound: usize) -> usize {
        (self.next() % bound as u64) as usize
    }

    /// Up to `most` of the bytes of `from`.
    fn bytes(&mut self, from: &[u8], most: usize) -> Vec<u8> {
        (0..self.below(most + 1)).map(|_| from[self.below(from.len())]).collect()
    }
}

#[test]
fn random_bytes_never_panic() {
    let mut random = Random(1);
    let all: Vec<u8> = (0..=255).collect();
    let notation = b"ab\n\0.*+?[]()|\\^$--\xc3\xa9\xff&19";
    let mut compiled = 0;
    for round in 0..if cfg!(miri) { 300 } else { 200_000 } {
        let from = if round % 4 == 0 { &all[..] } else { notation };
        let pattern = random.bytes(from, 12);
        let text = random.bytes(from, 12);
        let replacement = random.bytes(from, 6);
        let options = Options {
            dot_newline: random.below(2) == 0,
            fold_case: random.below(2) == 0,
            one_line: random.below(2) == 0,
            may_be_empty: random.below(2) == 0,
        };
        let Ok(regexp) = Regexp::with_options(&pattern, options) else { continue };
        compiled += 1;
        let start = random.below(14);
        for found in regexp.find_at(&text, start).into_iter().chain(regexp.find_all(&text)) {
            assert!(found.end() <= text.len());
            let ranges = (0..=MAX_GROUPS).filter_map(|n| found.group(n));
            for range in ranges {
                assert!(found.start() <= range.start && range.end <= found.end());
                assert!(range.start <= range.end);
            }
            let _ = substitute(&replacement, &found, &text, &mut Vec::new());
        }
    }
    assert!(compiled > if cfg!(miri) { 10 } else { 20_000 }, "{compiled}");
}

/// A pattern as a tree, for the matcher the machine is compared with.
enum Tree {
    Rune(char),
    Any,
    Class(bool, &'static str),
    Start,
    End,
    Group(usize, Box<Tree>),
    Repeat(char, Box<Tree>),
    Sequence(Vec<Tree>),
    Either(Vec<Tree>),
}

/// What to do at the end of each way to match, given that and the subexpressions.
type Then<'a> = &'a mut dyn FnMut(usize, &mut Slots);
type Slots = [usize; SLOTS];

impl Tree {
    fn random(random: &mut Random, depth: usize) -> Tree {
        match random.below(if depth == 0 { 9 } else { 18 }) {
            0..=5 => Tree::Rune(['a', 'b', 'c'][random.below(3)]),
            6 => Tree::Any,
            7 => Tree::Class(random.below(2) == 0, ["a", "ab", "bc"][random.below(3)]),
            8 => [Tree::Start, Tree::End, Tree::Any].into_iter().nth(random.below(3)).unwrap(),
            9..=11 => {
                let operand = match Tree::random(random, depth - 1) {
                    compound @ (Tree::Sequence(_) | Tree::Either(_)) => compound.group(),
                    single if random.below(2) == 0 => single.group(),
                    single => single,
                };
                Tree::Repeat(['*', '+', '?'][random.below(3)], operand.into())
            }
            12..=14 => {
                let parts = Tree::parts(random, depth).into_iter().map(|part| match part {
                    Tree::Either(_) => part.group(),
                    part => part,
                });
                Tree::Sequence(parts.collect())
            }
            _ => Tree::Either(Tree::parts(random, depth)),
        }
    }

    fn parts(random: &mut Random, depth: usize) -> Vec<Tree> {
        (0..2 + random.below(2)).map(|_| Tree::random(random, depth - 1)).collect()
    }

    fn group(self) -> Tree {
        Tree::Group(0, self.into())
    }

    /// Write the pattern, and number the subexpressions after the `groups` before.
    fn write(&mut self, groups: &mut usize, out: &mut String) {
        match self {
            Tree::Rune(rune) => out.push(*rune),
            Tree::Any => out.push('.'),
            Tree::Class(negated, runes) => {
                out.extend(["[", if *negated { "^" } else { "" }, runes, "]"]);
            }
            Tree::Start => out.push('^'),
            Tree::End => out.push('$'),
            Tree::Group(number, inner) => {
                *groups += 1;
                *number = *groups;
                out.push('(');
                inner.write(groups, out);
                out.push(')');
            }
            Tree::Repeat(rep, operand) => {
                operand.write(groups, out);
                out.push(*rep);
            }
            Tree::Sequence(parts) => parts.iter_mut().for_each(|part| part.write(groups, out)),
            Tree::Either(parts) => {
                for (at, part) in parts.iter_mut().enumerate() {
                    out.push_str(if at > 0 { "|" } else { "" });
                    part.write(groups, out);
                }
            }
        }
    }

    /// Whether this may match without taking text.
    fn may_be_empty(&self) -> bool {
        match self {
            Tree::Start | Tree::End | Tree::Repeat('*' | '?', _) => true,
            Tree::Group(_, inner) | Tree::Repeat(_, inner) => inner.may_be_empty(),
            Tree::Sequence(parts) => parts.iter().all(Tree::may_be_empty),
            Tree::Either(parts) => parts.iter().any(Tree::may_be_empty),
            _ => false,
        }
    }

    /// Whether a repetition in this may have a round that takes no text.
    fn has_empty_rounds(&self) -> bool {
        match self {
            Tree::Repeat(rep, inner) => {
                (*rep != '?' && inner.may_be_empty()) || inner.has_empty_rounds()
            }
            Tree::Group(_, inner) => inner.has_empty_rounds(),
            Tree::Sequence(parts) | Tree::Either(parts) => parts.iter().any(Tree::has_empty_rounds),
            _ => false,
        }
    }

    /// Try every way to match from `at`, the preferred first.
    fn each_way(&self, text: &[u8], at: usize, slots: &mut Slots, then: Then) {
        let next = text.get(at).copied();
        match self {
            Tree::Rune(rune) if next == Some(*rune as u8) => then(at + 1, slots),
            Tree::Any if next.is_some_and(|byte| byte != b'\n') => then(at + 1, slots),
            Tree::Class(negated, runes)
                if next.is_some_and(|byte| {
                    byte != b'\n' && runes.as_bytes().contains(&byte) != *negated
                }) =>
            {
                then(at + 1, slots)
            }
            Tree::Start if at == 0 || text[at - 1] == b'\n' => then(at, slots),
            Tree::End if at == text.len() || text[at] == b'\n' => then(at, slots),
            Tree::Group(number, inner) if *number <= MAX_GROUPS => {
                inner.each_way(text, at, slots, &mut |end, slots| {
                    let before = *slots;
                    slots[2 * number..2 * number + 2].copy_from_slice(&[at, end]);
                    then(end, slots);
                    *slots = before;
                });
            }
            Tree::Group(_, inner) => inner.each_way(text, at, slots, then),
            Tree::Repeat('?', operand) => {
                operand.each_way(text, at, slots, then);
                then(at, slots);
            }
            Tree::Repeat('+', operand) => {
                operand.each_way(text, at, slots, &mut |end, slots| {
                    operand.each_round(text, end, slots, then);
                });
            }
            Tree::Repeat(_, operand) => operand.each_round(text, at, slots, then),
            Tree::Sequence(parts) => Tree::each_way_of_all(parts, text, at, slots, then),
            Tree::Either(parts) => {
                parts.iter().for_each(|part| part.each_way(text, at, slots, then));
            }
            _ => {}
        }
    }

    /// Match any number of times, each of them some text.
    fn each_round(&self, text: &[u8], at: usize, slots: &mut Slots, then: Then) {
        self.each_way(text, at, slots, &mut |end, slots| {
            if end > at {
                self.each_round(text, end, slots, then);
            }
        });
        then(at, slots);
    }

    fn each_way_of_all(parts: &[Tree], text: &[u8], at: usize, slots: &mut Slots, then: Then) {
        match parts.split_first() {
            Some((first, rest)) => first.each_way(text, at, slots, &mut |end, slots| {
                Tree::each_way_of_all(rest, text, end, slots, then);
            }),
            None => then(at, slots),
        }
    }

    /// The match that ends last at `end` or before it, and the longest of those.
    fn find_before(&self, text: &[u8], end: usize) -> Option<Range<usize>> {
        let mut best: Option<Range<usize>> = None;
        for start in (0..=end).rev() {
            self.each_way(text, start, &mut [UNSET; SLOTS], &mut |found, _| {
                if found <= end && best.as_ref().is_none_or(|best| best.end <= found) {
                    best = Some(start..found);
                }
            });
        }
        best
    }

    /// The leftmost match, the longest there, and the preferred way to it.
    fn find(&self, text: &[u8]) -> Option<Match> {
        (0..=text.len()).find_map(|start| {
            let mut best: Option<Match> = None;
            self.each_way(text, start, &mut [UNSET; SLOTS], &mut |end, slots| {
                if best.is_none_or(|best| best.end() < end) {
                    let mut slots = *slots;
                    slots[..2].copy_from_slice(&[start, end]);
                    best = Some(Match { slots });
                }
            });
            best
        })
    }
}

/// The whole match is always compared.  The subexpressions are when no repetition can
/// have an empty round, since the machine leaves out ways that the matcher tries.
#[test]
fn random_patterns_match_as_trying_every_way_does() {
    let mut random = Random(2);
    let (mut matched, mut compared) = (0, 0);
    let rounds = if cfg!(miri) { 200 } else { 100_000 };
    for _ in 0..rounds {
        let mut tree = Tree::random(&mut random, 4);
        let mut pattern = String::new();
        tree.write(&mut 0, &mut pattern);
        let regexp = Regexp::new(&pattern).expect("a right pattern");
        let text = random.bytes(b"aabbcc\n", 6);
        let (found, expected) = (regexp.find(&text), tree.find(&text));
        let shown = String::from_utf8_lossy(&text);
        let range = |found: Option<Match>| found.map(|found| found.range());
        assert_eq!(range(found), range(expected), "{pattern} on {shown:?}");
        if !tree.has_empty_rounds() {
            assert_eq!(show(found), show(expected), "{pattern} on {shown:?}");
            compared += usize::from(expected.is_some());
        }
        matched += usize::from(expected.is_some());
    }
    assert!(matched > rounds / 4 && matched < rounds, "{matched}");
    assert!(compared > rounds / 4, "{compared}");
}

#[test]
fn backward_searches_match_as_trying_every_way_does() {
    let mut random = Random(3);
    let mut matched = 0;
    let rounds = if cfg!(miri) { 200 } else { 100_000 };
    for _ in 0..rounds {
        let mut tree = Tree::random(&mut random, 4);
        let mut pattern = String::new();
        tree.write(&mut 0, &mut pattern);
        let regexp = Backward::new(&pattern).expect("a right pattern");
        let text = random.bytes(b"aabbcc\n", 6);
        let end = random.below(text.len() + 1);
        let found = regexp.find_before(&text, end);
        for range in (1..=MAX_GROUPS).filter_map(|n| found?.group(n)) {
            assert!(range.start <= range.end && range.end <= end);
        }
        let expected = tree.find_before(&text, end);
        let shown = String::from_utf8_lossy(&text);
        assert_eq!(found.map(|found| found.range()), expected, "{pattern} on {shown:?} to {end}");
        matched += usize::from(expected.is_some());
    }
    assert!(matched > rounds / 4 && matched < rounds, "{matched}");
}

#[test]
fn a_backward_search_finds_what_ends_last() {
    let text = "ab aab\nb é b".as_bytes();
    for (pattern, end, want) in [
        ("a*b", 13, Some(12..13)),
        ("a*b", 12, Some(7..8)),
        ("a*b", 7, Some(3..6)),
        ("a+b", 13, Some(3..6)),
        ("^b", 13, Some(7..8)),
        ("b$", 13, Some(12..13)),
        ("b$", 12, Some(5..6)),
        ("^", 13, Some(7..7)),
        ("b\\nb", 13, Some(5..8)),
        ("é", 13, Some(9..11)),
        ("é|b.", 11, Some(9..11)),
        ("x", 13, None),
        ("b", 14, None),
    ] {
        let found = Backward::new(pattern).unwrap().find_before(text, end);
        assert_eq!(found.map(|found| found.range()), want, "{pattern} to {end}");
    }
    let found = Backward::new("(a+)(b)").unwrap().find_before(text, 13).unwrap();
    assert_eq!((found.group(1), found.group(2)), (Some(3..5), Some(5..6)));
}

/// Read from its end, a text has the same characters as from its start.
#[test]
fn characters_are_the_same_from_both_ends() {
    let mut random = Random(4);
    for _ in 0..if cfg!(miri) { 300 } else { 100_000 } {
        let text = random.bytes(b"a\n\xc3\xa9\xe2\x82\xac\xf0\x9d\x84\x9e\xff\x80", 10);
        let (mut forward, mut at) = (Vec::new(), 0);
        while let Some((rune, len)) = decode(&text[at..]) {
            forward.push((rune, len));
            at += len;
        }
        let mut backward = Vec::new();
        while let Some((rune, len)) = rune::decode_last(&text[..at]) {
            backward.insert(0, (rune, len));
            at -= len;
        }
        assert_eq!(backward, forward, "{text:x?}");
    }
}

/// What is passed over fast has no match, whatever is in the text and wherever the search
/// starts, also when there are more states than are kept.
#[test]
fn passing_over_text_changes_no_match() {
    let mut random = Random(5);
    let bytes = "ab\n\0é€\u{10ffff}\u{e8}".as_bytes();
    let many = "(a|b|é)*a".to_string() + &"(a|b|[^a])".repeat(8);
    let mut found = 0;
    for round in 0..if cfg!(miri) { 200 } else { 60_000 } {
        let mut pattern = random.bytes(b"ab.\n*+?[]()|\\^$-\xc3\xa9\xff", 9);
        if round % 50 == 0 {
            pattern = many.clone().into_bytes();
        }
        let most = if round % 50 == 0 { 300 } else { 20 };
        let mut text = random.bytes(bytes, most);
        text.extend_from_slice(&random.bytes(b"ab\xff\xa9", 5));
        let mut starts: Vec<_> = (0..=text.len()).collect();
        let mut at = 0;
        starts.retain(|&start| {
            while at < start {
                at += decode(&text[at..]).unwrap().1;
            }
            at == start
        });
        let start = starts[random.below(starts.len())];
        let (Ok(forward), Ok(backward)) = (Regexp::new(&pattern), Backward::new(&pattern)) else {
            continue;
        };
        for regexp in [&forward, &backward.0] {
            let slow = regexp
                .machine
                .borrow_mut()
                .run(&regexp.program, &text, start, &mut { u64::MAX })
                .unwrap();
            assert_eq!(regexp.find_at(&text, start), slow, "{pattern:?} on {text:?} from {start}");
            found += usize::from(slow.is_some());
        }
    }
    assert!(found > 100, "{found}");
}

/// A match in a part of a text is as if each way were tried that ends in it, with the lines of
/// the whole text.
#[test]
fn a_search_in_a_part_sees_what_is_around_it() {
    let mut random = Random(6);
    let (mut matched, mut cut) = (0, 0);
    for _ in 0..if cfg!(miri) { 200 } else { 100_000 } {
        let mut tree = Tree::random(&mut random, 3);
        let mut pattern = String::new();
        tree.write(&mut 0, &mut pattern);
        let regexp = Regexp::new(&pattern).expect("a right pattern");
        let text = random.bytes(b"aabbc\n", 8);
        for _ in 0..3 {
            let [a, b] = [(); 2].map(|()| random.below(text.len() + 1));
            let part = a.min(b)..a.max(b);
            let want = part.clone().chain([part.end]).find_map(|start| {
                let mut best = None;
                tree.each_way(&text, start, &mut [UNSET; SLOTS], &mut |end, _| {
                    best = best.max(Some(end).filter(|&end| end <= part.end));
                });
                best.map(|end| start..end)
            });
            let found = regexp.find_in(&text, part.clone(), &mut { u64::MAX }).unwrap();
            let shown = String::from_utf8_lossy(&text);
            assert_eq!(
                found.map(|found| found.range()),
                want,
                "{pattern} on {shown:?} in {part:?}"
            );
            matched += usize::from(want.is_some());
            cut += usize::from(
                pattern.contains('$') && text.get(part.end).is_some_and(|&b| b != b'\n'),
            );
        }
    }
    assert!(cfg!(miri) || matched > 50_000 && cut > 10_000, "{matched} {cut}");
}

/// A search does the same within enough work, takes what it did from that, and fails with less.
/// The first one costs more, as it finds out what follows each state.
#[test]
fn a_search_has_only_the_work_it_is_given() {
    let text = "ab ".repeat(100) + "abc";
    let large = "(a|b)?".repeat(80) + "c";
    for pattern in ["c", "(a|b)+c", large.as_str(), "x*"] {
        let (forward, backward) = (Regexp::new(pattern).unwrap(), Backward::new(pattern).unwrap());
        forward.find(text.as_bytes());
        let mut left = u64::MAX;
        let found = forward.find_within(text.as_bytes(), 0, &mut left).unwrap();
        assert_eq!(found, forward.find(text.as_bytes()));
        let cost = u64::MAX - left;
        let mut work = cost;
        assert_eq!(forward.find_within(text.as_bytes(), 0, &mut work), Ok(found));
        assert_eq!(work, 0);
        let within = forward.find_within(text.as_bytes(), 0, &mut { cost - 1 });
        assert_eq!(within, Err(Error::TooSlow), "{pattern}");
        assert_eq!(backward.find_within(text.as_bytes(), 0, &mut 0), Err(Error::TooSlow));
        assert_eq!(forward.find(text.as_bytes()), found);
    }
}

/// What follows a state is forgotten with it when there are more than the table has room for.
#[test]
fn a_full_table_is_begun_again() {
    let mut random = Random(6);
    let pattern = "(a|b)*a".to_string() + &"(a|b)".repeat(8) + "c";
    let regexp = Regexp::new(pattern).unwrap();
    let mut found = 0;
    let rounds = if cfg!(miri) { 3 } else { 300 };
    for _ in 0..rounds {
        let mut text = random.bytes(b"ab", 2000);
        for _ in 0..random.below(4) {
            text.push(b'c');
            text.extend_from_slice(&random.bytes(b"ab", 200));
        }
        let slow =
            regexp.machine.borrow_mut().run(&regexp.program, &text, 0, &mut { u64::MAX }).unwrap();
        assert_eq!(regexp.find(&text), slow);
        found += usize::from(slow.is_some());
    }
    assert!(cfg!(miri) || (found > 0 && found < rounds), "{found}");
}

#[test]
#[ignore = "measures, in a release build"]
fn speed() {
    let line = "The quick brown fox jumps over the lazy d\u{f6}g (once), and\n";
    let text = line.repeat(10_000_000 / line.len()).into_bytes();
    let many = "(a|b| )*o".to_string() + &"[a-z ]".repeat(9) + "Z";
    for pattern in ["dodo", "[a-z]+ing", ".*dodo.*", "(fox|dog)s", "^$", "ö.*Z", &many] {
        let (forward, backward) = (Regexp::new(pattern).unwrap(), Backward::new(pattern).unwrap());
        let start = std::time::Instant::now();
        assert!(forward.find(&text).is_none_or(|found| found.start() == text.len()));
        let middle = start.elapsed();
        assert!(backward.find_before(&text, text.len() - 1).is_none());
        let shown = &pattern[..pattern.len().min(20)];
        std::println!("{shown}: {middle:?}, backward {:?}", start.elapsed() - middle);
    }
}
