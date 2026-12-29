//! The script behind the right button, with commands that say what they were given.

use super::*;

const SCRIPT: &str = include_str!("../../../../../user/archive/rc/bin/winmenu");

const COMMANDS: &str = "fn mount {args $* >/tmp/mounted}
fn menu {args $* >/tmp/shown; cat /tmp/chosen}
fn echo {args $* >>/tmp/said; builtin echo $*}
";

/// What the script made of a choice.
#[derive(Debug, PartialEq, Default)]
struct Done {
    shown: String,
    /// What was said, and the file that has it.
    said: String,
    to: Vec<String>,
    /// The arguments of `window`.
    window: String,
}

/// Do as [`choose_with`] does, with a `window` that works.
#[track_caller]
fn choose(hidden: &str, chosen: &str, answer: &str) -> Done {
    choose_with("", hidden, chosen, answer)
}

/// Do as [`choose_with`] does, with the same answer to each question.
#[track_caller]
fn choose_with(more: &str, hidden: &str, chosen: &str, answer: &str) -> Done {
    answer_each(more, hidden, chosen, [answer; 3])
}

/// Run the script, with the functions `more`, with the list `hidden`, a user who chooses `chosen`, and questions that are
/// answered with `answers`, those to `sweep`, `pick` and `drag`.  It must print no error and leave its name space as it was.
#[track_caller]
fn answer_each(more: &str, hidden: &str, chosen: &str, answers: [&str; 3]) -> Done {
    let mut fake = Fake::new(&[]);
    let directories = ["/mnt/", "/mnt/3/", "/mnt/17/"].map(|path| (path, "", false));
    let texts = [("/tmp/chosen", chosen), ("/mnt/hidden", hidden)];
    let questions = ["/mnt/sweep", "/mnt/pick", "/mnt/drag"].into_iter().zip(answers);
    let texts = texts.into_iter().chain(questions).map(|(path, text)| (path, text, false));
    for (path, text, is_program) in
        directories.into_iter().chain(texts).chain([("/bin/window", "", true)])
    {
        fake.files.insert(path.to_string(), (text.into(), is_program));
    }
    let (window, errors, _) = outcome(&mut fake, &["-c", &[COMMANDS, more, SCRIPT].concat()]);
    assert_eq!(errors, "");
    let text = |path: &str| {
        let bytes = fake.files.get(path).map_or(&[][..], |file| &file.0);
        String::from_utf8_lossy(bytes).into_owned()
    };
    assert_eq!(text("/tmp/mounted"), "</srv/wsys></mnt>\n");
    let is_told = |path: &&String| path.ends_with("/wctl");
    let to = fake.files.keys().filter(is_told).cloned().collect();
    Done { shown: text("/tmp/shown"), said: text("/tmp/said"), to, window }
}

#[test]
fn the_menu_has_the_hidden_windows_with_their_numbers() {
    let done = choose("3 rc\n17 two  words\n20 rc\n21 \n22 $x `{y} *\n", "", "3\n");
    let shown =
        "<New><Delete><Resize><Move><Hide><3 rc><17 two  words><20 rc><21 ><22 $x `{y} *>\n";
    assert_eq!(done, Done { shown: shown.into(), ..Done::default() });
}

#[test]
fn each_entry_asks_and_does_its_part() {
    let shown = String::from("<New><Delete><Resize><Move><Hide>\n");
    let nothing = Done { shown, ..Done::default() };
    let done = choose("", "New\n", "10 20 300 400\n");
    assert_eq!(done.window, "<-r><10><20><300><400>\n");
    assert_eq!(Done { window: String::new(), ..done }, nothing);
    assert_eq!(choose("", "Move\n", "3\n"), nothing);
    for (chosen, said) in [("Delete\n", "<delete>\n"), ("Hide\n", "<hide>\n")] {
        let done = choose("", chosen, "17\n");
        assert_eq!((&*done.said, &done.to[..]), (said, &["/mnt/17/wctl".to_string()][..]));
        assert_eq!(done.window, "");
    }
    for chosen in ["New\n", "Move\n", "Delete\n", "Hide\n", "Resize\n"] {
        assert_eq!(choose("", chosen, ""), nothing, "{chosen} without an answer");
    }
}

#[test]
fn a_resize_asks_for_the_window_and_then_for_the_place() {
    let done = answer_each("", "", "Resize\n", ["10 20 300 400\n", "17\n", ""]);
    assert_eq!(done.said, "<resize><10><20><300><400>\n");
    assert_eq!(done.to, ["/mnt/17/wctl"]);
    assert_eq!((&*done.window, &*done.shown), ("", "<New><Delete><Resize><Move><Hide>\n"));
    for answers in [["10 20 300 400\n", "", ""], ["", "17\n", ""]] {
        let done = answer_each("", "", "Resize\n", answers);
        assert_eq!((&*done.said, done.to.len(), &*done.window), ("", 0, ""), "{answers:?}");
    }
    let inherited = "place=(1 2 3 4)\n";
    let done = answer_each(inherited, "", "Resize\n", ["10 20 300 400\n", "", ""]);
    assert_eq!((&*done.said, done.to.len()), ("", 0), "a place of the environment is used");
    let refuse = "fn echo {args $* >>/tmp/said; false}\n";
    let done = answer_each(refuse, "", "Resize\n", ["1 2 3 4\n", "17\n", ""]);
    assert_eq!(done.shown, "<Resize: false>\n");
}

#[test]
fn an_error_of_a_new_window_is_shown() {
    let refuse = "fn window {args $* >/tmp/window; false}\n";
    let done = choose_with(refuse, "", "New\n", "10 20 300 400\n");
    assert_eq!(done.shown, "<New: false>\n");
}

#[test]
fn a_hidden_window_comes_back_by_its_number() {
    for chosen in ["3 rc\n", "3 \n", "3 17 New\n", "3 Delete\n"] {
        let done = choose("3 rc\n17 rc\n", chosen, "17\n");
        assert_eq!(done.said, "<unhide>\n<top>\n<current>\n", "{chosen}");
        assert_eq!(done.to, ["/mnt/3/wctl"], "{chosen}");
        assert_eq!(done.window, "");
    }
}
