//! What button 3 and `Look` do with files in memory.

use super::*;
use crate::editor::Side;

impl User {
    /// Click button 3 at the start of the last `word` of a text.
    fn click(&mut self, text: TextId, word: &str) {
        let at = self.text(text).rfind(word).unwrap();
        let (x, y) = self.session.editor.spot(text, at).unwrap().unwrap();
        for buttons in [0, 4, 0] {
            self.session.mouse(Pointer { x: x + 1, y: y + 1, buttons, ms: 0 }, &mut self.disk);
        }
    }

    /// Have a window say `text`, and click `word` in it.
    fn click_in(&mut self, id: WindowId, text: &str, word: &str) {
        self.edit(id, text);
        self.session.editor.select(TextId::Body(id), 0..0).unwrap();
        self.click(TextId::Body(id), word);
    }

    fn selected(&mut self, id: WindowId) -> Range<usize> {
        self.session.editor.selection(TextId::Body(id)).unwrap()
    }

    pub fn holder(&mut self, name: &str) -> WindowId {
        let ids: Vec<_> = self.session.editor.windows().collect();
        ids.into_iter().find(|&id| self.name(id) == name).unwrap()
    }
}

const POEM: &str = "one two\ntwo three\nthree one\n";

#[test]
fn a_line_of_grep_opens_the_file_there() {
    let mut user = User::new(&[("/d/a.rs", POEM), ("/d/s/", "")]);
    let id = user.session.editor.open(b"/d/+Errors", vec![], Side::Right).unwrap();
    user.click_in(id, "a.rs:2: two three\n", "rs:2");
    let a = user.holder("/d/a.rs");
    assert_eq!(user.selected(a), 8..18);
    for (said, word, want) in [
        ("see a.rs:3.", "a.rs", 18..28),
        ("a.rs:3:7: error", "rs", 24..24),
        ("a.rs:3:99: error", ":99", 27..27),
        ("(a.rs:$)", "a.rs", 28..28),
        ("a.rs:/three/", "three", 12..17),
        ("a.rs:#4,1", "#4", 4..8),
        ("a.rs:2-3: x", "2-3", 8..28),
        ("a.rs:2.5-2.9: x", "a.rs", 12..12),
        ("a.rs:1,2", "1,2", 0..18),
        ("a.rs", "rs", 0..18),
        ("a.rs:2x", "a.rs", 0..18),
    ] {
        user.click_in(id, said, word);
        assert_eq!(user.selected(a), want, "{said}");
    }
    assert_eq!((user.names().len(), user.body(id)), (2, "a.rs:2x".into()));
}

#[test]
fn a_place_that_is_not_there_is_told_of_and_the_file_is_shown() {
    for (said, want) in [
        ("a.rs:9", "/d/a.rs:9: no such line\n"),
        ("a.rs:#99", "/d/a.rs:#99: no such character\n"),
        ("a.rs:/four/", "/d/a.rs:/four/: no match\n"),
        ("a.rs:2-9", "/d/a.rs:9: no such line\n"),
        ("a.rs:/(/", "/d/a.rs:/(/: unmatched (\n"),
        ("a.rs:3,1", "/d/a.rs:3,1: the second place is before the first\n"),
    ] {
        let mut user = User::new(&[("/d/a.rs", POEM), ("/d/f", "")]);
        let id = user.open("f");
        user.click_in(id, said, "rs");
        let a = user.holder("/d/a.rs");
        assert_eq!((user.selected(a), user.errors("/d").as_str()), (0..0, want));
    }
}

/// What is no address makes the whole a text to be searched for, even if there is such a file.
#[test]
fn a_sweep_without_an_address_is_searched_for() {
    let (mut user, id) = User::with_file("s:foo s:foo");
    user.disk.put("/d/s/", 0o755, b"");
    let body = TextId::Body(id);
    let [from, to] = [0, 5].map(|at| user.session.editor.spot(body, at).unwrap().unwrap());
    for ((x, y), buttons) in [(from, 0), (from, 4), (to, 4), (to, 0)] {
        user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
    }
    assert_eq!((user.selected(id), user.names().len()), (6..11, 1));
}

#[test]
fn a_place_in_the_window_itself_has_no_name() {
    let (mut user, id) = User::with_file(POEM);
    let tag = TextId::Tag(id);
    let len = user.text(tag).len();
    user.session.editor.change(tag, len..len, b":2 :/one/ :9").unwrap();
    user.click(tag, ":2");
    assert_eq!(user.selected(id), 8..18);
    user.click(tag, "one");
    assert_eq!(user.selected(id), 24..27);
    user.click(tag, "one");
    assert_eq!(user.selected(id), 0..3);
    user.click(tag, "9");
    assert_eq!((user.selected(id), user.errors("/d").as_str()), (0..3, ":9: no such line\n"));
}

/// What is selected is taken as it is, whatever is around it.
#[test]
fn a_click_in_the_selection_takes_that() {
    let mut user = User::new(&[("/d/a.rs", POEM), ("/d/f", "a.rs:2 rs\n")]);
    let id = user.open("f");
    user.session.editor.select(TextId::Body(id), 2..4).unwrap();
    user.click(TextId::Body(id), "rs:");
    assert_eq!((user.selected(id), user.names().len()), (7..9, 1));
    user.click(TextId::Body(id), "rs:");
    assert_eq!(user.names().len(), 2);
}

/// The first click goes to the next place, wherever the selection was, and the ones after it go
/// on from there, at the same spot or at another of the same word.
#[test]
fn a_word_in_a_body_is_searched_from_its_end_on() {
    let (mut user, id) = User::with_file("two one two. two\n");
    let body = TextId::Body(id);
    let mut places = vec![];
    for at in [0, 0, 0, 0, 13, 8] {
        let (x, y) = user.session.editor.spot(body, at).unwrap().unwrap();
        for buttons in [0, 4, 0] {
            user.session.mouse(Pointer { x: x + 1, y, buttons, ms: 0 }, &mut user.disk);
        }
        places.push(user.selected(id).start);
    }
    assert_eq!(places, [8, 13, 0, 8, 13, 0]);
    user.session.editor.select(body, 4..7).unwrap();
    user.click(body, "two.");
    assert_eq!(user.selected(id), 13..16);
    user.click(body, "one");
    assert_eq!(user.selected(id), 4..7);
    user.click(TextId::Tag(id), "Snarf");
    assert_eq!((user.selected(id), user.errors("/d").as_str()), (4..7, ""));
}

#[test]
fn a_word_in_a_tag_is_searched_from_the_selection_on() {
    let (mut user, id) = User::with_file("two one two. two\n");
    let tag = TextId::Tag(id);
    let len = user.text(tag).len();
    user.session.editor.change(tag, len..len, b"two").unwrap();
    for want in [0..3, 8..11, 13..16, 0..3] {
        user.click(tag, "two");
        assert_eq!(user.selected(id), want);
    }
}

/// What is swept in a body is no selection, and the search starts at its end all the same.
#[test]
fn a_sweep_in_a_body_is_searched_from_its_end_on() {
    let (mut user, id) = User::with_file("a b a b a b\n");
    let body = TextId::Body(id);
    let [from, to] = [4, 7].map(|at| user.session.editor.spot(body, at).unwrap().unwrap());
    for ((x, y), buttons) in [(from, 0), (from, 4), (to, 4), (to, 0)] {
        user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
    }
    assert_eq!(user.selected(id), 8..11);
    for ((x, y), buttons) in [(from, 0), (from, 4), (to, 4), (to, 0)] {
        user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
    }
    assert_eq!(user.selected(id), 0..3);
}

#[test]
fn a_sentence_does_not_keep_a_word_or_a_name() {
    let mut user = User::new(&[("/d/a.rs", POEM), ("/d/x.", ""), ("/d/f", "")]);
    let id = user.open("f");
    user.click_in(id, "word. a word->b\n", "word.");
    assert_eq!(user.selected(id), 8..12);
    user.click_in(id, "It is in a.rs.", "a.rs");
    user.click_in(id, "It is in x.", "x");
    let mut names = user.names();
    names.sort_unstable();
    assert_eq!(names, ["/d/a.rs", "/d/f", "/d/x."]);
}

#[test]
fn a_sweep_is_searched_for_with_its_blanks() {
    let (mut user, id) = User::with_file("a b\nab\n b\nx b\n");
    let tag = TextId::Tag(id);
    let len = user.text(tag).len();
    user.session.editor.change(tag, len..len, b"x b |").unwrap();
    let [from, to] =
        [len + 1, len + 3].map(|at| user.session.editor.spot(tag, at).unwrap().unwrap());
    for ((x, y), buttons) in [(from, 0), (from, 4), (to, 4), (to, 0)] {
        user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
    }
    assert_eq!(user.selected(id), 1..3);
    user.edit(id, "a::b(c) a::b");
    user.session.editor.select(TextId::Body(id), 0..4).unwrap();
    user.click(TextId::Body(id), "a::b(");
    assert_eq!(user.selected(id), 8..12);
}

#[test]
fn a_window_is_shown_without_a_file() {
    let (mut user, id) = User::with_file("");
    user.session.say("/d", "hello\n");
    user.open("new");
    user.disk.asked.clear();
    user.click_in(id, "+Errors new", "Errors");
    user.click_in(id, "+Errors new:1", "new");
    assert_eq!((user.disk.asked.len(), user.names().len()), (0, 3));
}

/// Two names at most are asked for, each once, and once more the one that is opened.
#[test]
fn a_click_asks_for_two_files_at_most() {
    let said =
        ["word", "word.", "word:12", "x word:12.", "12:30", "a:/b/", "word-", "a::b", "...", ""];
    for (said, there) in said.iter().flat_map(|said| [(said, ""), (said, "word"), (said, "12")]) {
        for at in 0..=said.len() {
            let (mut user, id) = User::with_file(said);
            user.disk.put(&format!("/d/{there}"), 0o644, b"x\n");
            user.disk.asked.clear();
            let (x, y) = user.session.editor.spot(TextId::Body(id), at).unwrap().unwrap();
            for buttons in [0, 4, 0] {
                user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
            }
            let is_opened = user.names().iter().any(|name| *name == format!("/d/{there}"));
            let asked = std::mem::take(&mut user.disk.asked);
            let mut names = asked.clone();
            names.sort_unstable();
            names.dedup();
            assert!(names.len() <= 2, "{said} at {at}: {asked:?}");
            assert_eq!(
                asked.len(),
                names.len() + usize::from(is_opened),
                "{said} at {at}: {asked:?}"
            );
        }
    }
}

#[test]
fn look_searches_for_its_argument_or_the_selection() {
    let (mut user, id) = User::with_file("two (one) two = two\n");
    let body = TextId::Body(id);
    user.run(id, "Look two");
    assert_eq!(user.selected(id), 0..3);
    user.sweep_word(TextId::Tag(id), "Look");
    assert_eq!(user.selected(id), 10..13);
    user.sweep_word(TextId::Tag(id), "Look");
    assert_eq!(user.selected(id), 16..19);
    user.run(id, "Look  (one) two ");
    assert_eq!(user.selected(id), 4..13);
    user.run(id, "Look four");
    assert_eq!((user.selected(id), user.errors("/d").as_str()), (4..13, ""));
    user.session.editor.select(body, 0..0).unwrap();
    user.run(id, "Look");
    assert_eq!(user.selected(id), 0..0);
    let piece = |bytes: &[u8]| crate::Piece { bytes: bytes.to_vec(), text: body, range: 0..0 };
    let found = user.session.look_for(id, &piece(b"Look"), Some(&piece(b" = ")));
    assert!(found.is_ok());
    assert_eq!(user.selected(id), 13..16);
    user.session.editor.close(id).unwrap();
    let column = user.session.editor.desk.columns.get(0).id;
    let screen = TextId::Column(column);
    user.session.editor.change(screen, 0..0, b"Look x ").unwrap();
    user.sweep_word(screen, "Look x");
    assert_eq!(user.errors("/d"), "Look: no window\n");
    user.click(screen, "x");
}

/// Click button 3 where the mouse was moved to.
fn click_again(user: &mut User) {
    let (x, y) = user.disk.pointed.take().unwrap();
    for buttons in [0, 4, 0] {
        user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
    }
}

impl User {
    /// The character of a body that the mouse was moved to.
    fn pointed(&mut self, id: WindowId) -> Option<usize> {
        let (x, y) = self.disk.pointed?;
        let mut pane = self.session.editor.desk.pane_mut(TextId::Body(id)).unwrap();
        let area = pane.area();
        let is_in = (area.left..area.right).contains(&x) && (area.top..area.bottom).contains(&y);
        is_in.then(|| pane.place(x, y))
    }
}

/// The mouse goes to a word that is out of sight at first, and from there to the next one.
#[test]
fn the_mouse_goes_to_what_was_found() {
    let rows = |count| "row\n".repeat(count);
    let text = format!("a word\n{}\tword\n{}word", rows(200), rows(200));
    let (mut user, id) = User::with_file(&text);
    let places: Vec<usize> = text.match_indices("word").map(|(at, _)| at).collect();
    user.session.editor.select(TextId::Body(id), 0..0).unwrap();
    let (x, y) = user.session.editor.spot(TextId::Body(id), places[0]).unwrap().unwrap();
    user.disk.pointed = Some((x + 1, y + 1));
    for at in [places[1], places[2], places[0], places[1]] {
        click_again(&mut user);
        assert_eq!((user.selected(id), user.pointed(id)), (at..at + 4, Some(at)));
    }
}

/// In a new window, one that is there, one that was scrolled, and one without a character.
#[test]
fn the_mouse_goes_to_the_file_that_is_shown() {
    let long = "row\n".repeat(300);
    let mut user = User::new(&[("/d/long", &long), ("/d/empty", "")]);
    let id = user.session.editor.open(b"/d/+Errors", vec![], Side::Right).unwrap();
    for (said, at) in [("long:200", 796), ("long:7:3", 26), ("long", 26), ("long:$", 1200)] {
        user.click_in(id, said, "long");
        let shown = user.holder("/d/long");
        assert_eq!(user.pointed(shown), Some(at), "{said}");
    }
    let shown = user.holder("/d/long");
    user.session.editor.show(TextId::Body(shown), 0).unwrap();
    user.click_in(id, "long", "long");
    assert_eq!(user.pointed(shown), Some(0));
    user.click_in(id, "empty", "empty");
    let empty = user.holder("/d/empty");
    assert_eq!(user.pointed(empty), Some(0));
}

/// It stays when nothing is found, when there is an error, and after a command.
#[test]
fn the_mouse_stays_when_there_is_nothing_to_go_to() {
    let mut user = User::new(&[("/d/a.rs", POEM), ("/d/f", "")]);
    let id = user.open("f");
    user.click_in(id, "word", "word");
    assert_eq!((user.pointed(id), user.disk.pointed.take().is_some()), (Some(0), true));
    user.click_in(id, "a.rs:9", "a.rs");
    user.edit(id, "one two one");
    user.click(TextId::Tag(id), "Look");
    user.run(id, "Look one");
    assert_eq!(user.disk.pointed, None);
}

/// Whatever is clicked, the texts, the tag and what was cut stay as they are, and no file is
/// changed.
#[test]
fn random_clicks_change_no_text() {
    let mut random = crate::tests::Random::new(31);
    let parts =
        ["a", "b.c", ":", "2", "/a/", "?b?", ".", " ", "\n", "(", ")", ",", "é", "$", "s/", "-"];
    for _ in 0..400 {
        let said: String =
            (0..random.below(20)).map(|_| parts[random.below(parts.len())]).collect();
        let files = [("/d/f", said.as_str()), ("/d/a", "a\nb\n"), ("/d/b.c", ""), ("/d/s/", "")];
        let mut user = User::new(&files);
        let id = user.open("f");
        user.session.editor.set_snarf(b"cut".to_vec());
        let tag = user.text(TextId::Tag(id));
        for _ in 0..8 {
            let (x, y) = (random.below(1600) as i32, random.below(900) as i32);
            let (x, y) = if random.below(4) > 0 { (x % 250, 40 + y % 100) } else { (x, y) };
            let to = if random.below(3) == 0 { x + 60 } else { x };
            user.disk.pointed = None;
            for (x, buttons) in [(x, 0), (x, 4), (to, 4), (to, 0)] {
                user.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut user.disk);
            }
            let ids: Vec<_> = user.session.editor.windows().collect();
            let is_there = ids.into_iter().any(|id| {
                let start = user.selected(id).start;
                let seen = user.session.editor.spot(TextId::Body(id), start).unwrap();
                user.pointed(id).is_some_and(|at| at == start || seen.is_none())
            });
            assert_eq!(is_there, user.disk.pointed.is_some(), "{said:?}");
            assert_eq!(user.body(id), said);
            assert_eq!(user.text(TextId::Tag(id)), tag);
            assert_eq!(user.session.editor.snarf(), b"cut");
            let is_look = |act: &String| act.starts_with("read ") || act.starts_with("list ");
            assert!(user.disk.done.iter().all(is_look), "{:?}", user.disk.done);
        }
    }
}
