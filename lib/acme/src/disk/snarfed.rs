//! What is cut in the editor and in other programs.

use super::*;

const TOO_LARGE: &str =
    "/dev/snarf: too much text for snarf; what was cut can be pasted only in acme\n";

impl User {
    /// With one window for `/d/f`, and a place for what is cut, which has `snarf`.
    fn with_snarf(text: &str, snarf: &str) -> (User, WindowId) {
        let (mut user, id) = User::with_file(text);
        user.disk.snarf = Some(snarf.into());
        user.disk.snarf_max = 8;
        (user, id)
    }

    fn select(&mut self, id: WindowId, range: Range<usize>) {
        self.session.editor.select(TextId::Body(id), range).unwrap();
    }

    /// Run a command for the selection of the window, by a tag of which it is not a part.
    fn run_there(&mut self, command: &str) {
        let top = TextId::Screen;
        let end = self.text(top).len();
        self.session.editor.change(top, end..end, command.as_bytes()).unwrap();
        self.sweep_word(top, command);
        self.session.editor.change(top, end..end + command.len(), b"").unwrap();
    }

    /// Press Escape with the mouse in the body.
    fn cut_by_key(&mut self, id: WindowId) {
        let (x, y) = self.session.editor.spot(TextId::Body(id), 0).unwrap().unwrap();
        self.session.mouse(Pointer { x, y, buttons: 0, ms: 0 }, &mut self.disk);
        self.session.key(Key::Typed('\u{1b}'));
    }

    fn shared(&self) -> String {
        String::from_utf8(self.disk.snarf.clone().unwrap()).unwrap()
    }

    /// Press button 1 at the start of the body, and add the others one after another.
    fn chord(&mut self, id: WindowId, added: &[u32]) {
        let (x, y) = self.session.editor.spot(TextId::Body(id), 0).unwrap().unwrap();
        for buttons in [0, 1].into_iter().chain(added.iter().copied()).chain([1, 0]) {
            self.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut self.disk);
        }
    }
}

#[test]
fn what_is_cut_goes_to_the_others() {
    let (mut user, id) = User::with_snarf("one two\n", "");
    user.select(id, 0..3);
    user.run_there("Snarf");
    user.session.share_snarf(&mut user.disk);
    assert_eq!(user.shared().as_str(), "one");
    user.select(id, 3..7);
    user.run_there("Cut");
    user.session.share_snarf(&mut user.disk);
    assert_eq!((user.shared().as_str(), user.body(id).as_str()), (" two", "one\n"));
    user.disk.snarf = Some(b"theirs".to_vec());
    user.session.share_snarf(&mut user.disk);
    assert_eq!(user.shared().as_str(), "theirs");
    user.select(id, 0..1);
    user.cut_by_key(id);
    user.session.share_snarf(&mut user.disk);
    assert_eq!((user.shared().as_str(), user.errors("/d").as_str()), ("o", ""));
}

#[test]
fn what_others_cut_is_pasted() {
    let (mut user, id) = User::with_snarf("one\n", "theirs");
    user.select(id, 0..3);
    user.run_there("Paste");
    assert_eq!(user.body(id), "theirs\n");
    user.disk.snarf = Some(b"2 ".to_vec());
    user.chord(id, &[5]);
    assert_eq!(user.body(id), "2 theirs\n");
    user.chord(id, &[5, 1, 3]);
    assert_eq!((user.body(id).as_str(), user.shared().as_str()), ("2 theirs\n", "2 "));
}

/// What a key cut just now is newer than what the others have, and is not pasted from there.
#[test]
fn a_paste_after_a_cut_has_that() {
    let (mut user, id) = User::with_snarf("one two\n", "old");
    user.select(id, 0..4);
    user.cut_by_key(id);
    user.run_there("Paste");
    assert_eq!((user.body(id).as_str(), user.shared().as_str()), ("one two\n", "one "));
}

/// No older text and no part of it is pasted for one that the others can't have.
#[test]
fn a_text_that_is_too_large_is_pasted_here_and_nowhere_else() {
    let (mut user, id) = User::with_snarf("one two three\n", "old");
    user.select(id, 0..14);
    user.run_there("Cut");
    user.session.share_snarf(&mut user.disk);
    assert_eq!((user.shared().as_str(), user.errors("/d").as_str()), ("", TOO_LARGE));
    user.session.share_snarf(&mut user.disk);
    user.run_there("Paste");
    assert_eq!((user.body(id).as_str(), user.errors("/d").as_str()), ("one two three\n", ""));
    user.disk.snarf = Some(b"new".to_vec());
    user.run_there("Paste");
    assert_eq!(user.body(id), "new");
}

#[test]
fn a_place_that_cannot_be_opened_is_tried_again() {
    let (mut user, id) = User::with_snarf("one\n", "old");
    user.disk.snarf_fault = Some("disk error");
    user.select(id, 0..4);
    user.run_there("Cut");
    user.session.share_snarf(&mut user.disk);
    user.run_there("Paste");
    let said = "/dev/snarf: disk error; what was cut can be pasted only in acme\n";
    assert_eq!((user.body(id).as_str(), user.errors("/d").as_str()), ("one\n", said));
    user.disk.snarf_fault = None;
    user.session.share_snarf(&mut user.disk);
    assert_eq!(user.shared().as_str(), "one\n");
    user.disk.snarf_fault = Some("disk error");
    user.select(id, 0..0);
    user.run_there("Paste");
    let said = "/dev/snarf: disk error; what was cut in acme last is pasted\n";
    assert_eq!((user.body(id).as_str(), user.errors("/d").as_str()), ("one\none\n", said));
}

#[test]
fn without_a_place_the_editor_has_its_own() {
    let (mut user, id) = User::with_file("one\n");
    user.select(id, 0..3);
    user.run_there("Snarf");
    user.session.share_snarf(&mut user.disk);
    assert!(user.session.editor.new_snarf().is_none());
    user.select(id, 0..0);
    user.run_there("Paste");
    assert_eq!((user.body(id).as_str(), user.errors("/d").as_str()), ("oneone\n", ""));
}

/// Another program that had too much to share empties the place, and then what was cut here is old.
#[test]
fn an_empty_place_has_nothing_to_paste() {
    let (mut user, id) = User::with_snarf("one\n", "");
    user.select(id, 0..3);
    user.run_there("Snarf");
    user.session.share_snarf(&mut user.disk);
    user.disk.snarf = Some(vec![]);
    user.run_there("Paste");
    assert_eq!((user.body(id).as_str(), user.errors("/d").as_str()), ("one\n", ""));
}
