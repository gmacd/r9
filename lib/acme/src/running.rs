//! Programs in memory, and what commands do with them.

extern crate std;

use std::format;
use std::string::String;
use std::vec;
use std::vec::Vec;

use command::{Error as Reason, OwnedStat};
use input::{Key, Pointer};

use crate::commands::{Action, COLLECTED_MAX, ERRORS_LEFT, ERRORS_MAX, MOST};
use crate::editor::TextId::{self, Body, Screen, Tag};
use crate::editor::{Editor, Side, WindowId};
use crate::report::{OUTPUT_MAX, Report, Request};
use crate::session::{Files, Give, Session};
use crate::testalloc::with_allocations;

/// A system that has no files.
struct NoFiles;

const NONE: &str = "file does not exist";

impl Files for NoFiles {
    fn show(&mut self, _: &mut Editor) {}
    fn point(&mut self, _: i32, _: i32) {}
    fn snarf(&mut self) -> Result<Option<Vec<u8>>, Reason> {
        Ok(None)
    }
    fn set_snarf(&mut self, _: &[u8]) -> Result<(), Reason> {
        Err(NONE.into())
    }
    fn now(&mut self) -> u64 {
        0
    }
    fn stat(&mut self, _: &str) -> Result<OwnedStat, Reason> {
        Err(NONE.into())
    }
    fn read(&mut self, _: &str) -> Result<Vec<u8>, Reason> {
        Err(NONE.into())
    }
    fn list(
        &mut self,
        _: &str,
        _: &mut dyn FnMut(&str, bool) -> Result<(), Reason>,
    ) -> Result<(), Reason> {
        Err(NONE.into())
    }
    fn check_writable(&mut self, _: &str) -> Result<(), Reason> {
        Err(NONE.into())
    }
    fn write(&mut self, _: &str, _: u32, _: [&[u8]; 2]) -> Result<(), Reason> {
        Err(NONE.into())
    }
    fn pid(&mut self) -> u64 {
        1
    }
    fn start(&mut self, _: &str, _: &mut [u8]) -> Result<usize, Reason> {
        Err(NONE.into())
    }
    fn write_by(&mut self, _: &str, _: u32, _: &mut Give) -> Result<(), Reason> {
        Err(NONE.into())
    }
    fn set_mode(&mut self, _: &str, _: u32) -> Result<(), Reason> {
        Err(NONE.into())
    }
    fn replace(&mut self, _: &str, _: &str, _: u32) -> Result<(), Reason> {
        Err(NONE.into())
    }
    fn remove(&mut self, _: &str) -> Result<(), Reason> {
        Err(NONE.into())
    }
}

/// What a command was started with.
struct Started {
    id: u32,
    dir: String,
    command: String,
    variables: [String; 3],
    is_collected: bool,
    input: Option<String>,
}

/// A user with one window for `/w/f`, and an editor that was started in `/d`.
struct User {
    session: Session,
    window: WindowId,
}

impl User {
    fn new(text: &str) -> User {
        let mut editor = Editor::new(2).unwrap();
        editor.resize(1600, 900).unwrap();
        let window = editor.open(b"/w/f", text.as_bytes().to_vec(), Side::Active).unwrap();
        User { session: Session::new(editor, "/d".into()), window }
    }

    fn said(&mut self, text: TextId) -> String {
        let len = self.session.editor.text(text).unwrap().len();
        String::from_utf8(self.session.editor.bytes(text, 0..len).unwrap().to_vec()).unwrap()
    }

    fn body(&mut self) -> String {
        self.said(Body(self.window))
    }

    fn find(&mut self, name: &str) -> Option<WindowId> {
        let ids: Vec<_> = self.session.editor.windows().collect();
        ids.into_iter().find(|&id| self.session.editor.name(id) == Ok(name.as_bytes()))
    }

    /// What the window called `name` says, or nothing when there is none.
    fn window_said(&mut self, name: &str) -> String {
        self.find(name).map_or(String::new(), |id| self.said(Body(id)))
    }

    fn errors(&mut self) -> String {
        self.window_said("/w/+Errors")
    }

    /// Select the first `wanted` in the body.
    fn select(&mut self, wanted: &str) {
        let start = self.body().find(wanted).unwrap();
        self.session.editor.select(Body(self.window), start..start + wanted.len()).unwrap();
    }

    /// Hold these buttons at places of a text, one after the other, and return whether the program
    /// is to end.
    fn hold(&mut self, text: TextId, steps: &[(usize, u32)]) -> bool {
        steps.iter().fold(false, |is_end, &(at, buttons)| {
            let (x, y) = self.session.editor.spot(text, at).unwrap().unwrap();
            self.session.mouse(Pointer { x, y, buttons, ms: 0 }, &mut NoFiles) | is_end
        })
    }

    /// Sweep button 2 over a command that is written at the end of a text and taken away again,
    /// with a click of button 1 if it `has_argument`.
    fn sweep(&mut self, text: TextId, command: &str, has_argument: bool) -> bool {
        let start = self.said(text).len();
        let end = start + command.len();
        self.session.editor.change(text, start..start, command.as_bytes()).unwrap();
        let added = if has_argument { 3 } else { 2 };
        let steps = [(start, 0), (start, 2), (end, 2), (end, added), (end, 2), (end, 0)];
        let is_end = self.hold(text, &steps);
        let now = self.said(text);
        let start = now.rfind(command).unwrap();
        self.session.editor.change(text, start..start + command.len(), b"").unwrap();
        is_end
    }

    /// Run a command from the tag of the window.
    fn run(&mut self, command: &str) -> Started {
        self.sweep(Tag(self.window), command, false);
        self.started().expect("nothing was started")
    }

    fn started(&mut self) -> Option<Started> {
        let Action::Start { id, request } = self.session.next_action()? else { panic!("no start") };
        let request = Request::parse(id, &request[Request::HEAD..]).unwrap();
        let text = |bytes: &[u8]| String::from_utf8(bytes.to_vec()).unwrap();
        Some(Started {
            id,
            dir: request.dir.into(),
            command: request.command.into(),
            variables: [request.file, request.window, request.place].map(text),
            is_collected: request.is_collected,
            input: request.input.map(|input| text(&input.concat())),
        })
    }

    fn tell(&mut self, id: u32, reports: &[Report]) {
        reports.iter().for_each(|&report| self.session.take_report(id, report));
    }

    /// Have a command print this and end well.
    fn finish(&mut self, id: u32, output: &str) {
        for piece in output.as_bytes().chunks(OUTPUT_MAX) {
            self.tell(id, &[Report::Output(piece)]);
        }
        self.tell(id, &[Report::Ended(""), Report::Gone]);
    }

    fn undo(&mut self) {
        self.sweep(Tag(self.window), "Undo", false);
    }
}

#[test]
fn a_command_runs_in_the_directory_of_its_window() {
    let mut user = User::new("one two\n");
    let started = user.run("ls -l");
    assert_eq!((started.dir.as_str(), started.command.as_str()), ("/w", "ls -l"));
    assert_eq!((started.input, started.is_collected), (None, false));
    let number = format!("{}", user.window.0);
    assert_eq!(started.variables, ["/w/f", &number, ""]);
    user.sweep(Screen, "date", false);
    let started = user.started().unwrap();
    assert_eq!((started.dir.as_str(), started.command.as_str()), ("/d", "date"));
    assert_eq!(started.variables, ["", "", ""]);
    let dir = user.session.editor.open(b"/x/", vec![], Side::Active).unwrap();
    user.sweep(Tag(dir), "pwd", false);
    assert_eq!(user.started().unwrap().dir, "/x");
    assert_eq!(user.errors(), "");
}

#[test]
fn an_argument_is_one_word_and_says_where_it_is() {
    let mut user = User::new("é it's so\n");
    user.select("it's so\n");
    user.sweep(Tag(user.window), "grep -n", true);
    let started = user.started().unwrap();
    assert_eq!(started.command, "grep -n 'it''s so'");
    assert_eq!(started.variables[2], "/w/f:#2,#10");
    user.select(" ");
    user.sweep(Tag(user.window), "date", true);
    let started = user.started().unwrap();
    assert_eq!((started.command.as_str(), started.variables[2].as_str()), ("date", ""));
}

#[test]
fn output_goes_to_the_window_for_messages_as_it_comes() {
    let mut user = User::new("");
    let id = user.run("ls").id;
    user.tell(id, &[Report::Started(5)]);
    assert!(user.find("/w/+Errors").is_none());
    user.tell(id, &[Report::Output(b"a\nb")]);
    assert_eq!(user.errors(), "a\nb");
    user.tell(id, &[Report::Ended("no"), Report::Gone]);
    assert_eq!(user.errors(), "a\nb\nls: exit status: no\n");
    let shown = user.find("/w/+Errors").unwrap();
    assert!(!user.session.editor.is_unsaved(shown).unwrap());
    let id = user.run("true").id;
    user.finish(id, "");
    assert_eq!(user.errors(), "a\nb\nls: exit status: no\n");
    user.session.editor.close(shown).unwrap();
    let id = user.run("none").id;
    user.tell(id, &[Report::Failed("no pipe is left")]);
    assert_eq!(user.errors(), "none: can't start: no pipe is left\n");
}

/// Also when others print in between, and what is no character comes out as it is.
#[test]
fn characters_are_whole_wherever_the_output_is_cut() {
    let text = "a\u{e9}\u{20ac}\u{1f600}z".as_bytes();
    for cut in 0..=text.len() {
        let mut user = User::new("");
        let [a, b] = ["a", "b"].map(|name| user.run(name).id);
        user.tell(a, &[Report::Output(&text[..cut])]);
        user.tell(b, &[Report::Output(b"-")]);
        user.tell(a, &[Report::Output(&text[cut..])]);
        let said = user.errors();
        assert_eq!(said.replacen('-', "", 1).as_bytes(), text, "{cut}");
        assert_eq!(said.len(), text.len() + 1);
    }
    let mut user = User::new("");
    let id = user.run("a").id;
    user.tell(id, &[Report::Output(b"\x80\x80\x80\xff\xe2\x82"), Report::Ended("")]);
    let errors = Body(user.find("/w/+Errors").unwrap());
    assert_eq!(user.session.editor.bytes(errors, 0..9).unwrap(), b"\x80\x80\x80\xff\xe2\x82");
}

#[test]
fn a_selection_is_piped_through_a_command_and_undone_at_once() {
    for command in ["|sort", "| sort", "<sort", ">sort"] {
        let mut user = User::new("x\nb\na\ny\n");
        user.select("b\na\n");
        user.hold(Tag(user.window), &[(0, 0), (0, 1), (0, 0)]);
        let started = user.run(command);
        assert_eq!(started.command, "sort");
        let (is_read, is_written) = (!command.starts_with('<'), !command.starts_with('>'));
        assert_eq!(started.input, is_read.then(|| "b\na\n".into()));
        assert_eq!(started.is_collected, is_written);
        user.tell(started.id, &[Report::Output(b"a\n"), Report::Errors(b"hm\n")]);
        assert_eq!(user.body(), "x\nb\na\ny\n");
        user.finish(started.id, "b\n");
        if is_written {
            assert_eq!((user.body().as_str(), user.errors().as_str()), ("x\na\nb\ny\n", "hm\n"));
            assert_eq!(user.session.editor.selection(Body(user.window)), Ok(2..6));
            user.undo();
        } else {
            assert_eq!(user.errors(), "a\nhm\nb\n");
        }
        assert_eq!(user.body(), "x\nb\na\ny\n");
    }
}

/// What the user types meanwhile stays, before and after the text, and so does the selection.
#[test]
fn output_goes_where_the_text_is_by_then() {
    let mut user = User::new("x\nb\na\ny\n");
    user.select("b\na\n");
    let id = user.run("|sort").id;
    let body = Body(user.window);
    user.hold(body, &[(0, 0), (0, 1), (0, 0)]);
    user.session.key(Key::Typed('1'));
    user.hold(body, &[(7, 0), (7, 1), (7, 0)]);
    user.session.key(Key::Typed('3'));
    assert_eq!(user.body(), "1x\nb\na\n3y\n");
    user.finish(id, "sorted\n");
    assert_eq!(user.body(), "1x\nsorted\n3y\n");
    let end = user.body().find('y').unwrap();
    assert_eq!(user.session.editor.selection(body), Ok(end..end));
    user.session.key(Key::Typed('4'));
    assert_eq!(user.body(), "1x\nsorted\n34y\n");
    user.undo();
    user.undo();
    assert_eq!(user.body(), "1x\nb\na\n3y\n");
}

/// The command didn't read what is there now, whoever put it there, so that stays.
#[test]
fn output_never_replaces_what_was_not_read() {
    let changed = "sort: the selected text has changed; the text stays as it is; \
                   the output is in /w/+Output\n";
    let change = |user: &mut User, range: core::ops::Range<usize>, new: &str| {
        user.session.editor.change(Body(user.window), range, new.as_bytes()).unwrap();
    };
    type Case<'a> = (&'a str, &'a dyn Fn(&mut User), &'a str);
    let cases: [Case; 5] = [
        ("typed inside", &|user| change(user, 4..4, "2"), "x\nb\n2a\ny\n"),
        (
            "typed over and undone",
            &|user| {
                user.session.key(Key::Typed('q'));
                assert_eq!(user.body(), "x\nqy\n");
                user.undo();
            },
            "x\nb\na\ny\n",
        ),
        ("read again", &|user| change(user, 0..8, "b\nc\na\nend\n"), "b\nc\na\nend\n"),
        ("of the same length", &|user| change(user, 2..3, "c"), "x\nc\na\ny\n"),
        ("deleted", &|user| change(user, 2..6, ""), "x\ny\n"),
    ];
    for command in ["|sort", "<sort"] {
        for (what, act, wanted) in &cases {
            let mut user = User::new("x\nb\na\ny\n");
            user.select("b\na\n");
            user.hold(Tag(user.window), &[(0, 0), (0, 1), (0, 0)]);
            let id = user.run(command).id;
            user.hold(Body(user.window), &[(0, 0)]);
            act(&mut user);
            user.finish(id, "a\nb\n");
            assert_eq!(user.body(), *wanted, "{what}");
            assert_eq!(user.window_said("/w/+Output"), "a\nb\n", "{what}");
            assert_eq!(user.errors(), changed, "{what}");
        }
    }
}

#[test]
fn two_commands_do_not_replace_the_same_text() {
    for second in ["b\na\n", "a\ny\n"] {
        let mut user = User::new("x\nb\na\ny\n");
        user.select("b\na\n");
        let first = user.run("|sort").id;
        user.select(second);
        let other = user.run("|tr").id;
        user.finish(first, "a\nb\n");
        user.finish(other, "OTHER\n");
        assert_eq!(user.body(), "x\na\nb\ny\n");
        assert_eq!(user.window_said("/w/+Output"), "OTHER\n");
        user.undo();
        assert_eq!(user.body(), "x\nb\na\ny\n");
    }
}

/// Neither when the chord cut the text, nor when the output comes to where the caret then is.
#[test]
fn a_chord_does_not_replace_output() {
    for second in [3, 5] {
        let mut user = User::new("x\nb\na\ny\n");
        user.session.editor.set_snarf(b"SNARF".to_vec());
        user.select("b\na\n");
        let id = user.run("|sort").id;
        let body = Body(user.window);
        user.hold(body, &[(2, 0), (2, 1), (6, 1), (6, second)]);
        user.finish(id, "a\nb\n");
        user.hold(body, &[(0, 1), (0, 8 - second), (0, 0)]);
        assert_eq!(user.body(), "x\nb\na\ny\n");
        assert_eq!(user.window_said("/w/+Output"), "a\nb\n");
    }
    let mut user = User::new("ab word\n");
    let body = Body(user.window);
    user.session.editor.select(body, 3..3).unwrap();
    let id = user.run("<date").id;
    user.hold(body, &[(3, 0), (3, 1), (7, 1), (7, 3)]);
    assert_eq!(user.body(), "ab \n");
    user.finish(id, "DATE");
    user.hold(body, &[(0, 1), (0, 5), (0, 0)]);
    assert_eq!(user.body(), "ab DATEword\n");
    let mut user = User::new("ab word\n");
    user.select("word");
    let id = user.run("|date").id;
    user.hold(body, &[(3, 0), (3, 1), (7, 1)]);
    user.finish(id, "DATE");
    user.hold(body, &[(0, 1), (0, 5), (0, 0)]);
    assert!(user.body().contains("DATE"), "{}", user.body());
}

#[test]
fn a_command_that_fails_leaves_the_text() {
    let mut user = User::new("text\n");
    user.select("text");
    let id = user.run("|no").id;
    user.tell(id, &[Report::Output(b"part"), Report::Ended("bad"), Report::Gone]);
    let id = user.run("|kill").id;
    user.tell(id, &[Report::Started(9), Report::Output(b"part")]);
    user.sweep(Screen, "Kill", false);
    assert_eq!(user.session.next_action(), Some(Action::Kill { pid: 9, is_forced: false }));
    user.tell(id, &[Report::Ended("kill"), Report::Gone]);
    assert_eq!(user.body(), "text\n");
    assert_eq!(
        user.errors(),
        "no: exit status: bad; the text stays as it is; the output is in /w/+Output\n\
         kill: killed; the text stays as it is; the output is in /w/+Output\n"
    );
    assert_eq!(user.window_said("/w/+Output"), "part");
    assert!(!user.session.editor.is_unsaved(user.window).unwrap());
}

/// Commands that couldn't write, as nobody read any more, have done what was wanted of them.
#[test]
fn a_pipeline_is_as_good_as_its_last_command() {
    let closed = "sys: write on closed pipe";
    let cases = [
        ("", true),
        ("|", true),
        (&format!("{closed}|"), true),
        (&format!("{closed}||{closed}|"), true),
        (closed, false),
        (&format!("|{closed}"), false),
        (&format!("no|{closed}|"), false),
        ("no|", false),
        ("|no", false),
    ];
    for (status, is_good) in cases {
        let mut user = User::new("text\n");
        user.select("text");
        let id = user.run("|yes | sed 1q").id;
        user.tell(id, &[Report::Output(b"y"), Report::Ended(status), Report::Gone]);
        assert_eq!(user.body() == "y\n", is_good, "{status}");
        let id = user.run("yes | sed 1q").id;
        user.tell(id, &[Report::Ended(status), Report::Gone]);
        assert_eq!(user.errors().is_empty(), is_good, "{status}");
    }
}

/// The window that has the output then counts as saved.
#[test]
fn output_without_a_place_goes_to_a_window() {
    let mut user = User::new("text\n");
    user.select("text");
    let id = user.run("|sort").id;
    user.session.editor.close(user.window).unwrap();
    user.finish(id, "sorted\n");
    assert_eq!(user.window_said("/w/+Output"), "sorted\n");
    assert_eq!(user.errors(), "sort: window is gone; the output is in /w/+Output\n");
    assert!(user.sweep(Screen, "Exit", false));
}

/// However often it is asked for, and what could be undone before still can.
#[test]
fn output_that_could_not_be_undone_goes_to_a_window() {
    let large = "line\n".repeat(2 << 20);
    let said = "large: too large to undo; the output is in /w/+Output\n";
    for command in ["<large", "|large", "Edit ,<large", "Edit $<large", "Edit 0|large"] {
        let mut user = User::new("text\n");
        user.session.editor.change(Body(user.window), 0..0, b"a ").unwrap();
        user.select("a text\n");
        for _ in 0..2 {
            let id = user.run(command).id;
            user.finish(id, &large);
            assert_eq!(user.body(), "a text\n", "{command}");
            assert_eq!(user.window_said("/w/+Output").len(), large.len());
            assert_eq!(user.errors(), said, "{command}");
            for name in ["/w/+Output", "/w/+Errors"] {
                let id = user.find(name).unwrap();
                user.session.editor.close(id).unwrap();
            }
        }
        user.undo();
        assert_eq!(user.body(), "text\n", "{command}");
    }
}

#[test]
fn a_command_that_is_gone_without_an_end_is_told_of() {
    let gone = "it is gone without a status";
    let mut user = User::new("text\n");
    user.select("text");
    for (command, said) in [
        ("<sort", format!("sort: {gone}; the text stays as it is; the output is in /w/+Output\n")),
        ("sort", format!("partsort: {gone}\n").replace("part", "part\n")),
    ] {
        let id = user.run(command).id;
        user.tell(id, &[Report::Started(5), Report::Output(b"part"), Report::Gone]);
        assert_eq!((user.body().as_str(), user.errors()), ("text\n", said));
        let id = user.find("/w/+Errors").unwrap();
        user.session.editor.close(id).unwrap();
    }
    assert_eq!(user.window_said("/w/+Output"), "part");
    assert_eq!(user.session.commands().count(), 0);
}

/// What is left is the end, in whole lines, and the count of what is gone is right.
#[test]
fn output_without_end_is_dropped_from_its_start() {
    let mut user = User::new("");
    let id = user.run("yes").id;
    let line = "a line of 20 bytes.\n";
    let piece = line.repeat(400);
    let mut count = 0;
    while count < 5 * ERRORS_MAX / 2 {
        user.tell(id, &[Report::Output(piece.as_bytes())]);
        count += piece.len();
        let errors = Body(user.find("/w/+Errors").unwrap());
        let text = user.session.editor.text(errors).unwrap();
        let len = text.len();
        assert!(len <= ERRORS_MAX && (count < ERRORS_MAX || len >= ERRORS_LEFT - line.len()));
        assert!(user.session.editor.spot(errors, len).unwrap().is_some(), "the end is not seen");
    }
    let said = user.errors();
    let (first, rest) = said.split_once('\n').unwrap();
    assert_eq!(rest, line.repeat(rest.len() / line.len()));
    assert_eq!(first, format!("({} bytes before this were dropped)", count - rest.len()));
}

/// Also when the user takes back that something was dropped, or the line that says so.
#[test]
fn bytes_that_are_dropped_are_counted_once() {
    let mut user = User::new("");
    let id = user.run("yes").id;
    let piece = "a line of 20 bytes.\n".repeat(400);
    let print = |user: &mut User| user.tell(id, &[Report::Output(piece.as_bytes())]);
    (0..ERRORS_MAX / piece.len() + 1).for_each(|_| print(&mut user));
    let said = user.errors();
    assert!(said.starts_with('('));
    let errors = user.find("/w/+Errors").unwrap();
    user.sweep(Tag(errors), "Undo", false);
    assert!(!user.errors().starts_with('('));
    print(&mut user);
    let said = user.errors();
    let (first, rest) = said.split_once('\n').unwrap();
    let all = (ERRORS_MAX / piece.len() + 2) * piece.len();
    assert_eq!(first, format!("({} bytes before this were dropped)", all - rest.len()));
}

#[test]
fn one_long_line_is_dropped_too() {
    let mut user = User::new("");
    let id = user.run("cat").id;
    let piece = "\u{e9}".repeat(OUTPUT_MAX / 2);
    for _ in 0..2 * ERRORS_MAX / piece.len() {
        user.tell(id, &[Report::Output(piece.as_bytes())]);
    }
    let said = user.errors();
    assert!(said.len() <= ERRORS_MAX);
    assert!(said.split_once('\n').unwrap().1.chars().all(|c| c == '\u{e9}'));
}

/// The window comes in sight for the first output, and then stays as the user has it.
#[test]
fn a_window_that_is_put_away_stays_so() {
    let mut user = User::new("");
    let id = user.run("yes").id;
    user.tell(id, &[Report::Output(b"y\n")]);
    let errors = user.find("/w/+Errors").unwrap();
    let other = user.session.editor.open(b"/o", vec![], Side::Right).unwrap();
    let is_seen =
        |user: &User| user.session.editor.desk.window(errors).unwrap().tag.pane().is_seen();
    user.session
        .editor
        .desk
        .click(crate::desk::Boxed::Window(other), crate::Button::Right)
        .unwrap();
    user.session.editor.settle().unwrap();
    assert!(!is_seen(&user));
    user.tell(id, &[Report::Output(b"y\n")]);
    assert!(!is_seen(&user));
    let id = user.run("ls").id;
    user.tell(id, &[Report::Output(b"a\n")]);
    assert!(is_seen(&user));
    user.session.editor.close(errors).unwrap();
    user.tell(id, &[Report::Output(b"b\n")]);
    assert_eq!(user.errors(), "b\n");
}

#[test]
fn collected_output_has_a_limit() {
    let mut user = User::new("text\n");
    let id = user.run("|yes").id;
    user.tell(id, &[Report::Started(9)]);
    let piece = [b'y'; OUTPUT_MAX];
    for _ in 0..COLLECTED_MAX / OUTPUT_MAX {
        user.tell(id, &[Report::Output(&piece)]);
    }
    assert_eq!(user.session.next_action(), None);
    user.tell(id, &[Report::Output(&piece), Report::Output(&piece)]);
    assert_eq!(user.session.next_action(), Some(Action::Kill { pid: 9, is_forced: false }));
    assert_eq!(user.session.next_action(), None);
    user.tell(id, &[Report::Ended("kill"), Report::Gone]);
    let said = "yes: its output is too large; the text stays as it is; \
                the output is in /w/+Output\n";
    assert_eq!(user.errors(), said);
    assert_eq!(user.window_said("/w/+Output").len(), COLLECTED_MAX / OUTPUT_MAX * OUTPUT_MAX);
    assert_eq!(user.body(), "text\n");
}

#[test]
fn want_of_memory_for_output_is_said() {
    let mut user = User::new("text\n");
    user.select("text");
    let id = user.run("|cat").id;
    user.tell(id, &[Report::Started(9)]);
    with_allocations(0, || user.tell(id, &[Report::Output(b"more")]));
    assert!(matches!(user.session.next_action(), Some(Action::Kill { pid: 9, .. })));
    user.tell(id, &[Report::Ended("")]);
    assert_eq!(user.errors(), "cat: out of memory; the text stays as it is\n");
    assert_eq!(user.body(), "text\n");
}

#[test]
fn kill_ends_the_commands_that_are_named_or_all() {
    let mut user = User::new("");
    let [a, b, late] = ["a 1", "b 2", "a late"].map(|command| user.run(command).id);
    user.tell(a, &[Report::Started(10)]);
    user.tell(b, &[Report::Started(20)]);
    let tag = Tag(user.window);
    let kill = |pid, is_forced| Some(Action::Kill { pid, is_forced });
    user.sweep(tag, "Kill a c", false);
    assert_eq!(user.errors(), "c: no such command runs\n");
    assert_eq!(user.session.next_action(), kill(10, false));
    assert_eq!(user.session.next_action(), None);
    user.tell(late, &[Report::Started(30)]);
    assert_eq!(user.session.next_action(), kill(30, false));
    user.sweep(tag, "Kill", false);
    let next = [(); 4].map(|()| user.session.next_action());
    assert_eq!(next, [kill(10, true), kill(20, false), kill(30, true), None]);
    for id in [a, b, late] {
        user.tell(id, &[Report::Ended("kill"), Report::Output(b"left\n")]);
    }
    assert_eq!(user.session.next_action(), None);
    assert!(user.errors().ends_with("a: killed\nleft\nb: killed\nleft\na: killed\nleft\n"));
}

/// Its name stays, `Kill` is for what holds its outputs, and a command that was killed before is
/// let go at once.
#[test]
fn a_command_whose_outputs_are_held_can_be_killed() {
    let mut user = User::new("");
    let before = user.said(Screen);
    let kill = |pid| Some(Action::Kill { pid, is_forced: false });
    let id = user.run("left").id;
    user.tell(id, &[Report::Started(5), Report::Ended(""), Report::Held(6), Report::Long]);
    assert_eq!(user.said(Screen), before.clone() + "left ");
    user.sweep(Screen, "Kill left", false);
    assert_eq!((user.session.next_action(), user.session.next_action()), (kill(6), None));
    user.tell(id, &[Report::Gone]);
    let said = "left: what it left behind may still run\n";
    assert_eq!((user.said(Screen), user.errors().as_str()), (before, said));
    let id = user.run("both").id;
    user.tell(id, &[Report::Started(7)]);
    user.sweep(Screen, "Kill", false);
    user.tell(id, &[Report::Ended("kill"), Report::Held(8)]);
    assert_eq!([(); 3].map(|()| user.session.next_action()), [kill(7), kill(8), None]);
}

#[test]
fn the_tag_at_the_top_lists_what_runs_long() {
    let mut user = User::new("");
    let before = user.said(Screen);
    let ids = ["one", "two 2", "a-name-that-is-much-too-long"].map(|command| {
        let id = user.run(command).id;
        assert!(user.said(Screen) == before || id > 1);
        user.tell(id, &[Report::Started(1), Report::Long, Report::Long]);
        id
    });
    assert_eq!(user.said(Screen), before.clone() + "one two a-name-that-is-much- ");
    user.tell(ids[0], &[Report::Ended(""), Report::Gone]);
    assert_eq!(user.said(Screen), before.clone() + "two a-name-that-is-much- ");
    let len = user.said(Screen).len();
    user.session.editor.change(Screen, len..len, b"mine").unwrap();
    user.tell(ids[2], &[Report::Gone]);
    user.tell(ids[1], &[Report::Ended(""), Report::Gone]);
    assert_eq!(user.said(Screen), before + "mine");
}

#[test]
fn a_name_goes_and_what_was_typed_in_it_stays() {
    for (range, new, left) in [(4..4, " mine ", " mine "), (0..0, "a", "a"), (2..5, "", "")] {
        let mut user = User::new("");
        let before = user.said(Screen);
        let id = user.run("verylong").id;
        user.tell(id, &[Report::Started(1), Report::Long]);
        let range = before.len() + range.start..before.len() + range.end;
        user.session.editor.change(Screen, range, new.as_bytes()).unwrap();
        user.tell(id, &[Report::Gone]);
        assert_eq!(user.said(Screen), before + left);
    }
}

#[test]
fn only_so_many_run_at_once() {
    let mut user = User::new("");
    let ids: Vec<_> = (0..MOST).map(|_| user.run("a").id).collect();
    user.sweep(Tag(user.window), "ls", false);
    assert!(user.started().is_none());
    assert_eq!(user.errors(), "ls: too many commands run already\n");
    user.tell(ids[3], &[Report::Ended(""), Report::Gone]);
    user.run("ls");
}

/// Half of the system's are left to others, and what is over has room for commands with fewer.
#[test]
fn commands_have_only_so_many_pipes() {
    let mut user = User::new("");
    let ids = [(); 3].map(|()| user.run("|a").id);
    user.run("b");
    user.run("b");
    user.sweep(Tag(user.window), "|b", false);
    user.sweep(Tag(user.window), ">b", false);
    assert!(user.started().is_none());
    assert_eq!(user.errors(), "b: too many commands run already\n".repeat(2));
    user.run("c");
    user.tell(ids[0], &[Report::Ended(""), Report::Held(1)]);
    user.sweep(Tag(user.window), "c", false);
    assert!(user.started().is_none());
    user.tell(ids[0], &[Report::Gone]);
    user.run("|d");
}

#[test]
fn exit_does_not_ask_about_commands() {
    let mut user = User::new("");
    let id = user.run("yes").id;
    user.tell(id, &[Report::Started(1)]);
    assert!(user.sweep(Screen, "Exit", false));
}

#[test]
fn what_is_no_command_is_nothing() {
    let mut user = User::new("");
    for command in ["|", " > ", "<"] {
        user.sweep(Tag(user.window), command, false);
        assert!(user.started().is_none());
    }
    assert_eq!(user.errors(), "");
}

/// The range of an `Edit` is not the selection, which stays, also when the output comes.
#[test]
fn edit_runs_a_program_on_its_range() {
    for (first, is_read, is_written) in [("|", true, true), ("<", false, true), (">", true, false)]
    {
        let mut user = User::new("x\nb\na\ny\n");
        user.select("y");
        let started = user.run(&format!("Edit 2,3 {first} sort -r"));
        assert_eq!((started.dir.as_str(), started.command.as_str()), ("/w", "sort -r"));
        assert_eq!(started.variables, ["/w/f", &format!("{}", user.window.0), ""]);
        assert_eq!(started.input, is_read.then(|| "b\na\n".into()));
        assert_eq!(started.is_collected, is_written);
        assert_eq!(user.session.editor.selection(Body(user.window)), Ok(6..7));
        user.tell(started.id, &[Report::Long, Report::Errors(b"hm\n")]);
        assert!(user.said(Screen).ends_with("sort "));
        user.finish(started.id, "sorted\n");
        if is_written {
            assert_eq!((user.body().as_str(), user.errors().as_str()), ("x\nsorted\ny\n", "hm\n"));
            assert_eq!(user.session.editor.selection(Body(user.window)), Ok(9..10));
            user.undo();
        } else {
            assert_eq!(user.errors(), "hm\nsorted\n");
        }
        assert_eq!(user.body(), "x\nb\na\ny\n");
        assert!(!user.session.editor.is_unsaved(user.window).unwrap());
    }
}

/// An empty range takes output, and the range that is the selection has it selected.
#[test]
fn edit_puts_output_into_the_text() {
    let mut user = User::new("one\ntwo\n");
    let id = user.run("Edit $<date").id;
    user.finish(id, "today\n");
    assert_eq!(user.body(), "one\ntwo\ntoday\n");
    user.select("two\n");
    let id = user.run("Edit |tr").id;
    user.finish(id, "TWO!\n");
    assert_eq!(user.body(), "one\nTWO!\ntoday\n");
    assert_eq!(user.session.editor.selection(Body(user.window)), Ok(4..9));
}

#[test]
fn edit_never_replaces_what_the_program_did_not_read() {
    let stays = "sort: the selected text has changed; the text stays as it is; \
                 the output is in /w/+Output\n";
    for first in ["|", "<"] {
        let mut user = User::new("b\na\ny\n");
        let id = user.run(&format!("Edit 1,2{first}sort")).id;
        user.session.editor.change(Body(user.window), 5..5, b"!").unwrap();
        user.finish(id, "a\nb\n");
        assert_eq!((user.body().as_str(), user.errors().as_str()), ("a\nb\ny!\n", ""));
        let id = user.run(&format!("Edit 1,2{first}sort")).id;
        user.session.editor.change(Body(user.window), 2..2, b"c").unwrap();
        user.finish(id, "a\nb\n");
        assert_eq!((user.body().as_str(), user.errors().as_str()), ("a\ncb\ny!\n", stays));
        assert_eq!(user.window_said("/w/+Output"), "a\nb\n");
    }
}

#[test]
fn a_program_of_edit_that_fails_leaves_the_text() {
    for first in ["|", "<", ">"] {
        let mut user = User::new("text\n");
        let id = user.run(&format!("Edit ,{first}no")).id;
        user.tell(id, &[Report::Output(b"part"), Report::Ended("bad"), Report::Gone]);
        let id = user.run(&format!("Edit ,{first}slow")).id;
        user.tell(id, &[Report::Started(9)]);
        user.sweep(Screen, "Kill slow", false);
        assert_eq!(user.session.next_action(), Some(Action::Kill { pid: 9, is_forced: false }));
        user.tell(id, &[Report::Ended("kill"), Report::Gone]);
        assert_eq!(user.body(), "text\n");
        let is_written = first != ">";
        assert_eq!(user.window_said("/w/+Output"), if is_written { "part" } else { "" });
        let errors = user.errors();
        assert!(errors.contains("no: exit status: bad"), "{errors}");
        assert!(errors.contains("slow: killed"), "{errors}");
    }
}

/// The commands of `Edit` and others have one limit.
#[test]
fn edit_has_the_limits_of_other_commands() {
    let mut user = User::new("text\n");
    let mut count = 0;
    while user.errors().is_empty() {
        user.sweep(Tag(user.window), "Edit ,|sort", false);
        count += usize::from(user.started().is_some());
    }
    assert_eq!((count, user.errors().as_str()), (4, "sort: too many commands run already\n"));
    user.sweep(Tag(user.window), "Edit |sort\nd", false);
    assert!(user.started().is_none());
}

/// Commands from another text are for the window that `Edit` is in.
#[test]
fn a_program_of_edit_can_be_an_argument() {
    let mut user = User::new("b\na\n");
    let scratch = user.session.editor.open(b"/s/x", b",|sort".to_vec(), Side::Active).unwrap();
    user.session.editor.select(Body(scratch), 0..6).unwrap();
    user.sweep(Tag(user.window), "Edit", true);
    let started = user.started().unwrap();
    assert_eq!((started.command.as_str(), started.dir.as_str()), ("sort", "/w"));
    assert_eq!(started.input.as_deref(), Some("b\na\n"));
    user.finish(started.id, "a\nb\n");
    assert_eq!(user.body(), "a\nb\n");
}

/// The output of a command goes to the text though the window that it was run in is closed, and
/// each window has a number of its own.
#[test]
fn a_command_outlives_one_of_two_windows() {
    let mut user = User::new("b\na\n");
    user.select("b\na\n");
    let first = user.window;
    user.hold(Tag(first), &[(0, 0), (0, 1), (0, 0)]);
    let started = user.run("|sort");
    let second = user.session.editor.open_twin(first).unwrap();
    user.session.editor.close(first).unwrap();
    user.finish(started.id, "a\nb\n");
    user.window = second;
    assert_eq!((user.body().as_str(), user.errors().as_str()), ("a\nb\n", ""));
    let started = user.run("date");
    assert_eq!(started.variables[..2], ["/w/f".into(), format!("{}", second.0)]);
}

/// Messages go to a window for them that is in sight.
#[test]
fn two_windows_for_messages_have_one_text() {
    let mut user = User::new("");
    let id = user.run("ls").id;
    user.finish(id, "one\n");
    let first = user.find("/w/+Errors").unwrap();
    let second = user.session.editor.open_twin(first).unwrap();
    let id = user.run("ls").id;
    user.finish(id, "two\n");
    assert_eq!([first, second].map(|id| user.said(Body(id))), ["one\ntwo\n"; 2]);
    assert_eq!(user.session.editor.windows().count(), 3);
}

/// A dump doesn't have the names of the commands that run, which go on after a load.  What they
/// print for a text that is gone isn't lost.
#[test]
fn commands_go_on_after_a_load() {
    let mut user = User::new("b\na\n");
    let plain = user.said(Screen);
    user.select("b\na\n");
    user.hold(Tag(user.window), &[(0, 0), (0, 1), (0, 0)]);
    let started = user.run("|sort");
    user.tell(started.id, &[Report::Started(1), Report::Long]);
    let end = user.said(Screen).len();
    user.session.editor.change(Screen, end..end, b"mine").unwrap();
    user.session.editor.select(Screen, end..end + 2).unwrap();
    assert!(user.said(Screen).contains("sort"));
    let (tag, selection) = user.session.lasting_tag().unwrap();
    assert_eq!(tag, (plain.clone() + "mine").as_bytes());
    assert_eq!(selection, plain.len()..plain.len() + 2);
    let bytes = crate::dump::write(&user.session.editor, "/d", &(tag, selection), 0).unwrap();
    let mut last_id = 100;
    let dump = crate::dump::Dump::parse(&bytes).unwrap();
    let desk = dump.build(&mut last_id, |_, _, _| Ok(b"other\n".to_vec())).unwrap();
    user.session.editor.install(desk, last_id);
    user.session.show_names_again();
    assert!(user.said(Screen).contains("sort"));
    user.finish(started.id, "a\nb\n");
    assert_eq!(user.said(Screen).trim_end(), plain + "mine");
    let ids: Vec<_> = user.session.editor.windows().collect();
    let said: Vec<_> = ids.into_iter().map(|id| user.said(Body(id))).collect();
    assert!(said.contains(&"b\na\n".into()) && said.iter().any(|said| said.contains("a\nb\n")));
}

/// Output that can't be undone is refused for a text whose first window is closed too, and what
/// is put in is selected in the window that is left if the old text was.
#[test]
fn output_for_the_window_that_is_left_is_put_in_as_for_one() {
    for (count, is_put) in [(1, true), (10 << 20, false)] {
        let mut user = User::new("b\n");
        user.select("b\n");
        let first = user.window;
        user.hold(Tag(first), &[(0, 0), (0, 1), (0, 0)]);
        let started = user.run("|big");
        user.window = user.session.editor.open_twin(first).unwrap();
        user.session.editor.close(first).unwrap();
        let output = "z".repeat(count);
        user.finish(started.id, &output);
        let selected = user.session.editor.selection(Body(user.window)).unwrap();
        assert_eq!(selected, if is_put { 0..count } else { 0..2 });
        assert_eq!(user.body() == output, is_put);
        assert_eq!(user.errors().contains("undo"), !is_put);
        assert!(is_put || user.body() == "b\n");
    }
}

/// What the user typed inside the name of a command that runs is in a dump, as it stays when the
/// command ends.
#[test]
fn words_in_the_name_of_a_command_are_dumped() {
    for (at, word) in [(5, " Mine"), (2, "x"), (0, "a "), (6, "b")] {
        let mut user = User::new("");
        let id = user.run("sleep").id;
        user.tell(id, &[Report::Started(1), Report::Long]);
        let start = user.said(Screen).find("sleep").unwrap();
        user.session.editor.change(Screen, start + at..start + at, word.as_bytes()).unwrap();
        let (tag, _) = user.session.lasting_tag().unwrap();
        user.tell(id, &[Report::Ended(""), Report::Gone]);
        assert_eq!(String::from_utf8(tag).unwrap(), user.said(Screen));
        assert!(user.said(Screen).contains(word));
    }
}
