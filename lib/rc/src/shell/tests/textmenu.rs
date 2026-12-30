//! The script behind the middle button, with commands that say what they were given.

use super::*;

const SCRIPT: &str = include_str!("../../../../../user/archive/rc/bin/textmenu");

/// What the script shows and writes to `wctl` of its window, when `chosen` is chosen and `echo` ends
/// with `end`.
#[track_caller]
fn choose(chosen: &str, end: &str) -> (String, String) {
    let commands = format!(
        "fn mount {{args $* >/tmp/mounted}}
fn menu {{args $* >>/tmp/shown; cat /tmp/chosen}}
fn echo {{builtin echo $*; {end}}}
*=17
"
    );
    let mut fake = Fake::new(&[]);
    for (path, text) in [("/mnt/", ""), ("/mnt/17/", ""), ("/tmp/chosen", chosen)] {
        fake.files.insert(path.to_string(), (text.into(), false));
    }
    let (said, errors, _) = outcome(&mut fake, &["-c", &[&commands, SCRIPT].concat()]);
    assert_eq!((&*said, &*errors), ("", ""));
    let text = |path: &str| {
        let bytes = fake.files.get(path).map_or(&[][..], |file| &file.0);
        String::from_utf8_lossy(bytes).into_owned()
    };
    assert_eq!(text("/tmp/mounted"), "</srv/wsys></mnt>\n");
    (text("/tmp/shown"), text("/mnt/17/wctl"))
}

#[test]
fn each_entry_of_the_text_menu_tells_the_window() {
    let menu = "<Cut><Snarf><Scroll><Paste><Send>\n".to_string();
    for (chosen, told) in [
        ("Cut\n", "cut\n"),
        ("Snarf\n", "snarf\n"),
        ("Scroll\n", "scroll\n"),
        ("Paste\n", "paste\n"),
        ("Send\n", "send\n"),
        ("", ""),
    ] {
        assert_eq!(choose(chosen, "true"), (menu.clone(), told.to_string()));
    }
    for name in ["Paste", "Send"] {
        let (shown, _) = choose(&format!("{name}\n"), "false");
        assert_eq!(shown, format!("{menu}<{name}: false>\n"));
    }
}
