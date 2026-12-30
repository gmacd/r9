//! The scripts that the machine starts with, with commands that say what they were given.

use super::*;

pub const PROFILE: &str = include_str!("../../../../../user/archive/rc/lib/profile");
const WINSTART: &str = include_str!("../../../../../user/archive/rc/bin/winstart");

const COMMANDS: &str = "fn test {args test $* >>/tmp/ran; ~ $has_scripts yes}
fn bind {args bind $* >>/tmp/ran}
fn wsys {args wsys $* >>/tmp/ran}
fn mkdir {args mkdir $* >>/tmp/made}
fn chmod {args chmod $* >>/tmp/made}
";

/// Run the profile with the variables `set` and then the line `then`, and return what it ran, what
/// `init` was told, and the status at the end.  It must print nothing.
#[track_caller]
fn log_in(set: &[(&str, &str)], then: &str) -> (String, String, String) {
    let mut fake = Fake::new(&[]);
    for directory in ["/proc/7/", "/tmp/lib/"] {
        fake.files.insert(directory.to_string(), (Vec::new(), false));
    }
    for (name, value) in [("home", "/tmp"), ("init", "7")].iter().chain(set) {
        fake.process.environment.insert(name.as_bytes().to_vec(), value.as_bytes().to_vec());
    }
    let text = [COMMANDS, PROFILE, then].concat();
    let (output, errors, status) = outcome(&mut fake, &["-c", &text]);
    assert_eq!((&*output, &*errors), ("", ""));
    let file = |path: &str| {
        let bytes = fake.files.get(path).map_or(&[][..], |file| &file.0);
        String::from_utf8_lossy(bytes).into_owned()
    };
    (file("/tmp/ran"), file("/proc/7/note"), status)
}

#[test]
fn the_profile_starts_the_windows_unless_told_not_to() {
    let test = "<test><-d></tmp/lib>\n<test><-d></tmp/bin/rc>\n";
    let bind = "<bind><-b></tmp/bin/rc></bin>\n";
    let wsys = "<wsys><-i><winstart>\n";
    for (set, ran) in [
        (&[][..], [test, wsys].concat()),
        (&[("windows", "no")], test.to_string()),
        (&[("windows", "yes")], [test, wsys].concat()),
        (&[("has_scripts", "yes")], [test, bind, wsys].concat()),
        (&[("has_scripts", "yes"), ("windows", "no")], [test, bind].concat()),
    ] {
        assert_eq!(log_in(set, "").0, ran, "{set:?}");
    }
}

#[test]
fn halt_tells_init_and_ends_the_shell() {
    let (_, told, status) = log_in(&[], "halt; true");
    assert_eq!((&*told, &*status), ("halt 1\n", "halt"));
    for word in ["shutdown", "reboot"] {
        let (_, told, status) = log_in(&[], &[word, "; true"].concat());
        assert_eq!((told, &*status), ([word, " 1\n"].concat(), word));
    }
    let (_, told, _) = log_in(&[], "rc -c halt");
    assert!(
        told.starts_with("halt ") && told != "halt 1\n",
        "a shell that another started: {told}"
    );
    let (_, told, _) = log_in(&[], "@{halt}");
    assert_eq!(told, "halt 1\n", "a subshell is named as its shell");
    let mut fake = Fake::new(&[]);
    let text = [COMMANDS, PROFILE, "halt"].concat();
    let ended = outcome(&mut fake, &["-c", &text]);
    assert_eq!(ended, ("".into(), "".into(), "halt".into()), "without any variable");
}

#[test]
fn halt_ends_the_shell_though_init_is_not_there() {
    let mut fake = Fake::new(&[]);
    let text = [COMMANDS, PROFILE, "init=99999\nfn sigexit {echo bye}\nhalt\necho no"].concat();
    let (output, errors, status) = outcome(&mut fake, &["-c", &text]);
    assert_eq!((&*output, &*status), ("bye\n", "halt"));
    assert!(errors.contains("/proc/99999/note"), "{errors}");
}

#[test]
fn the_first_window_has_a_shell() {
    let mut fake = Fake::new(&[]);
    fake.files.insert("/bin/window".to_string(), (Vec::new(), true));
    let (window, errors, _) = outcome(&mut fake, &["-c", WINSTART]);
    assert_eq!((&*window, &*errors), ("<-r><40><60><900><600>\n", ""));
}
