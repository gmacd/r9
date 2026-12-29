//! The game's options, whose case doesn't matter.

use alloc::{format, string::String};

/// The options that name files, up to the next option.
const FILES: [&str; 8] =
    ["-iwad", "-file", "-merge", "-nwtmerge", "-af", "-as", "-aa", "-statdump"];

/// The options that name a demo: a file, whose `.lmp` can be left out, or a part of the game's data.
const DEMOS: [&str; 2] = ["-playdemo", "-timedemo"];

fn is_in(options: &[&str], arg: &str) -> bool {
    options.iter().any(|option| option.eq_ignore_ascii_case(arg))
}

/// Give the files that `args` name by a path from the directory `here` their whole paths.
pub fn name_wholly(args: &mut [String], here: &str, is_file: impl Fn(&str) -> bool) {
    let here = here.trim_end_matches('/');
    let mut option = String::new();
    for arg in args {
        if arg.starts_with('-') {
            option.clone_from(arg);
            continue;
        }
        if arg.starts_with(['/', '#']) {
            continue;
        }
        let whole = format!("{here}/{arg}");
        let is_demo = || is_file(&whole) || is_file(&format!("{whole}.lmp"));
        if is_in(&FILES, &option) || is_in(&DEMOS, &option) && is_demo() {
            *arg = whole;
        }
    }
}

/// What follows `option`, if it is there.
pub fn value<'a>(args: &'a [String], option: &str) -> Option<&'a str> {
    let at = args.iter().position(|arg| arg.eq_ignore_ascii_case(option))?;
    args.get(at + 1).map(String::as_str)
}

#[cfg(test)]
mod tests {
    use super::*;

    fn whole(line: &str, here: &str) -> String {
        let mut args: Vec<_> = line.split(' ').map(String::from).collect();
        name_wholly(&mut args, here, |path| ["/tmp/d.lmp", "/tmp/e"].contains(&path));
        args.join(" ")
    }

    #[test]
    fn files_get_whole_paths() {
        assert_eq!(whole("doom -iwad a.wad", "/tmp"), "doom -iwad /tmp/a.wad");
        assert_eq!(whole("doom -IWAD a.wad -skill 4", "/tmp"), "doom -IWAD /tmp/a.wad -skill 4");
        assert_eq!(whole("doom -file a /b #c/d e", "/x"), "doom -file /x/a /b #c/d /x/e");
        assert_eq!(whole("doom -merge a", "/"), "doom -merge /a");
        assert_eq!(whole("doom -warp 1 1", "/tmp"), "doom -warp 1 1");
    }

    #[test]
    fn a_demo_is_a_file_only_if_there_is_one() {
        assert_eq!(whole("doom -playdemo d", "/tmp"), "doom -playdemo /tmp/d");
        assert_eq!(whole("doom -timedemo e", "/tmp"), "doom -timedemo /tmp/e");
        assert_eq!(whole("doom -timedemo demo1", "/tmp"), "doom -timedemo demo1");
    }

    #[test]
    fn an_option_has_a_value_in_any_case() {
        let args = ["doom", "-LoadGame", "3", "-iwad"].map(String::from);
        assert_eq!(value(&args, "-loadgame"), Some("3"));
        assert_eq!(value(&args, "-iwad"), None);
        assert_eq!(value(&args, "-file"), None);
    }
}
