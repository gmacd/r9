//! A disk from before is given to one user, and a cut or an error in the middle does no harm.

use super::crash::in_steps;
use super::*;
use crate::layout::DIRECT;
use ninep::DMTMP;

const USER: &str = "r9";
const TIME: u32 = 77;

/// What the new files say.
const TEXTS: [(&str, &str, u32); 3] = [
    ("owner", "r9 nologin\n", 0o644),
    ("users", "1:adm:adm:\n2:r9:r9:\n", 0o644),
    ("keys", "", 0o600),
];

/// A list by which `eve` leads all groups.
const EVES: &[u8] = b"1:adm:eve:eve\n2:r9:eve:eve\n";

fn hand(fs: &mut Fs<Disk>) -> Result<HandOver, &'static str> {
    fs.hand_over(USER, TIME)
}

fn set(fs: &mut Fs<Disk>, id: Id, who: &str, mode: u32) {
    fs.wstat(id, &Stat { uid: who, gid: who, muid: who, mode, ..Stat::unchanged() }, BY).unwrap();
}

/// A disk with files of several users, open to others or not, and nothing in `/adm`'s place.
fn old_disk() -> Fs<Disk> {
    let mut fs = new_fs(200);
    let home = fs.create(ROOT, "usr", DMDIR | 0o777, BY).unwrap();
    for (at, (who, mode)) in
        [("none", 0o666), ("eve", 0o644), (USER, 0o620), ("adm", 0o602), (USER, 0o755)]
            .into_iter()
            .enumerate()
    {
        let id = fs.create(home, &format!("f{at}"), mode, BY).unwrap();
        fs.write(id, 0, &vec![at as u8 + 1; 3000 * at], BY).unwrap();
        set(&mut fs, id, who, mode);
    }
    let marked = fs.create(home, "marked", DMTMP | 0o666, BY).unwrap();
    fs.write(marked, 0, b"kept", BY).unwrap();
    set(&mut fs, home, "none", DMDIR | 0o777);
    set(&mut fs, ROOT, "none", DMDIR | 0o777);
    fs
}

/// Put an `/adm` there as `eve` could have made it: all that can be seen of it is right.
fn forge(fs: &mut Fs<Disk>) {
    let adm = fs.create(ROOT, "adm", DMDIR | 0o755, BY).unwrap();
    for (name, data) in [("users", EVES), ("owner", b"eve nologin\n"), ("keys", b"eve:x\n")] {
        let id = fs.create(adm, name, 0o644, BY).unwrap();
        fs.write(id, 0, data, BY).unwrap();
        set(fs, id, "adm", 0o644);
    }
    set(fs, adm, "adm", DMDIR | 0o755);
}

/// The files of `files` that aren't in the new `/adm`.
fn others(files: &Files) -> Files {
    let is_new = |path: &str| path == "/adm" || path.starts_with("/adm/");
    files.iter().filter(|(path, _)| !is_new(path)).map(|(p, d)| (p.clone(), d.clone())).collect()
}

/// `files` with the old `/adm` as `name`.
fn moved(files: &Files, name: &str) -> Files {
    let rename = |path: &String| match path.strip_prefix("/adm") {
        Some(rest) if rest.is_empty() || rest.starts_with('/') => format!("/{name}{rest}"),
        _ => path.clone(),
    };
    files.iter().map(|(path, data)| (rename(path), data.clone())).collect()
}

/// Fail unless the disk is one that was given to the user: with the files `want`, the new `/adm`, and
/// nothing that others own or can write.
fn assert_given(fs: &mut Fs<Disk>, want: &Files) {
    assert_clean(fs);
    let files = all_files(fs);
    assert!(others(&files) == *want, "{:?}", files.keys());
    assert_eq!(files.len(), want.len() + 1 + TEXTS.len());
    for (name, text, mode) in TEXTS {
        let id = find(fs, &format!("/adm/{name}"));
        assert_eq!(contents(fs, id), text.as_bytes());
        assert_eq!(fs.mode(id), Ok(mode));
    }
    for path in files.keys().map(String::as_str).chain(["/"]) {
        let id = if path == "/" { ROOT } else { find(fs, path) };
        let whose = if others(&files).contains_key(path) || path == "/" { USER } else { "adm" };
        with_stat(fs, id, |stat| {
            assert_eq!([stat.uid, stat.gid, stat.muid], [whose; 3], "{path}");
            assert_eq!(stat.mode & 0o022, 0, "{path}");
        });
    }
    let mut started = Fs::mount(fs.dev.clone()).unwrap();
    let groups = started.new_groups().unwrap().expect("they are read");
    assert!(groups.has_leader("adm", "adm") && groups.has_leader(USER, USER));
    assert!(!groups.has_leader("adm", USER) && !groups.has_member("adm", USER));
    for group in ["adm", USER] {
        assert!(!groups.has_leader(group, "eve") && !groups.has_member(group, "eve"));
    }
}

/// All files become the user's and closed to others, their texts stay, and what the plan says is what
/// is done.  The plan writes nothing.
#[test]
fn a_disk_is_given_whole() {
    let mut fs = old_disk();
    let files = all_files(&mut fs);
    fs.dev.log = Some(Vec::new());
    let plan = fs.plan_hand_over(USER).unwrap();
    assert_eq!(fs.dev.log.take(), Some(vec![]));
    assert_eq!(
        plan,
        HandOver {
            files: files.len() + 1,
            others: 6,
            open: 6,
            open_in: vec![("/".into(), 2), ("/usr".into(), 4)],
            is_complete: false,
            old: None
        }
    );
    let modes = |fs: &mut Fs<Disk>| {
        let mut mode = |path: &String| {
            let id = find(fs, path);
            fs.mode(id)
        };
        files.keys().map(&mut mode).collect::<Vec<_>>()
    };
    let before = modes(&mut fs);
    assert_eq!(hand(&mut fs), Ok(plan));
    assert_given(&mut fs, &files);
    let closed: Vec<_> = before.iter().map(|mode| mode.map(|mode| mode & !0o022)).collect();
    assert_eq!(modes(&mut fs), closed);
    let after = fs.plan_hand_over(USER).unwrap();
    assert_eq!(
        after,
        HandOver {
            files: files.len() + 1,
            others: 0,
            open: 0,
            open_in: vec![],
            is_complete: true,
            old: None
        }
    );
}

/// No `/adm` from before counts, whatever its owners and modes say.  It is kept for the user alone,
/// under a name that is free, unless it has only what this writes.
#[test]
fn an_adm_from_before_is_put_aside() {
    let mut fs = old_disk();
    forge(&mut fs);
    let mut want = moved(&all_files(&mut fs), "adm.old");
    assert_eq!(hand(&mut fs).unwrap().old.as_deref(), Some("adm.old"));
    assert_given(&mut fs, &want);
    let old = find(&mut fs, "/adm.old");
    assert_eq!(fs.mode(old), Ok(DMDIR | 0o700));

    assert_eq!(hand(&mut fs).unwrap().old, None);
    assert_given(&mut fs, &want);

    let keys = find(&mut fs, "/adm/keys");
    fs.write(keys, 0, b"r9:hash\n", BY).unwrap();
    want.extend(
        moved(&all_files(&mut fs), "adm.old1")
            .into_iter()
            .filter(|(path, _)| path == "/adm.old1" || path.starts_with("/adm.old1/")),
    );
    assert_eq!(hand(&mut fs).unwrap().old.as_deref(), Some("adm.old1"));
    assert_given(&mut fs, &want);

    let mut fs = old_disk();
    add(&mut fs, "adm", b"a file");
    let begun = fs.create(ROOT, "adm.new", DMDIR | 0o777, BY).unwrap();
    fs.create(begun, "mine", 0o666, BY).unwrap();
    let want = moved(&all_files(&mut fs), "adm.old");
    assert_eq!(hand(&mut fs).unwrap().old.as_deref(), Some("adm.old"));
    assert_given(&mut fs, &want);
}

/// Only what is refused is an error, and then nothing has changed.
#[test]
fn a_disk_that_is_refused_stays_as_it_is() {
    for user in ["", "none", "adm", "a:b", "a b", ".a", &"x".repeat(28)] {
        let mut fs = old_disk();
        let before = fs.dev.clone();
        assert_eq!(fs.hand_over(user, TIME), Err(ERR_NOT_OWNER), "{user}");
        assert!(fs.dev.is_like(&before));
    }
    let mut fs = old_disk();
    let file = add(&mut fs, "fill", b"");
    let mut at = 0;
    while fs.free_blocks() > 2 {
        fs.write(file, at, &[1; BLOCK], BY).unwrap();
        at += BLOCK as u64;
    }
    let before = fs.dev.clone();
    assert_eq!(fs.plan_hand_over(USER), Err(ERR_NO_ROOM));
    assert_eq!(hand(&mut fs), Err(ERR_NO_ROOM));
    assert!(fs.dev.is_like(&before));
    fs.set_len(file, at - 4 * BLOCK as u64, BY).unwrap();
    let files = all_files(&mut fs);
    hand(&mut fs).unwrap();
    assert_given(&mut fs, &files);
}

/// The disk after the whole of it, done to `disk` after a repair as a start would do.
fn done(mut disk: Disk) -> Fs<Disk> {
    repair_disk(&mut disk).unwrap();
    let mut fs = Fs::mount(disk).unwrap();
    hand(&mut fs).unwrap();
    fs
}

/// A cut anywhere leaves a disk without `/adm`, or with the old one as it was, or with the new one and
/// all done.  Doing it again ends it as if nothing had been cut, also when that is cut too.
#[test]
fn a_cut_in_a_hand_over_does_no_harm() {
    let mut starts = Vec::new();
    starts.push((old_disk(), "none"));
    let mut fs = old_disk();
    forge(&mut fs);
    starts.push((fs, "adm.old"));
    let mut fs = old_disk();
    hand(&mut fs).unwrap();
    let home = find(&mut fs, "/usr");
    set(&mut fs, home, "eve", DMDIR | 0o777);
    starts.push((fs, "none"));
    for (mut fs, old) in starts {
        let before = all_files(&mut fs);
        let is_new = before.contains_key("/adm") && old == "none";
        let want = if is_new { others(&before) } else { moved(&before, old) };
        let mut disk = fs.dev.clone();
        fs.dev.log = Some(Vec::new());
        hand(&mut fs).unwrap();
        assert_given(&mut fs, &want);
        let writes = in_steps(&disk, fs.dev.log.take().unwrap());
        for (cut, write) in writes.iter().enumerate() {
            let mut now = disk.clone();
            repair_disk(&mut now).unwrap();
            let mut now = Fs::mount(now).unwrap();
            let files = all_files(&mut now);
            if now.plan_hand_over(USER).unwrap().is_complete {
                assert_given(&mut now, &want);
            }
            if files.contains_key("/adm") && files != before {
                assert_given(&mut now, &want);
            }
            for (path, data) in &want {
                let is_there = |files: &Files, path: &str| files.get(path) == Some(data);
                let was = path.replacen(&format!("/{old}"), "/adm", 1);
                assert!(is_there(&files, path) || is_there(&files, &was), "cut {cut}: {path}");
            }
            assert_given(&mut done(disk.clone()), &want);
            if cut % 5 == 0 {
                let mut again = now.dev.clone();
                now.dev.log = Some(Vec::new());
                hand(&mut now).unwrap();
                for write in in_steps(&again, now.dev.log.take().unwrap()) {
                    again.set(&write);
                    assert_given(&mut done(again.clone()), &want);
                }
            }
            disk.set(write);
        }
        assert!(disk.is_like(&fs.dev));
    }
}

/// Only a disk with the whole `/adm` that this makes is said to be done.
#[test]
fn a_disk_that_is_not_done_is_not_said_to_be() {
    let is_complete = |fs: &mut Fs<Disk>| fs.plan_hand_over(USER).unwrap().is_complete;
    let mut fs = new_fs(200);
    set(&mut fs, ROOT, USER, DMDIR | 0o755);
    assert!(!is_complete(&mut fs), "there is no /adm");
    hand(&mut fs).unwrap();
    assert!(is_complete(&mut fs));
    let disk = fs.dev.clone();
    type Change = fn(&mut Fs<Disk>);
    let changes: [Change; 9] = [
        |fs| {
            let id = find(fs, "/adm");
            set(fs, id, "adm", DMDIR | 0o777);
        },
        |fs| {
            let id = find(fs, "/adm");
            set(fs, id, "eve", DMDIR | 0o755);
        },
        |fs| {
            let id = find(fs, "/adm/keys");
            set(fs, id, "adm", 0o644);
        },
        |fs| {
            let id = find(fs, "/adm/keys");
            fs.remove(id, BY).unwrap();
        },
        |fs| {
            for name in ["owner", "users"] {
                let id = find(fs, &format!("/adm/{name}"));
                fs.set_len(id, 0, BY).unwrap();
                set(fs, id, "adm", 0o644);
            }
        },
        |fs| {
            for (name, text) in [
                ("owner", "r9:eve:eve\n3:x nologin\n"),
                ("users", "1:adm:adm:\n2:r9:eve:eve\n3:x:r9:eve:eve\n3:x:\n"),
            ] {
                let id = find(fs, &format!("/adm/{name}"));
                fs.set_len(id, 0, BY).unwrap();
                fs.write(id, 0, text.as_bytes(), BY).unwrap();
                set(fs, id, "adm", 0o644);
            }
        },
        |fs| {
            let id = add(fs, "more", b"");
            set(fs, id, "eve", 0o644);
        },
        |fs| {
            let id = add(fs, "more", b"");
            set(fs, id, USER, 0o664);
        },
        |fs| {
            let id = fs.create(ROOT, "adm.new", DMDIR | 0o755, BY).unwrap();
            set(fs, id, "adm", DMDIR | 0o755);
        },
    ];
    for (at, change) in changes.iter().enumerate() {
        let mut fs = Fs::mount(disk.clone()).unwrap();
        change(&mut fs);
        set(&mut fs, ROOT, USER, DMDIR | 0o755);
        assert!(!is_complete(&mut fs), "change {at}");
        hand(&mut fs).unwrap();
        assert!(is_complete(&mut fs), "change {at}");
    }
    let mut fs = Fs::mount(disk).unwrap();
    assert!(!fs.plan_hand_over("ann").unwrap().is_complete);
}

/// A disk that is nearly full is refused before anything is written, or else can always be ended,
/// also for another user, and also when the root has to grow by a block of pointers.
#[test]
fn a_cut_on_a_full_disk_can_be_ended() {
    for (names, has_old) in [(0, false), (0, true), (1, false), (2, false), (2, true), (3, true)] {
        cut_when_full(DIRECT * 8 - names, has_old);
    }
}

/// Cut the step on disks with ever less room, whose root has `names` names.
fn cut_when_full(names: usize, has_old: bool) {
    let mut fs = new_fs(400);
    if has_old {
        forge(&mut fs);
    }
    for at in 0..names - usize::from(has_old) {
        fs.create(ROOT, &format!("n{at}"), 0o666, BY).unwrap();
    }
    let fill = find(&mut fs, "/n0");
    let mut at = 0;
    while fs.free_blocks() > 12 {
        fs.write(fill, at, &[1; BLOCK], BY).unwrap();
        at += BLOCK as u64;
    }
    let mut refused = 0;
    while fs.free_blocks() > 0 {
        let mut now = Fs::mount(fs.dev.clone()).unwrap();
        let before = all_files(&mut now);
        let before = if has_old { moved(&before, "adm.old") } else { before };
        now.dev.log = Some(Vec::new());
        let result = hand(&mut now);
        let writes = now.dev.log.take().unwrap();
        if result.is_err() {
            assert_eq!((result, writes), (Err(ERR_NO_ROOM), vec![]));
            refused += 1;
        } else {
            let mut disk = fs.dev.clone();
            for write in &writes {
                disk.set(write);
                assert_given(&mut done(disk.clone()), &before);
                let mut other = disk.clone();
                repair_disk(&mut other).unwrap();
                let mut other = Fs::mount(other).unwrap();
                other.hand_over("ann", TIME).unwrap();
                assert!(others(&all_files(&mut other)) == before);
            }
        }
        fs.write(fill, at, &[1; BLOCK], BY).unwrap();
        at += BLOCK as u64;
    }
    assert!((1..9).contains(&refused), "{names} {refused}");
}

/// A file that lost its directory in a cut is counted, and is no damage.
#[test]
fn a_lost_file_can_be_looked_at() {
    let mut fs = new_fs(400);
    set(&mut fs, ROOT, USER, DMDIR | 0o755);
    let dir = fs.create(ROOT, "dir", DMDIR | 0o755, BY).unwrap();
    let file = fs.create(dir, "file", 0o666, BY).unwrap();
    set(&mut fs, file, USER, 0o666);
    fs.open(file).unwrap();
    fs.remove(file, BY).unwrap();
    fs.remove(dir, BY).unwrap();
    let disk = fs.dev.clone();
    let plan = Fs::mount(disk.clone()).unwrap().plan_hand_over(USER).unwrap();
    assert_eq!(plan.open_in, [("no directory".into(), 1)]);
    let mut fs = done(disk);
    assert!(fs.plan_hand_over(USER).unwrap().is_complete);
}

/// What was made for one user and cut while it was removed is known as that for another one too.
#[test]
fn a_step_that_was_done_can_be_cut_and_ended_for_another_user() {
    let mut fs = old_disk();
    let files = all_files(&mut fs);
    hand(&mut fs).unwrap();
    let mut disk = fs.dev.clone();
    fs.dev.log = Some(Vec::new());
    hand(&mut fs).unwrap();
    for write in fs.dev.log.take().unwrap() {
        disk.set(&write);
        let mut cut = disk.clone();
        repair_disk(&mut cut).unwrap();
        let mut cut = Fs::mount(cut).unwrap();
        assert_eq!(cut.hand_over("ann", TIME).unwrap().old, None);
        assert!(others(&all_files(&mut cut)) == files);
    }
}

/// Two entries of one name, as only a change of the disk's own bytes makes, are refused before anything
/// is written: the second would take the place of the first.
#[test]
fn two_directories_of_one_name_are_refused() {
    for (first, second) in [("adm", "adm"), ("adm.new", "adm.new"), ("adm.old", "adm.old")] {
        let mut fs = old_disk();
        forge(&mut fs);
        let adm = find(&mut fs, "/adm");
        fs.wstat(adm, &Stat { name: "odd", ..Stat::unchanged() }, BY).unwrap();
        for name in [first, "xxx"] {
            let id = fs.create(ROOT, name, DMDIR | 0o755, BY).unwrap();
            set(&mut fs, id, "adm", DMDIR | 0o755);
        }
        let mut disk = fs.dev.clone();
        for at in 0..disk.count {
            let block = disk.block(at);
            for slot in 0..BLOCK / SECTOR {
                let place = slot * SECTOR;
                if block[place..place + 16].windows(4).any(|part| part == b"\x03xxx") {
                    let from = (place..).find(|&at| block[at..].starts_with(b"\x03xxx")).unwrap();
                    disk.change(at, |block| {
                        block[from] = second.len() as u8;
                        block[from + 1..][..second.len()].copy_from_slice(second.as_bytes());
                    });
                }
            }
        }
        let mut fs = Fs::mount(disk.clone()).unwrap();
        assert_eq!(list(&mut fs, ROOT, 4096).iter().filter(|(name, _)| name == first).count(), 2);
        assert_eq!(fs.plan_hand_over(USER), Err(ERR_TWO_NAMES));
        assert_eq!(hand(&mut fs), Err(ERR_TWO_NAMES));
        assert!(fs.dev.is_like(&disk));
    }
}

/// What an old `/adm` has that can't be read is put aside with it.  A flush that fails is an error.
#[test]
fn an_old_text_that_cannot_be_read_is_put_aside() {
    let mut fs = old_disk();
    forge(&mut fs);
    let before = fs.dev.clone();
    let users = |at: &u32| before.block(*at).starts_with(EVES);
    let block = (0..before.count).find(users).unwrap();
    fs.dev.failing.insert(block);
    assert_eq!(hand(&mut fs).unwrap().old.as_deref(), Some("adm.old"));
    assert_eq!(fs.plan_hand_over(USER).map(|plan| (plan.others, plan.open)), Ok((0, 0)));

    let mut fs = Fs::mount(before).unwrap();
    fs.dev.is_flush_failing = true;
    assert_eq!(hand(&mut fs), Err(disk::ERR_DISK));
}

/// A write that fails is an error, and what it leaves can be done again.  So is a block that can't be
/// read, and nothing is written when the plan already comes to that.
#[test]
fn a_disk_that_fails_is_not_said_to_be_given() {
    let mut fs = old_disk();
    forge(&mut fs);
    let want = moved(&all_files(&mut fs), "adm.old");
    for writes in 0.. {
        let mut fs = Fs::mount(fs.dev.clone()).unwrap();
        fs.dev.writes_left = writes;
        if hand(&mut fs).is_ok() {
            assert!(writes > 20);
            break;
        }
        fs.dev.writes_left = usize::MAX;
        assert_given(&mut done(fs.dev), &want);
    }
    for block in 1..fs.layout().data {
        let mut fs = Fs::mount(fs.dev.clone()).unwrap();
        fs.dev.failing.insert(block);
        let before = fs.dev.clone();
        let plan = fs.plan_hand_over(USER);
        let result = hand(&mut fs);
        if plan.is_err() {
            assert_eq!(result, plan);
            assert!(fs.dev.is_like(&before), "block {block}");
        }
        if let Err(err) = result {
            assert!([disk::ERR_DISK, ERR_STOPPED].contains(&err), "block {block}: {err}");
        }
    }
}
