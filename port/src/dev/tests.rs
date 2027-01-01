//! Who may do what with the files of the devices.

use super::*;
use crate::namespace::{self, Nspace};
use crate::proc::{become_user, lock_for_test, regroup, reset_for_test, run_for_test};
use crate::syscall::{MAFTER, MCREATE, MREPL, OEXEC, RFENVG, RFFDG, RFNAMEG};

/// What each file of the kernel lets the host's owner do, and everybody else: 4 to read, 2 to
/// write and 1 to execute.
const FILES: [(&str, u32, u32); 39] = [
    ("/", 5, 5),
    ("/boot", 5, 5),
    ("/dev", 5, 5),
    ("/dev/cons", 6, 6),
    ("/dev/null", 6, 6),
    ("/dev/zero", 6, 6),
    ("/dev/consctl", 2, 2),
    ("/dev/pid", 4, 4),
    ("/dev/ppid", 4, 4),
    ("/dev/time", 6, 4),
    ("/dev/user", 6, 6),
    ("/dev/hostowner", 6, 4),
    ("/dev/kmesg", 4, 4),
    ("#w", 5, 5),
    ("#w/wdctl", 6, 4),
    ("#$/pci", 5, 5),
    ("#f", 5, 5),
    ("#f/fb", 6, 0),
    ("#f/fbctl", 6, 0),
    ("#i", 5, 5),
    ("#i/mouse", 4, 0),
    ("#i/kbd", 4, 0),
    ("#i/mousein", 2, 0),
    ("#i/kbdin", 2, 0),
    ("#A", 5, 5),
    ("#A/audio", 2, 0),
    ("#A/volume", 6, 0),
    ("#A/audiostat", 4, 4),
    ("#S", 5, 5),
    ("#u/usb", 5, 5),
    ("#u/usb/ctl", 4, 4),
    ("/srv", 7, 7),
    ("/srv/shared", 6, 6),
    ("/srv/private", 6, 0),
    ("#g", 7, 7),
    ("#g/private/ctl", 6, 0),
    ("#g/private/data", 6, 0),
    ("/env", 7, 7),
    ("/env/v", 6, 6),
];

/// A running process of the user `name`, and its name space.
fn run_as(name: &str) -> Arc<Nspace> {
    drop(run_for_test(name));
    if name != "r9" {
        become_user(User::new(name.as_bytes()).expect("a name")).expect("the owner may");
    }
    let ns = namespace::boot().expect("there is memory");
    drop(namespace::create(&ns, b"/env/v", OWRITE, 0).expect("the environment is one's own"));
    ns
}

#[test]
fn each_file_is_for_whom_it_says() {
    let _lock = lock_for_test();
    reset_for_test();
    let owners = run_as("r9");
    let posts = [("/srv/shared", OWRITE, 0o666), ("/srv/private", OWRITE, 0o600)];
    let made = posts.into_iter().chain([("#g/private", OREAD, ninep::DMDIR | 0o700)]);
    for (path, mode, perm) in made.clone() {
        drop(namespace::create(&owners, path.as_bytes(), mode, perm).expect(path));
    }
    for name in ["r9", "ann", "none"] {
        let ns = run_as(name);
        for (path, host, others) in FILES {
            let chan = namespace::lookup(&ns, path.as_bytes(), true).expect(path);
            let dev = DEVICES[chan.dev()].dev;
            let allowed = if name == "r9" { host } else { others };
            for needs in 1..8 {
                let is_allowed = needs & !allowed == 0;
                let result = check(dev, chan.qid(), needs);
                assert_eq!(
                    result,
                    if is_allowed { Ok(()) } else { Err(ERR_PERM) },
                    "{path} {name}"
                );
            }
        }
    }
    drop(run_for_test("owner"));
    for (path, ..) in made {
        assert_eq!(namespace::remove(&owners, path.as_bytes()), Ok(()));
    }
    reset_for_test();
}

/// The records of the files that aren't everybody's say the same as the checks.
#[test]
fn a_record_has_the_mode() {
    let _lock = lock_for_test();
    reset_for_test();
    let ns = run_as("r9");
    for (path, mode) in [
        ("#f/fb", 0o600),
        ("#f/fbctl", 0o600),
        ("#i/mouse", 0o400),
        ("#i/mousein", 0o200),
        ("#A/audio", 0o220),
        ("#A/volume", 0o660),
        ("#A/audiostat", 0o444),
        ("#w/wdctl", 0o644),
        ("/dev/time", 0o644),
        ("/env/v", 0o600),
    ] {
        let chan = namespace::lookup(&ns, path.as_bytes(), true).expect(path);
        let mut buf = [0; RECORD_MAX];
        let len = stat(&chan, &mut buf).expect("a record");
        assert_eq!(ninep::Stat::decode(&buf[..len]).expect("it decodes").mode, mode, "{path}");
    }
    reset_for_test();
}

/// An open needs what it is for, by whatever name the file is reached, and a refused one is not
/// seen by the device.
#[test]
fn an_open_needs_what_it_is_for() {
    let _lock = lock_for_test();
    reset_for_test();
    let ns = run_as("ann");
    let open = |path: &str, mode| {
        namespace::lookup(&ns, path.as_bytes(), true).and_then(|chan| open(chan, mode)).err()
    };
    let bin = namespace::lookup(&ns, b"/bin", false).expect("it is there");
    let console = namespace::lookup(&ns, b"#c", true).expect("it is there");
    ns.bind(&console, &bin, crate::syscall::MREPL).expect("it binds");
    for path in ["/dev/time", "#c/time", "/bin/time"] {
        assert_eq!(open(path, OREAD), None);
        for mode in [OWRITE, ORDWR, OREAD | OTRUNC, OWRITE | ORCLOSE] {
            assert_eq!(open(path, mode), Some(ERR_PERM), "{path} {mode}");
        }
        assert_eq!(namespace::create(&ns, path.as_bytes(), OWRITE, 0o666).err(), Some(ERR_PERM));
    }
    assert_eq!(open("/dev/cons", OEXEC), Some(ERR_PERM));
    assert_eq!(open("#i/kbd", OREAD), Some(ERR_PERM));
    drop(run_for_test("owner"));
    assert_eq!(open("#i/kbd", OREAD), None);
    reset_for_test();
}

/// Only the host's owner takes a name away that is the host's, and everybody a variable.
#[test]
fn a_remove_is_for_the_owner() {
    let _lock = lock_for_test();
    reset_for_test();
    drop(run_for_test("owner"));
    let ns = namespace::boot().expect("there is memory");
    for (path, perm) in [("/srv/post", 0o666), ("#g/segment", ninep::DMDIR | 0o777)] {
        let mode = if perm & ninep::DMDIR != 0 { OREAD } else { OWRITE };
        drop(namespace::create(&ns, path.as_bytes(), mode, perm).expect(path));
    }
    let owner = crate::proc::up();
    let anns = run_as("ann");
    for path in ["/srv/post", "#g/segment"] {
        assert_eq!(namespace::remove(&anns, path.as_bytes()), Err(ERR_PERM));
    }
    assert_eq!(namespace::remove(&anns, b"/env/v"), Ok(()));
    regroup(RFFDG | RFNAMEG | RFENVG).expect("there is memory");
    crate::mach::mach().current.store(owner.expect("it runs"), Ordering::Relaxed);
    for path in ["/srv/post", "#g/segment"] {
        assert_eq!(namespace::remove(&ns, path.as_bytes()), Ok(()));
    }
    reset_for_test();
}

/// A create by the host's owner takes the place of a name that another user made, which then can't be
/// made again by them, and what they have open is another file.  Files in a segment's directory are
/// opened, as ever.
#[test]
fn the_owner_takes_a_name_from_others() {
    let _lock = lock_for_test();
    reset_for_test();
    drop(run_for_test("owner"));
    let owner = crate::proc::up().expect("it runs");
    let ns = namespace::boot().expect("there is memory");
    let anns = run_as("ann");
    let ann = crate::proc::up().expect("it runs");
    let run = |pid| crate::mach::mach().current.store(pid, Ordering::Relaxed);
    let names = [("/srv/post", OWRITE, 0o600), ("#g/segment", OREAD, ninep::DMDIR | 0o700)];
    for (path, mode, perm) in names {
        let make = |ns| namespace::create(ns, path.as_bytes(), mode, perm);
        let theirs = make(&anns).expect(path);
        run(owner);
        let ours = make(&ns).expect(path);
        assert_ne!(ours.qid(), theirs.qid(), "{path}");
        let found = namespace::lookup(&ns, path.as_bytes(), true).expect(path);
        assert_eq!(found.qid(), ours.qid(), "{path}");
        run(ann);
        assert!(make(&anns).is_err(), "{path}");
        assert!(remove(theirs).is_err(), "{path}");
        run(owner);
        assert!(namespace::lookup(&ns, path.as_bytes(), true).is_ok(), "{path}");
        if mode == OWRITE {
            assert_eq!(make(&ns).err(), Some(ERR_EXISTS), "the owner's own name stays");
        }
        run(ann);
    }
    let theirs = namespace::create(&anns, b"#g/anns", OREAD, ninep::DMDIR | 0o777).expect("made");
    run(owner);
    namespace::create(&ns, b"#g/anns/ctl", OWRITE, 0).expect("it opens");
    drop(theirs);
    for path in ["/srv/post", "#g/segment", "#g/anns"] {
        assert_eq!(namespace::remove(&ns, path.as_bytes()), Ok(()), "{path}");
    }
    reset_for_test();
}

/// A create by the host's owner takes no name where the new file would be elsewhere in a union, or where
/// something is mounted on the name.  It says that the file exists then.
#[test]
fn the_owner_takes_a_name_only_in_its_place() {
    let _lock = lock_for_test();
    reset_for_test();
    drop(run_for_test("owner"));
    let owner = crate::proc::up().expect("it runs");
    let ns = namespace::boot().expect("there is memory");
    let anns = run_as("ann");
    let make = |ns, path: &str| namespace::create(ns, path.as_bytes(), OWRITE, 0o666);
    let find = |path: &str, cross| namespace::lookup(&ns, path.as_bytes(), cross).expect("there");
    let theirs = make(&anns, "/srv/union").expect("it is made");
    make(&anns, "/srv/bound").expect("it is made");
    crate::mach::mach().current.store(owner, Ordering::Relaxed);

    let place = find("/bin", false);
    ns.bind(&find("#s", true), &place, MREPL).expect("it binds");
    assert_eq!(make(&ns, "/bin/union").err(), Some(ERR_EXISTS), "no member takes files");
    ns.bind(&find("#e", true), &place, MAFTER | MCREATE).expect("it binds");
    assert_eq!(make(&ns, "/bin/union").err(), Some(ERR_EXISTS), "it would be a variable");
    assert_eq!(find("/bin/union", true).qid(), theirs.qid());

    make(&ns, "/srv/place").expect("it is made");
    let place = find("/srv/place", false);
    ns.bind(&find("/srv/bound", true), &place, MREPL).expect("it binds");
    assert_eq!(make(&ns, "/srv/place").err(), Some(ERR_EXISTS));
    for count in 0.. {
        let (made, is_short) = crate::testalloc::without_allocation_if_any(count, || {
            make(&ns, "/srv/place").map(drop)
        });
        if !is_short {
            assert!(count > 6, "two walks and a look at the directory");
            break;
        }
        assert_eq!(made, Err(ERR_NOMEM), "allocation {count}");
    }
    ns.unmount(None, &find("/srv/place", false)).expect("it can be undone");
    for path in ["/srv/union", "/srv/bound", "/srv/place"] {
        assert_eq!(namespace::remove(&ns, path.as_bytes()), Ok(()), "{path}");
    }
    reset_for_test();
}

/// A create by the host's owner works, and the name is theirs, wherever another user removes the file
/// of that name, or makes it, or both.
#[test]
fn the_owner_gets_a_name_that_changes_meanwhile() {
    let _lock = lock_for_test();
    reset_for_test();
    drop(run_for_test("owner"));
    let owner = crate::proc::up().expect("it runs");
    let ns = namespace::boot().expect("there is memory");
    let anns = run_as("ann");
    let ann = crate::proc::up().expect("it runs");
    let run = |pid| crate::mach::mach().current.store(pid, Ordering::Relaxed);
    const PATH: &[u8] = b"/srv/race";
    let make = |ns: &Nspace| namespace::create(ns, PATH, OWRITE, 0o600);
    for (is_there, removes, makes) in [
        (true, true, false),
        (true, true, true),
        (true, false, true),
        (false, true, true),
        (false, false, true),
    ] {
        for after in 0.. {
            if is_there {
                run(ann);
                make(&anns).expect("it is made");
            }
            run(owner);
            let theirs = Arc::clone(&anns);
            let other = move || {
                run(ann);
                if removes {
                    let _ = namespace::remove(&theirs, PATH);
                }
                if makes {
                    let _ = make(&theirs);
                }
                run(owner);
            };
            let (made, is_cut) = crate::arch::preempt_after(after, other, || make(&ns));
            let case = (is_there, removes, makes, after);
            let made = made.unwrap_or_else(|err| panic!("{case:?}: {err}"));
            let found = namespace::lookup(&ns, PATH, true).map(|found| found.qid());
            assert!(found.is_ok_and(|found| found == made.qid()), "{case:?}");
            assert_eq!(namespace::remove(&ns, PATH), Ok(()), "{case:?}");
            if !is_cut {
                assert!(after > 10, "{case:?}");
                break;
            }
        }
    }
    reset_for_test();
}

/// A file's record names whoever is the host's owner now, and a variable's whoever asks.
#[test]
fn a_record_has_the_owners_name() {
    let _lock = lock_for_test();
    reset_for_test();
    drop(run_for_test("owner"));
    crate::proc::set_host_owner(User::new(b"eve").expect("a name")).expect("it is the first");
    drop(run_for_test("other"));
    become_user(User::new(b"ann").expect("a name")).expect("the owner may");
    let ns = namespace::boot().expect("there is memory");
    for (path, uid) in [("/dev/cons", "eve"), ("/env", "ann")] {
        let chan = namespace::lookup(&ns, path.as_bytes(), true).expect(path);
        let mut buf = [0; RECORD_MAX];
        let len = stat(&chan, &mut buf).expect("a record");
        let stat = ninep::Stat::decode(&buf[..len]).expect("it decodes");
        assert_eq!((stat.uid, stat.gid, stat.muid), (uid, "eve", uid));
    }
    reset_for_test();
}

/// What a user makes in `/srv` and `#g` is theirs, whichever of their processes asks, and the host's
/// owner may take it away.  What a process of `none` makes is for its note group only.
#[test]
fn what_is_made_belongs_to_its_maker() {
    let _lock = lock_for_test();
    for (maker, other) in [("ann", "bob"), ("ann", "none"), ("none", "none"), ("none", "ann")] {
        reset_for_test();
        let ns = run_as(maker);
        let open = |ns: &Nspace, path: &str, mode| {
            namespace::lookup(ns, path.as_bytes(), true).and_then(|chan| open(chan, mode)).err()
        };
        let make = |path: &str, mode, perm| namespace::create(&ns, path.as_bytes(), mode, perm);
        drop(make("/srv/post", OWRITE, 0o600).expect("it is made"));
        drop(make("#g/seg", OREAD, ninep::DMDIR | 0o600).expect("it is made"));
        assert_eq!(open(&ns, "#g/seg/ctl", ORDWR), None, "{maker}");
        assert_ne!(open(&ns, "/srv/post", ORDWR), Some(ERR_PERM), "{maker}");

        if maker == "ann" {
            let anns = run_as("ann");
            assert_eq!(open(&anns, "#g/seg/ctl", ORDWR), None);
            drop(namespace::create(&ns, b"/srv/other", OWRITE, 0o600).expect("it is made"));
            assert_eq!(namespace::remove(&anns, b"/srv/other"), Ok(()));
        }
        let others = run_as(other);
        for path in ["#g/seg/ctl", "/srv/post"] {
            assert_eq!(open(&others, path, OREAD), Some(ERR_PERM), "{maker} {other} {path}");
        }
        for path in ["#g/seg", "/srv/post"] {
            assert_eq!(namespace::remove(&others, path.as_bytes()), Err(ERR_PERM));
        }
        drop(run_for_test("owner"));
        for path in ["#g/seg", "/srv/post"] {
            assert_eq!(namespace::remove(&ns, path.as_bytes()), Ok(()), "{maker} {path}");
        }
    }
    reset_for_test();
}

/// The host's owner has the rights of the group and of all others on a user's file.
#[test]
fn the_hosts_owner_is_in_every_group() {
    let _lock = lock_for_test();
    reset_for_test();
    let ns = run_as("ann");
    let modes = [(0o600, false), (0o060, true), (0o006, true)];
    for (perm, _) in modes {
        let path = std::format!("/srv/{perm}");
        drop(namespace::create(&ns, path.as_bytes(), OWRITE, perm).expect("it is made"));
    }
    drop(run_for_test("owner"));
    for (perm, may) in modes {
        let path = std::format!("/srv/{perm}");
        let chan = namespace::lookup(&ns, path.as_bytes(), true).expect("it is there");
        assert_eq!(open(Arc::clone(&chan), OREAD).err() != Some(ERR_PERM), may, "{perm:o}");
        assert_eq!(remove(Arc::clone(&chan)), Ok(()));
        let again = namespace::lookup(&ns, path.as_bytes(), true).err();
        assert_eq!(again, Some(ERR_NOENT));
    }
    reset_for_test();
}

/// A name that is gone says so, and not that it is another's.
#[test]
fn a_name_that_is_gone_says_so() {
    let _lock = lock_for_test();
    reset_for_test();
    let ns = run_as("ann");
    drop(namespace::create(&ns, b"/srv/gone", OWRITE, 0o600).expect("it is made"));
    let [one, other] =
        [(); 2].map(|()| namespace::lookup(&ns, b"/srv/gone", true).expect("it is there"));
    assert_eq!((remove(one), remove(other)), (Ok(()), Err(ERR_NOENT)));
    reset_for_test();
}

/// Four pipes are left for the host's owner too.
#[test]
fn the_owner_finds_a_pipe() {
    let _lock = lock_for_test();
    reset_for_test();
    drop(run_as("ann"));
    let pipes =
        || core::iter::from_fn(|| crate::devpipe::make().ok()).collect::<std::vec::Vec<_>>();
    let anns = pipes();
    drop(run_for_test("owner"));
    let owners = pipes();
    assert_eq!((anns.len(), owners.len()), (crate::devpipe::NPIPES - 4, 4));
    drop((anns, owners));
    reset_for_test();
}

/// Whoever is not the host's owner fills no table: some places are left for the owner.
#[test]
fn the_owner_finds_a_place_when_others_took_all() {
    let _lock = lock_for_test();
    reset_for_test();
    let ns = run_as("ann");
    let fill = |ns: &Nspace, dir: &str, perm: u32, who: &str| {
        let mode = if perm & ninep::DMDIR != 0 { OREAD } else { OWRITE };
        let make = |n| namespace::create(ns, std::format!("{dir}/{who}{n}").as_bytes(), mode, perm);
        (0..100).take_while(|&n| make(n).is_ok()).count()
    };
    let anns = [fill(&ns, "/srv", 0o600, "a"), fill(&ns, "#g", ninep::DMDIR | 0o700, "a")];
    drop(run_for_test("owner"));
    let owners = [fill(&ns, "/srv", 0o600, "o"), fill(&ns, "#g", ninep::DMDIR | 0o700, "o")];
    assert_eq!(anns, [crate::devsrv::NSRV - 4, crate::devseg::NSEG - 8]);
    assert_eq!(owners, [4, 8]);
    for (dir, who, count) in [
        ("/srv", "a", anns[0]),
        ("#g", "a", anns[1]),
        ("/srv", "o", owners[0]),
        ("#g", "o", owners[1]),
    ] {
        for n in 0..count {
            let path = std::format!("{dir}/{who}{n}");
            assert_eq!(namespace::remove(&ns, path.as_bytes()), Ok(()), "{path}");
        }
    }
    reset_for_test();
}

/// Of two users that make one name with [`OEXCL`](crate::syscall::OEXCL) only one succeeds, the
/// host's owner too, wherever the other cuts in.
#[test]
fn an_exclusive_create_is_one_users() {
    let _lock = lock_for_test();
    let names = [("/srv/post", OWRITE, 0o600), ("#g/segment", OREAD, ninep::DMDIR | 0o700)];
    let mut both = std::vec::Vec::new();
    for (path, mode, perm) in names {
        for after in 0.. {
            reset_for_test();
            drop(run_for_test("owner"));
            let owner = crate::proc::up().expect("it runs");
            let ns = namespace::boot().expect("there is memory");
            let anns = run_as("ann");
            let ann = crate::proc::up().expect("it runs");
            let run = |pid| crate::mach::mach().current.store(pid, Ordering::Relaxed);
            run(owner);
            let mode = mode | crate::syscall::OEXCL;
            let theirs = std::rc::Rc::new(core::cell::Cell::new(None));
            let told = std::rc::Rc::clone(&theirs);
            let other = move || {
                crate::mach::mach().current.store(ann, Ordering::Relaxed);
                told.set(Some(namespace::create(&anns, path.as_bytes(), mode, perm)));
                crate::mach::mach().current.store(owner, Ordering::Relaxed);
            };
            let op = || namespace::create(&ns, path.as_bytes(), mode, perm);
            let (ours, cut) = crate::arch::preempt_after(after, other, op);
            let theirs = theirs.take().expect("the other ran");
            if ours.is_ok() && theirs.is_ok() {
                both.push((path, after));
            }
            drop((ours, theirs));
            let _ = namespace::remove(&ns, path.as_bytes());
            if !cut {
                break;
            }
        }
    }
    reset_for_test();
    assert_eq!(both, [], "both made it");
}
