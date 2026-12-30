use super::*;
use crate::dev::ERR_PERM;
use crate::proc::note;

fn user(name: &str) -> User {
    User::new(name.as_bytes()).expect("a name")
}

/// Make `pid` the running process.
fn switch_to(pid: Pid) {
    mach().current.store(pid, Ordering::Relaxed);
}

fn user_of(pid: Pid) -> String {
    info(pid).expect("it lives").user.as_str().into()
}

/// A process with open files of its own.
fn process(name: &str) -> Pid {
    drop(run_for_test(name));
    up().expect("it runs")
}

#[test]
fn a_name_is_one_word() {
    let long = "x".repeat(USER_LEN);
    for name in ["r9", "none", "adm", "a", "_", "A.b_9", "zo\u{eb}", &long] {
        assert_eq!(user(name).as_str(), name);
    }
    let too_long = "x".repeat(USER_LEN + 1);
    for name in [
        "",
        ".",
        ".a",
        "a b",
        "a\n",
        "a:b",
        "a,b",
        "a/b",
        "a-b",
        "a\0",
        "a\u{85}",
        "a\u{2028}",
        &too_long,
    ] {
        assert_eq!(User::new(name.as_bytes()), Err(ERR_BADUSER), "{name:?}");
    }
    assert_eq!(User::new(b"a\xff"), Err(ERR_BADUSER));
}

/// The host's owner may become anybody, all may become nobody, and nothing leads back.
#[test]
fn only_the_owner_takes_a_name() {
    let _lock = lock_for_test();
    reset_for_test();
    let [a, b] = ["a", "b"].map(process);
    let group = note::group(b);
    assert_eq!(user_of(b), "r9");
    assert_eq!(become_user(user("ann")), Ok(()));
    assert_eq!((user_of(a), user_of(b)), ("r9".into(), "ann".into()));
    let of_ann = note::group(b);
    assert_ne!(group, of_ann);
    for name in ["ann", "bob", "r9"] {
        assert_eq!(become_user(user(name)), Err(ERR_PERM));
    }
    assert_eq!((user_of(b), note::group(b)), ("ann".into(), of_ann));
    for _ in 0..2 {
        assert_eq!(become_user(user(NOBODY)), Ok(()));
        assert_eq!(user_of(b), NOBODY);
    }
    assert_eq!(become_user(user("r9")), Err(ERR_PERM));
    reset_for_test();
}

/// Who shares a group would go on with what the other opens, binds or sets.
#[test]
fn who_shares_a_group_stays_who_they_are() {
    let _lock = lock_for_test();
    reset_for_test();
    let [a, b] = ["a", "b"].map(process);
    let group = note::group(a);
    let share = |which: usize| {
        let old = with_table(|table| {
            let [a, b] = [a, b].map(|pid| table.slot_of(pid).expect("it lives"));
            let (fdg, ns, env) = {
                let a = &table.procs[a];
                (a.fdg.clone(), a.ns.clone(), a.env.clone())
            };
            let b = &mut table.procs[b];
            match which {
                0 => (core::mem::replace(&mut b.fdg, fdg), None, None),
                1 => (None, core::mem::replace(&mut b.ns, ns), None),
                _ => (None, None, core::mem::replace(&mut b.env, env)),
            }
        });
        drop(old);
    };
    for which in 0..3 {
        share(which);
        for (pid, name) in [(a, NOBODY), (b, "ann")] {
            switch_to(pid);
            assert_eq!(become_user(user(name)), Err(ERR_SHARED), "{which}");
        }
        assert_eq!((user_of(a), note::group(a)), ("r9".into(), group));
        regroup(RFFDG | RFNAMEG | RFENVG).expect("there is memory");
    }
    switch_to(a);
    assert_eq!(become_user(user(NOBODY)), Ok(()));
    assert_eq!((user_of(a), user_of(b)), (NOBODY.into(), "r9".into()));
    reset_for_test();
}

/// The owner's processes go with the name, those of others stay, and it is done once.
#[test]
fn the_owner_is_named_once() {
    let _lock = lock_for_test();
    reset_for_test();
    let daemon = kproc("daemon", noop, 0);
    let [a, b, c] = ["a", "b", "c"].map(process);
    become_user(user("ann")).expect("the owner may");
    assert_eq!(set_host_owner(user("ann")), Err(ERR_PERM));
    switch_to(b);
    for name in [NOBODY, "adm"] {
        assert_eq!(set_host_owner(user(name)), Err(ERR_BADUSER));
    }
    assert_eq!(set_host_owner(user("eve")), Ok(()));
    assert_eq!(host_owner(), user("eve"));
    let names = [daemon, a, b, c].map(user_of);
    assert_eq!(names, ["eve", "eve", "eve", "ann"]);
    assert_eq!(set_host_owner(user("eve")), Err(ERR_PERM));
    assert_eq!(user_of(process("d")), "eve");
    assert_eq!(user_of(kproc("later", noop, 0)), "eve");
    assert_eq!(become_user(user("bob")), Ok(()));
    reset_for_test();
}

/// A user can't take the last processes, which are the host's owner's.
#[test]
fn the_owner_finds_a_process() {
    let _lock = lock_for_test();
    reset_for_test();
    let [ann, host] = ["ann", "r9"].map(process);
    switch_to(ann);
    become_user(user("ann")).expect("the owner may");
    let forks = || (0..NPROC).take_while(|_| rfork(RFPROC, 1).is_ok()).count();
    assert_eq!(forks(), NPROC - NPROC_KEPT - 2);
    switch_to(host);
    assert_eq!(forks(), NPROC_KEPT);
    reset_for_test();
}
