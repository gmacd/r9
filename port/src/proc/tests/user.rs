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
    let lend = |space| {
        with_table(|table| {
            let b = table.slot_of(b).expect("it lives");
            core::mem::replace(&mut table.procs[b].space, space)
        })
    };
    let of_a = with_table(|table| table.procs[table.slot_of(a).expect("it lives")].space.clone());
    let own = lend(of_a);
    switch_to(a);
    assert_eq!(become_user(user(NOBODY)), Err(ERR_SHARED));
    for (membership, result) in [
        (Membership::Kept, Err(ERR_SHARED)),
        (Membership::Left, Ok(())),
        (Membership::Full, Err(ERR_SHARED)),
    ] {
        with_table(|table| {
            let b = table.slot_of(b).expect("it lives");
            table.procs[b].membership = membership;
        });
        assert_eq!(become_user(user(NOBODY)), result, "{membership:?}");
    }
    drop(lend(own));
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

/// The process `pid` has run another program.
fn exec(pid: Pid) {
    with_table(|table| {
        let idx = table.slot_of(pid).expect("it lives");
        table.procs[idx].is_closed = false;
    });
}

/// A process of the user `name` that has run another program since it became that.
fn process_of(name: &str) -> Pid {
    let pid = process(name);
    if name != "r9" {
        become_user(user(name)).expect("the owner may");
        exec(pid);
    }
    pid
}

/// Open the file `name` of the process `pid`.
fn open(pid: Pid, name: &str, mode: u64) -> crate::Result<Arc<Chan>> {
    let ns = crate::namespace::boot()?;
    let path = std::format!("#p/{pid}/{name}");
    crate::dev::open(crate::namespace::lookup(&ns, path.as_bytes(), true)?, mode)
}

const PRIVATE: [(&str, u64); 13] = [
    ("ctl", ORDWR),
    ("ctl", OREAD),
    ("regs", OREAD),
    ("regs", OWRITE),
    ("fpregs", ORDWR),
    ("mem", OREAD),
    ("mem", ORDWR),
    ("note", OWRITE),
    ("notepg", OWRITE),
    ("noteid", OREAD),
    ("fd", OREAD),
    ("segment", OREAD),
    ("syscall", OREAD),
];

/// Everybody sees that a process is there, and only its user and the host's owner look into it.
#[test]
fn a_process_is_its_users() {
    let _lock = lock_for_test();
    reset_for_test();
    let [host, ann, anns, bob, none, other_none] =
        ["r9", "ann", "ann", "bob", "none", "none"].map(process_of);
    for (caller, target, may) in [
        (host, ann, true),
        (host, none, true),
        (ann, anns, true),
        (ann, ann, true),
        (none, none, true),
        (ann, host, false),
        (ann, bob, false),
        (ann, none, false),
        (none, ann, false),
        (none, host, false),
        (none, other_none, false),
    ] {
        switch_to(caller);
        for name in ["status", "args", "ns"] {
            assert_eq!(open(target, name, OREAD).err(), None, "{caller} {target} {name}");
        }
        for (name, mode) in PRIVATE {
            let refused = (!may).then_some(ERR_PERM);
            assert_eq!(open(target, name, mode).err(), refused, "{caller} {target} {name}");
        }
        assert_eq!(open(target, "text", OREAD).err(), (!may).then_some(ERR_PERM));
    }
    reset_for_test();
}

/// Until it runs another program, one that has changed its user is the host's owner's only, and so
/// is a file that was opened before.
#[test]
fn a_new_user_waits_for_the_next_program() {
    let _lock = lock_for_test();
    reset_for_test();
    let [ann, login] = ["ann", "r9"].map(process_of);
    let before = open(login, "noteid", OREAD).expect("it is its own");
    let read = |chan: &Chan| crate::dev::read(chan, 0, &mut [0; 32]).err();
    assert_eq!(read(&before), None);
    become_user(user("ann")).expect("the owner may");
    for caller in [login, ann] {
        switch_to(caller);
        assert_eq!(open(login, "mem", OREAD).err(), Some(ERR_PERM));
        assert_eq!(read(&before), Some(ERR_PERM));
        assert_eq!(open(login, "status", OREAD).err(), None);
    }
    exec(login);
    assert_eq!((open(login, "mem", OREAD).err(), read(&before)), (None, None));
    switch_to(process_of("bob"));
    assert_eq!(read(&before), Some(ERR_PERM));
    reset_for_test();
}

/// An open file is worth no more in the hands of another user.
#[test]
fn a_file_asks_again_at_each_use() {
    let _lock = lock_for_test();
    reset_for_test();
    let [target, ann, bob] = ["ann", "ann", "bob"].map(process_of);
    switch_to(ann);
    let files = PRIVATE.map(|(name, mode)| (name, mode, open(target, name, mode).expect(name)));
    switch_to(bob);
    for (name, mode, file) in &files {
        if *mode != OWRITE {
            assert_eq!(crate::dev::read(file, 0, &mut [0; 8]), Err(ERR_PERM), "{name}");
        }
        if *mode != OREAD {
            assert_eq!(crate::dev::write(file, 0, b"kill"), Err(ERR_PERM), "{name}");
        }
    }
    reset_for_test();
}

/// A note to a group passes over those that the sender may not send one to.
#[test]
fn a_note_to_a_group_goes_to_ones_own() {
    let _lock = lock_for_test();
    reset_for_test();
    let [host, ann, anns, bobs] = ["r9", "ann", "ann", "bob"].map(process_of);
    let set_group = |group| {
        with_table(|table| {
            for pid in [ann, anns, bobs] {
                let idx = table.slot_of(pid).expect("it lives");
                table.procs[idx].note_group = group;
            }
        });
    };
    set_group(note::group(ann).expect("it lives"));
    let has_note = |pid| {
        with_table(|table| {
            let idx = table.slot_of(pid).expect("it lives");
            table.procs[idx].notes.as_ref().is_some_and(|notes| notes.oldest().is_some())
        })
    };
    let note = note::Note::new(b"hello").expect("it is short");
    switch_to(ann);
    assert_eq!(note::post_group(anns, &note), Ok(()));
    assert_eq!([ann, anns, bobs].map(has_note), [false, true, false]);
    switch_to(host);
    assert_eq!(note::post_group(ann, &note), Ok(()));
    assert_eq!([ann, anns, bobs].map(has_note), [true; 3]);
    reset_for_test();
}

/// The interrupt key goes to the groups of one's own processes and to nobody else's.
#[test]
fn the_interrupt_key_goes_to_ones_own() {
    let _lock = lock_for_test();
    reset_for_test();
    let [host, ann, anns, bob] = ["r9", "ann", "ann", "bob"].map(process_of);
    let may = || [host, ann, anns, bob].map(|pid| group_to_interrupt(pid) != Err(ERR_PERM));
    switch_to(ann);
    assert_eq!(may(), [false, true, true, false]);
    switch_to(host);
    assert_eq!(may(), [true; 4]);
    become_user(user("ann")).expect("the owner may");
    assert_eq!(may(), [true, true, true, false]);
    switch_to(ann);
    assert_eq!(group_to_interrupt(host), Err(ERR_PERM));
    assert_eq!(group_to_interrupt(9999), Err(ERR_GONE));
    let ns = crate::namespace::boot().expect("there is memory");
    let console = crate::namespace::lookup(&ns, b"#c/consctl", true).expect("it is there");
    let console = crate::dev::open(console, OWRITE).expect("it opens");
    let write = |text: &str| crate::dev::write(&console, 0, text.as_bytes());
    assert_eq!(write(&std::format!("notegroup {bob}")), Err(ERR_PERM));
    assert!(write(&std::format!("notegroup {anns}")).is_ok());
    reset_for_test();
}

/// A child that is forked after the change is closed too, also when its parent runs another program,
/// and one from before is still the host's owner's.
#[test]
fn a_child_is_closed_as_its_parent_was() {
    const OWN: u64 = RFFDG | RFNAMEG | RFENVG;
    let _lock = lock_for_test();
    reset_for_test();
    let [ann, login] = ["ann", "r9"].map(process_of);
    let before = rfork(RFPROC | OWN, 1).expect("there is room") as Pid;
    become_user(user("ann")).expect("the owner may");
    let after = rfork(RFPROC, 1).expect("there is room") as Pid;
    exec(login);
    switch_to(ann);
    let may = |pid| open(pid, "mem", OREAD).is_ok();
    assert_eq!([login, before, after].map(may), [true, false, false]);
    exec(after);
    assert!(may(after));
    reset_for_test();
}

/// A process that is gone says so to everybody.
#[test]
fn a_process_that_is_gone_says_so() {
    let _lock = lock_for_test();
    reset_for_test();
    let [host, ann, none] = ["r9", "ann", "none"].map(process_of);
    let gone = process_of("ann");
    switch_to(ann);
    let file = open(gone, "noteid", OREAD).expect("it is her own");
    end_for_test(gone);
    for caller in [host, ann, none] {
        switch_to(caller);
        assert_eq!(crate::dev::read(&file, 0, &mut [0; 8]), Err(ERR_GONE));
        assert_eq!(open(gone, "noteid", OREAD).err(), Some(ERR_GONE));
    }
    reset_for_test();
}

/// Others see in the list of crashes only what ended of their own.
#[test]
fn a_crash_is_its_users() {
    let _lock = lock_for_test();
    reset_for_test();
    crash::clear();
    let callers = ["r9", "ann", "bob", "none", "none"].map(process_of);
    for pid in callers {
        switch_to(pid);
        crash::record(DeathReason::new(), crate::arch::Links { pc: 0, lr: 0, fp: 0 });
    }
    become_user(user(NOBODY)).expect("all may");
    crash::record(DeathReason::new(), crate::arch::Links { pc: 0, lr: 0, fp: 0 });
    let seen = callers.map(|pid| {
        switch_to(pid);
        crash::all().expect("there is memory").len()
    });
    assert_eq!(seen, [6, 1, 1, 1, 0]);
    crash::clear();
    reset_for_test();
}
