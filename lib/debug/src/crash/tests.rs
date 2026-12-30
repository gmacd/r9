use super::*;

/// Two records as the kernel writes them.
const TEXT: &str = "\
crash 57 my rc
why fault: data abort at 0x0 pc 0x1a2c4 status 0x6
text /bin/rc
pc 0x1a2c4
lr 0x1b010
at 0x1b010
at 0x10a40

crash 60 ufault
why breakpoint
pc 0x20
lr 0x0
in note
pc 0xffffffffffffffff
lr 0x30
at 0x40

";

#[test]
fn records_have_what_the_kernel_wrote() {
    let all: Vec<_> = records(TEXT).map(Option::unwrap).collect();
    let [rc, other] = all[..] else { panic!("{all:?}") };
    assert_eq!((rc.pid, rc.name, rc.text), (57, "my rc", Some("/bin/rc")));
    assert_eq!(rc.why, "fault: data abort at 0x0 pc 0x1a2c4 status 0x6");
    assert_eq!((rc.own.pc, rc.own.lr), (0x1a2c4, 0x1b010));
    assert_eq!(rc.own.returns().collect::<Vec<_>>(), [0x1b010, 0x10a40]);
    assert_eq!(rc.interrupted, None);

    assert_eq!((other.pid, other.name, other.text), (60, "ufault", None));
    assert_eq!((other.own.pc, other.own.lr, other.own.returns().count()), (0x20, 0, 0));
    let chain = other.interrupted.unwrap();
    assert_eq!((chain.pc, chain.lr), (u64::MAX, 0x30));
    assert_eq!(chain.returns().collect::<Vec<_>>(), [0x40]);
}

#[test]
fn no_text_is_no_record() {
    assert_eq!(records("").count(), 0);
}

#[test]
fn a_wrong_record_is_told_from_the_others() {
    let is_right = |text: &str| records(text).map(|r| r.is_some()).collect::<Vec<_>>();
    assert_eq!(is_right(TEXT), [true, true]);
    for (old, new, want) in [
        ("crash 57", "crash x", [false, true]),
        ("crash 57 my rc", "crash 57", [false, true]),
        ("why fault", "fault", [false, true]),
        ("text /bin/rc\n", "text /bin/rc\ntext /bin/rc\n", [false, true]),
        ("pc 0x1a2c4\nlr", "lr", [false, true]),
        ("at 0x10a40", "at 10a40", [false, true]),
        ("at 0x10a40", "at 0x10000000000000000", [false, true]),
        ("at 0x10a40", "at 0x10a40\nas 0x1", [false, true]),
        ("at 0x40", "in note\npc 0x1\nlr 0x1", [true, false]),
        ("pc 0xffffffffffffffff\n", "", [true, false]),
        ("lr 0x0\n", "", [true, false]),
    ] {
        assert!(TEXT.contains(old));
        assert_eq!(is_right(&TEXT.replacen(old, new, 1)), want, "{old:?} as {new:?}");
    }
}

#[test]
fn a_record_that_is_cut_short_is_wrong() {
    let first = TEXT.find("\n\n").unwrap() + 2;
    for len in 1..TEXT.len() {
        let all: Vec<_> = records(&TEXT[..len]).collect();
        let whole = usize::from(len >= first);
        assert_eq!(all.iter().flatten().count(), whole, "{len}");
        assert_eq!(all.len(), whole + usize::from(len != first), "{len}");
    }
}
