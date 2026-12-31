//! Changes of the list of users.

use fileserver::{ERR_NO_NUMBER, Groups, add_user, remove_member};

const LIST: &str = "# 9:eve:eve:\n1:adm:adm:\n2:r9:r9:\n7:dev::ann,bob\n";

#[test]
fn a_new_user_gets_the_next_number() {
    let list = add_user(LIST, "eve", "r9").unwrap();
    assert_eq!(list, format!("{LIST}8:eve:eve:r9\n"));
    assert_eq!(add_user("", "eve", "r9").unwrap(), "1:eve:eve:r9\n");
    assert_eq!(add_user("3:ann:ann:", "eve", "r9").unwrap(), "3:ann:ann:\n4:eve:eve:r9\n");
    assert_eq!(add_user("4294967295:ann:ann:\n", "eve", "r9"), Err(ERR_NO_NUMBER));
}

/// Whoever is a member for a while leaves nothing behind, and the other lines stay as they are.
#[test]
fn a_member_comes_and_goes() {
    for name in ["eve", "adm", "dev"] {
        let with = add_user(LIST, name, "r9").unwrap();
        assert!(Groups::new(&with).unwrap().has_member(name, "r9"), "{name}");
        assert_eq!(add_user(&with, name, "r9").unwrap(), with);
        let without = remove_member(&with, name, "r9");
        assert!(!Groups::new(&without).unwrap().has_member(name, "r9"), "{name}");
        assert!(without.starts_with(LIST), "{name}");
        assert_eq!(remove_member(&without, name, "r9"), without);
    }
}

/// The first line for a name counts, so that is the one that changes.
#[test]
fn the_line_that_counts_changes() {
    let list = add_user("1:dev::ann\n2:dev::bob\n", "dev", "r9").unwrap();
    assert_eq!(list, "1:dev::ann,r9\n2:dev::bob\n");
}

/// Whoever else leads a group or is in it has it to themselves.
#[test]
fn a_group_of_others_shows() {
    let groups = Groups::new("1:a:a:r9\n2:b::r9,b\n3:c:c:bob\n4:d:bob:\n5:e::\n").unwrap();
    for (name, is_own) in [("a", true), ("b", true), ("c", false), ("d", false), ("e", true)] {
        assert_eq!(groups.has_only(name, &[name, "r9"]), is_own, "{name}");
    }
    assert!(groups.has_only("nobody", &[]));
}
