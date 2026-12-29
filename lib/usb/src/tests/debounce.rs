use crate::{DEBOUNCE_MAX_MS, DEBOUNCE_MS, Debounce};

/// When the wait is over that begins at `start`, with a look every 10 ms, of which `has_changed`
/// says whether it finds a change.
fn end(start: u64, has_changed: impl Fn(u64) -> bool) -> u64 {
    let mut debounce = Debounce::new(start);
    let mut looks = (1..).map(|n| 10 * n);
    start + looks.find(|&after| debounce.is_over(start + after, has_changed(after))).unwrap()
}

#[test]
fn a_steady_connection_takes_the_shortest_time() {
    for start in [0, 12_345] {
        assert_eq!(end(start, |_| false), start + DEBOUNCE_MS);
    }
}

#[test]
fn a_change_starts_the_time_again() {
    assert_eq!(end(0, |after| after == 90), 90 + DEBOUNCE_MS);
    assert_eq!(end(0, |after| after == DEBOUNCE_MS), 2 * DEBOUNCE_MS);
    assert_eq!(end(0, |after| [50, 140, 230].contains(&after)), 230 + DEBOUNCE_MS);
}

#[test]
fn a_plug_that_never_stops_is_waited_for_no_longer_than_the_bound() {
    assert_eq!(end(7, |_| true), 7 + DEBOUNCE_MAX_MS);
    assert_eq!(end(0, |after| after % 90 == 0), DEBOUNCE_MAX_MS);
}

#[test]
fn a_late_look_ends_the_wait() {
    assert!(Debounce::new(5).is_over(5 + 10 * DEBOUNCE_MAX_MS, false));
    assert!(Debounce::new(5).is_over(5 + 10 * DEBOUNCE_MAX_MS, true));
    assert!(!Debounce::new(5).is_over(5 + DEBOUNCE_MS, true));
}
