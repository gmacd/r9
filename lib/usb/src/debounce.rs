//! When a plug has stopped bouncing.

/// How long a new connection has to be steady before its port is reset, in milliseconds (USB 2.0,
/// 7.1.7.3).
pub const DEBOUNCE_MS: u64 = 100;

/// How long that is waited for, in milliseconds.  The specification has no bound, so this is r9's.
pub const DEBOUNCE_MAX_MS: u64 = 2_000;

/// Tells when a new connection has been steady for [`DEBOUNCE_MS`].  A change of it starts that
/// time again, but after [`DEBOUNCE_MAX_MS`] in all it is taken as it is.
pub struct Debounce {
    began: u64,
    steady_since: u64,
}

impl Debounce {
    /// Begin at the time `now`, in milliseconds of any clock that doesn't go back.
    pub const fn new(now: u64) -> Self {
        Self { began: now, steady_since: now }
    }

    /// Take a look at the port at the time `now`, which says whether its connection has changed
    /// since the last one.  Returns whether the wait is over.
    pub fn is_over(&mut self, now: u64, has_changed: bool) -> bool {
        if has_changed {
            self.steady_since = now;
        }
        now.saturating_sub(self.steady_since) >= DEBOUNCE_MS
            || now.saturating_sub(self.began) >= DEBOUNCE_MAX_MS
    }
}
