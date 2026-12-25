//! A cell holding one value: the first caller to [`Once::set`] stores it,
//! and every reader takes it with [`Once::get`].

use core::cell::UnsafeCell;
use core::mem::MaybeUninit;
use core::sync::atomic::{AtomicU8, Ordering};

const EMPTY: u8 = 0;
const STORING: u8 = 1;
const READY: u8 = 2;

/// A cell that holds one value, stored by the first caller to [`Once::set`]
/// and read by [`Once::get`].
pub struct Once<T> {
    state: AtomicU8,
    value: UnsafeCell<MaybeUninit<T>>,
}

impl<T> Once<T> {
    /// A cell that holds no value.
    pub const fn new() -> Self {
        Self { state: AtomicU8::new(EMPTY), value: UnsafeCell::new(MaybeUninit::uninit()) }
    }

    /// Store `value` if the cell holds none, and return the stored value.
    /// The first caller wins; a caller that comes second or later gets its
    /// own value back in `Err`.
    pub fn set(&self, value: T) -> Result<&T, T> {
        if self.state.compare_exchange(EMPTY, STORING, Ordering::AcqRel, Ordering::Acquire).is_err()
        {
            return Err(value);
        }
        // SAFETY: only the one setter that won the compare-exchange writes
        // the cell, and while the state is STORING no reader reads it.
        unsafe { (*self.value.get()).write(value) };
        self.state.store(READY, Ordering::Release);
        // SAFETY: the state is READY, so the value was written above and
        // will not be written again.
        Ok(unsafe { &*self.value.get().cast::<T>() })
    }

    /// The stored value, or `None` while the cell holds none or one is
    /// being stored.
    pub fn get(&self) -> Option<&T> {
        if self.state.load(Ordering::Acquire) != READY {
            return None;
        }
        // SAFETY: the state is READY, so the winning setter wrote the value
        // and its release store to READY pairs with this acquire load, and
        // the cell is never written again.
        Some(unsafe { &*self.value.get().cast::<T>() })
    }
}

impl<T> Default for Once<T> {
    fn default() -> Self {
        Self::new()
    }
}

// SAFETY: the state is atomic. The cell is written only by the one setter
// that wins the compare-exchange in `set`, and read only after an acquire
// load of the state sees the setter's release store to READY, so a read
// never overlaps a write and always sees the written value. `T: Sync`
// makes the shared references `get` hands out safe to share, and `T: Send`
// lets the value reach the cell from any thread.
unsafe impl<T: Send + Sync> Sync for Once<T> {}

#[cfg(test)]
mod tests {
    use super::Once;
    use std::sync::Barrier;
    use std::sync::atomic::{AtomicUsize, Ordering};

    #[test]
    fn get_before_set_is_none() {
        let once: Once<u8> = Once::new();
        assert!(once.get().is_none());
    }

    #[test]
    fn set_stores_the_first_value() {
        let once = Once::new();
        let stored = once.set(42).unwrap();
        assert_eq!(*stored, 42);
        assert_eq!(*once.get().unwrap(), 42);
    }

    #[test]
    fn a_second_set_fails_and_returns_its_value() {
        let once = Once::new();
        once.set(1).unwrap();
        match once.set(2) {
            Ok(v) => panic!("the second set won with {v}"),
            Err(v) => assert_eq!(v, 2),
        }
        assert_eq!(*once.get().unwrap(), 1);
    }

    #[test]
    fn exactly_one_setter_wins_a_race() {
        const THREADS: usize = 8;
        let once = Once::new();
        let start = Barrier::new(THREADS);
        let winners = AtomicUsize::new(0);
        let winner = AtomicUsize::new(usize::MAX);
        let (once, start, winners, winner) = (&once, &start, &winners, &winner);
        std::thread::scope(|scope| {
            for id in 0..THREADS {
                scope.spawn(move || {
                    start.wait();
                    if once.set(id).is_ok() {
                        winners.fetch_add(1, Ordering::Relaxed);
                        winner.store(id, Ordering::Relaxed);
                    }
                });
            }
        });
        assert_eq!(winners.load(Ordering::Relaxed), 1);
        assert_eq!(*once.get().unwrap(), winner.load(Ordering::Relaxed));
    }
}
