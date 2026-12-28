//! A map that says so when it runs out of memory, which `alloc`'s do not.

use alloc::vec::Vec;

/// The error for a request that needs memory when there is none.
pub const ERR_NOMEM: &str = "out of memory";

/// A map from `K` to `V`, in the order of the keys.  An insert or remove moves
/// all that comes after, which is nothing for a new highest key.
#[derive(Default)]
pub struct Table<K, V> {
    entries: Vec<(K, V)>,
}

impl<K: Copy + Ord, V> Table<K, V> {
    /// An empty map, which takes no memory.
    pub const fn new() -> Table<K, V> {
        Table { entries: Vec::new() }
    }

    /// The number of keys.
    pub fn len(&self) -> usize {
        self.entries.len()
    }

    pub fn is_empty(&self) -> bool {
        self.entries.is_empty()
    }

    /// Where `key` is, or else where it would go.
    fn find(&self, key: K) -> Result<usize, usize> {
        self.entries.binary_search_by_key(&key, |entry| entry.0)
    }

    pub fn get(&self, key: K) -> Option<&V> {
        self.find(key).ok().map(|at| &self.entries[at].1)
    }

    pub fn get_mut(&mut self, key: K) -> Option<&mut V> {
        self.find(key).ok().map(|at| &mut self.entries[at].1)
    }

    /// Make room for the next [`insert`](Table::insert), which cannot fail then.
    pub fn reserve(&mut self) -> Result<(), &'static str> {
        reserve_one(&mut self.entries)
    }

    /// Put `value` at `key`, in place of what is there.  A new key needs a
    /// [`reserve`](Table::reserve) first.
    pub fn insert(&mut self, key: K, value: V) {
        match self.find(key) {
            Ok(at) => self.entries[at].1 = value,
            Err(at) => self.entries.insert(at, (key, value)),
        }
    }

    pub fn remove(&mut self, key: K) -> Option<V> {
        let at = self.find(key).ok()?;
        let (_, value) = self.entries.remove(at);
        trim(&mut self.entries);
        Some(value)
    }

    /// Take the entry with the highest key.
    pub fn pop(&mut self) -> Option<V> {
        let (_, value) = self.entries.pop()?;
        trim(&mut self.entries);
        Some(value)
    }

    /// The values, in the order of their keys.
    pub fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|entry| &entry.1)
    }
}

/// Make room for one more item in `items`.
pub fn reserve_one<T>(items: &mut Vec<T>) -> Result<(), &'static str> {
    items.try_reserve(1).map_err(|_| ERR_NOMEM)
}

/// Give back memory when `items` uses less than a quarter of what it has.
pub fn trim<T>(items: &mut Vec<T>) {
    if items.len() < items.capacity().div_ceil(4) {
        shrink(items, 2 * items.len());
    }
}

/// Move `items` to memory with room for `room` of them, no fewer than there are.
/// They stay where they are when there is none.
pub fn shrink<T>(items: &mut Vec<T>, room: usize) {
    let mut smaller = Vec::new();
    if room < items.capacity() && smaller.try_reserve_exact(room).is_ok() {
        smaller.append(items);
        *items = smaller;
    }
}
