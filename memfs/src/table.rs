//! A map that says so when it runs out of memory, which `alloc`'s do not, and
//! the limit on what all the server keeps may take.

use alloc::vec::Vec;

pub(crate) const ERR_NOMEM: &str = "out of memory";
pub(crate) const ERR_FULL: &str = "file system full";

/// The bytes of memory a server may use, and those it has taken.  The last
/// [`FOR_FIDS`](Budget::FOR_FIDS) are kept for fids, without which no file could
/// be removed from a full tree.
pub(crate) struct Budget {
    limit: usize,
    used: usize,
}

impl Budget {
    /// The bytes that files cannot take.
    pub(crate) const FOR_FIDS: usize = 16 * 1024;

    pub(crate) fn new(limit: usize) -> Budget {
        Budget { limit, used: 0 }
    }

    /// Take `bytes` for a file, or fail when there are not so many.
    pub(crate) fn take(&mut self, bytes: usize) -> Result<(), &'static str> {
        self.take_up_to(self.limit.saturating_sub(Self::FOR_FIDS), bytes)
    }

    /// Take `bytes` for a fid, or fail when there are not so many.
    pub(crate) fn take_for_fid(&mut self, bytes: usize) -> Result<(), &'static str> {
        self.take_up_to(self.limit, bytes)
    }

    fn take_up_to(&mut self, limit: usize, bytes: usize) -> Result<(), &'static str> {
        let used = self.used.checked_add(bytes).filter(|&used| used <= limit);
        self.used = used.ok_or(ERR_FULL)?;
        Ok(())
    }

    /// Give back `bytes` that were taken.
    pub(crate) fn give(&mut self, bytes: usize) {
        self.used -= bytes;
    }

    #[cfg(test)]
    pub(crate) fn used(&self) -> usize {
        self.used
    }
}

/// A map from `K` to `V`, in the order of the keys.  An insert or remove moves
/// all that comes after, which is nothing for a new highest key.
pub(crate) struct Table<K, V> {
    entries: Vec<(K, V)>,
}

impl<K: Copy + Ord, V> Table<K, V> {
    pub(crate) const fn new() -> Table<K, V> {
        Table { entries: Vec::new() }
    }

    pub(crate) fn len(&self) -> usize {
        self.entries.len()
    }

    /// Where `key` is, or else where it would go.
    fn find(&self, key: K) -> Result<usize, usize> {
        self.entries.binary_search_by_key(&key, |entry| entry.0)
    }

    pub(crate) fn get(&self, key: K) -> Option<&V> {
        self.find(key).ok().map(|at| &self.entries[at].1)
    }

    pub(crate) fn get_mut(&mut self, key: K) -> Option<&mut V> {
        self.find(key).ok().map(|at| &mut self.entries[at].1)
    }

    /// Make room for the next [`insert`](Table::insert), which cannot fail then.
    pub(crate) fn reserve(&mut self) -> Result<(), &'static str> {
        reserve_one(&mut self.entries)
    }

    /// Put `value` at `key`, in place of what is there.  A new key needs a
    /// [`reserve`](Table::reserve) first.
    pub(crate) fn insert(&mut self, key: K, value: V) {
        match self.find(key) {
            Ok(at) => self.entries[at].1 = value,
            Err(at) => self.entries.insert(at, (key, value)),
        }
    }

    pub(crate) fn remove(&mut self, key: K) -> Option<V> {
        let at = self.find(key).ok()?;
        let (_, value) = self.entries.remove(at);
        trim(&mut self.entries);
        Some(value)
    }

    /// Take the entry with the highest key.
    pub(crate) fn pop(&mut self) -> Option<V> {
        let (_, value) = self.entries.pop()?;
        trim(&mut self.entries);
        Some(value)
    }

    #[cfg(test)]
    pub(crate) fn values(&self) -> impl Iterator<Item = &V> {
        self.entries.iter().map(|entry| &entry.1)
    }
}

/// Make room for one more item in `items`.
pub(crate) fn reserve_one<T>(items: &mut Vec<T>) -> Result<(), &'static str> {
    items.try_reserve(1).map_err(|_| ERR_NOMEM)
}

/// Give back memory when `items` uses less than a quarter of what it has.
pub(crate) fn trim<T>(items: &mut Vec<T>) {
    if items.len() < items.capacity().div_ceil(4) {
        shrink(items, 2 * items.len());
    }
}

/// Move `items` to memory with room for `room` of them, no fewer than there are.
/// They stay where they are when there is none.
pub(crate) fn shrink<T>(items: &mut Vec<T>, room: usize) {
    let mut smaller = Vec::new();
    if room < items.capacity() && smaller.try_reserve_exact(room).is_ok() {
        smaller.append(items);
        *items = smaller;
    }
}
