//! The limit on what all the server keeps may take.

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

    /// The bytes that can still be taken.
    pub(crate) fn room(&self) -> usize {
        self.limit - self.used
    }

    #[cfg(test)]
    pub(crate) fn used(&self) -> usize {
        self.used
    }
}
