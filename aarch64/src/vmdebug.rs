//!! Debug tools for VM code

#[cfg(test)]
use crate::vm::{Level, RootPageTableType};

#[cfg(test)]
#[derive(Clone, Copy, Debug, PartialEq)]
struct PteIndices {
    pgtype: RootPageTableType,
    l0: Option<usize>,
    l1: Option<usize>,
    l2: Option<usize>,
    l3: Option<usize>,
}

#[cfg(test)]
impl PteIndices {
    fn new(
        pgtype: RootPageTableType,
        l0: Option<usize>,
        l1: Option<usize>,
        l2: Option<usize>,
        l3: Option<usize>,
    ) -> Self {
        Self { pgtype, l0, l1, l2, l3 }
    }

    fn none(pgtype: RootPageTableType) -> Self {
        Self { pgtype, l0: None, l1: None, l2: None, l3: None }
    }

    fn with_next_index(&self, i: usize) -> Option<Self> {
        if self.l0.is_none() {
            Some(Self { pgtype: self.pgtype, l0: Some(i), l1: None, l2: None, l3: None })
        } else if self.l1.is_none() {
            Some(Self { pgtype: self.pgtype, l0: self.l0, l1: Some(i), l2: None, l3: None })
        } else if self.l2.is_none() {
            Some(Self { pgtype: self.pgtype, l0: self.l0, l1: self.l1, l2: Some(i), l3: None })
        } else if self.l3.is_none() {
            Some(Self { pgtype: self.pgtype, l0: self.l0, l1: self.l1, l2: self.l2, l3: Some(i) })
        } else {
            None
        }
    }

    fn as_va(&self) -> usize {
        let mut va = match self.pgtype {
            RootPageTableType::Kernel => 0xffff_0000_0000_0000,
            RootPageTableType::User => 0x0000_0000_0000_0000,
        };

        va |= if let Some(i) = self.l0 { i << 39 } else { 0 };
        va |= if let Some(i) = self.l1 { i << 30 } else { 0 };
        va |= if let Some(i) = self.l2 { i << 21 } else { 0 };
        va |= if let Some(i) = self.l3 { i << 12 } else { 0 };

        va
    }
}

/// Returns a tuple of page table indices for the given virtual address
#[cfg(test)]
pub fn va_indices(va: usize) -> (usize, usize, usize, usize) {
    use crate::vm::va_index;

    (
        va_index(va, Level::Level0),
        va_index(va, Level::Level1),
        va_index(va, Level::Level2),
        va_index(va, Level::Level3),
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn test_pte_indices() {
        let p = PteIndices::none(RootPageTableType::User);
        assert_eq!(p, PteIndices::none(RootPageTableType::User));

        let p = p.with_next_index(1).unwrap();
        assert_eq!(p, PteIndices::new(RootPageTableType::User, Some(1), None, None, None));

        let p = p.with_next_index(2).unwrap();
        assert_eq!(p, PteIndices::new(RootPageTableType::User, Some(1), Some(2), None, None));

        let p = p.with_next_index(3).unwrap();
        assert_eq!(p, PteIndices::new(RootPageTableType::User, Some(1), Some(2), Some(3), None));

        let p = p.with_next_index(4).unwrap();
        assert_eq!(p, PteIndices::new(RootPageTableType::User, Some(1), Some(2), Some(3), Some(4)));

        let p = PteIndices::new(RootPageTableType::Kernel, Some(15), Some(0), Some(400), Some(4));
        assert_eq!(va_indices(p.as_va()), (15, 0, 400, 4));

        let p = PteIndices::new(RootPageTableType::User, Some(0), Some(10), Some(40), Some(23));
        assert_eq!(va_indices(p.as_va()), (0, 10, 40, 23));

        let va = 0xfffffffffff20000;
        assert_eq!(va_indices(va), (511, 511, 511, 288));
    }
}
