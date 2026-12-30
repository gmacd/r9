use super::*;

const LDAXR: u32 = 0x885f_fc01;
const STXR: u32 = 0x8802_7c03;
const NOP: u32 = 0xd503_201f;
const PC: u64 = 0x1_0000;

fn ends(words: &[u32]) -> Vec<u64> {
    match step(PC, words) {
        Step::Whole(ends, count) => ends[..count].to_vec(),
        other => panic!("{other:?}"),
    }
}

#[test]
fn a_sequence_ends_behind_its_store() {
    assert_eq!(ends(&[LDAXR, NOP, STXR, NOP]), [PC + 12]);
    let mut words = [NOP; REACH + 2];
    (words[0], words[REACH]) = (LDAXR, STXR);
    assert_eq!(ends(&words), [PC + 4 * REACH as u64 + 4]);
    words.swap(REACH, REACH + 1);
    assert_eq!(step(PC, &words), Step::Unknown);
    assert_eq!(step(PC, &[LDAXR]), Step::Unknown);
}

/// The words are those of the assembler for each kind of access.
#[test]
fn only_an_exclusive_load_starts_one() {
    let loads = [0x085f_7c00, 0x485f_7c00, 0xc85f_7c00, 0xc85f_fc00, 0x887f_0400, 0xc87f_8400];
    for load in loads {
        assert_eq!(ends(&[load, STXR]), [PC + 8], "{load:#x}");
    }
    let others = [0x88df_fc00, 0x889f_fc00, 0x0860_7c82, 0x4860_7c82, 0x88a0_7c41, STXR, NOP];
    for other in others {
        assert_eq!(step(PC, &[other, STXR]), Step::Single, "{other:#x}");
    }
    assert_eq!(step(PC, &[]), Step::Single);
}

/// Branches that leave the sequence, each way and of each kind, and some that don't.
#[test]
fn a_sequence_ends_where_its_branches_lead() {
    let far = [
        (0x1400_0008, 32),
        (0x5400_0101, 32),
        (0x3500_0103, 32),
        (0xb400_0103, 32),
        (0x3700_0103, 32),
        (0x17ff_fffc, -16),
        (0x54ff_ff81, -16),
        (0x3607_ff83, -16),
    ];
    for (word, offset) in far {
        let found = ends(&[LDAXR, NOP, word, word, STXR]);
        let target = (PC + 8).wrapping_add_signed(offset);
        assert_eq!(found, [PC + 20, target, target + 4], "{word:#x}");
    }
    assert_eq!(ends(&[LDAXR, 0x5400_0041, NOP, STXR]), [PC + 16]);
    assert_eq!(ends(&[LDAXR, 0x5400_0060, STXR]), [PC + 12, PC + 16]);
}

#[test]
fn a_sequence_with_a_call_is_unknown() {
    for word in [0x9400_0008, 0xd65f_03c0, 0xd61f_0000, 0xd63f_0000, 0xd400_0001, 0xd420_0020] {
        assert_eq!(step(PC, &[LDAXR, word, STXR]), Step::Unknown, "{word:#x}");
    }
}
