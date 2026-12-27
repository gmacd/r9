# Review: M5-T7a, the 9P2000 wire format

Stat record: claude-opus-5-6. Message codec: qwen-4. Reviewer: a
separate claude-opus-5-6 agent, from memory of the protocol; the
planner then fetched the manual (spike/reference/9p2000.md), which
confirms every blocker.

The stat record is right on the wire. The message codec was not
9P2000: its 28 tests passed because the hand-written bytes shared the
codec's mistakes.

1. BLOCKER — `size[4]` excluded itself; it counts the whole message.
2. BLOCKER — Rflush was 106 (the illegal Terror); it is 109.
3. BLOCKER — Tread and Twrite offsets were 4 bytes; they are 8.
4. BLOCKER — Tcreate had no `mode[1]` and had perm before name.
5. BLOCKER — Rstat and Twstat lacked the two-byte count before the
   record.
6. BLOCKER — OWRITE, ORDWR and OEXEC had the wrong values.
7. BLOCKER — OTRUNC, ORCLOSE and the qid and mode bits were missing.
8. BLOCKER — the byte tests were written to the codec's layout.
9. BLOCKER — the prefix sweep never reached the body parsers (a test
   gap; the reviewer ran the sweep and nothing panicked).
10. NOTE — leftover bytes tested for two messages only.
11. NOTE — the short-buffer encode test tries one length.
12. NOTE — ERR_TRUNCATED means both "not all here yet" and "malformed".
13. NOTE — `stat_len` repeats the record's length arithmetic.
14. NOTE — helpers wanted: data that fits an msize; a "change nothing"
    Stat.
15. NOTE — the enums are about 270 bytes; public counts can exceed 16.
16. NOTE — wrong docs for NOTAG, msize, and a failed walk.
17. NOTE — NUL in a string is accepted.
18. NOTE — Rauth has no constant; say why.

Verdict: changes requested

## Round 2

Reviewer decoded every byte-literal test in `ninep/src/msg.rs` and
`ninep/src/lib.rs` by hand against `spike/reference/9p2000.md` — the
sheet, not memory — checking each size[4] against the total byte
count, the type number, the tag, every field in the sheet's order and
width, every string length, and for Rstat and Twstat the n[2] with the
record's own size[2] = n−2. Every literal asserted in the tests is
also asserted against the sheet's constants. All 26 messages of the
sheet (all but Rauth and Terror) have a literal test. Every test is
OK; no offending bytes found. `spike/gate.sh` passes (gate: ok).

Tests checked, each against the sheet:

1. `the_type_numbers_are_the_protocols` (msg.rs:905) — OK. 100, 101,
   102, 103; 104, 105, 107 (106 Terror has no constant); 108, 109,
   110, 111; 112–115; 116–119; 120–123; 124–127. Rflush is 109, the
   round-1 blocker, correct here and in the Rflush byte test.
2. `the_modes_and_limits_are_the_protocols` (msg.rs:917) — OK.
   OREAD 0, OWRITE 1, ORDWR 2, OEXEC 3; OTRUNC 0x10, ORCLOSE 0x40;
   NOTAG 0xFFFF, NOFID 0xFFFFFFFF; MAXWELEM 16, IOHDRSZ 24, version
   "9P2000".
3. `the_type_and_mode_bits_are_the_protocols` (lib.rs:476) — OK. QT
   bits 0x80, 0x40, 0x20, 0x08, 0x04, 0; DM bits 0x80000000,
   0x40000000, 0x20000000, 0x08000000, 0x04000000.
4. `a_tversion_is_the_bytes_of_the_protocol` (msg.rs:926) — OK.
   0x13 = 19 = 4+1+2+4+2+6; type 100; tag 0xffff; msize LE
   0x01020304; "9P2000" with len 6.
5. `an_rversion_is_the_bytes_of_the_protocol` (msg.rs:938) — OK.
   0x14 = 20; type 101; msize LE 0x2000; "unknown" with len 7.
6. `a_tauth_is_the_bytes_of_the_protocol` (msg.rs:950) — OK.
   0x15 = 21; type 102; afid LE 0x11121314; "glenda" len 6; aname
   len 0.
7. `a_tattach_is_the_bytes_of_the_protocol` (msg.rs:963) — OK.
   0x19 = 25; type 104; fid LE 0x21222324; afid 0xffffffff; "r9"
   len 2, "main" len 4.
8. `an_rattach_is_the_bytes_of_the_protocol` (msg.rs:978) — OK.
   0x14 = 20; type 105; qid 0x80, vers LE 0x0a0b0c0d, path LE
   0x0102030405060708, 13 bytes.
9. `an_rerror_is_the_bytes_of_the_protocol` (msg.rs:991) — OK.
   0x10 = 16; type 107; "no file" len 7.
10. `a_tflush_is_the_bytes_of_the_protocol` (msg.rs:1002) — OK.
    0x09 = 9; type 108; oldtag LE 0x3132.
11. `an_rflush_is_the_bytes_of_the_protocol` (msg.rs:1012) — OK.
    7 bytes, type 109, smallest message per the sheet.
12. `a_twalk_is_the_bytes_of_the_protocol` (msg.rs:1018) — OK.
    0x1c = 28 = 7+4+4+2+(2+3)+(2+4); type 110; nwname 2; "sys" len 3,
    "motd" len 4. Second case 0x11 = 17 with nwname 0.
13. `an_rwalk_is_the_bytes_of_the_protocol` (msg.rs:1042) — OK.
    0x23 = 35 = 7+2+13+13; type 111; nwqid 2; both qids in sheet
    order type, vers, path.
14. `a_topen_is_the_bytes_of_the_protocol` (msg.rs:1060) — OK.
    0x0c = 12; type 112; mode 0x11 = OWRITE|OTRUNC, one byte.
15. `an_ropen_is_the_bytes_of_the_protocol` (msg.rs:1072) — OK.
    0x18 = 24 = 7+13+4; type 113; iounit LE 0x51525354.
16. `a_tcreate_is_the_bytes_of_the_protocol` (msg.rs:1086) — OK.
    0x15 = 21 = 7+4+(2+3)+4+1; type 114; name before perm, mode[1]
    0x42 = ORDWR|ORCLOSE last — the round-1 field order and mode,
    correct.
17. `an_rcreate_is_the_bytes_of_the_protocol` (msg.rs:1101) — OK.
    0x18 = 24; type 115; qid then iounit LE 0x51525354.
18. `a_tread_is_the_bytes_of_the_protocol` (msg.rs:1115) — OK.
    0x17 = 23 = 7+4+8+4; type 116; offset eight bytes LE
    0x5152535455565758, then count — the round-1 offset width,
    correct.
19. `an_rread_is_the_bytes_of_the_protocol` (msg.rs:1129) — OK.
    0x0f = 15 = 7+4+4; type 117; count LE 4 then the data.
20. `a_twrite_is_the_bytes_of_the_protocol` (msg.rs:1141) — OK.
    0x1c = 28 = 7+4+8+4+5; type 118; offset eight bytes, count[4] 5,
    then "hello".
21. `an_rwrite_is_the_bytes_of_the_protocol` (msg.rs:1156) — OK.
    0x0b = 11; type 119; count LE 0x61626364.
22. `a_tclunk_is_the_bytes_of_the_protocol` (msg.rs:1167) — OK.
    0x0b = 11; type 120; fid LE 0x41424344.
23. `an_rclunk_is_the_bytes_of_the_protocol` (msg.rs:1177) — OK.
    7 bytes; type 121.
24. `a_tremove_is_the_bytes_of_the_protocol` (msg.rs:1183) — OK.
    0x0b = 11; type 122; fid LE 0x41424344.
25. `an_rremove_is_the_bytes_of_the_protocol` (msg.rs:1193) — OK.
    7 bytes; type 123.
26. `a_tstat_is_the_bytes_of_the_protocol` (msg.rs:1199) — OK.
    0x0b = 11; type 124; fid LE 0x41424344.
27. `an_rstat_is_the_bytes_of_the_protocol` (msg.rs:1210) — OK.
    0x3c = 60 = 7+2+51; type 125; n[2] 0x33 = 51, record size[2]
    0x31 = 49 = n−2, the record's fields in the sheet's order with
    every value LE-correct, "r9" len 2 and three empty strings.
28. `a_twstat_is_the_bytes_of_the_protocol` (msg.rs:1236) — OK.
    First 0x40 = 64 = 7+4+2+51, type 126, same double size. Second
    (rename over `Stat::unchanged`) 0x41 = 65 = 7+4+2+52, n[2] 0x34,
    size[2] 0x32 = n−2, every number all ones and the strings empty
    but name — the sheet's wstat "leave alone" values.
29. `an_rwstat_is_the_bytes_of_the_protocol` (msg.rs:1283) — OK.
    7 bytes; type 127.
30. `what_is_too_long_for_its_length_refuses_the_encode` (msg.rs:1565)
    — OK. At bytes 7..11 of the max Rstat, [0xff, 0xff, 0xfd, 0xff]:
    n = 0xffff and the record's size[2] = 0xfffd = n−2, a 65535-byte
    record, the sheet's maximum.
31. lib.rs `a_record_is_the_bytes_of_the_protocol` (lib.rs:437) —
    OK. size[2] 0x3b = 59 = 61−2; the record's fields in the sheet's
    order, every value LE-correct; "motd" len 4, "glenda" len 6, gid
    empty, muid é as c3 a9 len 2.
32. lib.rs `the_unchanged_record_is_all_ones_and_empty_strings`
    (lib.rs:511) — OK. 49 bytes total, size[2] 0x2f = 47 = 49−2,
    bytes 2..41 all ones, four empty strings.
33. lib.rs `a_record_too_long_refuses_both_directions` (lib.rs:366) —
    OK. [0xfd, 0xff] = 65533 = 65535−2; 65536 refuses.
34. lib.rs `a_record_round_trips` (lib.rs:316) — OK. 57 = 41 + 4×(2+2)
    for the sample record.

Coverage: all 26 messages of the sheet have a byte-literal test — the
13 T-messages (Tversion, Tauth, Tattach, Tflush, Twalk, Topen,
Tcreate, Tread, Twrite, Tclunk, Tremove, Tstat, Twstat) and the 13
R-messages (Rversion, Rattach, Rerror, Rflush, Rwalk, Ropen, Rcreate,
Rread, Rwrite, Rclunk, Rremove, Rstat, Rwstat). Rauth (103) and
Terror (106) have none, as the brief says; `an_unknown_type_refuses_the_decode`
(msg.rs:1353) asserts both refuse, which matches the sheet. The four
messages the brief names specifically — Tversion, Twalk with two
names, Rread, Rstat — are among them. The brief asked the bytes be
written out from the manual's layout: the literals now agree with the
sheet byte for byte, including the six round-1 blockers (whole-message
size, Rflush 109, eight-byte offsets, Tcreate order and mode, the
n[2] before the stat record, the open-mode values and the qid/mode
bits).

No findings: no BLOCKER, no NOTE.

Verdict: approve

## Round 3: planner

A third claude-opus-5-6 agent fixed all 18 items against
spike/reference/9p2000.md and rewrote the codec's body around a cursor
(57 tests; gate ok). Round 2, by qwen-4, decoded every byte literal by
hand against the sheet and found none wrong.

Not verified: any exchange with a real 9P2000 peer. The sheet does not
say whether a record's 65535-byte limit counts its own size field; the
codec takes it as the whole record. Plan 9's mount bit in the qid type
is not in the sheet and not in the crate.

Verdict: approve (planner, claude-fable-5-2)

