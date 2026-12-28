# Review: M5-T8b, wstat and fwstat

The diff adds the `wstat` and `fwstat` calls (numbers 24 and 25, the next two
free after `MOUNT`=23, `lib/syscalls.rs:197-201`), which change a file's 9P2000
stat record and reach the mount device's already-present `Dev::wstat` /
`Mount::wstat` Twstat path, plus the libr9 `wstat(path, &Stat)` / `fwstat(fd,
&Stat)` wrappers and host tests. Reviewed read-only against the working tree
(no gate or build run — one is in flight on this machine). The kernel side is
sound. The record is copied in and checked whole by `ninep` in `copy_record`
(`port/src/syscall/file.rs:180-191`) *before* `change_stat` calls `find()`, so
a malformed record triggers neither the path walk nor any device
(`file.rs:169-175`); every user-supplied number is bounded before use — `len >
WSTAT_MAX` is refused before the `usize` cast (`file.rs:181-184`), and the
record's size word must equal its length exactly (`file.rs:186-188`) and decode
(`file.rs:189`) — so `usize::MAX` and a lying size word are both `bad length`
before anything is allocated beyond a bounded bounce buffer. `wstat` resolves
the path through the same `walk_path` (`cross_last`=true) as `stath`
(`file.rs:155-157` vs `:106-113`), so a mount point is the first of what is
mounted there; `fwstat` takes the Chan by cloning it out from under the
descriptor group's lock (`port/src/fd.rs:93-99`), and no lock is held across
the device call, with the `Arc<Chan>` dropping in process context after it —
the scripted server's `assert!(islo())` (`port/src/devmnt/tests.rs:339,358`)
guards this. Every failure path leaves no fid or allocation, which
`a_bad_record_is_not_sent` and `a_wstat_without_memory_leaves_nothing` verify
by counting requests sent and live fids. The libr9 register order matches the
dispatch (`WSTAT => wstat(args[0..4])`, `FWSTAT => fwstat(args[0..3])`,
`port/src/syscall/mod.rs:88-89`), and the scripted-server change adds `T::Wstat`
to the ready-on-any-fid list (`port/src/devmnt/tests.rs:218-224`) without
weakening an existing test — the one prior test that sends `T::Wstat`
(`:566`) uses an unopened fid, already ready. The tests cover every case the
brief names: the Twstat bytes on the wire, an Rerror as the error string, a
lying size word, a short buffer, a bad address, and a device without wstat. I
found no blocker; two notes follow.

1. NOTE — the record's new `name` is not checked against the rules `create`
   applies to a name. `create`'s name rules come from `path::clean`
   (`port/src/path.rs:33`): it refuses a control character anywhere
   (`:37-39`, `ERR_BADCHAR`), drops empty and `.` elements and resolves `..`
   (`:56-63`), and refuses an element over 65535 bytes (`:71`); the mount
   device's create then checks the name is UTF-8 (`port/src/devmnt.rs:951`).
   `wstat`'s record name gets only `ninep::Stat::decode`'s check — UTF-8 and no
   NUL (`ninep/src/lib.rs:255-260`) — and is then passed to the server as-is
   (`port/src/devmnt.rs:1013-1021`), so an empty name, `.`, `..`, a name
   containing `/`, or one with a control character is accepted and sent. This
   is defensible rather than wrong: the kernel deliberately delegates
   (`Dev::wstat`, `port/src/dev.rs:300-306`: "The device decides what may
   change"; `lib/syscalls.rs:196-198`: "is for the server of the file to say"),
   and the kernel keeps the name nowhere — `Mount::wstat` does not update the
   Chan's name and `stath` reports the path's last component via `stat_as`
   (`file.rs:111-112`), so the kernel's own namespace is not corrupted and the
   name is fire-and-forget. But a name holding `/` or a control character, if a
   server stores it as a directory entry, would garble a later walk or a
   line-based protocol. Fix: either say in the `wstat`/`Dev::wstat` docs that
   the kernel does not vet the record's name and leaves it to the server, or
   refuse in `copy_record` a name containing `/` or a control character
   (`ERR_BADCHAR`/`ERR_BADPATH`) while still delegating the rest.

2. NOTE — `encode_change` (`user/libr9/src/syscall.rs:530-532`) maps every
   encode failure to `WSTAT_MAX + 1`, so the kernel refuses it with `bad
   length`; a record with a NUL in a string, which the kernel itself would call
   `bad string` (it returns `ERR_BADSTR`, exercised at
   `port/src/syscall/tests/mount.rs:496`), therefore reaches the user as `bad
   length` through libr9. This is documented (`user/libr9/src/syscall.rs:478-479`)
   and minor — the wrapper returns a bool and routes the reason through the
   kernel's `errstr`, so a single refuse sentinel is a fair simplification —
   but the error string differs from the kernel's for the NUL case. Fix: none
   required; if the exact string matters, return a `Result` from `encode_change`
   and let the wrappers report the encode error's own text.

Verdict: approve

## Round 2

Planner. Note 1 taken as a change: the kernel now refuses a new name
that is `.`, `..`, or holds `/` or a control character, through
`path::check_elem`, which the mount device's reply check also uses; an
empty name still means no change. Note 2 left as documented.

Checks: the implementer's gate after the change; the port suite 100 and
then 50 times, no failure; each of the six tests shown failing with its
code broken.

Not verified: no program calls either yet, so neither has run on a
booted kernel; that comes with the ramfs checks.

Verdict: approve (planner, claude-fable-5-2)

