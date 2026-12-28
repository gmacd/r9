# Review: M5-T7c, the mount device

Implementer: claude-opus-5-6. Reviewer: a separate claude-opus-5-6
agent, read-only; nothing built or run.

1. BLOCKER — a clunk can sleep, so a close or an exit can hang for
   good. "Cannot sleep" is inferred from the sizes of unanswered
   requests, but a server can answer a request it has not read: the
   ring is still full, the clunk's write sleeps holding `writing`, and
   every later sender queues behind it. Fix: a pipe write that puts the
   whole message in the ring or nothing, in one lock hold; connections
   are pipes only.
2. NOTE — `exec` reads its image holding the global exec buffer lock: a
   server that does not answer a read stops every exec (S-5; next
   subtask).
3. NOTE — a session that dies does not wake a process asleep in the
   connection's write. Fix: death hangs up the kernel's end.
4. NOTE — 32 requests blocked in long reads stall the mount.
5. NOTE — clunks queued past 32 are sent late, and lost when the last
   Chan goes while the connection stays open.
6. NOTE — a union listing skips a mounted member whose read runs out of
   memory.
7. NOTE — `mount` checks its flags only in `bind`, after the server has
   been asked; its doc says otherwise.
8. NOTE — the claim on a connection is never given back.
9. NOTE — an Rerror over 512 bytes becomes "bad reply"; an empty one
   gives an empty error string.
10. NOTE — names from a server are not checked against path rules; a
    record longer than the kernel's own maximum gives ERR_SHORT for
    good.
11. NOTE — fids run out after 2^32 walks.
12. NOTE — test gaps: two tests leave a process unwound inside a lock
    and check only that it became ready; two could pass after one
    iteration; a clunk against a real full pipe, a writer blocked at
    death, racing first mounts.
13. NOTE — a directory at its end keeps an 8 KiB buffer until close.

No defect found by reading in: the reader protocol (no lost wakeup in
the cases walked), reply bounds, fid lifetimes on failure paths, what
is done under the session and table locks, the directory read-ahead,
the error marker.

Verdict: changes requested

## Round 2

The working-tree diff against HEAD, read only; the gate was not run
(another agent has the machine). The three items asked for, with the
evidence read from the code.

1. OK — no clunk path can sleep, and a clunk that does not fit is
   neither forgotten nor sent twice. Every Tclunk goes through
   `Mounted::clunk` (devmnt.rs:819) into `Session::clunk`
   (devmnt.rs:644): from `Dev::close`/`release` (devmnt.rs:964-973),
   from `make` on a bad reply (devmnt.rs:795-799), from `create`
   (devmnt.rs:959) and from `remove` on ERR_NOMEM (devmnt.rs:1005-
   1009); the retries after a write and after a received reply are
   `send_clunks` at devmnt.rs:468 and 499. `send_clunks`
   (devmnt.rs:660-667) and `offer_clunks` (devmnt.rs:671-691) take
   the session state IrqLock only in short pure holds, take `writing`
   with `try_with` (qlock.rs:80-93, never sleeps), encode into a
   stack array, and write only through `wire.offer`; `Session::write`
   and `dev::write`, which sleep in a pipe write, are used for
   requests only (devmnt.rs:635-640, called at 465). `Pipes::offer`
   (devpipe.rs:236-245) takes the writers lock with `try_with`, puts
   the whole message or nothing in one hold of the pipe lock (the
   `least` check at devpipe.rs:211-215 comes before any copy), and
   wakes the reader after the lock is released (a `Rendez::wakeup`,
   sleep.rs:83-90, never sleeps). devmnt never holds an IrqLock
   across `offer`: `take_clunk`'s hold (devmnt.rs:673) and the
   put-back hold (devmnt.rs:681-684) end before the wakeup at 685,
   and the pipe lock is a leaf (devpipe.rs:8-11). A clunk that does
   not fit (offer `Ok(false)`, devmnt.rs:680-687) frees its tag, goes
   back to the head of the unsent list, and is retried by the next
   send, reply or clunk; the `clunks_due` flag (devmnt.rs:661-666),
   set before the try and rechecked after it, leaves no retry lost
   when `writing` was held by someone else. It cannot be sent twice:
   `take_clunk` (devmnt.rs:233-239) unlinks the file and marks the
   tag in one hold, `Ok(true)` puts the message in once and never
   requeues, and a Chan clunks once because `take_back` runs close or
   release, not both (dev.rs:327-333), on one drop (chan.rs:564-
   569). On `Err` the session dies and `end()` (devmnt.rs:393-402)
   drops the list on purpose, the connection hung up. The one
   residual — queued clunks lost when the last Chan goes while the
   connection stays open — is the round 1 note 5, now documented at
   devmnt.rs:40-43.
2. OK — `hang_up` (devpipe.rs:226-232) ends the pipe both ways and
   wakes every sleeper. It sets `open[self.end] = false` under the
   pipe lock, then wakes `data` and `space` on both queues after the
   lock is out. A sleeping reader's condition (devpipe.rs:265-267)
   and a sleeping writer's (devpipe.rs:282-285) both test
   `open != [true; 2]`, so both wake; a read then gives the bytes
   left and `Some(0)`, the end of file (devpipe.rs:187-201, whose
   None branch needs both ends open), and a write returns what went
   in or `ERR_CLOSED` (devpipe.rs:207-209), so later reads and writes
   never sleep. The slot is still freed exactly once: `hang_up` does
   not touch `ends`, and `close` (devpipe.rs:306-311) is `hang_up`
   plus one `ends -= 1`; `ends` starts at 2 (devpipe.rs:129-134) and
   each end's Chan closes once, so the two closes free the slot, with
   no third access and no leak — a session that dies hangs up but
   keeps the connection's `Arc` (devmnt.rs:386-389), so the closes
   still come. `a_hang_up_ends_both_directions` (devpipe.rs:658-676)
   checks the wake, the EOF, the failed writes and the slot count at
   every cut.
3. OK — `mount` checks afd first and the flags before the server is
   asked, and refuses a Chan whose device has no Connection before
   anything is sent. `mount_on` (syscall/file.rs:209-220) refuses
   `afd != -1` at its first statement (file.rs:210-212), walks `old`,
   then calls `check_flags` (file.rs:217) before `attach` (file.rs:
   218). `check_flags` (namespace.rs:221-225) is the old inline bind
   check by De Morgan, and bind uses it too (namespace.rs:123),
   leaving the file/directory mismatch to bind as the doc says
   (file.rs:195-200). `attach` (devmnt.rs:772-773) goes straight to
   `Session::on`, whose first statement is
   `dev::connection(conn).ok_or(ERR_BADCONN)?` (devmnt.rs:317-318) —
   before the readable/writable checks, before the session table, and
   before `start`'s claim and Tversion (devmnt.rs:339-355); among
   real devices only pipes implement `Connection` (devpipe.rs:299-
   301, the default None at dev.rs:306-309). The tests at
   syscall/tests/mount.rs:108-113 check the bad flags, a union flag
   on a file, and a mount through `/dev/null` failing with ERR_BADCONN
   with nothing sent to the server.

No blocker found in what was asked. Round 1's blocker 1 is cleared by
the offer path above, note 3 by `hang_up`, note 7 by the flag check
before the server.

Verdict: approve

## Round 3: planner

The implementer's agent fixed 1 and 3 to 13 (2 is T7d): a pipe `offer`
that takes a whole message or nothing, connections that are pipes
only, a hang-up when a session dies, checks before the server is
asked, long and empty error texts, names and lengths of records from a
server, the tests' gaps. 31 deliberate breakages, 30 caught at once,
the last after a new assertion. Round 2, by qwen-4, read the clunk
path, the hang-up and the mount checks and found no way to sleep, lose
or double a clunk.

Checks: gate ok; virt 40/40, raspi4b 20/20. Stack, read from the
disassembly and not measured: about 6.8 KiB of 16 from exception entry
to the deepest mount request.

Left: S-18 (rfork and the boot name space use about 11.4 KiB of stack
between them), S-19 (what the mount device does not do). No real
server has talked to it.

Verdict: approve (planner, claude-fable-5-2)

