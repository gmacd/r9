# Review of the mend of the race in S-109

**Verdict: 7b3b805d can be merged.** No blocker. The race in `/srv` and `#g` is closed, a lack of memory is still passed on, and a bind on the name is safe from other users. A `NOENT` can come from something else than the removed file. I found two such cases, both narrow. A mend for the first is optional.

"Tried" is a host test of mine on 7b3b805d. "Read" is from the code only.

## Your questions

**1. A union whose first member lost the name while another still has it.** Tried with `#s` bound first and `#e` after it with `MCREATE`.
- This gives no `NOENT`. The second lookup finds the other member's file.
- The new file would go to `#e` and not to `#s`, so `place_to_replace` says `None`. The removed file is opened, and the create fails with `file does not exist`. It does so at cuts 4 to 30 of 34.
- It is the same when the name is in no member any more. There the second lookup does give `NOENT`, but the comparison of the devices still says no.
- By reading, 4c11e12 does the same, as it had that comparison too. Nothing is lost, and a second try works.
- `/srv` in the usual name space is no such union, and `#g` neither.
- With `#s` as the member that takes files, all 47 cuts work.
- Optional mend: on `ERR_NOENT` return `Some(place)` at once, without the comparison. The name is free in the whole union then, so an ordinary create is right. The other half, with the name still in a second member, would stay.

**2. A directory on the way that is gone.**
- For `#s` and `#g` there is none that another user can remove. The files that `is_for_device` takes lie in the root of the device. `#g/sg` removed meanwhile: all 20 cuts work (tried).
- `#g/sg/ctl` with `sg` removed meanwhile gives `file does not exist`, which is right (tried).
- If the directory goes before `place_to_create` looks, that fails, and the found file is opened as before (read).

**3. A mount on the way that is undone meanwhile.** Tried. This is the one case where `NOENT` is wrong and something is lost.
- `#s` is bound on `/bin` with `MCREATE`, and something is bound on `/srv/u`. The owner creates `/bin/u`. A process that shares the name space unmounts `/bin` in between.
- At cuts 14 to 19 the create replaces `/srv/u`, and its bind can't be undone by path: `not mounted`.
- Only a process in the owner's own name space can do it, in that short time. By reading 4c11e12 had it, and 2d26b570 did not. I would leave it. A line in the comment would be enough.

**4. Is a bind on the name still safe if its source is removed?** Yes. Tried with `/srv/k2` bound on `/srv/k`.
- `ann` removes `k2`, before the create or at any cut of it: the create fails with `file does not exist`. `/srv/k` stays, and the bind is there and can be undone. The owner has to unmount it before the name can be used again.
- `ann` removes `k` itself: the owner gets a new file of that name. The old bind stays in the table on a file that has no name any more. That is `ann`'s remove and not this commit: a remove looks only at the binds of the remover's own name space.
- Both removed: as with `k`, or `file does not exist` when they go later. No bind is lost by the create.

## Your runs again

- `d_race`: no failure in any of the six orders. 21 cuts with the name free, 35 with it taken. On 2d26b570 it was 15 failures of 35.
- A failed allocation, with a bind on the name and without: allocations 0 to 9 give `out of memory`. From 10 on nothing fails. The bind and the old file stay each time.

## The new test

- It can fail. It panics on any error, and the order "there, removed" is the one that failed on 2d26b570 (read).
- It asks that the name is the new file, and removes it after each round, so it leaves nothing behind.
- It doesn't cover a union or a bind. For this mend that is enough.

## Small

- The comment of `create` says that a file which another process removes after the walk found it fails the call. For the files that `is_for_device` takes in their own place that isn't so any more.
- In `place_to_replace`, "its owner has removed `chan`" could be "somebody has removed": the host's owner may too.

## Checks

- `cargo test -p port --lib` on the clean commit: 946 passed, once.
- `dev::tests` with my cases in: all 20 pass. Two runs before that failed, because my own `c_places` left posts behind. That is mended in my file. It also accounts for the failures of `port` with my cases that I reported last time: those tests ran out of posts.

## Not checked

- The gate, clippy, `fmt`, other architectures, QEMU.
- An interrupt in the second lookup, which needs a 9P server on the way.
- I didn't run the cases of points 1 and 3 on the older commits.

The worktree is removed, nothing was committed, and no process of mine is left. In `/home/dev/code/r9/s67/target/scratch/review/`: `port_reader.rs` (now with the cases `e_`, `f_` and `g_`), `out-race-7b3b805d.txt` and `out-suite-7b3b805d.txt`.

## What was done (by the author)

- 1 and 3 stay as they are: they need a union, or a process in the owner's own name space.
- Small: both comments are right now, on `spike/m20-t8`.
