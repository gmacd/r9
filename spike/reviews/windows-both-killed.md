# Review of the check of two killed parts of wsys

**Verdict: sound, can stay as it is.** I found no fault that makes it fail in rare boots, and no wait without an end. It proves a little less about the mouse, and more surely that nobody ends the group. All findings are low. This is from reading only; nothing was built or run.

**Before:** in some round within 20 s nobody ended the group, and both readers lived until their events. Rounds where the group was ended were forgiven.
**Now:** in the one round there is, the keyboard's reader must outlive the server, the frame shower and the notes' process.

## Findings, worst first (`W` = user/selftest/src/windows.rs)
1. **Low: the mouse check is sometimes empty.** W:243-245 passes at once if the mouse's reader (`ours[2]`) ended before the event. Little is lost: a reader that stays after a failed write still holds `/dev/mouse` and fails there. What goes unseen is a mouse reader that ends too early for another reason; `pass_on` is shared, so the keyboard covers most of that.
   Optional mend: before the stops, wait for the pointer in the middle (`screen.expect_all`, as W:93-94), then make one mount of `/srv/wsys` that is answered. The server is one loop, so the mouse's write is answered by then. After that `processes().starts_with(&ours[2..4])` can be asked again. The pointer alone is not enough: the server draws before it writes that reply (lib/winfs/src/lib.rs, `serve`).
2. **Low, older than this commit: the start may count an old `wsys`.** `menus::check` ends with `stop(0)`, which waits for the screen and input to be free, not for all processes to be gone. An old notes' process that is slow to end makes seven, and W:233 fails with "too few". Mend: `expect(wait_until(|| processes().is_empty()), "an old wsys goes on")` before the `capture` at W:231.
3. **Low: a person at a real keyboard can fail it.** A key pressed after the server is stopped, or held as `wsys` opens `/dev/kbd`, ends the reader early, so W:242 fails. The old loop tried again. Nothing in the test itself does this. Accept it, or say it in the doc comment.
4. **Nit: the message at W:242 is out of date.** Neither of the two can end the others now. Better: "somebody ended the group".

## Is each promise still checked?
- **Nobody ends the group:** yes, W:242. The 50 ms only make it weaker on a slow machine, as `ENDING_MS` says; they cannot make it fail.
- **Screen free:** yes. It is asked before any event, so a waiting keyboard reader that kept it would fail the test. "At once" means within 20 s, as before.
- **Mouse:** yes, with finding 1. **Keyboard:** yes, in full: alive before the key, free after it.
- **Notes' process:** yes, W:240. **Starter:** only by the last line, which is enough, as nothing else there ends it.

## What holds
- **A stopped process ends as a running one does.** `mark_to_die` makes it ready, `next_step` tests `dying` before a stop, and `user_died` closes the files on the same path. One asleep with a stop asked is woken by the kill if its sleep can be interrupted, else it dies when that sleep ends.
- **The stop hides no fault that I can see.** When the server dies first, the shower's read fails, but it stops before user mode and so cannot reach `end_group`. That is the case the test wants. Kills without a stop are still covered by `stop(0)` and `stop(1)`.
- **`stop` does not wait for good.** A process asleep in a call counts as still. A stopped one is at the way to user mode and holds no kernel lock. If the shower waits for the stopped server, it is asleep, so still. If it reads the connection for others, it goes on doing so in the kernel.
- **The keyboard's reader has nothing waiting.** Opening `kbd` drops old messages and gives a `K` only if a key is down. Each `write_file` to `kbdin` closes it, which lets all keys go.
- **One CPU, slow host:** `stop` sleeps, so the others run. The order server, shower, mouse, keyboard, notes, starter is by pid, which only grows. No step needs to win a race.
- **Comments:** doc comments only, none inline, as spike/PROCESS.md asks. The new text is right, if a little long.

## Not checked
Any run, on QEMU or the Pi; how often finding 1 happens; the display drivers' flip beyond its time limit on aarch64; other users of `stop`.

## What was done about it

By the author, 2026-12-30. 2 and 4 are mended as proposed. 1 and 3 are left: what isn't seen is little, and a person at the keyboard of a machine under test is their own fault.
