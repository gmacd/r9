# Review: Doom's sound while a level starts

Reviewed: e0613cd on `spike/m14-sound`, by an agent that didn't write it.

**Verdict: merge after fixes.** The hooks are safe: no re-entrancy, no write that blocks, no use before or after the sound.

| # | Severity | Finding | Shown by | Now |
|---|---|---|---|---|
| 1 | medium | 160 ms written ahead don't cover the start of E1M2 (312 to 362 ms) and E1M3 (157 to 172 ms) | experiment | the cause is gone |
| 2 | medium | The cause isn't the conversion of a song, which takes 2 to 7 ms, but our `realloc`: it copies the list of events for each one | experiment | `realloc` grows a block in place; writing further ahead is taken out |
| 3 | low | Comments, the commit message and the notes give the wrong cause | reading | corrected, but for the message of e0613cd |

The fixes were not reviewed again. `chello` tests them: it fails with the old `realloc`.

Not checked: the Pi, sound by ear, and the songs of the intermission and the end.
