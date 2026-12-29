# Review: disks that can only be read

Commit bec1ca7, by an agent that did not write it (claude-opus-5-6), 2026-12-29. Verdict: merge after
small fixes. The fixes were tested, not reviewed again.

| # | Weight | Finding | What was done |
|---|---|---|---|
| 1 | medium | A locked first disk was taken before a later one that can be written, so `$home` was in memory | Those that can be written come first |
| 2 | medium | The check passed when `diskfs -r` tried to repair a locked disk | A boot with a locked disk that needs a repair |
| 3 | low | Four texts were not true any more | Corrected |
| 4 | low | An image file without write permission is served to be read now | Kept, and `diskfs` says so |
| 5, 6 | low | An image on a disk that is only read; a harmless leftover makes a locked card unusable | S-64 |
| 7 | low | A pattern of `card-check.sh` could match a time in milliseconds | It wants the end of the line |

Found right: nothing writes to such a disk, by 600 rounds of requests and by commands in QEMU; several
servers on one; a clean halt; a damaged card still gives a shell; a card taken out does no harm.

Not checked: the board.
