# Review of the last mend of M20-T8

Verdict: can be merged at 6754f649. I found no fault in the code. The findings are small, and none blocks.

36fb7ec9 and 3c77a5e8 differ only in `spike/reviews/M20-T8-mends.md` (diffed). That file now has a real review, and what it says of the code is true.

## Findings

**1. Paths of this computer are still in the filed reviews. (read)**
- `spike/reviews/M20-T8-connections.md`, lines 8 and 101, and `spike/reviews/M20-T8-mends.md`, line 61. The first two are from my own report.
- Line 101 can go. In line 8 "a private transcript" is enough. Line 61 can say "in the worktree's scratch directory".
- Older reviews, such as those of M17 to M20-T3, have such paths too.

**2. No test covers a list that is longer than one piece. (read)**
- The loop of `find_file` is in the `wsys` program, so no host test reaches it, and the selftest has only short lists.
- My host program tried a copy of the loop (see below). If the loop went into `winfs`, with the read as a closure, a small test could stay. That can wait.

**3. Decision 102: one sentence is hard to read.**
- "That asks of the process that is named; then its whole group gets the note" doesn't say what "that" is.
- Better: "Only the process that is named must have a file of the window open. Then its whole group gets the note, as `^C` must end all of a pipeline."

## The questions

**1. `find_file`**
- **Can a false line be believed?** No. Each piece is one read, so of one moment. All but its first line are whole lines of that moment, and `skip(1)` drops the first. If the list has changed and a piece starts in the middle of a line, that part is dropped too.
- **Does the last line count?** Yes. The piece is cut before its last newline, and `lines()` gives a last line without one.
- **A line cut at the end of a piece:** it is left out there. The next piece starts at the newline before it and has it whole. No line is as long as a piece: at most 112 bytes, a name of 256 and the newline.
- **Can a window's file be passed over?** Not in a list that stays the same. If descriptors before it close between two reads, it can move to before the offset, and this look misses it. The note is then not sent, and a hangup isn't sent again. That needs a list over 8 KiB and a change at that moment. I would leave it.
- **Does the loop end?** Yes. The offset grows by at least 1 each time, and a read past the end of the list gives nothing. An empty list, a list of one newline and a piece of one newline all give `last == 0`, which ends it. A list that stays the same takes a few reads. One that changes all the time took 9 at most in my tries.
- An error of a read sends no note. For the server's own list it ends the process with that error, and a missing connection now does so too.

**2. `forge`**
- Right. It waits for a whole message, answers it, and moves the rest to the front, so two messages in one read are both answered.
- With fewer than 4 bytes it reads on. A size that is too small or over 1024 fills the buffer. The next read then has no room, gives 0, and the server ends. It can't loop for ever.

**3. Texts**
- `users.md` is right: "the group of a process that has a file of that window open".
- Decision 102 is true; see finding 3 for the wording.
- The check now says "another program than the window's ended, or it did without the note". That is true of both ways in which it can fail.
- S-124 is gone from the list of issues, rightly. Only the review still names it.

## What I tried
A host program with a copy of the loop and the real `winfs::has_open`:
- 60,000 random lists of up to 64 files, whose names look like lines of the list, in pieces of 8192 and of 400 bytes. The window's file was found each time, 5,700 times after the first piece.
- As many rounds in which the list was another one at each read, and never had the window's file. It was never found, and the loop always ended.
- Lists that are empty, have only newlines, or have no newline.
- The window's file as the last line, with 700 lengths of the list before it, around the end of the first piece. Found each time.

## Not checked
- I built nothing of 6754f649 and ran no machine: `find_file` in `wsys` itself and `forge` are read only. The selftest and the long checks are yours.
- Clippy and the format of this commit.

I changed nothing in the worktree.

## What was done (by the author)

- 1: the paths are gone from the reviews of T8.
- 2: left. The loop is short, and a test of it would need the read as a parameter.
- 3: the sentence is the reviewer's.
