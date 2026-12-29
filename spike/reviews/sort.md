# sort, uniq, and cp and mv over two mounts

Branch `spike/sort`, e28db08 to 80bf1fa. Written by one agent (Opus 5.6), reviewed twice by
another that hadn't seen the work before (Opus 5.6): e28db08, then db0da86 and b8630b9. The
last fixes, ee644b2 and 80bf1fa, were read by the session that planned the work, and not
reviewed again.

## First review: merge after fixes

The order and the keys were right: 32,000 random cases against GNU's `sort`, no difference.

| Finding | Outcome |
|---|---|
| Medium: an input reached by a second mount of its server is emptied by `-o` | fixed; `cp` and `mv` had the same hole, fixed too |
| Medium: `-o` overwrites or removes a `f.~sort` that is somebody else's | fixed: left alone, and named |
| Medium: `-c -o f` removes `f.~old` | fixed |
| Low: the state between the two renames isn't in the docs | fixed |
| Low: the new file has mode 0666 while it is written | fixed |
| Low: a path of 242 bytes and more is refused by `-o` | stays; nothing is lost |
| Low: keys are found anew at each comparison | fixed for the first key |
| Small ones: usage, `uniq` after a failed read | fixed |

## Second review: sort may be merged, cp and mv after a fix

| Finding | Outcome |
|---|---|
| Medium: `cp` over two mounts still empties a file that is being written (40 of 40) | fixed, with a self-test |
| Low to medium: two files that look alike are refused as one | fixed: their contents are compared |
| Low: an interrupt can leave `f.~sort` (2 of 400), which blocks the next `-o` | fixed: 0 of 400 |
| Low: an interrupt can leave `f.~old` (2 of 400) | fixed: 0 of 400 |

In 950 interrupted runs of the reviewer and 400 of the author, the file was always the whole
old text or the whole new one.

## What stays

- The kernel can't create a file only if it isn't there: one that somebody makes between
  `sort`'s look and its create is emptied.
- Two files with one number and name on two mounts are refused while the first is written.
- Not tried: a read that fails while contents are compared, a real disk, the Pi.
