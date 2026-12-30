# M17-T13: what file and line in stacks would cost

2026-12-30, measured before any code. **Decided on the same day: B** (decision 76).

All 62 programs of `spike/m17-t9-step` at 467b7b7 were built with line tables, and those packed by a script (one to three bytes for most rows, the names of the files, 4 bytes for each function). The sizes are the script's; no reader exists yet, so take them as good to about a tenth.

| | shipped today | names in it | A: every line | B: calls only |
|---|---|---|---|---|
| all programs | 10,925,576 | 1,252,755 | + 2,332,419 (21 %) | + 630,038 (6 %) |
| the 23 core programs, in the boot image | 3,375,504 | 390,357 | + 699,397 (21 %) | + 194,414 (6 %) |
| `rc` | 471,712 | 82,098 | + 117,163 | + 31,918 |
| `acme` | 958,320 | 126,334 | + 250,719 | + 58,459 |
| the kernel | | | + 376,270 | + 84,648 |

- **A** has a place for each instruction, as GDB does. **B** has one for each call only, which is what a stack is made of.
- **What B lacks:** the line of a fault that is not at a call, such as a bad address. The function and the distance into it are still there. A panic's place is in its message already.
- **The line must be the one in r9's own code.** The compiler puts small functions of the library into ours, and the plain table then names the library's file: for 71 % of the calls in `rc`, 53 % in `acme`, 66 % in `ls`, 28 % in the kernel. So the table has to keep the place outside of the library. That was not measured. It should not be larger, as there are fewer files.
- **Memory:** a program's table is read from its file by `stack` or `db` only, as the names are, and costs a process nothing. The core programs lie in the boot image, which stays in memory. The kernel's table would too.
- **Work:** the host has to read DWARF, with a crate or a reader of our own, and that is the larger part. The device needs a small reader in `lib/debug`.

**Recommended: B, for all programs and the kernel**, about 0.7 MB in all, of which about 0.28 MB stays in memory.

## What it came to

The tables of all programs grew from 1,295,311 to 1,519,930 bytes: 224,619 more, about 2 % of the programs, where 630,038 were agreed. The kernel's grew from 258,884 to 321,037. The estimate had a row for the calls inside of the library's own functions, which have no place now, and an index for each function, where the table has one for 32 rows.
