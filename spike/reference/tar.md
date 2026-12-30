# tar and dircp

For M19-T5. Read on 2026-12-30: `sys/src/cmd/tar.c`, `sys/man/1/tar` and `rc/bin/dircp` in Plan 9, and how the first two differ in 9front. Lines with **r9** say what r9 does otherwise, or decides where they leave it open.

## The archive

An archive is a run of blocks of 512 bytes. Each member is a header block and then its bytes, filled up to whole blocks with zeros. Two blocks of zeros end it. It is written in records of 20 blocks, so the end is filled with zeros too.

The header, all in text; a number is octal digits, after blanks or zeros, and ends at a blank or a zero byte:

| offset | bytes | |
|---|---|---|
| 0 | 100 | name; ends at a zero byte or at the field's end |
| 100 | 8 | mode, of which 0777 counts |
| 108, 116 | 8 each | numbers of the user and the group |
| 124 | 12 | size in bytes |
| 136 | 12 | time of change, seconds since 1970 |
| 148 | 8 | sum of all bytes of the header, unsigned, with this field taken as blanks |
| 156 | 1 | kind |
| 157 | 100 | name that a link is to |
| 257 | 6 | `ustar` and a zero byte |
| 263 | 2 | `00` |
| 265, 297 | 32 each | names of the user and the group |
| 329, 337 | 8 each | device numbers |
| 345 | 155 | prefix |

- **r9** A name that isn't UTF-8 gets the replacement character for what is wrong in it.
- The name is `prefix/name` when the magic is there and the prefix isn't empty. GNU's older magic is `ustar` and a blank, and then there is no prefix.
- Kinds: zero byte, `0` and `7` a file; `1` a link; `2` (and an old `s`) a symbolic link; `3` and `4` devices; `5` a directory; `6` a pipe. A name with `/` at its end is a directory too, and so is a mode with the type bits 040000.
- A size of 8 GB or more isn't octal: the first byte is 0x80, and the last bytes are the number, the highest first. A first byte of 0xff is a negative number, which makes no sense as a size.
  **r9** All 11 bytes after the first are the number. Plan 9 writes a blank as the last one, which other tars read as part of it. A size that doesn't fit in 63 bits is an error.
- A directory and a link have no bytes after the header, whatever the size says.
  **r9** That goes by the kind. A directory of another kind (`D` of GNU's incremental archives, or a file whose name ends with `/`) can have bytes, which are passed over. From the review: GNU's tar does so.
- `x` (POSIX's pax) comes before the member that it is about. Its bytes are lines `length key=value`, where the length is decimal and counts the whole line, itself and the newline too. Keys: `path`, `size`, `mtime` (may have a fraction), `uname`, `gname`, `linkpath` and others. `g` is the same for all members after it. GNU's `L` is a member whose bytes are the name of the next, and `K` the same for the name of a link.
  Plan 9 doesn't know these and takes them for files. 9front reads them.
  **r9** Takes `path`, `size`, `mtime`, `uname` and `gname` from `x`, and the name from `L`; passes over `g` and `K` and all other keys. They have at most 1 MiB, or it is an error. An empty name in them says nothing. A key that starts with `GNU.sparse.` means a file with holes, which isn't made.

## What it does

`tar key [file ...]`. The key is one word of letters, with or without `-` before it. Letters that take a value have it as the next argument, in the order of the letters.
Plan 9 takes the rest of the word as the value if there is any, so `cfv a` writes to `v`. **r9** always takes the next argument.

One of these:
- `c`: write a new archive of the files, to `f` or to standard output.
- `r`: write the files after the last member of the archive `f`, over its end. Without `f` it is like `c`.
- `t`: print the names of the members, or of those asked for.
- `x`: make the files that are in the archive, or those asked for.

Others:
- `f name`: the archive.
- `v`: with `c`, `r` and `x` print each name to standard error, but with `c` only of files, and with `x` only of what was made. With `t`, print before the name the mode as `ls -l` does, the size in 8 places, the month, day and time in 12, and the year.
- `u n`, `g n`: the numbers of the user and the group in the headers, which are 0 without them.
- `k`: `x` leaves files alone that are there.
- `T`: `x` sets the time and the mode, and if it can the user and the group. `m` is the default, not to.
- `R`: `x` takes a name with `/` at its start as it is. Without it, it is under the current directory.
- `i`: go on after an error of reading, with zeros for what is missing.
- `s`: after a bad header, look for the next good one. **r9** So too after a bad size or bad lines of an `x`. What an `x` or `L` said of the member whose header is bad is forgotten. An empty block after damage ends the archive only if no good header follows, as a file can have such blocks.
- `P`: write no magic, names of owners or prefix, so names have at most 100 bytes. `p` is the default.
- `z`: through `gzip`, `compress` or `bzip2`, by the ending of the archive's name. With `x` and `t` the ending is enough.
  **r9** has none of these programs, so it says so and ends.

Writing:
- Operands are cleaned (`a//b/.` is `a/b`). One that starts with `..` is written, with a warning.
- A directory is written with `/` after its name, and then all that is in it. A file that can't be opened is reported, and the rest goes on.
  **r9** The status is then not empty. Plan 9 ends with an empty one.
- **r9** What is in a directory is written in the order of the names.
- A name over 100 bytes is cut at the last `/` that leaves at most 155 bytes before it and 100 after it. Without such a one it is reported and left out.
  **r9** writes an `x` with the `path`, as 9front does, since `dircp` would lose the file otherwise. The header after it has the end of the name.
- A file has as many bytes as its header says: one that has got shorter meanwhile is filled with zeros, and one that has got longer is cut.
  **r9** also reports one that is shorter. A read error is reported, and the rest is zeros; with `i` it goes on behind the error. Plan 9 ends there without `i`.
- **r9** An archive that is among the files is left out with a warning, since it would grow for ever.

Reading:
- A header whose sum is wrong ends it with an error, but for `s`. **r9** Some old programs summed signed bytes, which is accepted too.
- An archive that ends in the middle of a member, or without its end blocks, is an error. **r9** Without the end blocks, after a whole member, it is accepted with a warning.
- An operand asks for the member of that name and all that are below it, both names cleaned. **r9** An operand that no member had is reported at the end. Plan 9 says nothing.
- `x` makes the directories that a name needs. A file that is there is emptied and written again, so the last member of a name wins. A directory that is there is no error.
- The mode of a new file is that of the header; a directory's has 0700 too.
- A link or a pipe can't be made, which is reported, and the rest goes on. **r9** So is a device. The status is not empty then.
- **r9** A name with `..` as one of its parts is reported and left out, but for `R`, so an archive can't write outside the directory. Plan 9 follows it.
- **r9** A file that is the archive itself is reported and left alone.
- A file that can't be made is reported, and its bytes are passed over.
- With `T` Plan 9 sets a directory's time before its files are made, which changes it again. **r9** sets those of directories at the end, the deepest first, as the last member of that name says, also of one that a file in it needed before its own member came.

`dircp from to` is `tar c .` in one directory piped to `tar xT` in the other. It takes exactly two arguments, or prints its usage and ends with `usage`. Append-only and exclusive-use bits aren't in an archive.
