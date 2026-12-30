# fmt, file and bc: what they do

For M19-T8. From section 1 of the Plan 9 4th edition manual (`fmt`, `file`, `bc`, `dc`) and from Plan 9's `sys/src/cmd/fmt.c`, `file.c`, `bc.y` and
`dc.c` in the clone that PROCESS.md names, with 9front's of the same names beside them, read on 2026-12-30 and paraphrased. No code, no table and no
internal name is taken from them. What the pages don't say and the code does is marked **p9**. What r9 decides for itself is marked **r9**.

`bc` and not `dc`: people type `bc`'s notation, and `dc` is mostly what Plan 9's `bc` is built on. r9's `bc` does its own arithmetic.

An error is printed on the standard error and is the exit status as for r9's other commands.

## fmt

`fmt [-j] [-l n] [-w n] [-i n] [file ...]`: copies the files, or standard input, with the lines filled.

- `-l n`, `-w n`: the length of a line in characters, 70 without it. The indent of the text counts. **p9** That of `-i` doesn't.
- `-i n`: indent all by `n` spaces more. `-j`: don't join short lines, only fold long ones.
- Empty lines and the indent of a line stay. Text that is formatted already isn't changed. There is an empty line between two files.
- **p9** A line with blanks only is an empty line.
- **p9** A word is what stands between blanks and tabs. Words are put on a line as long as they fit. One that is longer than a line has a line of its own.
- **p9** A line whose indent is another than that of the line before begins a new line.
- **p9** Two spaces follow a word that ends with `.`, `!` or `?`, and one any other. One follows a word of a single byte, and one of
  up to three bytes that begins with a capital letter, as in `Mr.`.
- **p9** Tabs are 8 wide, or as `$tabstop` says. An indent is written with as many tabs as fit, and spaces.
- **p9** A file that can't be opened is reported, and the others get their turn.
- **r9** Bytes that are no UTF-8 are copied as they are, and count one each. Output comes as soon as a line is full, and not only at the end of the file.
- **r9** A length of 0 is a usage error.

`htmlfmt`, on the same page, is not part of this.

## file

`file [-m] [file ...]`: says of each file, or of standard input, what is in it, by a number of tests.

- The output is `name: what`, with the answers below each other. **p9** Standard input is called `stdin`.
- `-m`: the MIME type in place of the words. **p9** With one file or none the name isn't left out, except for standard input.
- It looks for a directory, a device, an empty file, programs, archives, images, fonts, sources, scripts and mail. If nothing fits, it goes by the
  characters: ASCII, Latin, or UTF with the scripts that occur. If that doesn't fit either, it is binary. It can make mistakes.
- **p9** The first 6000 bytes are looked at. A file that can't be opened or read is reported in the place of the answer. **r9** It is reported as by the other commands, and has no line among the answers.
- **p9** The order: a number or text at the start, a program, mail, `tar`, HTML, sources, fonts and images, then what looks random, then English.
- **p9** A character that is cut at the end of what was read doesn't count.

**r9** The list is r9's own, of what is met on r9 and beside it. Formats are known by the marks that their own specifications give:

- At the start: ELF, with its machine and whether it is a program, an object, a library or a dump; gzip, bzip2, xz, zstd, zip; `ar`; PNG, GIF, JPEG,
  TIFF, BMP; PDF, PostScript; WAVE, AVI, AIFF, FLAC, Ogg, MP3 with an ID3 tag; a flattened device tree; Doom's game data; WebAssembly; WebP, MP4; `cpio` with a header in ASCII; a DOS program;
  UTF-16 and UTF-8 with a mark of the byte order.
- `#!` and a path that begins with `/` is a script of the program whose name ends the path. For `env` it is the first word behind it that is no flag and no setting.
- A `tar` archive by the sum in its header, as `lib/tar` knows it.
- Images of Plan 9: five fields of 11 places, each with a blank after it, the first the depth or the channels, the others the corners. A subfont begins in the same way
  and isn't told from an image. A font is a text with two numbers on the first line, and then lines of two or three numbers and a name that is none, all of them.
- A page of the manual or another text for `troff`: the first line begins with `.` and one of its common requests, with nothing or a blank after the request.
- Mail: three or more header lines at the start, among them of `from`, `to`, `date`, `subject`, `received`. A mailbox begins with `From `.
- HTML: the text begins with `<!doctype html` or `<html`, in letters of either case.
- Sources, from words at the start of lines. Rust: `use`, `pub`, `fn`, `impl`, `mod`, `let`, `#[` and `///`. C: `#include`, `#define`, `typedef`, `static`, `struct`, `void`, `int`, `char`.
  Three such lines are needed, and a `;` or a `{`. The language with more of them is taken. `use`, `let` and `///` stand in other languages too, so Rust needs one of the others.
- Latin-1: no UTF-8, no control characters, and three of four bytes ASCII.
- English: ASCII, at least 100 bytes, four of five of them letters or blanks, a blank for every 12 bytes or more, and `e` and `t` among the five most frequent letters.
- Random bytes, as of an unknown compressed or encrypted file, are called binary, like other bytes. Plan 9 calls them encrypted, which is a guess.
- What is no file of a server or of the boot archive, no pipe and no variable is a device. So is a file of a server that has neither a length nor a time, as those of a window
  have. A device isn't opened, as that can fail or change something, and not read, as that can wait.

## bc

`bc [-l] [-s] [file ...]`: runs the files, then standard input. A language like C, for numbers of any length.

- `-l` reads the mathematical library first. `-s` prints no results, only what `print` and texts say.
- **r9** `-c` and `-d` don't exist, since there is no `dc` below.

### Notation

- `/* */` is a comment. A newline or `;` ends a statement. `\` and a newline is nothing.
- Names are one letter, `a` to `z`. A variable, an array and a function can have one name. `ibase`, `obase` and `scale` are variables too.
- **p9** Of a reserved word the first two letters count. **r9** All do, and others are an error.
- A number has digits `0` to `9` and `A` to `F`, and may have a point. **p9** A digit counts what it is also when `ibase` is lower, so that `ibase = A` is always ten.
- `( E )`, `sqrt(E)`, `length(E)` the significant digits, `scale(E)` the digits after the point, `f(E, ...)`.
- **p9** `length` of 0 is 0, and zeros at the front don't count: that of `.05` is 1. That of 100 is 3.
- `+ - * / % ^`, `++ --` before and behind, `== <= >= != < >`, `= += -= *= /= %= ^=`.
- **p9** `^` binds tightest and to the right, then `* / %`, then `+ -`, both to the left, then assignment, to the right. A `-` in front binds like the one between:
  `-2^2` is -4. **r9** Behind another operator it takes the power that follows and no more: `8/-2*2` is -8. In Plan 9 all that binds tighter than `-` belongs to it.
- **p9** Comparisons are only for `if`, `while` and `for`. There an expression without one is true if it isn't 0.
- **p9** `.` alone is the number that was printed last.
- Statements: `E`, `{ S ; ... }`, `print E`, `if (E) S`, `while (E) S`, `for (E; E; E) S`, nothing, `break`, `quit`, `"text"`, `return E`, `return`.
- All three parts of a `for` must be there. There is no `else`, `&&`, `||` or `!`. `quit` counts when it is read, not when it is run.
- `define f(a, b[]) {`, newline, `auto c, d[]`, statements, `}`. Arguments go by value, arrays too. `auto` variables are 0 at first, and what they were before is there
  again after the call. All others are global, and a function that is called sees the `auto` ones of its caller.
- **p9** A function without `return` gives 0.
- **r9** The statement of an `if`, `while` or `for` can stand on the next line. In Plan 9 a newline there is an empty statement.
- **r9** `print E, E` isn't there. An `auto` line can stand only at the beginning. There can be several.

### What is printed

- An expression at the top level is printed, with a newline, unless its main operator is an assignment. **p9** In `( )` it is printed, as `++` is. Inside of braces,
  `if`, `while`, `for` or a function nothing is printed but by `print` and texts.
- A text is printed as it is, without a newline after it. It can have newlines.
- **p9** No 0 stands before the point: `.5`, `-.5`. Zeros at the end stay: `1.50`. Zero is `0`, whatever its scale is.
- **p9** After 70 characters comes a `\` and a new line.
- In `obase` up to 16 each digit is a character. Above, each is a group of decimal digits, all as wide as the largest. **p9** A blank stands before each group.
- **r9** The digits above 9 are `A` to `F`, as they are read. Plan 9 prints small letters, which its `bc` can't read.
- **r9** After the point there are as many digits of `obase` as are needed to tell apart what the decimal digits do, and at least one.

### Arithmetic

`s` is `scale`, `sa` and `sb` are those of the operands. All results are cut, not rounded.

- `+ -`: max(sa, sb), exact. `*`: min(sa+sb, max(s, sa, sb)). `/`: s. `sqrt`: max(s, sa).
- `%`: a - b * (a/b), with the quotient at s digits. **p9** Its scale is max(s+sb, sa). It has the sign of a.
- `^`: the fraction of the exponent is dropped. min(sa*|b|, max(s, sa)). For a negative exponent, 1 is divided by the power, at s digits. **p9** The power is cut before that.
  **r9** Only the quotient is cut, since `.1^-3` would be a division by 0 otherwise.
- **p9** A number read in another base has as many decimal digits after the point as it has digits there, cut.
- `scale` is 0 at first, `ibase` and `obase` are 10. **r9** An assignment to them takes the whole part. `scale` goes from 0 to 100000 (99 in Plan 9), `ibase` from 2 to 16,
  `obase` from 2 to 1000000. All else is an error.
- **p9** An index is a whole number from 0, the fraction is dropped. Plan 9 has 2048 places. **r9** 65536.
- Division by 0 and the root of a negative number are errors.

### Errors

- **r9** An error is printed with the file's name and the line. What was typed or read of that statement is dropped, what the functions had put aside is back in place,
  and it goes on with the next line. At the end the status says so. Plan 9 prints errors among the results.
- **r9** An interrupt ends what is being calculated, also in the middle of one operation, and not `bc`, while it reads from a terminal. While it runs the files, it ends `bc`.
- **r9** There are limits, so that a slip of the finger doesn't use up the memory or the time: digits in a number (1000000), calls in each other (1000), and brackets and statements in each other (100).

### The library

`-l` sets `scale` to 50 (**p9**) and has `s(x)` sine, `c(x)` cosine, `e(x)`, `l(x)` logarithm to e, `a(x)` arctangent and `j(n, x)` the Bessel function of whole order n.

- **r9** The functions are written anew, from the series that any textbook has. They calculate with more digits, and cut the result to `scale`. Whatever `ibase` is, they work.
  `l` of 0 or less is an error, that of a division by 0 or of the root of a negative number. In Plan 9 it is a large negative number.
