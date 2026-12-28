# Plan 9 regular expressions, grep, sed and ed: what the manual says

From the Plan 9 4th edition manual, pages regexp(6), regexp(2),
grep(1), sed(1) and ed(1), fetched from `9p.io/magic/man2html/` on
2026-12-28 and paraphrased. Where a page is silent this file says so
and the brief rules. Nobody fills a gap from memory.

## regexp(6): the notation

"Character" means any rune but newline.

    e3:  literal | charclass | '.' | '^' | '$' | '(' e0 ')'
    e2:  e3 | e2 REP
    REP: '*' | '+' | '?'
    e1:  e2 | e1 e2
    e0:  e1 | e0 '|' e1

- A literal is any non-metacharacter, or a metacharacter or the
  delimiter preceded by `\`. The metacharacters: `. * + ? [ ] ( ) | \
  ^ $`.
- A charclass is a nonempty string in brackets, `[s]` or `[^s]`: any
  character in `s`, or any not in `s`. A negated class never matches
  newline. `a-b` is an inclusive range, ascending. In `s`, a `-`, a
  `]`, an initial `^` and the delimiter must be preceded by `\`; other
  metacharacters mean themselves. Silent on `\` itself in a class and
  on a `^` that is not first.
- `.` matches any character (so not newline). `^` matches the
  beginning of a line, `$` the end.
- `*` zero or more, `+` one or more, `?` zero or one of the preceding
  e2. Concatenation binds tighter than `|`.
- The one rule for choosing among matches: a match to any part of an
  expression extends as far as possible without preventing a match to
  the remainder. Silent on leftmost, on subexpressions, on `\n` and
  other escape letters.

## regexp(2): the library

- `regcomp` compiles the notation. `regcomplit` treats every character
  literally. `regcompnl` is `regcomp` but `.` matches newline too
  (silent on negated classes).
- `regexec(prog, string, match, msize)` returns 1 and fills `match` on
  a match, 0 otherwise. `match[0]` is the whole match; `match[i]` is
  the subexpression that starts at the i-th left parenthesis, counted
  from 1; each is a start and an end just past it; unused entries are
  zero. Repetitions are extended as far as possible.
- If `match[0]`'s start is set on entry the search starts there; if
  its end is set, matching stops before that point.
- `regsub(source, dest, dlen, match, msize)`: each `\n` (a digit) in
  `source` becomes the text of `match[n]`, each `&` the text of
  `match[0]`; the result is cut to fit. Silent on writing a literal
  backslash.
- A bad expression: `regerror(msg)` is called, which prints and exits;
  if replaced by one that returns, `regcomp` returns 0. Silent on the
  messages.
- No NUL can be in a pattern or a string. Silent on other limits.

## grep

`grep [ -bchiLlnsv ] [ -e ] pattern | -f patternfile [ file ... ]`

- The pattern is the notation above, with newline as an alternative
  to `|` of lowest precedence. Files default to standard input.
- `-b` do not buffer output. `-c` print only a count of matching
  lines. `-e` the next argument is the pattern. `-f` the argument
  names a file of expressions, one to a line. `-h` no file name tags.
  `-i` ignore case: letters of pattern and input are folded to lower
  case to match; lines print as they were. `-L` print names of files
  with no selected lines. `-l` print names of files with selected
  lines, not the lines. `-n` prefix each line with its line number.
  `-s` no output, only the status. `-v` print lines that do not match.
- Lines are tagged with the file name when there is more than one
  input file.
- An expression starting with `*` treats the rest as literal.
- Exit status is null if any lines are selected, and not null when
  none are or on an error.
- Silent on the tag's format, the format of `-c` and `-n`, several
  `-e`, `-e` with `-f`, and what counts as a line.

## sed

`sed [ -n ] [ -g ] [ -e script ] [ -f sfile ] [ file ... ]`

- `-e` and `-f` accumulate; with one `-e` and no `-f` the `-e` may be
  left out. `-n` suppresses the default output. `-g` makes every `s`
  global.
- A script line: `[address [, address]] function [argument ...] [;]`.
- A cycle: copy an input line to the pattern space (unless `D` left
  something), apply in order each command whose addresses select it,
  then write the pattern space (not under `-n`) and delete it.
- Addresses: a decimal number counts input lines across files; `$` is
  the last line; `/re/` is a context address, where `\n` matches a
  newline in the pattern space. None selects every line; one selects
  what matches; two select from the first match through the next
  match of the second (if the second is a number not beyond the first
  line selected, that one line), then look for the first again. `!`
  applies the function to lines not selected.
- Text arguments: lines, all but the last ending in `\`; backslashes
  as in an `s` replacement; they protect leading blanks.
- `rfile` and `wfile` end the command line after exactly one blank;
  each `wfile` is created before processing; at most 120.
- Functions: `a\` text (append to output before the next input line);
  `b label` (branch; empty label: end of script); `c\` text (delete,
  and with 0 or 1 address or at the end of a range write text; next
  cycle); `d` (delete, next cycle); `D` (delete through the first
  newline, next cycle); `g`, `G` (hold space replaces or is appended
  to the pattern space); `h`, `H` (the reverse); `i\` text; `n` (write
  the pattern space, replace it with the next line); `N` (append the
  next line with a newline); `p`; `P` (through the first newline);
  `q` (branch to the end without a new cycle); `r rfile`;
  `s/re/replacement/flags` (as `regsub`; any delimiter; flags `g`,
  `p`, `w wfile`); `t label` (branch if a substitution was made since
  the last input line or `t`); `w wfile`; `x` (exchange); `y/s1/s2/`
  (equal lengths); `!`; `#` comment; `: label`; `=` (line number as a
  line); `{` ... `}`; an empty command.
- Silent on exit status, a numeric `s` flag, escapes in `y`.

## ed

`ed [ - ] [ -o ] [ file ]`

- `-` suppresses the character counts of `e`, `r`, `w` and the `!`
  after a shell command. `-o` writes all output but `w`'s to standard
  error. A file argument is as an `e` of it.
- The buffer is a copy; nothing reaches the file before `w`.
- Input mode (`a`, `i`, `c`) ends with a line holding only `.`.
- Expressions as regexp(6); `\` escapes a metacharacter, the delimiter
  or itself.
- Addresses: `.` the current line; `$` the last; `n` the n-th; `'x` the
  line marked `x`; `/re/` the next match forward, wrapping; `?re?`
  backward; `addr+n`, `addr-n` (the `+` may be left out); `addr/re/`;
  a leading `+` or `-` is from dot; a trailing `+` or `-` adds or
  takes 1, cumulatively; `^` is `-`. Addresses are separated by `,` or
  by `;`, which sets dot to the first before the second is read. A
  missing first is line 1, a missing second the last line. The second
  must not be before the first. A command given more addresses than
  it takes uses the last ones; one that takes none reports an error.
- Commands, default addresses in parentheses: `(.)a`; `(.,.)b` browse;
  `(.,.)c`; `(.,.)d`; `e file`; `E file`; `f file`; `(1,$)g/re/list`;
  `(.)i`; `(.,.+1)j`; `(.)k x`; `(.,.)l`; `(.,.)m a`; `(.,.)n`;
  `(.,.)p`; `(.,.)P`; `q` (an error if the buffer changed since the
  last `w`, `q` or `e`); `Q`; `($)r file`; `(.,.)s n/re/repl/` with
  optional `g`; `(.,.)t a`; `(.,.)u`; `(1,$)v/re/list`; `(1,$)w file`
  (creates with mode 666); `(1,$)W file` appends; `($)=`; `!command`;
  `(.+1)` newline prints. `p`, `l` or `n` may follow most commands.
- `s`: replaces the n-th match on each line (default first), and all
  later ones with `g`; an error if it fails on every line. In the
  replacement `&` is the match and `\n` the n-th subexpression; a
  literal `&`, delimiter, `\` or newline is written with `\` before.
- `g`: marks the matching lines, then runs the list on each with dot
  there; `g` and `v` may not be in the list; a list of several lines
  ends each but the last with `\`.
- Where dot is left after each command is on the page; the brief for
  `ed` will list it.
- DEL prints `?` and returns to command level. NULs and what follows
  the last newline are dropped when a file is read.
- Diagnostics: `?name` for a file that cannot be used; `?` for an
  error in a command.
