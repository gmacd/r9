# What man does

From man(1) and man(6) of Plan 9, and for what they leave open from Plan 9's `rc/bin/man`, `sys/lib/tmac/tmac.an` and `sys/lib/man/secindex` and 9front's `rc/bin/man`, read on 2026-12-30.
**src** marks what only the sources say, **r9** what we do otherwise.

Plan 9's `man` is a script around `troff`. **r9** has no `troff`: its `man` is a program that sets the macros of man(6) for a terminal, and knows no other requests than those below.

## Command

`man [-Snw] [section ...] title ...`

- Pages are `/sys/man/<section>/<title>`. **r9** They are in `/lib/man`, as there is no `/sys`; they are on the disk or card, not in the boot archive in memory.
- Arguments that name a section, up to the first that doesn't, are sections; without one all are searched. A title is taken in lower case; `intro` is the page `0intro` (**src**).
- Every page is printed whose NAME section has the title, by an index that somebody has to keep up. **r9** There is no index: a page with the title as its file name is taken, and in a section without one the NAME sections are read.
- `-S`: only file names. `-w`: the path of the page instead of the page. `-n`: the default, for a terminal.
  **r9** `-b`, `-p`, `-P` and `-t` are left out, as there are no plumber, `proof`, `page` and `troff`. So is `lookman`; `grep -l key /lib/man/1/*` does.
- **r9** A page that several titles lead to is printed once.
- **src** Nothing found: `man: no manual page`, and the status `no man`. **r9** That for each title that isn't found, with its name, and the other pages are printed.
- 9front also takes a path of a file for a title, which is good for one who writes a page. **r9** does so if there is a `/` in it; one that can't be read is told of with its error.

## Page

A line that starts with `.` is a request, with words after it. A word with blanks is in double quotes. Other lines are text. Words are filled into lines, the right edge is ragged and nothing is hyphenated (**src**).
**r9** An empty line of text is an empty line, and one that starts with a blank starts a new line. A quote in a quoted word is written twice.

Measures for a terminal (**src**): lines of 65 characters, text at 5, headings at 0, headings of parts at 3, tabs each 5. Several empty lines are one, and there is none at the end.
**r9** The lines are 70 long, with their indent, so that they fit in a window of 80 with its scroll bar.

| request | what it does |
|---|---|
| `.TH name section [extra]` | The first line: `NAME(1)` left and right, and `(extra)` in the middle (**src**). **r9** `extra` is without parentheses, and without it there is the name of the system. The indent and the distance are the usual ones |
| `.SH words` | An empty line and a heading at the edge. What follows starts without a distance, and the usual indent and distance hold again |
| `.SS words` | The same at 3 |
| `.PP`, `.LP`, `.P` | The distance, and a paragraph at the usual place. The remembered indent is the usual one again |
| `.TP [i]` | The distance, and a paragraph that is indented by `i`, or the remembered indent; 0 is the usual one. The next line of text is its tag, at the edge of the paragraph. A tag that is as wide as the indent or wider is on a line of its own |
| `.IP [tag [i]]` | `.TP` with the tag, or without one |
| `.TF word` | The distance (**src**); then the remembered indent is the width of `word` and two blanks, and the distance is 0, for lists |
| `.HP [i]` | A paragraph whose first line isn't indented and the others are |
| `.PD [d]` | The distance between paragraphs is `d` lines, or the usual one, which is 1. As several empty lines are one, any number above 0 is 1 |
| `.RS [i]`, `.RE` | Move the edge in by `i` or the remembered indent, and back. Inside, the remembered indent is the usual one |
| `.B .I .R .SM` words | The words in that font. Without words, the next line of text is |
| `.L` words | A literal: **src** on a terminal in quotes, `` `x' ``. Without words, the next line without quotes |
| `.BI .BR .IB .IR .RB .RI` | The words joined, in turn in each font |
| `.LR a b`, `.RL a b c` | Joined, with the literal one in quotes |
| `.EX`, `.EE`, `.nf`, `.fi` | Begin and end lines that aren't filled |
| `.br`, `.sp [n]` | A new line; an empty line, whatever `n` is |
| `.DT`, `.ft` | Nothing on a terminal |

**r9** Fonts don't show on our console, so they change nothing but the quotes of literals. Two-column text, tables, equations and the definition of macros are left out. A request that isn't known is passed over when a page is
printed, and is an error in the tests of our own pages.

In text `\-` is a minus, `\e` a backslash, `\ ` a blank that no line ends at, `\&`, `\|`, `\^` and `\%` nothing, `\fX` a font, `\"` starts a comment, `\0` a blank, `\(em` a dash and `\*R` the mark `(Reg.)`.
**r9** Characters are written as UTF-8, so other names after `\(` aren't known. At the end of a line `\c` joins the next to it, and elsewhere it is nothing. A line that starts with `'` is text.

The NAME section is `name, name \- what it is`.

## Pages of r9

They are our own words, in `user/archive/lib/man/<section>/<title>`: each program of `/bin` has one, in the section Plan 9 has it in, and says what r9's does and where it differs. The tests see to that, and to the pages that a page refers to.
