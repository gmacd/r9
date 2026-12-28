# Plan 9 notes, alarm, note groups and the console: what the manual says

From the Plan 9 4th edition manual, pages notify(2), proc(3), fork(2),
sleep(2) and cons(3), fetched from `9p.io/magic/man2html/` on
2026-12-28 and paraphrased. Where a page is silent this file says so
and the brief rules. Nobody fills a gap from memory.

## notify, noted

- `notify(f)` registers `f(ureg, note)` as the process's handler and
  replaces any earlier one; `notify(0)` restores the default.
- A note is a NUL-terminated string of at most ERRLEN bytes. Longer
  ones are cut.
- A note is posted when the process raises an exceptional condition, or
  by a write to its `/proc/n/note`, or to the `notepg` file of a
  process in its group.
- With no handler: a note from another process makes the process exit.
  A note the system generated prints the process's name and id,
  `suicide: ` and the note on standard error, and the process is left
  Broken for debugging.
- The handler gets a pointer to the saved registers and a pointer to
  the note. It must end by exiting or by calling `noted`; returning is
  undefined. It must not use floating point. Silent on which stack.
- `noted(NCONT)` resumes the process where it was notified.
  `noted(NDFLT)` does the default action as if there were no handler.
  Neither returns. (NSAVE and NRSTR exist for POSIX emulation and are
  discouraged.)
- A system call that a note interrupted returns an error, and the error
  string is `interrupted`, after the process resumes.
- Until `noted` is called, notes from outside (hangup, alarm) are held
  off. A note the program itself causes in the handler (divide by
  zero) kills it.
- Silent on how many notes may be pending and on notes that cannot be
  caught. proc(3) speaks of "the oldest note posted".
- Notes: `interrupt` (the DEL key), `hangup`, `alarm`, `sys:
  breakpoint`, `sys: bad address`, `sys: odd address`, `sys: bad sys
  call`, `sys: odd stack`, `sys: write on closed pipe`, `sys: fp: ...`,
  `sys: trap: ...`. `sys:` notes end with ` pc=0x...`.
- `fork` keeps the handler in parent and child. `exec` restores the
  default.
- `atnotify(f, in)`: a library list of handlers, each returning
  non-zero if it dealt with the note; the library then calls
  `noted(NCONT)`, or `noted(NDFLT)` if none did. Most programs should
  use it.

## proc: note, notepg, noteid, ctl

- `note`: a string written is posted to the process. A read of at
  least ERRLEN bytes takes the oldest pending note and prevents its
  delivery.
- `notepg`: write-only. The note goes to every process in the target's
  note group, except the writer if it is in the group.
- `noteid`: reads as the number of the note group. Writing moves the
  process to another group that exists and has the same owner.
- `ctl` `kill`: kill the process the next time it crosses between user
  and kernel. (`stop`, `start`, `hang`, `close n`, `closefiles` and
  others exist.) There is no `killgrp` on this page.
- Silent on who may write `note` and `notepg`.

## rfork: RFNOTEG

- `RFNOTEG`: the process becomes the first in a new note group. It
  works with or without `RFPROC`. By default a child is in its
  parent's group.

## sleep, alarm

- `sleep(ms)` returns -1 if interrupted, 0 otherwise.
- `alarm(ms)` has an `alarm` note sent to the caller after that time.
  A later call resets it; 0 clears it. It returns the time that was
  left on the clock. Silent on units of the return, and on fork and
  exec.

## cons

- `cons`: a read waits for a newline or ^D and returns up to one line;
  ^D is not put in the buffer; what is left of a line is returned by
  the next read. ^U removes the unread characters back to the last
  newline; backspace removes the last character, stopping at a
  newline. Writes go to the screen.
- `consctl`: `rawon` puts `cons` in raw mode while the file stays open:
  no echo, no special characters, characters readable as typed.
  `rawoff` or closing the file ends it. Silent on `holdon`.
- `pid`, `ppid`, `pgrpid`: one decimal number each.
- `time`: seconds since the epoch, then nanoseconds since the epoch,
  clock ticks and the clock's frequency; writing a decimal number sets
  the seconds. Numbers are 11 digits with leading blanks and a
  trailing blank, or 21 and a blank for a 64-bit value.
- `null`, `zero`, `random`, `user`, `hostowner`, `sysname`, `kmesg`,
  `kprint`, `reboot`, `cputime`, `osversion`, `drivers` and others
  exist.
- Silent on the interrupt key; notify(2) says DEL gives `interrupt`.
