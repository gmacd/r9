# ns: what a name space looks like from outside

For M19-T9. From the Plan 9 4th edition manual, `ns(1)`, `proc(3)` and `namespace(6)`, and from Plan 9's `sys/src/cmd/ns.c` and the part of
`sys/src/9/port/devproc.c` that opens and names the file, read on 2026-12-30 and paraphrased. No code is taken from them. What r9 decides for itself is marked **r9**.

## The file /proc/n/ns

- It has the name space of the process as commands, a line for each: `bind [-abc] new old`, `mount [-abc] server old [spec]`, and at the end `cd dir` with the current directory.
- `-a` is after, `-b` before, and `-c` lets files be created. Without `-a` and `-b` the new one replaces all.
- It goes by the names that the files had when they were bound. They can be wrong since, if something was renamed, bound over or unmounted.
- Opens to read only.
- **r9** Names are quoted as `rc` needs it, so that the file is a script. In Plan 9 it isn't, and `ns` does that.
- **r9** The lines come in an order in which they make the same name space again: each place's union is described as it is now, and not by what was done. The member that came first
  stands without `-a` and `-b`, and each other one with that which puts it where it is. The members come in the order in which they were bound, over all places, since a later
  one can be reached through an earlier one. That the place itself is in its union needs no line, if it was there first: `-a` and `-b` see to that.
- **r9** A bind of a union is one line as long as the union has still what it had then, and otherwise one for each member. Each line has the names of its own bind.
- **r9** A server is named as `/srv` has it. One that isn't there, or not any more, has the name by which its connection was opened.
- **r9** A process that is ending, and one of the kernel's, has no name space, and the file is empty.
- **r9** A read is of one moment. A file that is read in pieces can mix two. The kernel copies what it needs in one hold of the lock, and makes the text after it. What was
  unmounted meanwhile stays until then.

## The command ns

`ns [-r] [pid]`: prints the name space of the process, or its own.

- By default Plan 9's turns the name of a network connection into its address, and `-r` leaves it. **r9** There is no network yet, so there is no `-r`.
- **r9** The command prints the file as it is. A process that isn't there is an error.
