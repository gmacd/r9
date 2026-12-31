/// The number of the `exits` call, the first call: it ends the process, and none of
/// those that share its memory, with the message its first two arguments name, a pointer and a byte
/// length, as the reason its parent collects.
pub const EXITS: u64 = 0;

/// The number in the `brk` instruction by which a program ends itself after a panic.  Its
/// parent collects `panic`.
pub const PANIC_TRAP: u16 = 0x7239;

/// The number of the `rfork` call: with [`RFPROC`], it makes a child
/// that is a copy of the caller, returning 0 in the child and the
/// child's pid in the parent.  It fails with `interrupted`, and makes no child, when
/// the caller gets a note meanwhile.  Without it, the flags of the groups change
/// the caller's own, which its later children share, and it returns 0.  The
/// processes that share a group the caller leaves keep it, and a call that
/// fails changes none.  The copy has all that others with the same memory wrote before something that
/// the caller has seen, as whoever takes a lock sees all that was written under it.  What they write
/// during the call may be in it or not.  The child is alone in the copy.
pub const RFORK: u64 = 1;

/// The number of the `await` call: it waits for any child of the caller
/// to exit and writes the wait message into the caller's buffer, returning its length.
/// The message is the pid, the user, system and real time in milliseconds, each with a
/// space after it, and the exit string in quotes, with those in it doubled.  The first two
/// times are those of the child and of the children it waited for.
pub const AWAIT: u64 = 2;

/// The most bytes a wait message takes.
pub const AWAIT_LEN: usize = 4 * 21 + 2 + 2 * 96;

/// The number of the `brk` call: it sets the end of the caller's data
/// segment to the address its first argument names, returning 0 or -1.
pub const BRK: u64 = 3;

/// The number of the `sleep` call: the caller sleeps for the number of
/// milliseconds its first argument names — 0 yields the processor — and
/// returns 0.
pub const SLEEP: u64 = 4;

/// The number of the `nsec` call: it returns the machine's monotonic
/// clock in nanoseconds.  There is no real time clock yet.
pub const NSEC: u64 = 5;

/// The number of the `open` call: it walks the path its first two
/// arguments name — a pointer and a byte length — cleaning it against
/// the caller's current directory and then walking from the root, opens
/// the file it reaches with the mode in its third argument, and returns
/// the file descriptor of the new Chan, or -1.
pub const OPEN: u64 = 6;

/// The number of the `close` call: it closes the file descriptor in its
/// first argument and returns 0, or -1 when the descriptor names no
/// open file.
pub const CLOSE: u64 = 7;

/// The number of the `pread` call: it reads from the file the descriptor in
/// its first argument names into the buffer at its second argument, at most
/// the number of bytes in its third argument, at the offset in its fourth
/// argument — -1 meaning the Chan's own offset, which the call advances, and
/// any other offset leaving it alone except on a directory — and returns the
/// number of bytes read, or -1.  A request longer than the kernel's buffer is a
/// short read of at most that many bytes.
pub const PREAD: u64 = 8;

/// The number of the `pwrite` call: it writes to the file the descriptor in
/// its first argument names from the buffer at its second argument, at most
/// the number of bytes in its third argument, at the offset in its fourth
/// argument — -1 meaning the Chan's own offset, which the call advances, and
/// any other offset leaving it alone — and returns the number of bytes
/// written, or -1.  A request longer than the kernel's buffer is a short
/// write of at most that many bytes.
pub const PWRITE: u64 = 9;

/// The number of the `seek` call: it moves the offset of the file the
/// descriptor in its first argument names by the signed offset in its
/// second argument, measured from where the third argument says — the
/// start of the file, the current offset or the end — and returns the new
/// offset, or -1.
pub const SEEK: u64 = 10;

/// The number of the `errstr` call: it copies the process's last error
/// string into the buffer at its first argument, at most the number of
/// bytes in its second argument, and returns the number copied.
pub const ERRSTR: u64 = 11;

/// The number of the `stath` call: it writes the stat record of the
/// file the path its first two arguments name — a pointer and a byte
/// length, cleaned against the caller's current directory — into the
/// buffer at its third argument, at most the number of bytes in its
/// fourth argument, and returns the number of bytes written, or -1.
/// The record is the 9P2000 one [`ninep::Stat`] encodes and decodes.
pub const STATH: u64 = 12;

/// The number of the `fstat` call: it writes the stat record of the
/// file the descriptor in its first argument names into the buffer at
/// its second argument, at most the number of bytes in its third
/// argument, and returns the number of bytes written, or -1.
pub const FSTAT: u64 = 13;

/// The number of the `chdir` call: it makes the directory the path its
/// first two arguments name — a pointer and a byte length, cleaned
/// against the caller's current directory — the caller's current
/// directory, and returns 0, or -1 when the path names no directory
/// that is open or walkable.
pub const CHDIR: u64 = 14;

/// The number of the `fd2path` call: it writes the path of the file the
/// descriptor in its first argument names into the buffer at its second
/// argument, at most the number of bytes in its third argument, and
/// returns the number of bytes written, or -1.
pub const FD2PATH: u64 = 15;

/// The number of the `dup` call: it puts the Chan the descriptor in its
/// first argument names into the descriptor in its second argument — -1
/// meaning the lowest free one — and returns the descriptor it took, or
/// -1.  A descriptor that was open in the slot is closed.
pub const DUP: u64 = 16;

/// The number of the `exec` call: it loads the program the path its first
/// two arguments — a pointer and a byte length — name, with `argc`
/// arguments the `argc` (pointer, length) pairs at `argv` give, replaces
/// the caller's address space with the program's, and enters it; on
/// success it never returns.  A failure returns -1 and leaves the caller
/// running.
///
/// A file that starts with `#!` is a script, run by the program whose path
/// follows, up to a blank or the newline that ends the line, within the
/// file's first 256 bytes.  Blanks may come before the path, and after it one
/// argument.  The program's arguments are that path, that argument, the
/// script's path as the call gave it, and the caller's after the first.
/// They count towards the limits.  A line that has not this form, and a program
/// that is a script too, fail with `exec header invalid`.
pub const EXEC: u64 = 17;

/// The number of the `pipe` call: it makes a pipe — two connected files,
/// each a byte stream — and writes the descriptor of the read end and the
/// descriptor of the write end as two 32-bit integers into the buffer at
/// its first argument, returning 0 or -1.  What is written to one end is
/// read from the other, both ways.
pub const PIPE: u64 = 18;

/// The number of the `bind` call: it makes what the path its first two
/// arguments name — `new`, a pointer and a byte length — the whole of, or a
/// member of, what the path its third and fourth arguments name — `old`,
/// the mount point it names — under the flag in its fifth argument, and
/// returns 0 or -1.  [`MREPL`] makes `new` the whole of `old`,
/// [`MBEFORE`] and [`MAFTER`] put it before or after what is there, and
/// [`MCREATE`] lets files be created in `new` through `old`; any other
/// flag bit fails the call, and so do [`MBEFORE`] and [`MAFTER`] together.  A file binds only onto a file and a directory
/// only onto a directory, and [`MBEFORE`] and [`MAFTER`] need directories.
/// When `new` is a union, all of its members are bound, in order.
/// The number is Plan 9's.
pub const BIND: u64 = 19;

/// The `bind` flag that makes `new` the whole of what `old` names: the
/// place mounted on holds `new` and nothing else.  It is the value zero,
/// so a bind without flags is a replace.  The number is Plan 9's.
pub const MREPL: u64 = 0;

/// The `bind` flag that puts `new` before what is mounted on the place
/// `old` names, the old contents staying visible after it.  The first
/// before a place with nothing mounted makes a union of the place itself
/// and `new`.  The number is Plan 9's.
pub const MBEFORE: u64 = 1;

/// The `bind` flag that puts `new` after what is mounted on the place
/// `old` names, the old contents staying visible after it.  The first
/// after a place with nothing mounted makes a union of the place itself
/// and `new`.  The number is Plan 9's.
pub const MAFTER: u64 = 2;

/// The `bind` flag that lets files be created in the member it comes with: a
/// [`CREATE`] in a mounted directory makes the file in the first member bound
/// with it, and fails when there is none.  The number is Plan 9's.
pub const MCREATE: u64 = 4;

/// The number of the `unmount` call: its arguments are two paths, `new` and
/// `old`, each a pointer and a byte length.  With a null pointer for `new` it
/// removes everything mounted on `old`; otherwise it removes one member of the
/// union there, the first that is the file `new` names, and an empty `new` is
/// a bad path.  A `new` that is itself a union names its first member, so
/// undoing the bind of a union takes a call for each member.  A union left
/// with nothing but `old` itself is removed whole.  It returns 0, or -1 when
/// `old` has nothing mounted on it or `new` is not there.
pub const UNMOUNT: u64 = 20;

/// The number of the `create` call: it opens the file the path its first two
/// arguments name, a pointer and a byte length, with the mode in its third
/// argument, truncating the file when it exists and making it with the
/// permissions in its fourth argument when it does not, where `DMDIR` asks for
/// a directory.  It returns the file descriptor, or -1.
pub const CREATE: u64 = 21;

/// The number of the `remove` call: it removes the file the path its first two
/// arguments name, a pointer and a byte length, and returns 0 or -1.  A file
/// something is mounted on is refused.
pub const REMOVE: u64 = 22;

/// The number of the `mount` call: it makes the tree a 9P2000 file server
/// serves appear in the name space.  The first argument is a descriptor open to
/// read and write that is one end of a pipe whose other end the server holds, and
/// the second is a descriptor to authenticate on, which must be -1.  The
/// path its third and fourth arguments name, a pointer and a byte length, is
/// what the tree is mounted on, under the flags of [`BIND`] in the fifth.  The
/// sixth is the address of a (pointer, length) pair of 64-bit integers for the
/// name of the tree to ask the server for, or null for the empty name.  It
/// returns 0 or -1, and waits for the server, so the server must be another
/// process.  The end of the pipe belongs to the kernel once the server has been
/// asked, whether the mount works or not: a [`PREAD`] or [`PWRITE`] of it fails,
/// and it can be mounted from again unless the server broke the protocol.
pub const MOUNT: u64 = 23;

/// The number of the `wstat` call: it changes what the stat of the file the path
/// at its first argument, a pointer, and its second its byte length names says,
/// to the 9P2000 stat record at its third argument, a pointer, and its fourth its
/// byte length, and returns 0 or -1.  The path is resolved as [`STATH`] resolves
/// it, so a mount point is the first of what is mounted there.  The length must
/// be that of the one record, and at most [`WSTAT_MAX`].  An empty string or a
/// number of all ones leaves its field alone.  The kernel refuses a record that is
/// not well formed, and a new name that is `.` or `..` or has a `/` or a control
/// character in it, before it looks for the file.  The rest is for the server of
/// the file to say: who may change what, whether the name is taken, and what the
/// owner, the group and the numbers may be.
pub const WSTAT: u64 = 24;

/// The number of the `fwstat` call: [`WSTAT`] for the file the descriptor in its
/// first argument names, however that was opened, with the record's address in the
/// second and its byte length in the third.
pub const FWSTAT: u64 = 25;

/// The number of the `notify` call: it has the notes sent to the process go to the
/// handler at the address in its first argument, or end the process, as at the start,
/// when that is 0, and returns 0.  The kernel enters the handler on the process's own
/// stack, whatever it was doing, with the address of the note's text in the first
/// argument and its length in the second.  The handler does not return: it calls
/// [`NOTED`] or ends the process.  Notes that come meanwhile wait.
pub const NOTIFY: u64 = 26;

/// The number of the `noted` call, which ends the note handler that runs.  With
/// [`NCONT`] in its first argument the process goes on where the note found it, and a
/// system call it was in has failed with `interrupted`.  With [`NDFLT`] the process
/// ends with the note as its status.  It returns only to fail, with -1, when no
/// handler runs or the argument is neither.
pub const NOTED: u64 = 27;

/// The number of the `alarm` call: it has the note `alarm` sent to the caller after
/// the number of milliseconds in its first argument, in place of the alarm that was
/// set before, or none when that is 0.  It returns the milliseconds, rounded up, that
/// the one before had to go, or 0 for none.  One that has gone off but whose note is not
/// sent yet is replaced too, and had 1 to go.
pub const ALARM: u64 = 28;

/// The number of the `segattach` call: it maps the memory of the file the descriptor
/// in its first argument names, such as the `data` of a segment of `#g`, and returns
/// its address, or -1.  The descriptor is open to read, and the memory can be written
/// when it is open to write too.  The memory stays attached when the descriptor is
/// closed.  A child has it at the same address, and an exec detaches it.
pub const SEGATTACH: u64 = 29;

/// The number of the `segdetach` call: it unmaps the attached memory that holds the
/// address in its first argument, and returns 0 or -1.
pub const SEGDETACH: u64 = 30;

/// The number of the `exitsall` call: it is `exits`, but all processes that have the caller's
/// memory end with the message.
pub const EXITSALL: u64 = 31;

/// The number of the `waitword` call: it sleeps while the 32-bit word at the address in its first
/// argument is the second.  Processes meet at a word when they share the memory that it is in, a
/// segment of `#g` too, wherever each has that.  The third is when to give up, a time of [`NSEC`],
/// or [`u64::MAX`] for never; one that has passed only tests the word.  It returns [`WOKEN`],
/// [`CHANGED`] or [`TIMED_OUT`], or -1 with `interrupted`, or with `bad address` for an address
/// that isn't a multiple of 4, that no memory is at, or that is a device's.
pub const WAITWORD: u64 = 32;

/// The number of the `wakeword` call: it wakes those that sleep in [`WAITWORD`] at the address in
/// its first argument, up to the number in the second and the first to come first, and returns how
/// many.  Whoever calls it has changed the word before.  It never reads the word, and where no
/// memory is it wakes nobody.  An address that isn't a multiple of 4 gives -1 with `bad address`.
pub const WAKEWORD: u64 = 33;

/// The result of [`WAITWORD`] after a [`WAKEWORD`], and sometimes for no reason, so the
/// caller looks at the word again.
pub const WOKEN: u64 = 0;

/// The result of [`WAITWORD`] when the word was another before the sleep.
pub const CHANGED: u64 = 1;

/// The result of [`WAITWORD`] when the time has come.
pub const TIMED_OUT: u64 = 2;

/// The [`NOTED`] argument that goes on.  The number is Plan 9's.
pub const NCONT: u64 = 0;

/// The [`NOTED`] argument that does what is done without a handler.  The number is
/// Plan 9's.
pub const NDFLT: u64 = 1;

/// The most bytes a note has.
pub const NOTE_LEN: usize = 128;

/// The note a process gets when it writes to a pipe whose other end is closed.
pub const NOTE_CLOSED_PIPE: &str = "sys: write on closed pipe";

/// The most bytes of the record [`WSTAT`] and [`FWSTAT`] take, which is the most
/// that [`STATH`] and [`FSTAT`] give.
pub const WSTAT_MAX: usize = 1073;

/// The most bytes the value of an environment variable holds.
pub const ENV_VALUE_MAX: usize = 8 * 1024;

/// The `rfork` flag that makes a child process.  A call with no flag at all, with any
/// that is not one of the flags below, such as Plan 9's `RFNOMNT`, or with
/// two that ask for a copy and a clean start of one group fails with `bad flags`.
/// The number is Plan 9's.
pub const RFPROC: u64 = 1 << 4;

/// The `rfork` flag that copies the caller's file-descriptor group into
/// the child, so the child's descriptors are its own from the copy.
/// Without it the child shares the caller's group.  Without [`RFPROC`]
/// the caller itself gets the copy, which matters when it shares its group.
/// The number is Plan 9's.
pub const RFFDG: u64 = 1 << 2;

/// The `rfork` flag that makes the child's file-descriptor group empty,
/// rather than shared or a copy.  Without [`RFPROC`] the caller itself is left
/// with no descriptor.  The number is Plan 9's.
pub const RFCFDG: u64 = 1 << 12;

/// The `rfork` flag that copies the caller's name-space group into the
/// child, so the child's binds are its own from the copy: the copy shares
/// the Chans the groups hold, not the table they sit in.  Without it the
/// child shares the caller's group, and a bind in either is seen by both.
/// Without [`RFPROC`] the caller itself gets the copy.  The number is Plan 9's.
pub const RFNAMEG: u64 = 1 << 0;

/// The `rfork` flag that gives the child a fresh boot name space, rather
/// than shared or a copy, so the child does not see the parent's binds.
/// Without [`RFPROC`] the caller itself gets the fresh one.  With and without it the
/// name of the current directory stays, and a relative path is looked up from that
/// name in the fresh name space.  The number is Plan 9's.
pub const RFCNAMEG: u64 = 1 << 10;

/// The `rfork` flag that copies the caller's environment variables into a
/// group of the child's own.  Without it the child shares the caller's group,
/// and a change in either is seen by both.  Without [`RFPROC`] the caller itself gets
/// the copy.  The number is Plan 9's.
pub const RFENVG: u64 = 1 << 1;

/// The `rfork` flag that gives the child an empty environment, rather than
/// shared or a copy.  Without [`RFPROC`] the caller itself gets the empty one.  The
/// number is Plan 9's.
pub const RFCENVG: u64 = 1 << 11;

/// The `rfork` flag that makes the child the first process of a new note group, or the
/// caller without [`RFPROC`].  Without it a child is in the caller's group.  The
/// number is Plan 9's.
pub const RFNOTEG: u64 = 1 << 3;

/// The `rfork` flag that makes the child parentless, so nobody collects
/// it.  Without [`RFPROC`] it is refused.  The number is Plan 9's.
pub const RFNOWAIT: u64 = 1 << 6;

/// The `rfork` flag that gives the child the caller's memory, and not a copy.  Without [`RFPROC`]
/// it is refused.  The child doesn't return from the call: it starts at the entry in x1, on a new
/// stack of at least x2 bytes, with what is in x3 in its x0 and its TPIDR_EL0, and zero in all other
/// registers.  A stack is of 16 KiB to 2 MiB, and below it is a page that faults.  Each can read
/// and write all stacks.  A child that calls `exits` takes only its own
/// away and leaves the others.  When one faults, is killed or has a note that nobody handles, all
/// end with its reason.  A copy that a plain fork makes
/// has all that the space had, and those of others stay as long as its memory does.  With 128
/// stacks, beside the first, the call fails with `too many stacks`.  It fails with
/// `bad address` for an entry that isn't in the text and `bad argument` for another length.  The number
/// is Plan 9's.
pub const RFMEM: u64 = 1 << 5;

/// The most bytes of the text of an error.  A longer one is cut.
pub const ERRSTR_LEN: usize = 128;

/// The `open` mode that opens a file for reading.
pub const OREAD: u64 = 0;

/// The `open` mode that opens a file for writing.
pub const OWRITE: u64 = 1;

/// The `open` mode that opens a file for reading and writing.
pub const ORDWR: u64 = 2;

/// The `open` mode that opens a file to execute.
pub const OEXEC: u64 = 3;

/// The `open` mode that truncates the file to zero length.
pub const OTRUNC: u64 = 16;

/// The `open` flag that closes the descriptor when the process calls `exec`.
pub const OCEXEC: u64 = 32;

/// The `open` flag that removes the file when its last descriptor closes.  A
/// device whose files cannot be removed refuses it.
pub const ORCLOSE: u64 = 64;

/// The `create` flag that has the call fail when the file is there, and not open it.  Of several
/// programs that make one file with it only one succeeds.  A call that fails for want of memory or of
/// a free descriptor may leave the file, as any create may.  So does a program that ends, also by the fault of another
/// thread, unless it asked for [`ORCLOSE`] too.
pub const OEXCL: u64 = 0x1000;

/// The `seek` position that measures from the start of the file.
pub const SEEK_SET: u64 = 0;

/// The `seek` position that measures from the file's current offset.
pub const SEEK_CUR: u64 = 1;

/// The `seek` position that measures from the end of the file, which is where the
/// file's device says when the call asks it: what another process appends after that
/// is not counted, and a write at the new offset replaces it.  It fails on a directory
/// and on a file whose device knows no length, such as the console and a pipe.
pub const SEEK_END: u64 = 2;