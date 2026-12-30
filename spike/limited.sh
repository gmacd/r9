#!/bin/sh
# Run a program that cargo built with at most 16 GB of address space, unless it is xtask itself.
# usage: limited.sh program [argument ...]
# .cargo/config.toml has cargo start all programs for Linux with this, however cargo is called.  So a
# test that allocates without end fails by itself, and doesn't take the machine's memory.  xtask has
# no limit, as QEMU and the compiler, which it starts, need more.  Miri goes past this.
case $1 in
*/xtask) ;;
*) ulimit -v 16000000 2>/dev/null ;; # It fails if the limit is lower already.
esac
exec "$@"
