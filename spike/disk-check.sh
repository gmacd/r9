#!/bin/sh
# Check that files on a disk outlast the machine, on QEMU's virt.
# usage: disk-check.sh
# One boot writes a file, the machine is reset, and the next boot reads it.  That one makes
# copies of a file until QEMU is killed.  From QEMU's log of what was written and flushed,
# `cargo xtask cuts` looks at every disk that a loss of power could have left.  The last of
# those that needs a repair is booted: init repairs it, and the files are there.  A halt in
# the middle of a write leaves nothing to repair.
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
dir=$(mktemp -d)
log="$dir/console"
limit=${BOOT_TIMEOUT:-90}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"
pid=
trap '[ -n "$pid" ] && kill -9 $pid 2>/dev/null; rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT TERM

fail() {
    echo "disk-check: $1"
    echo "---- console ----"
    cat "$log"
    exit 1
}

# Boot with the options after the machine's own, and the keyboard on descriptor 3.
boot() {
    rm -f "$dir/keys"
    mkfifo "$dir/keys"
    qemu-system-aarch64 $args "$@" -device virtio-blk-device,drive=d0 \
        -display none -monitor none -kernel "$kernel" <"$dir/keys" >>"$log" 2>&1 &
    pid=$!
    exec 3>"$dir/keys"
}

# Wait until the console has had $1 at the end of a line $2 times.
await() {
    i=0
    while [ "$(tr -d '\r' <"$log" | grep -c -e "$1\$")" -lt "$2" ]; do
        grep -qi panic "$log" && fail "panic"
        [ $i -lt $((limit * 10)) ] || fail "missing: $1"
        sleep 0.1
        i=$((i + 1))
    done
}

: >"$log"
mkdir -p "$dir/files/sub"
echo "made by the host" >"$dir/files/hello"
seq 5000 >"$dir/files/sub/numbers"
cargo xtask mkfs "$dir/disk" 16M "$dir/files" >/dev/null 2>&1 || fail "no image"
cp "$dir/disk" "$dir/before"
: >"$dir/writes"
args=$(cargo xtask qemu-args --arch aarch64 --machine virt 2>/dev/null) || fail "no arguments"

boot -blockdev "driver=blklogwrites,node-name=d0,file.driver=file,file.filename=$dir/disk,log.driver=file,log.filename=$dir/writes"
await "init: starting rc" 1
echo "echo by the first boot >\$home/note; mkdir /n/disk/copies; echo no^'ted'" >&3
await "noted" 1
printf '\024\024r' >&3
await "init: starting rc" 2
echo "cat \$home/note; for(i in 1 2 3 4 5 6 7 8 9) for(j in 0 1 2 3 4 5 6 7 8 9) { cp /n/disk/sub/numbers /n/disk/copies/\$i\$j; echo co^'py' \$i\$j }" >&3
await "by the first boot" 1
await "copy 15" 1
kill -9 $pid
wait $pid 2>/dev/null
exec 3>&-

said=$(cargo -q xtask cuts "$dir/before" "$dir/writes" "$dir/files" sub/numbers copies "$dir/cut" 2>&1) ||
    fail "$said"

boot -drive "if=none,file=$dir/cut,format=raw,id=d0"
await "init: starting rc" 3
grep -q '^diskfs: /dev/sd0/data: [0-9]* repaired' "$log" || fail "nothing was repaired"
echo "cat \$home/note /n/disk/hello; wc /n/disk/copies/10" >&3
await "by the first boot" 2
await "made by the host" 1
await "   5000    5000   23893 /n/disk/copies/10" 1
echo "while() cat /dev/zero >/n/disk/zeros &" >&3
echo "sleep 1; echo bu^'sy'" >&3
await "busy" 1
echo "halt" >&3
await "init: all memory was given back" 1
kill $pid
wait $pid 2>/dev/null
exec 3>&-
pid=
found=$(cargo -q xtask fsck "$dir/cut" 2>&1) || fail "a halt left something to repair: $found"
echo "disk-check: ok, $(echo "$said" | tail -n 1)"
