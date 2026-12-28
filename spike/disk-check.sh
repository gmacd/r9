#!/bin/sh
# Check that files on a disk outlast the machine, on QEMU's virt.
# usage: disk-check.sh [partition]
# With a name the file system is in that partition, and else it is the whole disk.
# One boot writes a file, the machine is reset, and the next boot reads it.  That one makes
# copies of a file until QEMU is killed.  From QEMU's log of what was written and flushed,
# `cargo xtask cuts` looks at every disk that a loss of power could have left.  The last of
# those that needs a repair is booted: init repairs it, and the files are there.
# Three halts in the middle of writes leave nothing to repair.  That one is a matter of
# chance: a halt that does cut a write is seen in most runs, not in all.
# A disk whose table is damaged is not repaired as a whole, which could destroy a partition.
set -u
part=${1:-}
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
dir=$(mktemp -d)
log="$dir/console"
limit=${BOOT_TIMEOUT:-90}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"
pid=
trap '[ -n "$pid" ] && kill -9 $pid 2>/dev/null; rm -rf "$dir"' EXIT
trap 'exit 1' HUP INT PIPE TERM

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
cargo xtask mkfs ${part:+--part "$part"} "$dir/disk" 16M "$dir/files" >/dev/null 2>&1 || fail "no image"
cp "$dir/disk" "$dir/before"
: >"$dir/writes"
args=$(cargo xtask qemu-args --arch aarch64 --machine virt 2>/dev/null) || fail "no arguments"

boot -blockdev "driver=blklogwrites,node-name=d0,file.driver=file,file.filename=$dir/disk,log.driver=file,log.filename=$dir/writes"
await "init: starting rc" 1
echo "echo by the first boot >\$home/note; mkdir /n/disk/copies; echo no^'ted'" >&3
await "noted" 1
cp "$dir/writes" "$dir/idle"
printf '\024\024r' >&3
await "init: starting rc" 2
echo "cat \$home/note; for(i in 1 2 3 4 5 6 7 8 9) for(j in 0 1 2 3 4 5 6 7 8 9) { cp /n/disk/sub/numbers /n/disk/copies/\$i\$j; echo co^'py' \$i\$j }" >&3
await "by the first boot" 1
await "copy 15" 1
kill -9 $pid
wait $pid 2>/dev/null
exec 3>&-

said=$(cargo -q xtask cuts "$dir/before" "$dir/idle" "$dir/writes" "$dir/files" sub/numbers copies "$dir/cut" 2>&1) ||
    fail "$said"

start=2
for halt in 1 2 3; do
    start=$((start + 1))
    boot -drive "if=none,file=$dir/cut,format=raw,id=d0"
    await "init: starting rc" $start
    if [ $halt = 1 ]; then
        grep -q '^diskfs: /dev/sd0/'"${part:-data}"': [0-9]* repaired' "$log" || fail "nothing was repaired"
        echo "cat \$home/note /n/disk/hello; wc /n/disk/copies/10; rm -f /n/disk/copies/*" >&3
        await "by the first boot" 2
        await "made by the host" 1
        await "   5000    5000   23893 /n/disk/copies/10" 1
    fi
    echo "rm -f /n/disk/zeros; while() cat /dev/zero >/n/disk/zeros &" >&3
    echo "while(! test -s /n/disk/zeros) sleep .1; echo bu^'sy'" >&3
    await "busy" $halt
    echo "halt" >&3
    await "init: all memory was given back" $halt
    kill $pid
    wait $pid 2>/dev/null
    exec 3>&-
    pid=
    grep -q "server did not end" "$log" && fail "init did not let go of the disk"
    found=$(cargo -q xtask fsck "$dir/cut" 2>&1) || fail "a halt left something to repair: $found"
done
# Boot the disk $1, of which no more than a table is spoiled, and want nothing on it changed.
untouched() {
    cp "$1" "$dir/left"
    start=$((start + 1))
    boot -drive "if=none,file=$1,format=raw,id=d0"
    await "init: starting rc" $start
    await "/dev/sd0: not used, as its partitions are not known" 1
    kill $pid
    wait $pid 2>/dev/null
    exec 3>&-
    pid=
    cmp "$1" "$dir/left" || fail "a disk with a bad table was changed"
}

printf 'part old 8 16384\npart fs 16384 32769\n' |
    dd of="$dir/cut" bs=512 seek=1 conv=notrunc 2>/dev/null
printf spoil | dd of="$dir/cut" bs=4096 seek=4095 conv=notrunc 2>/dev/null
untouched "$dir/cut"
echo "disk-check${part:+ $part}: ok, $(echo "$said" | tail -n 1)"
