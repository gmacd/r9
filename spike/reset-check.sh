#!/bin/sh
# Boot the aarch64 kernel on QEMU's virt machine, type the reset keys (Ctrl-T
# twice, then r) and check that it resets and boots again.
# usage: reset-check.sh
set -u
root=$(cd "$(dirname "$0")/.." && pwd)
cd "$root"
. spike/room.sh
log=$(mktemp)
limit=${BOOT_TIMEOUT:-90}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"
args=$(cargo xtask qemu-args --arch aarch64 --machine virt) || exit 1
set -- $args

# In a directory of its own, so that a grep over /tmp/* does not read the keys.
fifo=$(mktemp -d)/keys
mkfifo "$fifo"
qemu-system-aarch64 "$@" -display none -monitor none -kernel "$kernel" <"$fifo" >"$log" 2>&1 &
pid=$!
exec 3>"$fifo"

# Wait until the console has printed "console: ready" $1 times.
ready() {
    i=0
    while [ $i -lt $((limit * 5)) ]; do
        [ "$(grep -cF 'console: ready' "$log")" -ge "$1" ] && return 0
        sleep 0.2
        i=$((i + 1))
    done
    return 1
}

status=1
if ! ready 1; then
    echo "reset-check: did not boot"
else
    printf '\024\024r' >&3
    if ! ready 2; then
        echo "reset-check: did not boot again"
    elif ! grep -qF 'console: resetting' "$log"; then
        echo "reset-check: missing: console: resetting"
    elif grep -qi panic "$log"; then
        echo "reset-check: panic"
    else
        status=0
    fi
fi
kill $pid 2>/dev/null
wait $pid 2>/dev/null
exec 3>&-
rm -r "${fifo%/*}"
if [ $status -ne 0 ]; then
    echo "---- console ----"; cat "$log"
else
    echo "reset-check: ok"
fi
rm -f "$log"
exit $status
