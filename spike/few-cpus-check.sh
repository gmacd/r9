#!/bin/bash
# Check that r9 gets on when the host has fewer CPUs for it than it believes to have.
# usage: few-cpus-check.sh   (after cargo xtask dist --arch aarch64)
# virt boots with four CPUs as usual.  Then QEMU gets a single one of the host's, and the shell makes
# some 700 files.  That takes 5 to 10 seconds; when a lock could only go to the next in line, it
# never came to an end (S-93).  Only Linux can bind a process to a CPU.
set -u
cd "$(dirname "$0")/.."
if ! command -v taskset >/dev/null; then
    echo "few-cpus-check: skipped, this host has no taskset"
    exit 0
fi
. spike/room.sh
dir=$(command mktemp -d "$TMPDIR/few.XXXXXX")
log=$dir/log
pid=
cleanup() {
    [ -n "$pid" ] && kill "$pid" 2>/dev/null && wait "$pid" 2>/dev/null
    rm -rf "$dir"
}
trap cleanup EXIT
trap 'exit 1' HUP INT TERM
wait_for() {
    local i
    for ((i = 0; i < $2 * 5; i++)); do
        grep -qF -e "$1" "$log" && return
        kill -0 "$pid" 2>/dev/null || break
        sleep 0.2
    done
    echo "few-cpus-check: missing: $1" >&2
    tail -n 20 "$log" >&2
    exit 1
}
args=$(cargo xtask qemu-args --arch aarch64 --machine virt --no-windows) || exit 1
mkfifo "$dir/keys"
# shellcheck disable=SC2086
qemu-system-aarch64 $args -display none -monitor none \
    -kernel target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz <"$dir/keys" >"$log" 2>&1 &
pid=$!
exec 3>"$dir/keys"
wait_for "init: starting rc" "${BOOT_TIMEOUT:-90}"
sleep 2
cpu=$(taskset -cp $$ | sed 's/.*: //' | tr ',' '\n' | while IFS=- read -r first last; do
    seq "$first" "${last:-$first}"
done | shuf -n 1)
if ! taskset -a -cp "$cpu" "$pid" >/dev/null; then
    echo "few-cpus-check: QEMU can't be bound to cpu $cpu" >&2
    exit 1
fi
echo "mkdir /tmp/few; cd /tmp/few; for(i in 1 2 3 4 5) cat /rc/bin/* >>big; sed 700q big >lines; echo ma''de lines" >&3
wait_for "made lines" 60
echo "split -n1 -f w lines; ls | wc -l; rm w*; echo rem''oved" >&3
wait_for "removed" 60
if ! tr -d '\r' <"$log" | grep -qE '^ *678 *$'; then
    echo "few-cpus-check: not all files were there" >&2
    tail -n 20 "$log" >&2
    exit 1
fi
echo "few-cpus-check: ok"
