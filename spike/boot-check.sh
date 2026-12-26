#!/bin/sh
# Boot the aarch64 kernel under QEMU and check the console output.
# usage: boot-check.sh <machine>   (raspi4b | virt | virt-8g)
# Passes when every line of spike/boot-expect/<machine>.txt appears, in order,
# and no panic is printed, within the time limit.
# If spike/boot-expect/<machine>.in exists, its contents are typed at the
# console once the line "console: ready" has been printed.
set -u
machine=${1:?machine}
root=$(cd "$(dirname "$0")/.." && pwd)
expect="$root/spike/boot-expect/$machine.txt"
log=$(mktemp)
limit=${BOOT_TIMEOUT:-30}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"

case "$machine" in
raspi4b | virt | virt-8g) ;;
*)
    echo "boot-check: unknown machine $machine" >&2; exit 2 ;;
esac

cd "$root"
if [ "$machine" = virt-8g ]; then
    args=$(cargo xtask qemu-args --arch aarch64 --machine virt) || exit 1
    set -- $(echo "$args" | sed 's/-m 1G/-m 8G/')
else
    args=$(cargo xtask qemu-args --arch aarch64 --machine "$machine") || exit 1
    set -- $args
fi

input="$root/spike/boot-expect/$machine.in"
fifo=$(mktemp -u)
mkfifo "$fifo"
qemu-system-aarch64 "$@" -display none -monitor none -kernel "$kernel" <"$fifo" >"$log" 2>&1 &
pid=$!
exec 3>"$fifo"
sent=0
last=$(tail -n 1 "$expect")
i=0
while [ $i -lt $((limit * 5)) ]; do
    if grep -q -e "panic" "$log" || grep -qF -e "$last" "$log"; then break; fi
    if [ $sent -eq 0 ] && [ -f "$input" ] && grep -qF -e "console: ready" "$log"; then
        cat "$input" >&3
        sent=1
    fi
    sleep 0.2
    i=$((i + 1))
done
kill $pid 2>/dev/null
wait $pid 2>/dev/null
exec 3>&-
rm -f "$fifo"

status=0
if grep -q -i "panic" "$log"; then
    echo "boot-check $machine: panic"; status=1
fi
pos=0
checked=0
while IFS= read -r want || [ -n "$want" ]; do
    [ -z "$want" ] && continue
    checked=$((checked + 1))
    n=$(tail -n +$((pos + 1)) "$log" | grep -nF -e "$want" | head -n 1 | cut -d: -f1)
    if [ -z "$n" ]; then
        echo "boot-check $machine: missing: $want"; status=1; break
    fi
    pos=$((pos + n))
done < "$expect"
if [ $checked -eq 0 ]; then
    echo "boot-check $machine: nothing expected"; status=1
fi
if [ $status -ne 0 ]; then
    echo "---- console ----"; cat "$log"
else
    echo "boot-check $machine: ok"
fi
[ -n "${KEEP_LOG:-}" ] && cp "$log" "$KEEP_LOG"
rm -f "$log"
exit $status
