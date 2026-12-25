#!/bin/sh
# Boot the aarch64 kernel under QEMU and check the console output.
# usage: boot-check.sh <machine>   (raspi4b)
# Passes when every line of spike/boot-expect/<machine>.txt appears, in order,
# and no panic is printed, within the time limit.
set -u
machine=${1:?machine}
root=$(cd "$(dirname "$0")/.." && pwd)
expect="$root/spike/boot-expect/$machine.txt"
log=$(mktemp)
limit=${BOOT_TIMEOUT:-30}
kernel="$root/target/aarch64-unknown-none-elf/debug/aarch64-qemu.gz"

case "$machine" in
raspi4b)
    set -- -M raspi4b -dtb "$root/aarch64/lib/bcm2711-rpi-4-b.dtb" \
        -serial null -serial file:"$log" ;;
*)
    echo "boot-check: unknown machine $machine" >&2; exit 2 ;;
esac

qemu-system-aarch64 "$@" -display none -monitor none -kernel "$kernel" &
pid=$!
last=$(tail -n 1 "$expect")
i=0
while [ $i -lt $((limit * 5)) ]; do
    if grep -q -e "panic" "$log" || grep -qF -e "$last" "$log"; then break; fi
    sleep 0.2
    i=$((i + 1))
done
kill $pid 2>/dev/null
wait $pid 2>/dev/null

status=0
if grep -q -i "panic" "$log"; then
    echo "boot-check $machine: panic"; status=1
fi
pos=0
while IFS= read -r want; do
    [ -z "$want" ] && continue
    n=$(tail -n +$((pos + 1)) "$log" | grep -nF -e "$want" | head -n 1 | cut -d: -f1)
    if [ -z "$n" ]; then
        echo "boot-check $machine: missing: $want"; status=1; break
    fi
    pos=$((pos + n))
done < "$expect"
if [ $status -ne 0 ]; then
    echo "---- console ----"; cat "$log"
else
    echo "boot-check $machine: ok"
fi
rm -f "$log"
exit $status
