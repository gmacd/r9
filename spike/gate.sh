#!/bin/sh
# The merge gate. Every step must pass with no warnings.
set -e
cd "$(dirname "$0")/.."
run() { echo "== $*"; "$@"; }
nowarn() {
    echo "== $*"
    out=$("$@" 2>&1) || { echo "$out"; exit 1; }
    if echo "$out" | grep -q "^warning"; then echo "$out"; echo "gate: warnings"; exit 1; fi
}
run cargo fmt --check
nowarn cargo xtask dist --arch aarch64
nowarn cargo xtask clippy --arch aarch64
nowarn cargo xtask dist --arch x86-64
nowarn cargo xtask dist --arch riscv64
nowarn cargo xtask clippy --arch x86-64
nowarn cargo xtask clippy --arch riscv64
nowarn cargo xtask test
# One after another: side by side three of ten rounds failed on a busy host.
for m in $(ls spike/boot-expect | sed -n 's/^virt-[st].*/virt/; s/\.txt$//; p' | grep -v '\.in$' | sort -u); do
    run spike/boot-check.sh "$m"
done
run spike/reset-check.sh
run spike/disk-check.sh virt
run spike/disk-check.sh virt fs
run spike/disk-check.sh raspi4b fs
run spike/power-check.sh
run spike/screen-check.sh raspi4b
run spike/screen-check.sh virt
run spike/desktop-check.sh
run spike/acme-check.sh
run spike/acme-check.sh windows
run cargo xtask stop-check
# This one builds another kernel, so it comes last.
run spike/card-check.sh
echo "gate: ok"
