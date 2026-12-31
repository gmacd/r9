# A sitting with the card: faster files, `halt`, `shutdown`

About 20 minutes, with Graham at the Pi. The image is integrate10 (03b9dca) with 0aaf7ad on top, which prints two registers of the card's
controller and is never merged: `/home/dev/code/r9/pi-f1/target/r9-sd.img`, 536870912 bytes, SHA-256
`228233aeec32d2a525b3a52d2283fe53ae4d2f93408071538b0385bf7dea9836`. A copy was started in QEMU's raspi4b on 2026-12-31:
`cardspeed` ran to its end, and `halt` gave all memory back.

1. Copy from the card what is to be kept. The size of the card must be 16039018496 bytes; with any other number, stop. Write the image as in `hardware/H5.md`, 1.
2. The console log runs, the card is in, then switch on. With a card in, the Pi starts from the card. The windows come.
3. On the console: the two lines `sd card: cfg 0x44 …` and the line on CMD6 are kept for `reference/sd-high-speed.md`.
4. `cardspeed`. Before, at 375eaea: a program 0.18 s, a new file 0.14, over an old one 0.46, a file of 958 KB at 1.4 MB/s. Wanted: 0.1 and 0.2 s.
5. `sedspeed`, and Doom with its sound.
6. In acme, change a file and don't save it, then `halt`: it says what isn't saved. Save, then `halt`.
7. `reboot`: it comes up by itself, and what was saved is there.
8. `powertest write`, the power taken away, `powertest check`, twice, as the cache is new.
9. `shutdown`: the power button starts it again.
