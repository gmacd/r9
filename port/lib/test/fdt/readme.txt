This folder contains test files for the devicetree code in the fdt module.  Each dtb has the corresponding dts for reference.

- test1.dtb: A copy of the bcm2710-rpi-3-b used for Raspberry Pi 3B
- test2.dtb: A small tree with a /chosen stdout-path and aliases, for the
  console-choice code
- test3.dtb: A small tree with a /memreserve/ entry and a /reserved-memory
  node whose children carry reg properties, for the page allocator's
  reserved-memory code
- test4.dtb: A small tree shaped like a Raspberry Pi 500+'s, with devices above
  4 GiB behind one and two levels of bus ranges.  Written for these tests, not
  taken from the board
- test5.dtb: A small tree whose memory node, stdout UART and GIC carry a
  status, for the code that skips disabled nodes.  Written for these tests
- test6.dtb: A small tree with a PCI root complex, a bridge behind it, a
  /chosen bootargs, and two interrupt controllers.  Written for these tests
- test7.dtb: The /psci and /cpus nodes of QEMU's virt with -smp 4
- test8.dtb: A small tree whose CPUs have two-cell affinities, a boot CPU that is
  not the first, and every kind of enable-method, status and cpu-release-addr
  that the code that starts CPUs tells apart.  Written for these tests
- test9.dtb: The interrupt controller and the PCI host of QEMU 10.2.1's `virt`
  machine with gic-version=2, cut from the tree that QEMU gives
