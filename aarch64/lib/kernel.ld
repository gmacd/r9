/*
 * Linker script for R9.
 */

ENTRY(start)
KZERO = 0xffff800000000000;

SECTIONS {
	/* Entrypoint for Raspberry Pi will be at 0x80000 */
	. = ${LOAD-ADDRESS};


	/* Group boottext and text */
	.text.boot : AT (ADDR(.text.boot) - KZERO) {
		*(.boottext .bootdata)
		. = ALIGN(4096);
	}
	PROVIDE(boottext_pa = LOADADDR(.text.boot));
	PROVIDE(eboottext_pa = LOADADDR(.text.boot) + SIZEOF(.text.boot));


	. = ALIGN(4096);
	.text : AT (ADDR(.text) - KZERO) {
		*(.text* .stub .gnu.linkonce.t.*)
		. = ALIGN(2097152);
	}
	PROVIDE(text_pa = LOADADDR(.text));
	PROVIDE(etext_pa = LOADADDR(.text) + SIZEOF(.text));


	/* RO data is in a separate page to other data */
	. = ALIGN(2097152);
	.rodata : ALIGN(2097152) {
		*(.rodata* .gnu.linkonce.r.*)
	}
	PROVIDE(rodata_pa = LOADADDR(.rodata));

	/* Room for the names of the functions and the lines of their calls, which xtask puts here once they are known */
	.r9.names : ALIGN(4096) {
		BYTE(0)
		. += 393216;
		. = ALIGN(2097152);
	}
	PROVIDE(names_pa = LOADADDR(.r9.names));
	PROVIDE(erodata_pa = LOADADDR(.r9.names) + SIZEOF(.r9.names));


	/* Group data and bss */
	.data : ALIGN(2097152) {
		*(.data*)
		*(.got)
		*(.got.plt)
		. = ALIGN(4096);
	}
	PROVIDE(data_pa = LOADADDR(.data));
	PROVIDE(edata_pa = LOADADDR(.data) + SIZEOF(.data));


	.bss : ALIGN(4096) {
		*(.bss*)
		*(COMMON)
		. = ALIGN(4096);
	}
	PROVIDE(bss_pa = LOADADDR(.bss));
	PROVIDE(ebss_pa = LOADADDR(.bss) + SIZEOF(.bss));


	/* Reserve section for early pagetables. */
	.earlyvm_pagetables : ALIGN(4096) {
		. += 32 * 4096;
	}
	PROVIDE(earlyvm_pagetables_pa = LOADADDR(.earlyvm_pagetables));
	PROVIDE(eearlyvm_pagetables_pa = LOADADDR(.earlyvm_pagetables) + SIZEOF(.earlyvm_pagetables));


	/* Align so we can map data, bss and early pagetables using 2MiB pages */
	.end : ALIGN(2097152) {}
	PROVIDE(end_pa = LOADADDR(.end));


	/DISCARD/ : {
		*(.eh_frame .note.GNU-stack)
	}
}
