/*
 * Linker script for r9 user programs: text at UTZERO, then the read-only
 * data, the data and the bss, each page-aligned, and the entry _start.
 * The stack is the kernel's: it maps one at the top of the user address
 * space and enters the program with the stack pointer at its top.
 */

ENTRY(_start)

SECTIONS {
	. = 0;

	.text : {
		*(.text.boot .boottext)
		*(.text* .gnu.linkonce.t.*)
		. = ALIGN(4096);
	}

	.rodata : {
		*(.rodata* .gnu.linkonce.r.*)
		. = ALIGN(4096);
	}

	.data : {
		*(.data*)
		*(.got)
		*(.got.plt)
		. = ALIGN(4096);
	}

	.bss : {
		*(.bss*)
		*(COMMON)
		. = ALIGN(4096);
	}

	/DISCARD/ : {
		*(.eh_frame .eh_frame_hdr .note.GNU-stack)
	}
}
