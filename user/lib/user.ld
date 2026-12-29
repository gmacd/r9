/*
 * Linker script for r9 user programs: text at UZERO, the first
 * address the kernel lets a program use, then the read-only data, the data and the bss, each page-aligned, and the entry _start.
 * The `end` symbol names the page-aligned top of the bss, where the
 * program's data ends and the room `brk` grows begins.
 * The stack is the kernel's: it maps one at the top of the user address
 * space and enters the program with the stack pointer at its top.
 */

ENTRY(_start)

SECTIONS {
	. = 0x10000;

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

	/* Functions that C wants called before main: nothing calls them. */
	.init_array : {
		*(.init_array* .ctors*)
	}
	ASSERT(SIZEOF(.init_array) == 0, "a C constructor is never called")

	.bss : {
		*(.bss*)
		*(COMMON)
		. = ALIGN(4096);
	}

	end = .;

	/DISCARD/ : {
		*(.eh_frame .eh_frame_hdr .note.GNU-stack)
	}
}
