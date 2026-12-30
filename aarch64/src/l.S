// Aarch64 entry (Raspberry Pi 4 focused)

// A kernel stack slot is 32 KiB aligned: the lower 16 KiB is the guard,
// never used, and the upper 16 KiB is the stack, so bit 14 of any address
// in the stack is 1 and 0 in the guard below it, which is what the
// exception entry test in trap.rs checks.
SLOTSZ = 32*1024

CURRENTEL_EL			= (1<<3) | (1<<2)

SCR_EL3_NS			= (1<<0)
SCR_EL3_SMD			= (1<<7)
SCR_EL3_HCE			= (1<<8)
SCR_EL3_RW			= (1<<10)

SPSR_EL3_M_EL2H			= (1<<3) | (1<<0)	// Exception level and SP: EL2H
SPSR_EL3_F			= (1<<6)		// FIQ
SPSR_EL3_I			= (1<<7)		// IRQ
SPSR_EL3_A			= (1<<8)		// SError
SPSR_EL3_D			= (1<<9)		// Debug exception

HCR_EL2_RW			= (1<<31)

CNTHCTL_EL2_EL1PCTEN		= (1<<0)
CNTHCTL_EL2_EL1PCEN		= (1<<1)

CPTR_EL2_RES1			= 0x33ff

// TDRA, TDOSA, TDA and TDE
MDCR_EL2_DEBUG			= 0xf00

SPSR_EL2_M_EL1H			= (1<<2) | (1<<0)	// Exception level and SP: EL1h
SPSR_EL2_F			= (1<<6)		// FIQ
SPSR_EL2_I			= (1<<7)		// IRQ
SPSR_EL2_A			= (1<<8)		// SError
SPSR_EL2_D			= (1<<9)		// Debug exception

CPACR_EL1_FPEN			= (3<<20)		// Allow FPU instr at EL0 and EL1

SCTLR_EL1_I			= (1 << 12)		// Instruction access cacheability
SCTLR_EL1_C			= (1 << 2)		// Data cacheability
SCTLR_EL1_M			= (1 << 0)		// Enable MMU
SCTLR_EL1_SA			= (1 << 3)
SCTLR_EL1_SA0			= (1 << 4)
SCTLR_EL1_SED			= (1 << 8)
SCTLR_EL1_EOS			= (1 << 11)
SCTLR_EL1_TSCXT			= (1 << 20)
SCTLR_EL1_EIS			= (1 << 22)
SCTLR_EL1_SPAN			= (1 << 23)
SCTLR_EL1_nTLSMD		= (1 << 28)
SCTLR_EL1_LSMAOE		= (1 << 29)

// Our SCTLR_EL1 value without the MMU and the caches
SCTLR_EL1_MMU_OFF		= (SCTLR_EL1_LSMAOE|SCTLR_EL1_nTLSMD|SCTLR_EL1_SPAN|SCTLR_EL1_EIS|SCTLR_EL1_TSCXT|SCTLR_EL1_EOS|SCTLR_EL1_SED|SCTLR_EL1_SA0|SCTLR_EL1_SA)

TCR_EL1_EPD0			= (1 << 7)

MPIDR_EL1_AFF			= 0xff00ffffff		// Aff3, Aff2, Aff1 and Aff0

// This defines the kernel's virtual address location.
// This value splits a 48 bit address space exactly in half, with the half
// beginning with 1 going to the kernel.
KZERO				= 0xffff800000000000

.section .boottext, "awx"
.globl start
start:
	// Mask interrupts
	msr	DAIFSet, #0xf

	// We use some registers throught this assembly code.  They shouldn't be
	// used by any code in this file.  Once we call main9, they can be
	// used again.  There's also a couple that are best avoided out of
	// principle.

	// x19: physical load offset (computed in el1)
	// x21: stack, x22: argument and x23: Rust function for the higher half
	// x27: DTB address (physical address), or the number of another core
	// x28: where to go on in EL1
	// x29: Frame pointer
	// x30: Link register
	mov	x27, x0			// Cache dtb pointer so we can pass to main9 later
	adr	x28, first_core

	// Only the core whose affinity is 0.0.0.0 boots; others that come here just
	// hang.
	// The core number is in Aff0 on a Cortex-A72 and in Aff1 on a
	// Cortex-A76, so test every affinity field (Arm ARM DDI 0487 M.d,
	// D24.2.137).
	mrs	x0, mpidr_el1
	ldr	x1, =MPIDR_EL1_AFF
	tst	x0, x1
	b.ne	dnr
	b	to_el1

// Where the firmware starts cores 1, 2 and 3, one branch each, when cpus.rs
// asks for them.  They have no stack, and with the MMU and the caches off they
// read memory past the caches of the others.  So until they are in the higher
// half they read only what cpus.rs has cleaned, this file and cpu_startup, and
// write nothing.
.globl start_others
start_others:
.irp	core, 1, 2, 3
	mov	x27, #\core
	b	1f
.endr
1:	msr	DAIFSet, #0xf
	adr	x28, other_core

to_el1:
	// Aarch64 has 4 exception levels:
	//  EL0 - Application level
	//  EL1 - OS
	//  EL2 - Hypervisor
	//  EL3 - Firmware
	// We want to be in EL1.  Qemu starts in EL3.  Hardware usually starts in EL2.

	// Dispatch to code to handle the current exception level
	mrs	x0, CurrentEL
	and	x0, x0, CURRENTEL_EL
	lsr	x0, x0, #2
	cmp	x0, #1
	beq	el1
	cmp	x0, #2
	beq	el2

	// Must be EL3, so prepare jump to EL2
	msr	cptr_el3, xzr
	msr	mdcr_el3, xzr
	ldr	x0, =(SCR_EL3_NS|SCR_EL3_SMD|SCR_EL3_HCE|SCR_EL3_RW)
	msr	scr_el3, x0
	ldr	x0, =(SPSR_EL3_M_EL2H|SPSR_EL3_F|SPSR_EL3_I|SPSR_EL3_A|SPSR_EL3_D)
	msr	spsr_el3, x0

	// Return to EL2
	adr	x0, el2
	msr	elr_el3, x0
	isb
	eret

el2:	// Now in EL2, so prepare jump to EL1
	// Enable AArch64 in EL1
	ldr	x0, =HCR_EL2_RW
	msr	hcr_el2, x0
	ldr	x0, =(CNTHCTL_EL2_EL1PCTEN|CNTHCTL_EL2_EL1PCEN)
	msr	cnthctl_el2, x0
	msr	cntvoff_el2, xzr

	// VTTBR_EL2, which the assembler doesn't know by name here.  Its VMID resets
	// to an UNKNOWN value and tags the TLB entries of EL1 even without stage 2
	// (Arm ARM DDI 0487 N.a, D8.16.3 and D24.2.233).  With another one a core
	// would miss the invalidations that the others broadcast.
	msr	S3_4_C2_C1_0, xzr

	ldr	x0, =CPTR_EL2_RES1
	msr	cptr_el2, x0

	// Debug exceptions, and the accesses of EL1 to the debug registers, don't come here.  These
	// bits may have any value after a reset (Arm ARM DDI 0487 C.a, D10.3.17).
	mrs	x0, mdcr_el2
	bic	x0, x0, #MDCR_EL2_DEBUG
	msr	mdcr_el2, x0

	// These reset to UNKNOWN values when EL2 is implemented (Arm ARM DDI
	// 0487 M.d, D24.2.174, D24.2.218 and D24.2.220).  EL1 must start with
	// its MMU off, and it reads its MIDR_EL1 and MPIDR_EL1 from the last two.
	ldr	x0, =SCTLR_EL1_MMU_OFF
	msr	sctlr_el1, x0
	mrs	x0, midr_el1
	msr	vpidr_el2, x0
	mrs	x0, mpidr_el1
	msr	vmpidr_el2, x0

	ldr	x0, =(SPSR_EL2_M_EL1H|SPSR_EL2_F|SPSR_EL2_I|SPSR_EL2_A|SPSR_EL2_D)
	msr	spsr_el2, x0

	// Return to EL1
	adr	x0, el1
	msr	elr_el2, x0
	isb
	eret

el1:	// In EL1

	// FP is enabled in EL0 for user programs, and in EL1 for fp.rs, which
	// saves their registers.  Nothing else in the kernel uses FP.
	ldr	x0, =CPACR_EL1_FPEN
	msr	cpacr_el1, x0

	adr	x19, start
	ldr	x20, =boottext_pa
	sub	x19, x19, x20
	br	x28

other_core:
	ldr	x20, =cpu_startup
	ldr	x0, =(KZERO)
	sub	x20, x20, x0
	add	x20, x20, x19
	ldp	x0, x1, [x20], #16
	msr	ttbr0_el1, x0
	msr	ttbr1_el1, x1
	ldp	x0, x1, [x20], #16
	msr	tcr_el1, x0
	msr	mair_el1, x1
	ldr	x21, [x20, x27, lsl #3]
	mov	x22, x27
	ldr	x23, =other_main
	b	enable_mmu

first_core:
	// Set up the initial stack using the physical address: SP at the top
	// of the slot, with the guard half of the slot below it unused.
	ldr	x0, =boot_stack
	ldr	x2, =(KZERO)
	sub	x0, x0, x2
	add	x0, x0, x19
	add	x0, x0, #SLOTSZ
	mov	sp, x0

	// Drop whatever firmware left in the caches for the memory boot is about
	// to write, so that no dirty line is written back over it (Arm ARM DDI
	// 0487 M.d, B2.11).
	bl	inval_boot_data

	// Clear BSS
	ldr	x0, =bss_pa
	ldr	x1, =ebss_pa
	add	x0, x0, x19
	add	x1, x1, x19
1:	str	xzr, [x0], #8
	cmp	x0, x1
	b.ne	1b

	mov	x0, x19			// Physical load offset
	bl	init_load_offset

	mov	x0, x27			// DTB pointer
	bl	arm_early		// Watchdog

	mov	x0, x27			// DTB pointer
	bl	init_early_uart

	mov	x0, #'.'
	bl	init_early_uart_putc

	mov	x0, x27			// DTB pointer
	bl	init_vm

	// With the MMU off, boot's writes went straight to memory (D8.2.12.1).
	// Drop any line fetched speculatively since, so that the kernel and the
	// table walker don't read stale data once they use the caches (B2.11).
	// This also completes every earlier write.
	bl	inval_boot_data

	// In the higher half, go on in main9 at the top of the same stack with
	// its virtual address, and pass the DTB at the virtual address the kernel
	// mappings give it: KZERO + physical address - load offset.
	ldr	x21, =boot_stack
	add	x21, x21, #SLOTSZ
	ldr	x22, =(KZERO)
	add	x22, x22, x27
	sub	x22, x22, x19
	ldr	x23, =main9

enable_mmu:
	// The translation registers take effect before the TLB is flushed, which
	// may hold anything after a reset (D8.16.1).  The instruction cache can
	// hold lines even while it is off (D7.5.7).
	isb
	tlbi	vmalle1
	ic	iallu
	dsb	nsh
	isb

	ldr	x0, =(SCTLR_EL1_MMU_OFF|SCTLR_EL1_I|SCTLR_EL1_C|SCTLR_EL1_M)
	msr	sctlr_el1, x0		// Enable MMU!

	// Force changes to be be seen by next instruction.
	// At this point the PC is still in the lower half, so we need to jump
	// up to the higher half.
	isb
	ldr	x20, =(higher_half)
	br	x20

higher_half:
	// The TTBR0 identity map was only needed for the instructions between
	// enabling the MMU and getting here.  Disable TTBR0 walks and flush the
	// TLB; the walks stay disabled until the scheduler loads the first
	// process's user root table.
	mrs	x0, tcr_el1
	orr	x0, x0, #TCR_EL1_EPD0
	msr	tcr_el1, x0
	isb
	tlbi	vmalle1
	dsb	nsh
	isb

	// Jump to rust
	mov	sp, x21
	mov	x29, xzr		// No frame record before this
	mov	x0, x22
	blr	x23

// Invalidate, to the point of coherency, everything boot writes with the MMU
// off: the BSS, which holds the early stack, and the early page tables that
// follow it.  Both ends are page-aligned, so no other data shares a line.
// Uses x0-x3, and no stack.
inval_boot_data:
	dsb	sy
	ldr	x0, =bss_pa
	ldr	x1, =eearlyvm_pagetables_pa
	add	x0, x0, x19
	add	x1, x1, x19
	mrs	x2, ctr_el0		// DminLine is log2 of the line size in words (D24.2.41)
	ubfx	x2, x2, #16, #4
	mov	x3, #4
	lsl	x2, x3, x2
1:	dc	ivac, x0
	add	x0, x0, x2
	cmp	x0, x1
	b.lo	1b
	dsb	sy
	ret

.globl dnr
dnr:	wfe
	b	dnr

.bss
.balign	SLOTSZ
.globl boot_stack
boot_stack:	.space SLOTSZ
