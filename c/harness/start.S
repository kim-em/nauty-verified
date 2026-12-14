/* Process entry of track 1's static gcc ELF (from track 4's start.S, unchanged
   apart from this comment). Linux starts a static non-PIE executable here
   with %rsp pointing at argc; nothing of the initial state is used.
   _start realigns %rsp to 16 bytes, so nv_start (c/harness/nv_rt.c) is
   entered with the ABI's alignment, and nv_start never returns. */
	.text
	.globl	_start
	.type	_start, @function
_start:
	xorl	%ebp, %ebp
	andq	$-16, %rsp
	call	nv_start
	hlt
	.size	_start, .-_start
	.section .note.GNU-stack,"",@progbits
