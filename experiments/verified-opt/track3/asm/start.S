/* Process entry of the track-4 ELF. Linux starts a static non-PIE
   executable here with %rsp 16-byte aligned and pointing at argc; nothing
   else of the initial state is used. The C entry nv_start never returns. */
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
