	.file	"zalloc.c"
	.text
	.p2align 4
	.globl	nauty_zalloc
	.type	nauty_zalloc, @function
nauty_zalloc:
.LFB11:
	.cfi_startproc
	movl	$1, %esi
	jmp	calloc
	.cfi_endproc
.LFE11:
	.size	nauty_zalloc, .-nauty_zalloc
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
