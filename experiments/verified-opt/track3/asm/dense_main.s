	.file	"dense_main.c"
	.text
	.p2align 4
	.type	emit_generator, @function
emit_generator:
.LFB22:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movl	$1, %edi
	movl	%r9d, %ebp
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	movq	%rsi, %rbx
	subq	$8, %rsp
	.cfi_def_cfa_offset 32
	call	t3_nv_write
	testl	%ebp, %ebp
	jle	.L1
	leal	-1(%rbp), %eax
	leaq	4(%rbx,%rax,4), %rbp
	.p2align 4,,10
	.p2align 3
.L3:
	movslq	(%rbx), %rdi
	addq	$4, %rbx
	call	t3_nv_write
	cmpq	%rbp, %rbx
	jne	.L3
.L1:
	addq	$8, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE22:
	.size	emit_generator, .-emit_generator
	.section	.text.startup,"ax",@progbits
	.p2align 4
	.globl	main
	.type	main, @function
main:
.LFB23:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$184, %rsp
	.cfi_def_cfa_offset 240
	call	t3_nv_read
	movq	%rax, (%rsp)
	testl	%eax, %eax
	jle	.L36
	movq	%rax, %rcx
	leal	-1(%rax), %r15d
	movslq	%ecx, %rbp
	movl	%r15d, %eax
	movl	%r15d, 44(%rsp)
	leaq	0(,%rbp,4), %r12
	sarl	$6, %eax
	movq	%r12, %rdi
	addl	$1, %eax
	movl	%eax, 40(%rsp)
	call	nauty_zalloc
	movq	%r12, %rdi
	movq	%rax, %r14
	call	nauty_zalloc
	movq	%r12, %rdi
	movq	%rax, %rbx
	call	nauty_zalloc
	movq	%r12, %rdi
	movq	%rax, %r13
	call	nauty_zalloc
	movq	%rax, 8(%rsp)
	movslq	40(%rsp), %rax
	imulq	%rax, %rbp
	movq	%rax, 64(%rsp)
	leaq	0(,%rbp,8), %r12
	movq	%r12, %rdi
	movq	%r12, 32(%rsp)
	call	nauty_zalloc
	movq	%r12, %rdi
	xorl	%r12d, %r12d
	movq	%rax, %rbp
	call	nauty_zalloc
	movq	%rbx, 48(%rsp)
	movq	%rax, 16(%rsp)
	leaq	4(,%r15,4), %rax
	movq	%rax, 24(%rsp)
	addq	%r14, %rax
	movq	%rbp, 56(%rsp)
	movq	%rax, %rbx
	movl	%r12d, %ebp
	movq	%r14, %r12
	.p2align 4,,10
	.p2align 3
.L10:
	call	t3_nv_read
	cmpl	%eax, %ebp
	movl	%eax, (%r12)
	cmovl	%eax, %ebp
	addq	$4, %r12
	cmpq	%rbx, %r12
	jne	.L10
	movq	48(%rsp), %rbx
	movl	%ebp, %r12d
	movq	56(%rsp), %rbp
	call	t3_nv_read
	movl	%eax, 48(%rsp)
	movq	%rax, %r9
	movq	32(%rsp), %rax
	leaq	0(%rbp,%rax), %rdi
	cmpq	%rdi, %rbp
	jnb	.L14
	movq	32(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r9, 56(%rsp)
	subq	%rdx, %rdi
	call	memset
	movq	56(%rsp), %r9
.L14:
	xorl	%esi, %esi
	testl	%r9d, %r9d
	jle	.L13
	movq	%r14, 56(%rsp)
	movl	%r12d, 32(%rsp)
	movq	64(%rsp), %r12
	movq	%rbx, 64(%rsp)
	movl	48(%rsp), %ebx
	movq	%r13, 72(%rsp)
	movq	%rbp, %r13
	movl	%esi, %ebp
	.p2align 4,,10
	.p2align 3
.L12:
	call	t3_nv_read
	addl	$1, %ebp
	movq	%rax, %r14
	call	t3_nv_read
	movslq	%r14d, %rcx
	movq	%r14, %rdx
	movl	%eax, %r8d
	imulq	%r12, %rcx
	andl	$63, %edx
	sarl	$6, %r8d
	movq	bit(,%rdx,8), %rdx
	movslq	%r8d, %r8
	addq	%r8, %rcx
	movq	%rax, %r8
	cltq
	andl	$63, %r8d
	imulq	%r12, %rax
	movq	bit(,%r8,8), %r8
	orq	%r8, 0(%r13,%rcx,8)
	movl	%r14d, %ecx
	sarl	$6, %ecx
	movslq	%ecx, %rcx
	addq	%rcx, %rax
	orq	%rdx, 0(%r13,%rax,8)
	cmpl	%ebp, %ebx
	jne	.L12
	movq	%r13, %rbp
	movl	32(%rsp), %r12d
	movq	56(%rsp), %r14
	movq	64(%rsp), %rbx
	movq	72(%rsp), %r13
.L13:
	addl	$1, %r12d
	xorl	%edi, %edi
	xorl	%esi, %esi
	.p2align 4,,10
	.p2align 3
.L15:
	xorl	%eax, %eax
	jmp	.L17
	.p2align 4,,10
	.p2align 3
.L25:
	movq	%rdx, %rax
.L17:
	cmpl	%esi, (%r14,%rax,4)
	jne	.L16
	movslq	%edi, %rdx
	addl	$1, %edi
	movl	%eax, (%rbx,%rdx,4)
	movl	$1, 0(%r13,%rdx,4)
.L16:
	leaq	1(%rax), %rdx
	cmpq	%r15, %rax
	jne	.L25
	addl	$1, %esi
	cmpl	%r12d, %esi
	jne	.L15
	movl	44(%rsp), %esi
	xorl	%eax, %eax
	jmp	.L18
	.p2align 4,,10
	.p2align 3
.L27:
	movq	%rdx, %rax
.L18:
	cmpl	%eax, %esi
	je	.L19
	movslq	4(%rbx,%rax,4), %rdx
	movslq	(%rbx,%rax,4), %rcx
	movl	(%r14,%rdx,4), %edi
	cmpl	%edi, (%r14,%rcx,4)
	je	.L20
.L19:
	movl	$0, 0(%r13,%rax,4)
.L20:
	leaq	1(%rax), %rdx
	cmpq	%r15, %rax
	jne	.L27
	subq	$8, %rsp
	.cfi_def_cfa_offset 248
	movq	%rbp, %rdi
	movl	$options.1, %r8d
	movq	%r13, %rdx
	pushq	24(%rsp)
	.cfi_def_cfa_offset 256
	movl	16(%rsp), %eax
	movq	%rbx, %rsi
	movl	$1, options.1(%rip)
	pushq	%rax
	.cfi_def_cfa_offset 264
	movl	64(%rsp), %eax
	movl	$0, options.1+16(%rip)
	pushq	%rax
	.cfi_def_cfa_offset 272
	movq	40(%rsp), %rcx
	movq	$emit_generator, options.1+48(%rip)
	movq	$dummyfile.0, options.1+32(%rip)
	leaq	112(%rsp), %r9
	call	densenauty
	addq	$32, %rsp
	.cfi_def_cfa_offset 240
	movl	$2, %edi
	call	t3_nv_write
	movq	24(%rsp), %rax
	leaq	(%rbx,%rax), %rbp
	.p2align 4,,10
	.p2align 3
.L21:
	movslq	(%rbx), %rdi
	addq	$4, %rbx
	call	t3_nv_write
	cmpq	%rbx, %rbp
	jne	.L21
	movl	$3, %edi
	call	t3_nv_write
	movq	8(%rsp), %rbx
	movq	24(%rsp), %rbp
	addq	%rbx, %rbp
	.p2align 4,,10
	.p2align 3
.L22:
	movslq	(%rbx), %rdi
	addq	$4, %rbx
	call	t3_nv_write
	cmpq	%rbx, %rbp
	jne	.L22
	movl	$4, %edi
	call	t3_nv_write
	movl	40(%rsp), %eax
	imull	(%rsp), %eax
	movq	16(%rsp), %rbx
	leaq	(%rbx,%rax,8), %rbp
	.p2align 4,,10
	.p2align 3
.L23:
	movq	(%rbx), %rdi
	addq	$8, %rbx
	call	t3_nv_write
	cmpq	%rbx, %rbp
	jne	.L23
	movl	$5, %edi
	call	t3_nv_write
	movslq	92(%rsp), %rdi
	call	t3_nv_write
	movslq	96(%rsp), %rdi
	call	t3_nv_write
	movq	104(%rsp), %rdi
	call	t3_nv_write
	movq	112(%rsp), %rdi
	call	t3_nv_write
	movslq	120(%rsp), %rdi
	call	t3_nv_write
	movq	128(%rsp), %rdi
	call	t3_nv_write
	movq	136(%rsp), %rdi
	call	t3_nv_write
	movslq	100(%rsp), %rdi
	call	t3_nv_write
.L9:
	addq	$184, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	xorl	%eax, %eax
	popq	%rbx
	.cfi_def_cfa_offset 48
	popq	%rbp
	.cfi_def_cfa_offset 40
	popq	%r12
	.cfi_def_cfa_offset 32
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	ret
.L36:
	.cfi_restore_state
	orq	$-1, %rdi
	call	t3_nv_write
	jmp	.L9
	.cfi_endproc
.LFE23:
	.size	main, .-main
	.local	dummyfile.0
	.comm	dummyfile.0,1,1
	.data
	.align 32
	.type	options.1, @object
	.size	options.1, 128
options.1:
	.long	0
	.long	0
	.long	0
	.long	0
	.long	1
	.long	0
	.long	78
	.zero	4
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.quad	0
	.long	100
	.long	0
	.long	1
	.long	0
	.quad	dispatch_graph
	.long	0
	.zero	4
	.quad	0
	.section	.rodata
	.align 32
	.type	bit, @object
	.size	bit, 512
bit:
	.quad	-9223372036854775808
	.quad	4611686018427387904
	.quad	2305843009213693952
	.quad	1152921504606846976
	.quad	576460752303423488
	.quad	288230376151711744
	.quad	144115188075855872
	.quad	72057594037927936
	.quad	36028797018963968
	.quad	18014398509481984
	.quad	9007199254740992
	.quad	4503599627370496
	.quad	2251799813685248
	.quad	1125899906842624
	.quad	562949953421312
	.quad	281474976710656
	.quad	140737488355328
	.quad	70368744177664
	.quad	35184372088832
	.quad	17592186044416
	.quad	8796093022208
	.quad	4398046511104
	.quad	2199023255552
	.quad	1099511627776
	.quad	549755813888
	.quad	274877906944
	.quad	137438953472
	.quad	68719476736
	.quad	34359738368
	.quad	17179869184
	.quad	8589934592
	.quad	4294967296
	.quad	2147483648
	.quad	1073741824
	.quad	536870912
	.quad	268435456
	.quad	134217728
	.quad	67108864
	.quad	33554432
	.quad	16777216
	.quad	8388608
	.quad	4194304
	.quad	2097152
	.quad	1048576
	.quad	524288
	.quad	262144
	.quad	131072
	.quad	65536
	.quad	32768
	.quad	16384
	.quad	8192
	.quad	4096
	.quad	2048
	.quad	1024
	.quad	512
	.quad	256
	.quad	128
	.quad	64
	.quad	32
	.quad	16
	.quad	8
	.quad	4
	.quad	2
	.quad	1
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
