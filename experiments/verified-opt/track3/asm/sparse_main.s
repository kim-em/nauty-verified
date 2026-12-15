	.file	"sparse_main.c"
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
	call	t3s_nv_write
	testl	%ebp, %ebp
	jle	.L1
	leal	-1(%rbp), %eax
	leaq	4(%rbx,%rax,4), %rbp
	.p2align 4,,10
	.p2align 3
.L3:
	movslq	(%rbx), %rdi
	addq	$4, %rbx
	call	t3s_nv_write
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
	subq	$328, %rsp
	.cfi_def_cfa_offset 384
	call	t3s_nv_read
	movq	%rax, 16(%rsp)
	testl	%eax, %eax
	jle	.L38
	movq	%rax, %rbp
	cltq
	leaq	0(,%rax,4), %r14
	movq	%rax, 40(%rsp)
	leal	-1(%rbp), %r13d
	xorl	%ebp, %ebp
	movq	%r14, %rdi
	movq	%r14, 48(%rsp)
	call	nauty_zalloc
	movq	%r14, %rdi
	movq	%rax, %r15
	call	nauty_zalloc
	movq	%r14, %rdi
	movq	%rax, %rbx
	call	nauty_zalloc
	movq	%r14, %rdi
	movq	%r15, %r14
	movq	%rax, %r12
	call	nauty_zalloc
	movl	%r13d, 28(%rsp)
	movq	%rax, 32(%rsp)
	leaq	1(%r13), %rax
	movq	%rax, 56(%rsp)
	leaq	(%r15,%rax,4), %rax
	movq	%rax, 8(%rsp)
	.p2align 4,,10
	.p2align 3
.L10:
	call	t3s_nv_read
	cmpl	%eax, %ebp
	movl	%eax, (%r14)
	cmovl	%eax, %ebp
	addq	$4, %r14
	cmpq	%r14, 8(%rsp)
	jne	.L10
	movq	40(%rsp), %rdi
	movl	16(%rsp), %eax
	pxor	%xmm0, %xmm0
	xorl	%r14d, %r14d
	movups	%xmm0, 88(%rsp)
	salq	$3, %rdi
	movaps	%xmm0, 112(%rsp)
	movaps	%xmm0, 128(%rsp)
	movups	%xmm0, 168(%rsp)
	movaps	%xmm0, 192(%rsp)
	movaps	%xmm0, 208(%rsp)
	movq	$0, 72(%rsp)
	movq	$0, 104(%rsp)
	movq	$0, 152(%rsp)
	movq	$0, 184(%rsp)
	movl	%eax, 80(%rsp)
	call	nauty_zalloc
	movq	48(%rsp), %rdi
	movq	%rax, 72(%rsp)
	call	nauty_zalloc
	xorl	%edx, %edx
	movq	%rax, 88(%rsp)
	movq	56(%rsp), %rax
	salq	$2, %rax
	movq	%rax, 8(%rsp)
	.p2align 4,,10
	.p2align 3
.L11:
	movq	%rdx, 16(%rsp)
	call	t3s_nv_read
	movq	88(%rsp), %rcx
	movq	16(%rsp), %rdx
	movl	%eax, (%rcx,%rdx)
	movq	72(%rsp), %rcx
	cltq
	movq	%r14, (%rcx,%rdx,2)
	addq	%rax, %r14
	addq	$4, %rdx
	cmpq	%rdx, 8(%rsp)
	jne	.L11
	movq	%r14, 64(%rsp)
	testq	%r14, %r14
	je	.L12
	leaq	0(,%r14,4), %rdi
	call	nauty_zalloc
	xorl	%edx, %edx
	movq	%rax, 96(%rsp)
	.p2align 4,,10
	.p2align 3
.L13:
	movq	%rdx, 16(%rsp)
	call	t3s_nv_read_e
	movq	16(%rsp), %rdx
	movq	96(%rsp), %rcx
	movl	%eax, (%rcx,%rdx,4)
	addq	$1, %rdx
	cmpq	%r14, %rdx
	jne	.L13
.L26:
	addl	$1, %ebp
	xorl	%edi, %edi
	xorl	%ecx, %ecx
	.p2align 4,,10
	.p2align 3
.L14:
	xorl	%eax, %eax
	jmp	.L16
	.p2align 4,,10
	.p2align 3
.L27:
	movq	%rdx, %rax
.L16:
	cmpl	%ecx, (%r15,%rax,4)
	jne	.L15
	movslq	%edi, %rdx
	addl	$1, %edi
	movl	%eax, (%rbx,%rdx,4)
	movl	$1, (%r12,%rdx,4)
.L15:
	leaq	1(%rax), %rdx
	cmpq	%rax, %r13
	jne	.L27
	addl	$1, %ecx
	cmpl	%ecx, %ebp
	jne	.L14
	xorl	%eax, %eax
	jmp	.L20
	.p2align 4,,10
	.p2align 3
.L28:
	movq	%rdx, %rax
.L20:
	cmpl	%eax, 28(%rsp)
	je	.L18
	movslq	4(%rbx,%rax,4), %rdx
	movslq	(%rbx,%rax,4), %rcx
	movl	(%r15,%rdx,4), %esi
	cmpl	%esi, (%r15,%rcx,4)
	je	.L19
.L18:
	movl	$0, (%r12,%rax,4)
.L19:
	leaq	1(%rax), %rdx
	cmpq	%rax, %r13
	jne	.L28
	subq	$8, %rsp
	.cfi_def_cfa_offset 392
	movq	%rbx, %rsi
	movl	$options.1, %r8d
	movq	%r12, %rdx
	leaq	152(%rsp), %rax
	movl	$1, options.1(%rip)
	pushq	%rax
	.cfi_def_cfa_offset 400
	movq	48(%rsp), %rcx
	movl	$0, options.1+16(%rip)
	movq	$emit_generator, options.1+48(%rip)
	leaq	240(%rsp), %r9
	leaq	80(%rsp), %rdi
	movq	$dummyfile.0, options.1+32(%rip)
	call	sparsenauty
	movl	$2, %edi
	call	t3s_nv_write
	movq	24(%rsp), %rax
	popq	%rcx
	.cfi_def_cfa_offset 392
	popq	%rsi
	.cfi_def_cfa_offset 384
	leaq	(%rbx,%rax), %rbp
	.p2align 4,,10
	.p2align 3
.L21:
	movslq	(%rbx), %rdi
	addq	$4, %rbx
	call	t3s_nv_write
	cmpq	%rbx, %rbp
	jne	.L21
	movl	$3, %edi
	call	t3s_nv_write
	movq	32(%rsp), %rbx
	movq	8(%rsp), %rax
	leaq	(%rbx,%rax), %rbp
	.p2align 4,,10
	.p2align 3
.L22:
	movslq	(%rbx), %rdi
	addq	$4, %rbx
	call	t3s_nv_write
	cmpq	%rbp, %rbx
	jne	.L22
	movl	$4, %edi
	xorl	%ebp, %ebp
	call	t3s_nv_write
	movq	168(%rsp), %rax
	.p2align 4,,10
	.p2align 3
.L25:
	movslq	(%rax,%rbp), %rdi
	call	t3s_nv_write
	movq	168(%rsp), %rax
	movl	(%rax,%rbp), %edx
	testl	%edx, %edx
	jle	.L23
	leaq	(%rbp,%rbp), %r12
	xorl	%ebx, %ebx
	.p2align 4,,10
	.p2align 3
.L24:
	movq	152(%rsp), %rax
	movq	(%rax,%r12), %rdx
	movq	176(%rsp), %rax
	addq	%rbx, %rdx
	addq	$1, %rbx
	movslq	(%rax,%rdx,4), %rdi
	call	t3s_nv_write
	movq	168(%rsp), %rax
	cmpl	%ebx, (%rax,%rbp)
	jg	.L24
.L23:
	addq	$4, %rbp
	cmpq	%rbp, 8(%rsp)
	jne	.L25
	movl	$5, %edi
	call	t3s_nv_write
	movslq	236(%rsp), %rdi
	call	t3s_nv_write
	movslq	240(%rsp), %rdi
	call	t3s_nv_write
	movq	248(%rsp), %rdi
	call	t3s_nv_write
	movq	256(%rsp), %rdi
	call	t3s_nv_write
	movslq	264(%rsp), %rdi
	call	t3s_nv_write
	movq	272(%rsp), %rdi
	call	t3s_nv_write
	movq	280(%rsp), %rdi
	call	t3s_nv_write
	movslq	244(%rsp), %rdi
	call	t3s_nv_write
.L36:
	addq	$328, %rsp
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
.L38:
	.cfi_restore_state
	orq	$-1, %rdi
	call	t3s_nv_write
	jmp	.L36
.L12:
	movl	$4, %edi
	call	nauty_zalloc
	movq	%rax, 96(%rsp)
	jmp	.L26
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
	.quad	dispatch_sparse
	.long	0
	.zero	4
	.quad	0
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
