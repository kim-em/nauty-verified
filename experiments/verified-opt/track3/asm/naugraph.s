	.file	"naugraph.c"
	.text
	.p2align 4
	.globl	isautom
	.type	isautom, @function
isautom:
.LFB22:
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
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	movl	%edx, 4(%rsp)
	testl	%r8d, %r8d
	jle	.L2
	movslq	%ecx, %rax
	movq	%rdi, %r13
	movq	%rsi, %r12
	movl	%ecx, %ebp
	movq	%rax, 8(%rsp)
	salq	$3, %rax
	movq	%rdi, %r14
	xorl	%r15d, %r15d
	movq	%rax, 16(%rsp)
	movslq	%r8d, %rax
	movq	%rax, 24(%rsp)
.L7:
	movl	4(%rsp), %eax
	movslq	(%r12,%r15,4), %rbx
	movl	$-1, %edx
	imulq	8(%rsp), %rbx
	testl	%eax, %eax
	cmove	%r15d, %edx
	jmp	.L4
	.p2align 4,,10
	.p2align 3
.L6:
	movslq	%edx, %rax
	movl	(%r12,%rax,4), %ecx
	movl	%ecx, %eax
	andl	$63, %ecx
	sarl	$6, %eax
	cltq
	addq	%rbx, %rax
	movq	0(%r13,%rax,8), %rax
	andq	bit(,%rcx,8), %rax
	je	.L9
.L4:
	movl	%ebp, %esi
	movq	%r14, %rdi
	call	nextelement
	movl	%eax, %edx
	testl	%eax, %eax
	jns	.L6
	addq	16(%rsp), %r14
	addq	$1, %r15
	cmpq	%r15, 24(%rsp)
	jne	.L7
.L2:
	addq	$40, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movl	$1, %eax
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
	.p2align 4,,10
	.p2align 3
.L9:
	.cfi_restore_state
	addq	$40, %rsp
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
	.cfi_endproc
.LFE22:
	.size	isautom, .-isautom
	.p2align 4
	.globl	naugraph_freedyn
	.type	naugraph_freedyn, @function
naugraph_freedyn:
.LFB32:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	movq	workset(%rip), %rdi
	testq	%rdi, %rdi
	je	.L14
	call	free
.L14:
	movq	workperm(%rip), %rdi
	movq	$0, workset(%rip)
	movq	$0, workset_sz(%rip)
	testq	%rdi, %rdi
	je	.L15
	call	free
.L15:
	movq	bucket(%rip), %rdi
	movq	$0, workperm(%rip)
	movq	$0, workperm_sz(%rip)
	testq	%rdi, %rdi
	je	.L16
	call	free
.L16:
	movq	dnwork(%rip), %rdi
	movq	$0, bucket(%rip)
	movq	$0, bucket_sz(%rip)
	testq	%rdi, %rdi
	je	.L17
	call	free
.L17:
	movq	$0, dnwork(%rip)
	movq	$0, dnwork_sz(%rip)
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE32:
	.size	naugraph_freedyn, .-naugraph_freedyn
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC0:
	.string	"testcanlab"
	.text
	.p2align 4
	.globl	testcanlab
	.type	testcanlab, @function
testcanlab:
.LFB23:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rdx, %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movl	%r8d, %r14d
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movslq	%r9d, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rsi, %rbx
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	movq	workperm_sz(%rip), %rax
	movq	%rdi, 8(%rsp)
	movq	%rcx, 24(%rsp)
	movl	%ebp, 20(%rsp)
	cmpq	%rax, %rbp
	jbe	.L32
	testq	%rax, %rax
	jne	.L60
.L33:
	leaq	0(,%rbp,4), %rdi
	movq	%rbp, workperm_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workperm(%rip)
	testq	%rax, %rax
	je	.L38
.L32:
	movq	workset_sz(%rip), %rax
	movslq	%r14d, %r12
	cmpq	%rax, %r12
	jbe	.L39
	testq	%rax, %rax
	jne	.L61
.L37:
	leaq	0(,%r12,8), %rdi
	movq	%r12, workset_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workset(%rip)
	testq	%rax, %rax
	je	.L38
.L39:
	movl	20(%rsp), %edx
	movq	workperm(%rip), %rcx
	xorl	%eax, %eax
	testl	%edx, %edx
	jle	.L36
	.p2align 4,,10
	.p2align 3
.L40:
	movslq	(%r15,%rax,4), %rdx
	movl	%eax, (%rcx,%rdx,4)
	addq	$1, %rax
	cmpq	%rax, %rbp
	jne	.L40
	leaq	0(,%r12,8), %rax
	xorl	%r13d, %r13d
	movq	%rax, (%rsp)
.L44:
	movq	workset(%rip), %rsi
	movslq	(%r15,%r13,4), %rdi
	movl	%r14d, %edx
	movl	%r13d, 16(%rsp)
	imulq	(%rsp), %rdi
	addq	8(%rsp), %rdi
	call	t3_permset
	testl	%r14d, %r14d
	jle	.L41
	movq	workset(%rip), %rcx
	xorl	%edx, %edx
	jmp	.L43
	.p2align 4,,10
	.p2align 3
.L62:
	ja	.L46
	addq	$1, %rdx
	cmpq	%r12, %rdx
	je	.L41
.L43:
	movq	(%rbx,%rdx,8), %rax
	cmpq	%rax, (%rcx,%rdx,8)
	jnb	.L62
	movl	$-1, %eax
.L42:
	movl	16(%rsp), %ebx
	movq	24(%rsp), %rsi
	movl	%ebx, (%rsi)
	addq	$40, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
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
	.p2align 4,,10
	.p2align 3
.L41:
	.cfi_restore_state
	addq	$1, %r13
	addq	(%rsp), %rbx
	cmpq	%r13, %rbp
	je	.L36
	movq	workperm(%rip), %rcx
	jmp	.L44
	.p2align 4,,10
	.p2align 3
.L46:
	movl	$1, %eax
	jmp	.L42
	.p2align 4,,10
	.p2align 3
.L60:
	movq	workperm(%rip), %rdi
	call	free
	jmp	.L33
	.p2align 4,,10
	.p2align 3
.L61:
	movq	workset(%rip), %rdi
	call	free
	jmp	.L37
.L36:
	movl	20(%rsp), %eax
	movl	%eax, 16(%rsp)
	xorl	%eax, %eax
	jmp	.L42
.L38:
	movl	$.LC0, %edi
	call	alloc_error
	.cfi_endproc
.LFE23:
	.size	testcanlab, .-testcanlab
	.section	.rodata.str1.1
.LC1:
	.string	"updatecan"
	.text
	.p2align 4
	.globl	updatecan
	.type	updatecan, @function
updatecan:
.LFB24:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movq	%rsi, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movslq	%r9d, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movq	%rdx, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rdi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movl	%r8d, %ebx
	subq	$24, %rsp
	.cfi_def_cfa_offset 80
	movq	workperm_sz(%rip), %rax
	cmpq	%rax, %r13
	jbe	.L69
	testq	%rax, %rax
	jne	.L81
.L67:
	leaq	0(,%r13,4), %rdi
	movl	%r9d, 12(%rsp)
	movl	%ecx, 8(%rsp)
	movq	%r13, workperm_sz(%rip)
	call	nauty_zalloc
	movl	8(%rsp), %ecx
	movl	12(%rsp), %r9d
	testq	%rax, %rax
	movq	%rax, workperm(%rip)
	je	.L82
.L69:
	movq	workperm(%rip), %rsi
	xorl	%eax, %eax
	testl	%r9d, %r9d
	jle	.L66
	.p2align 4,,10
	.p2align 3
.L72:
	movslq	(%r12,%rax,4), %rdx
	movl	%eax, (%rsi,%rdx,4)
	addq	$1, %rax
	cmpq	%rax, %r13
	jne	.L72
.L66:
	movslq	%ecx, %rax
	movslq	%ebx, %r15
	salq	$3, %r15
	movq	%rax, %rdx
	imulq	%r15, %rdx
	addq	%rdx, %r14
	cmpl	%ecx, %r9d
	jle	.L63
	subl	%ecx, %r9d
	leaq	(%r12,%rax,4), %r13
	leal	-1(%r9), %edx
	addq	%rdx, %rax
	leaq	4(%r12,%rax,4), %r12
	.p2align 4,,10
	.p2align 3
.L73:
	movslq	0(%r13), %rdi
	movq	workperm(%rip), %rcx
	movq	%r14, %rsi
	movl	%ebx, %edx
	addq	$4, %r13
	addq	%r15, %r14
	imulq	%r15, %rdi
	addq	%rbp, %rdi
	call	t3_permset
	cmpq	%r12, %r13
	jne	.L73
.L63:
	addq	$24, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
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
	.p2align 4,,10
	.p2align 3
.L81:
	.cfi_restore_state
	movq	workperm(%rip), %rdi
	movl	%r9d, 12(%rsp)
	movl	%ecx, 8(%rsp)
	call	free
	movl	12(%rsp), %r9d
	movl	8(%rsp), %ecx
	jmp	.L67
.L82:
	movl	$.LC1, %edi
	call	alloc_error
	.cfi_endproc
.LFE24:
	.size	updatecan, .-updatecan
	.section	.rodata.str1.1
.LC2:
	.string	"refine"
	.text
	.p2align 4
	.globl	refine
	.type	refine, @function
refine:
.LFB25:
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
	subq	$200, %rsp
	.cfi_def_cfa_offset 256
	movq	workperm_sz(%rip), %rax
	movslq	280(%rsp), %rbx
	movq	%rdi, 48(%rsp)
	movq	%rsi, 72(%rsp)
	movq	%rdx, 96(%rsp)
	movl	%ecx, 88(%rsp)
	movq	%r8, 160(%rsp)
	movq	%r9, 128(%rsp)
	cmpq	%rax, %rbx
	jbe	.L84
	testq	%rax, %rax
	jne	.L217
.L85:
	leaq	0(,%rbx,4), %rdi
	movq	%rbx, workperm_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workperm(%rip)
	testq	%rax, %rax
	je	.L88
.L84:
	movslq	272(%rsp), %rax
	movq	%rax, 176(%rsp)
	movq	%rax, %rcx
	movq	workset_sz(%rip), %rax
	cmpq	%rax, %rcx
	jbe	.L86
	testq	%rax, %rax
	jne	.L218
.L87:
	movq	176(%rsp), %rax
	leaq	0(,%rax,8), %rdi
	movq	%rax, workset_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workset(%rip)
	testq	%rax, %rax
	je	.L88
.L86:
	movl	280(%rsp), %eax
	leal	2(%rax), %ebx
	movq	bucket_sz(%rip), %rax
	movslq	%ebx, %rbx
	cmpq	%rax, %rbx
	ja	.L219
.L89:
	movq	160(%rsp), %rax
	movslq	(%rax), %rcx
	movq	%rcx, 80(%rsp)
	movq	%rcx, %rax
	cmpl	280(%rsp), %ecx
	jge	.L91
	movq	176(%rsp), %rax
	movl	$0, 112(%rsp)
	movl	$0, 152(%rsp)
	leaq	0(,%rax,8), %rcx
	movl	272(%rsp), %eax
	movq	%rcx, 40(%rsp)
	movq	%rcx, 184(%rsp)
	leal	-1(%rax), %r15d
	movabsq	$-9223372036854775808, %rax
.L92:
	movl	112(%rsp), %r14d
	movq	256(%rsp), %rcx
	movl	%r14d, %edx
	sarl	$6, %edx
	movslq	%edx, %rdx
	leaq	(%rcx,%rdx,8), %rdx
	movq	(%rdx), %rcx
	testq	%rax, %rcx
	je	.L220
.L141:
	notq	%rax
	movslq	%r14d, %rbp
	movl	88(%rsp), %esi
	andq	%rcx, %rax
	movq	80(%rsp), %rcx
	movq	%rax, (%rdx)
	movq	96(%rsp), %rax
	leaq	0(,%rbp,4), %rdx
	xorq	$27421, %rcx
	addq	%rdx, %rax
	cmpl	(%rax), %esi
	jge	.L93
	movl	%r14d, %ebx
	.p2align 4,,10
	.p2align 3
.L94:
	addq	$4, %rax
	movl	%ebx, %r12d
	addl	$1, %ebx
	cmpl	%esi, (%rax)
	jg	.L94
	leal	(%r14,%rbx), %eax
	addq	%rcx, %rax
	andl	$32767, %eax
	movq	%rax, 80(%rsp)
	cmpl	%ebx, %r14d
	je	.L145
	movq	workset(%rip), %r13
	movq	40(%rsp), %rax
	leaq	0(%r13,%rax), %rdi
	cmpq	%rdi, %r13
	jnb	.L207
	movq	184(%rsp), %rdx
	xorl	%esi, %esi
	subq	%rdx, %rdi
	call	memset
	movq	72(%rsp), %rcx
	.p2align 4,,10
	.p2align 3
.L108:
	movl	(%rcx,%rbp,4), %edx
	addq	$1, %rbp
	movl	%edx, %eax
	andl	$63, %edx
	sarl	$6, %eax
	movq	bit(,%rdx,8), %rdx
	cltq
	orq	%rdx, 0(%r13,%rax,8)
	leal	-1(%rbp), %eax
	cmpl	%eax, %r12d
	jge	.L108
	movq	80(%rsp), %rdx
	subl	%r14d, %ebx
	leal	1(%rbx), %eax
	xorq	$27421, %rdx
	addq	%rdx, %rax
	andl	$32767, %eax
	movq	%rax, 80(%rsp)
	movl	280(%rsp), %eax
	testl	%eax, %eax
	jle	.L97
	movq	workperm(%rip), %rax
	movl	$0, 24(%rsp)
	movq	bucket(%rip), %r12
	movq	%rax, 120(%rsp)
	movq	72(%rsp), %rax
	addq	$8, %rax
	movq	%rax, 168(%rsp)
	.p2align 4,,10
	.p2align 3
.L110:
	movslq	24(%rsp), %rax
	movq	96(%rsp), %rcx
	movq	%rax, 104(%rsp)
	movq	%rax, %r14
	salq	$2, %rax
	addq	%rax, %rcx
	movq	%rax, 64(%rsp)
	movq	%rcx, %rax
	movl	88(%rsp), %ecx
	movl	%ecx, %edx
	cmpl	(%rax), %ecx
	jge	.L112
	.p2align 4,,10
	.p2align 3
.L111:
	addq	$4, %rax
	movl	%r14d, %ecx
	addl	$1, %r14d
	cmpl	%edx, (%rax)
	jg	.L111
	movl	%ecx, 92(%rsp)
	cmpl	24(%rsp), %r14d
	je	.L112
	movq	72(%rsp), %rax
	addq	64(%rsp), %rax
	movslq	(%rax), %rsi
	movq	%rax, 136(%rsp)
	imulq	40(%rsp), %rsi
	addq	48(%rsp), %rsi
	testl	%r15d, %r15d
	js	.L149
	xorl	%eax, %eax
	xorl	%ebp, %ebp
	.p2align 4,,10
	.p2align 3
.L115:
	movq	(%rsi,%rax,8), %rdx
	xorl	%ecx, %ecx
	andq	0(%r13,%rax,8), %rdx
	popcntq	%rdx, %rcx
	addl	%ebp, %ecx
	testq	%rdx, %rdx
	cmovne	%ecx, %ebp
	addq	$1, %rax
	cmpl	%eax, %r15d
	jns	.L115
	movslq	%ebp, %rax
	leaq	(%r12,%rax,4), %rax
.L113:
	movq	128(%rsp), %rcx
	movq	64(%rsp), %rdi
	movl	24(%rsp), %ebx
	movl	%ebp, (%rcx,%rdi)
	movl	$1, (%rax)
	movl	92(%rsp), %eax
	cmpl	%eax, %ebx
	jg	.L150
	addq	$4, %rdi
	subl	%ebx, %eax
	movq	72(%rsp), %r10
	movq	%r12, 8(%rsp)
	addq	%rdi, %rcx
	movl	%eax, 156(%rsp)
	addq	104(%rsp), %rax
	movl	%ebp, %r12d
	movq	%rcx, 16(%rsp)
	movq	168(%rsp), %rcx
	addq	%rdi, %r10
	movq	%rdi, 144(%rsp)
	leaq	(%rcx,%rax,4), %rax
	movl	%r14d, 116(%rsp)
	movl	%ebp, %ecx
	movq	%r10, %r14
	movq	%rax, 56(%rsp)
	.p2align 4,,10
	.p2align 3
.L122:
	movslq	(%r14), %rdi
	imulq	40(%rsp), %rdi
	addq	48(%rsp), %rdi
	testl	%r15d, %r15d
	js	.L117
	xorl	%eax, %eax
	xorl	%ebx, %ebx
	.p2align 4,,10
	.p2align 3
.L119:
	movq	(%rdi,%rax,8), %rdx
	xorl	%esi, %esi
	andq	0(%r13,%rax,8), %rdx
	popcntq	%rdx, %rsi
	addl	%ebx, %esi
	testq	%rdx, %rdx
	cmovne	%esi, %ebx
	addq	$1, %rax
	cmpl	%eax, %r15d
	jns	.L119
	movq	8(%rsp), %rdi
	movslq	%ebx, %rax
	leaq	(%rdi,%rax,4), %rbp
	cmpl	%ebx, %r12d
	jle	.L120
.L144:
	leal	-1(%r12), %r11d
	movl	$4, %esi
	movl	%ecx, 36(%rsp)
	movl	%r11d, %r9d
	movl	%r11d, 32(%rsp)
	subl	%ebx, %r9d
	cmpl	%r12d, %ebx
	movl	%r9d, %eax
	movl	%r9d, 28(%rsp)
	leaq	4(,%rax,4), %rdx
	cmovge	%rsi, %rdx
	negq	%rax
	xorl	%esi, %esi
	salq	$2, %rax
	cmpl	%r12d, %ebx
	cmovge	%rsi, %rax
	movslq	%r12d, %rsi
	leaq	-4(%rax,%rsi,4), %rdi
	xorl	%esi, %esi
	addq	8(%rsp), %rdi
	call	memset
	movl	28(%rsp), %r9d
	xorl	%eax, %eax
	movl	36(%rsp), %ecx
	movl	32(%rsp), %r11d
	negl	%r9d
	cmpl	%r12d, %ebx
	cmovge	%eax, %r9d
	leal	(%r9,%r11), %r12d
.L120:
	cmpl	%ecx, %ebx
	jle	.L121
	movl	%ebx, %eax
	xorl	%esi, %esi
	subl	%ecx, %eax
	addl	$1, %ecx
	subl	$1, %eax
	movslq	%ecx, %rcx
	leaq	4(,%rax,4), %rdx
	movq	8(%rsp), %rax
	leaq	(%rax,%rcx,4), %rdi
	call	memset
	movl	%ebx, %ecx
.L121:
	movq	16(%rsp), %rax
	addl	$1, 0(%rbp)
	addq	$4, %r14
	movl	%ebx, (%rax)
	addq	$4, %rax
	movq	%rax, 16(%rsp)
	cmpq	56(%rsp), %r14
	jne	.L122
	movslq	%r12d, %rbp
	movl	116(%rsp), %r14d
	movq	8(%rsp), %r12
	cmpl	%ecx, %ebp
	je	.L116
	movl	24(%rsp), %eax
	movl	$-1, %r8d
	jg	.L124
	movq	%r13, 8(%rsp)
	movq	80(%rsp), %rsi
	movl	112(%rsp), %r13d
	movq	160(%rsp), %r10
	movq	256(%rsp), %r11
	.p2align 4,,10
	.p2align 3
.L129:
	movl	(%r12,%rbp,4), %edx
	testl	%edx, %edx
	je	.L125
	leal	(%rax,%rbp), %edi
	xorq	$27421, %rsi
	movl	%eax, (%r12,%rbp,4)
	leal	(%rdx,%rax), %r9d
	addq	%rdi, %rsi
	andl	$32767, %esi
	cmpl	%r8d, %edx
	jle	.L126
	movl	%eax, 152(%rsp)
	movl	%edx, %r8d
.L126:
	cmpl	%eax, 24(%rsp)
	je	.L127
	movl	%eax, %edi
	movl	%eax, %ebx
	sarl	$6, %edi
	andl	$63, %ebx
	movslq	%edi, %rdi
	movq	bit(,%rbx,8), %rbx
	orq	%rbx, (%r11,%rdi,8)
	cmpl	$1, %edx
	cmove	%eax, %r13d
	addl	$1, (%r10)
.L127:
	movl	%r9d, %eax
	cmpl	%r14d, %r9d
	jg	.L125
	movq	96(%rsp), %rdi
	movl	88(%rsp), %ebx
	movslq	%r9d, %rdx
	movl	%ebx, -4(%rdi,%rdx,4)
.L125:
	addq	$1, %rbp
	cmpl	%ebp, %ecx
	jge	.L129
	movq	%rsi, 80(%rsp)
	movl	%r13d, 112(%rsp)
	movq	8(%rsp), %r13
.L124:
	cmpl	24(%rsp), %r14d
	jl	.L136
	movl	92(%rsp), %eax
	subl	24(%rsp), %eax
	leal	1(%rax), %edi
	movq	104(%rsp), %rax
	movq	120(%rsp), %r9
	movq	72(%rsp), %r10
	movq	128(%rsp), %r11
	leaq	1(%rax), %r8
	addq	%r8, %rdi
	.p2align 4,,10
	.p2align 3
.L132:
	movslq	(%r11,%rax,4), %rdx
	leaq	(%r12,%rdx,4), %rcx
	movslq	(%rcx), %rdx
	leal	1(%rdx), %esi
	movl	%esi, (%rcx)
	movl	(%r10,%rax,4), %ecx
	addq	$1, %rax
	movl	%ecx, (%r9,%rdx,4)
	cmpq	%rax, %rdi
	jne	.L132
	movq	144(%rsp), %rax
	movq	120(%rsp), %r10
	movq	136(%rsp), %rbx
	addq	%r10, %rax
	movq	%rbx, %rdx
	subq	%rax, %rdx
	cmpq	$8, %rdx
	jbe	.L210
	movl	156(%rsp), %ecx
	leal	1(%rcx), %eax
	cmpl	$2, %eax
	jbe	.L210
	addl	$2, %ecx
	xorl	%eax, %eax
	movq	%rbx, %rdi
	movl	%ecx, %esi
	movq	64(%rsp), %rcx
	movl	%esi, %edx
	shrl	$2, %edx
	addq	%r10, %rcx
	salq	$4, %rdx
	.p2align 4,,10
	.p2align 3
.L134:
	movdqu	(%rcx,%rax), %xmm0
	movups	%xmm0, (%rdi,%rax)
	addq	$16, %rax
	cmpq	%rax, %rdx
	jne	.L134
	movl	24(%rsp), %eax
	movl	%esi, %edx
	andl	$-4, %edx
	addl	%edx, %eax
	cmpl	%esi, %edx
	je	.L136
	movq	120(%rsp), %rdi
	movslq	%eax, %rdx
	movq	72(%rsp), %rbx
	movl	92(%rsp), %r8d
	movl	(%rdi,%rdx,4), %ecx
	movl	%ecx, (%rbx,%rdx,4)
	leal	1(%rax), %edx
	cmpl	%eax, %r8d
	jl	.L136
	movslq	%edx, %rax
	movl	(%rdi,%rax,4), %esi
	leaq	0(,%rax,4), %rcx
	movl	%esi, (%rbx,%rax,4)
	cmpl	%r8d, %edx
	jg	.L136
	movl	4(%rdi,%rcx), %eax
	movl	%eax, 4(%rbx,%rcx)
.L136:
	movl	24(%rsp), %edi
	movq	256(%rsp), %rcx
	movl	%edi, %eax
	sarl	$6, %eax
	cltq
	leaq	(%rcx,%rax,8), %rdx
	movl	%edi, %ecx
	andl	$63, %ecx
	movq	(%rdx), %rax
	movq	bit(,%rcx,8), %rcx
	testq	%rcx, %rax
	jne	.L216
	orq	%rcx, %rax
	movl	152(%rsp), %ecx
	movq	%rax, (%rdx)
	movl	%ecx, %edx
	movl	%ecx, %eax
	movq	256(%rsp), %rcx
	andl	$63, %edx
	sarl	$6, %eax
	movq	bit(,%rdx,8), %rdx
	cltq
	notq	%rdx
	andq	%rdx, (%rcx,%rax,8)
.L216:
	movl	%r14d, 24(%rsp)
.L112:
	addl	$1, 24(%rsp)
	movl	24(%rsp), %eax
	cmpl	%eax, 280(%rsp)
	jg	.L110
.L97:
	movq	160(%rsp), %rax
	movslq	(%rax), %rax
	cmpl	280(%rsp), %eax
	jge	.L91
	movl	112(%rsp), %eax
	andl	$63, %eax
	movq	bit(,%rax,8), %rax
	jmp	.L92
	.p2align 4,,10
	.p2align 3
.L117:
	movq	8(%rsp), %rbp
	xorl	%ebx, %ebx
	testl	%r12d, %r12d
	jne	.L144
	jmp	.L121
.L150:
	movl	%ebp, %ecx
.L116:
	movq	80(%rsp), %rax
	addl	24(%rsp), %ecx
	movl	%r14d, 24(%rsp)
	xorq	$27421, %rax
	addq	%rcx, %rax
	andl	$32767, %eax
	movq	%rax, 80(%rsp)
	jmp	.L112
.L149:
	movq	%r12, %rax
	xorl	%ebp, %ebp
	jmp	.L113
.L93:
	leaq	(%rcx,%r14,2), %rax
	andl	$32767, %eax
	movq	%rax, 80(%rsp)
.L145:
	movq	72(%rsp), %rax
	xorl	%r11d, %r11d
	movslq	(%rax,%rdx), %rbx
	movl	280(%rsp), %edx
	imulq	176(%rsp), %rbx
	testl	%edx, %edx
	jle	.L97
	movl	%r15d, 8(%rsp)
	movq	48(%rsp), %r14
	movq	%rax, %r13
	movq	96(%rsp), %r10
	movl	88(%rsp), %ebp
	movl	280(%rsp), %r15d
	.p2align 4,,10
	.p2align 3
.L96:
	leal	1(%r11), %eax
	movslq	%r11d, %rdx
	movl	%r11d, %r8d
	cltq
	cmpl	(%r10,%rdx,4), %ebp
	jge	.L99
	.p2align 4,,10
	.p2align 3
.L98:
	movl	%eax, %r8d
	addq	$1, %rax
	cmpl	%ebp, -4(%r10,%rax,4)
	jg	.L98
	cmpl	%r11d, %r8d
	je	.L99
	jl	.L99
	movl	%r8d, %ecx
	movl	%r11d, %esi
	movslq	%r11d, %r12
	.p2align 4,,10
	.p2align 3
.L103:
	leaq	0(%r13,%r12,4), %rdi
	movl	(%rdi), %edx
	movl	%edx, %eax
	movl	%edx, %r9d
	sarl	$6, %eax
	andl	$63, %r9d
	cltq
	addq	%rbx, %rax
	movq	(%r14,%rax,8), %rax
	andq	bit(,%r9,8), %rax
	je	.L100
	addl	$1, %esi
	cmpl	%ecx, %esi
	jg	.L102
	movslq	%esi, %r12
	jmp	.L103
	.p2align 4,,10
	.p2align 3
.L100:
	movslq	%ecx, %rax
	subl	$1, %ecx
	leaq	0(%r13,%rax,4), %rax
	movl	(%rax), %r9d
	movl	%r9d, (%rdi)
	movl	%edx, (%rax)
	cmpl	%esi, %ecx
	jge	.L103
.L102:
	cmpl	%ecx, %r11d
	jg	.L99
	cmpl	%esi, %r8d
	jl	.L99
	movq	80(%rsp), %rax
	movslq	%ecx, %rdx
	movq	256(%rsp), %rdi
	movl	%ebp, (%r10,%rdx,4)
	xorq	$27421, %rax
	addq	%rdx, %rax
	andl	$32767, %eax
	movq	%rax, 80(%rsp)
	movq	160(%rsp), %rax
	addl	$1, (%rax)
	movl	%r11d, %eax
	sarl	$6, %eax
	cltq
	leaq	(%rdi,%rax,8), %rdx
	movl	%r11d, %edi
	andl	$63, %edi
	movq	(%rdx), %rax
	movq	bit(,%rdi,8), %rdi
	testq	%rdi, %rax
	jne	.L104
	movl	%ecx, %r12d
	movl	%r8d, %r9d
	subl	%r11d, %r12d
	subl	%esi, %r9d
	cmpl	%r9d, %r12d
	jge	.L104
	orq	%rdi, %rax
	cmpl	%ecx, %r11d
	cmovne	112(%rsp), %r11d
	movq	%rax, (%rdx)
	movl	%r11d, 112(%rsp)
	.p2align 4,,10
	.p2align 3
.L99:
	leal	1(%r8), %r11d
	cmpl	%r11d, %r15d
	jg	.L96
	movl	8(%rsp), %r15d
	jmp	.L97
.L104:
	movl	%esi, %eax
	movq	256(%rsp), %rcx
	movl	%esi, %edx
	sarl	$6, %eax
	andl	$63, %edx
	cltq
	movq	bit(,%rdx,8), %rdx
	orq	%rdx, (%rcx,%rax,8)
	movl	112(%rsp), %eax
	cmpl	%esi, %r8d
	cmove	%r8d, %eax
	movl	%eax, 112(%rsp)
	jmp	.L99
.L210:
	movq	104(%rsp), %rax
	movq	72(%rsp), %rsi
	movq	%r10, %rcx
	jmp	.L192
	.p2align 4,,10
	.p2align 3
.L221:
	addq	$1, %r8
.L192:
	movl	(%rcx,%rax,4), %edx
	movl	%edx, (%rsi,%rax,4)
	movq	%r8, %rax
	cmpq	%r8, %rdi
	jne	.L221
	jmp	.L136
.L220:
	movl	272(%rsp), %esi
	movq	256(%rsp), %rdi
	movl	%r14d, %edx
	call	nextelement
	movl	%eax, %r14d
	testl	%eax, %eax
	js	.L142
.L215:
	movl	%r14d, %eax
	movq	256(%rsp), %rcx
	sarl	$6, %eax
	cltq
	leaq	(%rcx,%rax,8), %rdx
	movl	%r14d, %eax
	andl	$63, %eax
	movq	(%rdx), %rcx
	movq	bit(,%rax,8), %rax
	jmp	.L141
.L142:
	movl	272(%rsp), %esi
	movq	256(%rsp), %rdi
	movl	$-1, %edx
	call	nextelement
	movl	%eax, %r14d
	testl	%eax, %eax
	jns	.L215
	movq	160(%rsp), %rax
	movslq	(%rax), %rax
.L91:
	movabsq	$-9223090553287868407, %rdx
	movq	80(%rsp), %rcx
	xorq	$27421, %rcx
	addq	%rax, %rcx
	andl	$32767, %ecx
	movq	%rcx, %rax
	imulq	%rdx
	leaq	(%rdx,%rcx), %rax
	sarq	$14, %rax
	movq	%rax, %rdx
	salq	$15, %rdx
	subq	%rax, %rdx
	movq	264(%rsp), %rax
	subq	%rdx, %rcx
	movl	%ecx, (%rax)
	addq	$200, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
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
.L207:
	.cfi_restore_state
	movq	72(%rsp), %rcx
	jmp	.L108
.L219:
	testq	%rax, %rax
	jne	.L222
.L90:
	leaq	0(,%rbx,4), %rdi
	movq	%rbx, bucket_sz(%rip)
	call	nauty_zalloc
	movq	%rax, bucket(%rip)
	testq	%rax, %rax
	jne	.L89
.L88:
	movl	$.LC2, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L222:
	movq	bucket(%rip), %rdi
	call	free
	jmp	.L90
.L217:
	movq	workperm(%rip), %rdi
	call	free
	jmp	.L85
.L218:
	movq	workset(%rip), %rdi
	call	free
	jmp	.L87
	.cfi_endproc
.LFE25:
	.size	refine, .-refine
	.section	.rodata.str1.1
.LC3:
	.string	"refine1"
	.text
	.p2align 4
	.globl	refine1
	.type	refine1, @function
refine1:
.LFB26:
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
	movl	%ecx, %r12d
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$168, %rsp
	.cfi_def_cfa_offset 224
	movq	workperm_sz(%rip), %rax
	movslq	248(%rsp), %rbx
	movq	%rdi, 24(%rsp)
	movq	%rsi, 72(%rsp)
	movq	%rdx, 56(%rsp)
	movq	%r8, 144(%rsp)
	movq	%r9, 112(%rsp)
	cmpq	%rax, %rbx
	jbe	.L224
	testq	%rax, %rax
	jne	.L337
.L225:
	leaq	0(,%rbx,4), %rdi
	movq	%rbx, workperm_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workperm(%rip)
	testq	%rax, %rax
	je	.L228
.L224:
	movl	248(%rsp), %eax
	leal	2(%rax), %ebx
	movq	bucket_sz(%rip), %rax
	movslq	%ebx, %rbx
	cmpq	%rax, %rbx
	ja	.L338
.L226:
	movq	144(%rsp), %rax
	movq	72(%rsp), %rsi
	movl	$0, 96(%rsp)
	movl	%r12d, %r15d
	movl	$0, 136(%rsp)
	movslq	(%rax), %rax
	addq	$8, %rsi
	movq	%rsi, 152(%rsp)
	movq	%rax, 48(%rsp)
	movq	%rax, %rdx
	movabsq	$-9223372036854775808, %rax
	cmpl	248(%rsp), %edx
	jge	.L339
.L229:
	movq	224(%rsp), %rsi
	movslq	96(%rsp), %rcx
	movq	(%rsi), %rdx
	movl	%ecx, %edi
	testq	%rax, %rdx
	je	.L340
.L272:
	movq	224(%rsp), %rsi
	notq	%rax
	movq	48(%rsp), %r9
	leaq	0(,%rcx,4), %r8
	andq	%rdx, %rax
	movq	%rax, (%rsi)
	movq	56(%rsp), %rax
	xorq	$27421, %r9
	leaq	(%rax,%r8), %rdx
	cmpl	(%rdx), %r15d
	jge	.L231
	movl	%edi, %eax
	.p2align 4,,10
	.p2align 3
.L232:
	addq	$4, %rdx
	movl	%eax, %esi
	addl	$1, %eax
	cmpl	%r15d, (%rdx)
	jg	.L232
	movq	$0, 16(%rsp)
	leal	(%rdi,%rax), %edx
	addq	%r9, %rdx
	andl	$32767, %edx
	movq	%rdx, 48(%rsp)
	cmpl	%eax, %edi
	je	.L275
	movq	72(%rsp), %r9
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L233:
	movslq	(%r9,%rcx,4), %r8
	addq	$1, %rcx
	orq	bit(,%r8,8), %rdx
	leal	-1(%rcx), %r8d
	cmpl	%r8d, %esi
	jge	.L233
	movq	%rdx, 16(%rsp)
	movq	48(%rsp), %rdx
	subl	%edi, %eax
	addl	$1, %eax
	xorq	$27421, %rdx
	addq	%rdx, %rax
	andl	$32767, %eax
	movq	%rax, 48(%rsp)
	movl	248(%rsp), %eax
	testl	%eax, %eax
	jle	.L235
	movq	workperm(%rip), %rax
	movl	$0, 12(%rsp)
	movl	%r15d, 80(%rsp)
	movq	bucket(%rip), %r14
	movq	%rax, 104(%rsp)
	.p2align 4,,10
	.p2align 3
.L245:
	movslq	12(%rsp), %rax
	movq	56(%rsp), %rbx
	movl	80(%rsp), %esi
	movq	%rax, 40(%rsp)
	movq	%rax, %r13
	movq	%rax, 88(%rsp)
	salq	$2, %rax
	movl	%esi, %edx
	addq	%rax, %rbx
	movq	%rax, 64(%rsp)
	movq	%rbx, %rax
	cmpl	(%rbx), %esi
	jge	.L247
	.p2align 4,,10
	.p2align 3
.L246:
	addq	$4, %rax
	movl	%r13d, %ecx
	addl	$1, %r13d
	cmpl	%edx, (%rax)
	jg	.L246
	movl	12(%rsp), %edi
	movl	%ecx, 84(%rsp)
	movl	%ecx, %ebx
	cmpl	%edi, %r13d
	je	.L247
	movq	72(%rsp), %rsi
	movq	64(%rsp), %r10
	movq	24(%rsp), %rcx
	movq	112(%rsp), %rdx
	movq	%rsi, %rax
	movq	40(%rsp), %r11
	movq	16(%rsp), %r8
	addq	%r10, %rax
	movq	%rax, 120(%rsp)
	movslq	(%rax), %rax
	andq	(%rcx,%rax,8), %r8
	movl	%ebx, %eax
	popcntq	%r8, %r8
	movl	%r8d, (%rdx,%r11,4)
	movl	$1, (%r14,%r8,4)
	cmpl	%ebx, %edi
	jg	.L280
	leaq	4(%r10), %rbx
	subl	%edi, %eax
	movl	%r13d, 100(%rsp)
	movl	%r8d, %r13d
	addq	%rbx, %rsi
	movl	%eax, 140(%rsp)
	addq	%r11, %rax
	addq	%rbx, %rdx
	movq	%rsi, %r15
	movq	152(%rsp), %rsi
	movq	%rbx, 128(%rsp)
	movq	%rdx, %r12
	movl	%r8d, %ebx
	leaq	(%rsi,%rax,4), %rax
	movq	%rax, 32(%rsp)
	jmp	.L253
	.p2align 4,,10
	.p2align 3
.L342:
	leal	-1(%rbp), %eax
	leal	1(%rbx), %r8d
	xorl	%esi, %esi
	addq	$4, %r15
	subl	%ebx, %eax
	movslq	%r8d, %r8
	addq	$4, %r12
	leaq	4(,%rax,4), %rdx
	leaq	(%r14,%r8,4), %rdi
	call	memset
	addl	$1, (%r14,%rbp,4)
	movl	%ebp, -4(%r12)
	cmpq	%r15, 32(%rsp)
	je	.L341
.L251:
	movl	8(%rsp), %ebx
.L253:
	movslq	(%r15), %rax
	movq	24(%rsp), %rsi
	xorl	%ebp, %ebp
	movq	16(%rsp), %r9
	andq	(%rsi,%rax,8), %r9
	popcntq	%r9, %rbp
	movl	%ebp, 8(%rsp)
	cmpl	%r13d, %ebp
	jge	.L249
	leal	-1(%r13), %eax
	movslq	%r13d, %rcx
	xorl	%esi, %esi
	movl	%ebp, %r13d
	subl	%ebp, %eax
	subq	%rax, %rcx
	leaq	4(,%rax,4), %rdx
	leaq	-4(%r14,%rcx,4), %rdi
	call	memset
.L249:
	cmpl	%ebx, %ebp
	jg	.L342
	addl	$1, (%r14,%rbp,4)
	addq	$4, %r15
	addq	$4, %r12
	movl	%ebp, -4(%r12)
	cmpq	%r15, 32(%rsp)
	je	.L281
	movl	%ebx, 8(%rsp)
	jmp	.L251
	.p2align 4,,10
	.p2align 3
.L341:
	movslq	%r13d, %rcx
	movl	8(%rsp), %ebp
	movl	100(%rsp), %r13d
.L252:
	cmpl	%ebp, %ecx
	je	.L248
	movq	224(%rsp), %rax
	movl	$-1, %ebx
	movq	(%rax), %rsi
	movl	12(%rsp), %eax
	jg	.L255
	movq	48(%rsp), %rdi
	movl	96(%rsp), %r10d
	movl	%eax, %r12d
	movq	144(%rsp), %r11
	movq	224(%rsp), %r15
	.p2align 4,,10
	.p2align 3
.L260:
	movl	(%r14,%rcx,4), %edx
	testl	%edx, %edx
	je	.L256
	leal	(%rax,%rcx), %r9d
	xorq	$27421, %rdi
	movl	%eax, (%r14,%rcx,4)
	leal	(%rdx,%rax), %r8d
	addq	%r9, %rdi
	andl	$32767, %edi
	cmpl	%ebx, %edx
	jle	.L257
	movl	%eax, 136(%rsp)
	movl	%edx, %ebx
.L257:
	cmpl	%eax, %r12d
	je	.L258
	movslq	%eax, %r9
	orq	bit(,%r9,8), %rsi
	cmpl	$1, %edx
	movq	%rsi, (%r15)
	cmove	%eax, %r10d
	addl	$1, (%r11)
.L258:
	movl	%r8d, %eax
	cmpl	%r13d, %r8d
	jg	.L256
	movslq	%r8d, %rdx
	movq	56(%rsp), %r9
	movl	80(%rsp), %r8d
	movl	%r8d, -4(%r9,%rdx,4)
.L256:
	addq	$1, %rcx
	cmpl	%ecx, %ebp
	jge	.L260
	movq	%rdi, 48(%rsp)
	movl	%r10d, 96(%rsp)
.L255:
	cmpl	12(%rsp), %r13d
	jl	.L267
	movl	84(%rsp), %eax
	subl	12(%rsp), %eax
	leal	1(%rax), %edi
	movq	40(%rsp), %rax
	movq	104(%rsp), %r10
	movq	72(%rsp), %r11
	movq	112(%rsp), %rbx
	leaq	1(%rax), %r8
	addq	%r8, %rdi
	.p2align 4,,10
	.p2align 3
.L263:
	movslq	(%rbx,%rax,4), %rdx
	leaq	(%r14,%rdx,4), %rcx
	movslq	(%rcx), %rdx
	leal	1(%rdx), %r9d
	movl	%r9d, (%rcx)
	movl	(%r11,%rax,4), %ecx
	addq	$1, %rax
	movl	%ecx, (%r10,%rdx,4)
	cmpq	%rax, %rdi
	jne	.L263
	movq	128(%rsp), %rax
	movq	104(%rsp), %r11
	movq	120(%rsp), %rbx
	addq	%r11, %rax
	movq	%rbx, %rdx
	subq	%rax, %rdx
	cmpq	$8, %rdx
	jbe	.L330
	movl	140(%rsp), %ecx
	leal	1(%rcx), %eax
	cmpl	$2, %eax
	jbe	.L330
	movl	%ecx, %edi
	movq	64(%rsp), %rcx
	xorl	%eax, %eax
	movq	%rbx, %r8
	addl	$2, %edi
	movl	%edi, %edx
	addq	%r11, %rcx
	shrl	$2, %edx
	salq	$4, %rdx
	.p2align 4,,10
	.p2align 3
.L265:
	movdqu	(%rcx,%rax), %xmm0
	movups	%xmm0, (%r8,%rax)
	addq	$16, %rax
	cmpq	%rax, %rdx
	jne	.L265
	movl	12(%rsp), %eax
	movl	%edi, %edx
	andl	$-4, %edx
	addl	%edx, %eax
	cmpl	%edi, %edx
	je	.L267
	movq	104(%rsp), %rbx
	movslq	%eax, %rdx
	movq	72(%rsp), %r11
	movl	84(%rsp), %r10d
	movl	(%rbx,%rdx,4), %ecx
	movl	%ecx, (%r11,%rdx,4)
	leal	1(%rax), %edx
	cmpl	%eax, %r10d
	jl	.L267
	movslq	%edx, %rax
	movl	(%rbx,%rax,4), %edi
	leaq	0(,%rax,4), %rcx
	movl	%edi, (%r11,%rax,4)
	cmpl	%edx, %r10d
	jl	.L267
	movl	4(%rbx,%rcx), %eax
	movl	%eax, 4(%r11,%rcx)
.L267:
	movq	40(%rsp), %rax
	movq	bit(,%rax,8), %rax
	testq	%rsi, %rax
	jne	.L336
	movslq	136(%rsp), %rdx
	orq	%rsi, %rax
	movq	224(%rsp), %rsi
	movq	bit(,%rdx,8), %rdx
	notq	%rdx
	andq	%rdx, %rax
	movq	%rax, (%rsi)
.L336:
	movl	%r13d, 12(%rsp)
.L247:
	addl	$1, 12(%rsp)
	movl	12(%rsp), %eax
	cmpl	%eax, 248(%rsp)
	jg	.L245
	movl	80(%rsp), %r15d
.L235:
	movq	144(%rsp), %rax
	movslq	(%rax), %rax
	cmpl	248(%rsp), %eax
	jge	.L230
	movslq	96(%rsp), %rax
	movq	bit(,%rax,8), %rax
	jmp	.L229
.L280:
	movl	%r8d, %ebp
.L248:
	movq	48(%rsp), %rax
	addl	12(%rsp), %ebp
	movl	%r13d, 12(%rsp)
	xorq	$27421, %rax
	addq	%rbp, %rax
	andl	$32767, %eax
	movq	%rax, 48(%rsp)
	jmp	.L247
.L231:
	leaq	(%r9,%rdi,2), %rax
	andl	$32767, %eax
	movq	%rax, 48(%rsp)
.L275:
	movq	72(%rsp), %rax
	movq	24(%rsp), %rsi
	xorl	%r10d, %r10d
	movl	248(%rsp), %edx
	movslq	(%rax,%r8), %rax
	leaq	(%rsi,%rax,8), %rbp
	testl	%edx, %edx
	jle	.L235
	movq	72(%rsp), %rbx
	movq	56(%rsp), %r9
	movl	248(%rsp), %r14d
	.p2align 4,,10
	.p2align 3
.L234:
	leal	1(%r10), %eax
	movslq	%r10d, %r13
	movl	%r10d, %edi
	cltq
	cmpl	%r15d, (%r9,%r13,4)
	jle	.L237
	.p2align 4,,10
	.p2align 3
.L236:
	movl	%eax, %edi
	addq	$1, %rax
	cmpl	%r15d, -4(%r9,%rax,4)
	jg	.L236
	cmpl	%r10d, %edi
	je	.L237
	jl	.L237
	movl	%edi, 8(%rsp)
	movq	0(%rbp), %r12
	movl	%edi, %eax
	movl	%r10d, %edx
	movslq	%r10d, %r11
	.p2align 4,,10
	.p2align 3
.L241:
	leaq	(%rbx,%r11,4), %rsi
	movq	%r12, %rdi
	movslq	(%rsi), %r8
	andq	bit(,%r8,8), %rdi
	movq	%r8, %rcx
	je	.L238
	addl	$1, %edx
	cmpl	%eax, %edx
	jg	.L240
	movslq	%edx, %r11
	jmp	.L241
	.p2align 4,,10
	.p2align 3
.L238:
	movslq	%eax, %r8
	subl	$1, %eax
	leaq	(%rbx,%r8,4), %r8
	movl	(%r8), %edi
	movl	%edi, (%rsi)
	movl	%ecx, (%r8)
	cmpl	%edx, %eax
	jge	.L241
.L240:
	movl	8(%rsp), %edi
	cmpl	%eax, %r10d
	jg	.L237
	cmpl	%edx, %edi
	jl	.L237
	movq	48(%rsp), %rcx
	movslq	%eax, %rsi
	movl	%r15d, (%r9,%rsi,4)
	xorq	$27421, %rcx
	addq	%rsi, %rcx
	movq	144(%rsp), %rsi
	andl	$32767, %ecx
	addl	$1, (%rsi)
	movq	224(%rsp), %rsi
	movq	%rcx, 48(%rsp)
	movq	(%rsi), %rcx
	movq	bit(,%r13,8), %rsi
	testq	%rsi, %rcx
	jne	.L242
	movl	%eax, %r11d
	movl	%edi, %r8d
	subl	%r10d, %r11d
	subl	%edx, %r8d
	cmpl	%r8d, %r11d
	jge	.L242
	orq	%rsi, %rcx
	movq	224(%rsp), %rsi
	cmpl	%eax, %r10d
	cmovne	96(%rsp), %r10d
	movq	%rcx, (%rsi)
	movl	%r10d, 96(%rsp)
	.p2align 4,,10
	.p2align 3
.L237:
	leal	1(%rdi), %r10d
	cmpl	%r10d, %r14d
	jg	.L234
	jmp	.L235
.L242:
	movslq	%edx, %rax
	orq	bit(,%rax,8), %rcx
	movq	224(%rsp), %rax
	cmpl	%edx, %edi
	movq	%rcx, (%rax)
	movl	96(%rsp), %eax
	cmove	%edi, %eax
	movl	%eax, 96(%rsp)
	jmp	.L237
.L330:
	movq	88(%rsp), %rax
	movq	72(%rsp), %r9
	movq	%r11, %rcx
	jmp	.L313
	.p2align 4,,10
	.p2align 3
.L343:
	addq	$1, %r8
.L313:
	movl	(%rcx,%rax,4), %edx
	movl	%edx, (%r9,%rax,4)
	movq	%r8, %rax
	cmpq	%r8, %rdi
	jne	.L343
	jmp	.L267
.L340:
	movq	224(%rsp), %rdi
	movl	%ecx, %edx
	movl	$1, %esi
	call	nextelement
	movl	%eax, %edi
	testl	%eax, %eax
	js	.L273
.L335:
	movq	224(%rsp), %rax
	movslq	%edi, %rcx
	movq	(%rax), %rdx
	movq	bit(,%rcx,8), %rax
	jmp	.L272
.L281:
	movslq	%r13d, %rcx
	movl	%ebx, %ebp
	movl	100(%rsp), %r13d
	jmp	.L252
.L273:
	movq	224(%rsp), %rdi
	movl	$-1, %edx
	movl	$1, %esi
	call	nextelement
	movl	%eax, %edi
	testl	%eax, %eax
	jns	.L335
	movq	144(%rsp), %rax
	movslq	(%rax), %rax
.L230:
	movabsq	$-9223090553287868407, %rdx
	movq	48(%rsp), %rcx
	xorq	$27421, %rcx
	addq	%rax, %rcx
	andl	$32767, %ecx
	movq	%rcx, %rax
	imulq	%rdx
	leaq	(%rdx,%rcx), %rax
	sarq	$14, %rax
	movq	%rax, %rdx
	salq	$15, %rdx
	subq	%rax, %rdx
	movq	232(%rsp), %rax
	subq	%rdx, %rcx
	movl	%ecx, (%rax)
	addq	$168, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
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
.L338:
	.cfi_restore_state
	testq	%rax, %rax
	jne	.L344
.L227:
	leaq	0(,%rbx,4), %rdi
	movq	%rbx, bucket_sz(%rip)
	call	nauty_zalloc
	movq	%rax, bucket(%rip)
	testq	%rax, %rax
	jne	.L226
.L228:
	movl	$.LC3, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L344:
	movq	bucket(%rip), %rdi
	call	free
	jmp	.L227
.L339:
	movq	48(%rsp), %rax
	jmp	.L230
.L337:
	movq	workperm(%rip), %rdi
	call	free
	jmp	.L225
	.cfi_endproc
.LFE26:
	.size	refine1, .-refine1
	.p2align 4
	.globl	cheapautom
	.type	cheapautom, @function
cheapautom:
.LFB27:
	.cfi_startproc
	xorl	%eax, %eax
	testl	%edx, %edx
	jne	.L345
	testl	%ecx, %ecx
	jle	.L352
	xorl	%r9d, %r9d
	movl	%ecx, %r8d
	jmp	.L350
	.p2align 4,,10
	.p2align 3
.L348:
	addl	$1, %edx
	cmpl	%edx, %ecx
	jle	.L355
.L350:
	movslq	%edx, %rax
	subl	$1, %r8d
	cmpl	(%rdi,%rax,4), %esi
	jge	.L348
	addl	$1, %edx
	movslq	%edx, %rax
	.p2align 4,,10
	.p2align 3
.L349:
	movl	%eax, %edx
	addq	$1, %rax
	cmpl	-4(%rdi,%rax,4), %esi
	jl	.L349
	addl	$1, %edx
	addl	$1, %r9d
	cmpl	%edx, %ecx
	jg	.L350
.L355:
	addl	$1, %r9d
	movl	$4, %eax
	cmpl	%eax, %r9d
	cmovl	%eax, %r9d
.L347:
	xorl	%eax, %eax
	cmpl	%r9d, %r8d
	setle	%al
.L345:
	ret
.L352:
	movl	%ecx, %r8d
	movl	$4, %r9d
	jmp	.L347
	.cfi_endproc
.LFE27:
	.size	cheapautom, .-cheapautom
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC4:
	.string	"Error: WORDSIZE mismatch in naugraph.c\n"
	.align 8
.LC5:
	.string	"Error: naugraph.c version mismatch\n"
	.text
	.p2align 4
	.globl	naugraph_check
	.type	naugraph_check, @function
naugraph_check:
.LFB31:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	cmpl	$64, %edi
	jne	.L360
	cmpl	$29299, %ecx
	jle	.L361
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 8
	ret
.L360:
	.cfi_restore_state
	movl	$.LC4, %edi
	movl	$39, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
.L361:
	movl	$.LC5, %edi
	movl	$35, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE31:
	.size	naugraph_check, .-naugraph_check
	.section	.rodata.str1.1
.LC6:
	.string	"bestcell"
	.text
	.p2align 4
	.globl	targetcell
	.type	targetcell, @function
targetcell:
.LFB29:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rsi, %r9
	movl	%ecx, %r15d
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movq	%rdx, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rdi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$120, %rsp
	.cfi_def_cfa_offset 176
	movl	176(%rsp), %eax
	movl	192(%rsp), %ebx
	testl	%eax, %eax
	js	.L363
	movslq	%eax, %rdx
	leaq	0(,%rdx,4), %rcx
	cmpl	%r15d, (%r14,%rdx,4)
	jg	.L440
.L363:
	cmpl	%r8d, %r15d
	jle	.L365
.L441:
	xorl	%eax, %eax
	testl	%ebx, %ebx
	jg	.L367
	jmp	.L362
	.p2align 4,,10
	.p2align 3
.L394:
	addl	$1, %eax
	addq	$4, %r14
	cmpl	%eax, %ebx
	je	.L400
.L367:
	cmpl	(%r14), %r15d
	jge	.L394
.L362:
	addq	$120, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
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
.L440:
	.cfi_restore_state
	testl	%eax, %eax
	je	.L400
	cmpl	%r15d, -4(%r14,%rcx)
	jle	.L362
	cmpl	%r8d, %r15d
	jg	.L441
.L365:
	movq	workperm_sz(%rip), %rax
	movslq	%ebx, %r12
	cmpq	%rax, %r12
	jbe	.L368
	testq	%rax, %rax
	jne	.L442
.L369:
	leaq	0(,%r12,4), %rdi
	movq	%r9, 8(%rsp)
	movq	%r12, workperm_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r9
	testq	%rax, %rax
	movq	%rax, workperm(%rip)
	je	.L372
.L368:
	movslq	184(%rsp), %rax
	movq	%rax, 8(%rsp)
	movq	%rax, %rdi
	movq	workset_sz(%rip), %rax
	cmpq	%rax, %rdi
	jbe	.L370
	testq	%rax, %rax
	jne	.L443
.L371:
	movq	8(%rsp), %rax
	movq	%r9, 16(%rsp)
	leaq	0(,%rax,8), %rdi
	movq	%rax, workset_sz(%rip)
	call	nauty_zalloc
	movq	16(%rsp), %r9
	testq	%rax, %rax
	movq	%rax, workset(%rip)
	je	.L372
.L370:
	leal	2(%rbx), %r12d
	movq	bucket_sz(%rip), %rax
	movslq	%r12d, %r12
	cmpq	%rax, %r12
	ja	.L373
.L376:
	movq	workperm(%rip), %rax
	xorl	%r12d, %r12d
	xorl	%edx, %edx
	movq	%rax, 48(%rsp)
	movq	%rax, %rsi
	testl	%ebx, %ebx
	jg	.L379
	jmp	.L380
	.p2align 4,,10
	.p2align 3
.L377:
	addl	$1, %edx
	cmpl	%edx, %ebx
	jle	.L444
.L379:
	movslq	%edx, %rax
	leaq	(%r14,%rax,4), %rax
	cmpl	(%rax), %r15d
	jge	.L377
	movl	%edx, (%rsi,%r12,4)
	leal	1(%r12), %ecx
	cmpl	(%rax), %r15d
	jge	.L398
	addl	$1, %edx
	movslq	%edx, %rax
	.p2align 4,,10
	.p2align 3
.L378:
	movl	%eax, %edx
	addq	$1, %rax
	cmpl	-4(%r14,%rax,4), %r15d
	jl	.L378
.L398:
	addl	$1, %edx
	movslq	%ecx, %r12
	cmpl	%edx, %ebx
	jg	.L379
.L444:
	movq	%r9, 56(%rsp)
	testl	%r12d, %r12d
	je	.L380
	leal	-1(%r12), %ecx
	movq	bucket(%rip), %r8
	movl	%r12d, %edx
	xorl	%esi, %esi
	movq	%rcx, %rax
	salq	$2, %rdx
	cltq
	movq	%r8, 80(%rsp)
	subq	%rcx, %rax
	leaq	(%r8,%rax,4), %rdi
	call	memset
	cmpl	$1, %r12d
	je	.L381
	movq	8(%rsp), %rax
	leal	-2(%r12), %edx
	movl	%r15d, 92(%rsp)
	movq	workset(%rip), %rbx
	movl	184(%rsp), %esi
	leaq	2(%rdx), %rcx
	salq	$3, %rax
	movq	%rcx, 64(%rsp)
	movq	56(%rsp), %r15
	movl	$1, %ecx
	leaq	(%rbx,%rax), %rdi
	movq	%rax, 104(%rsp)
	subl	$1, %esi
	movq	80(%rsp), %r8
	movq	%rdi, 72(%rsp)
	subq	%rax, %rdi
	movl	184(%rsp), %eax
	movq	%rdi, 96(%rsp)
	movl	$1, %edi
	subl	$2, %eax
	movl	%esi, 88(%rsp)
	cmpl	$-1, %eax
	cmovge	184(%rsp), %edi
	movq	%r14, 80(%rsp)
	movq	%rcx, %r14
	cmpl	$1, 184(%rsp)
	sete	%dl
	cmpl	$-1, %eax
	movl	%edi, 40(%rsp)
	setl	%al
	orl	%eax, %edx
	movslq	%esi, %rax
	movq	%rax, 24(%rsp)
	leaq	-8(%rbx,%rax,8), %r13
	movl	%edi, %eax
	andl	$-2, %edi
	shrl	%eax
	subl	%edi, %esi
	movb	%dl, 16(%rsp)
	leal	-1(%rax), %r12d
	movl	%edi, 36(%rsp)
	movl	%esi, 44(%rsp)
	notq	%r12
	salq	$4, %r12
	.p2align 4,,10
	.p2align 3
.L390:
	cmpq	72(%rsp), %rbx
	jnb	.L384
	movq	104(%rsp), %rdx
	movq	96(%rsp), %rdi
	xorl	%esi, %esi
	movq	%r8, 56(%rsp)
	call	memset
	movq	56(%rsp), %r8
.L384:
	movq	48(%rsp), %rax
	movq	80(%rsp), %rcx
	movl	92(%rsp), %r9d
	movslq	(%rax,%r14,4), %rsi
	.p2align 4,,10
	.p2align 3
.L383:
	movl	(%r15,%rsi,4), %edx
	addq	$1, %rsi
	movl	%edx, %eax
	andl	$63, %edx
	sarl	$6, %eax
	movq	bit(,%rdx,8), %rdx
	cltq
	orq	%rdx, (%rbx,%rax,8)
	cmpl	-4(%rcx,%rsi,4), %r9d
	jl	.L383
	movl	88(%rsp), %r9d
	movq	48(%rsp), %r10
	xorl	%r11d, %r11d
	.p2align 4,,10
	.p2align 3
.L389:
	movslq	(%r10,%r11,4), %rax
	movslq	(%r15,%rax,4), %rdx
	imulq	8(%rsp), %rdx
	leaq	0(,%rdx,8), %rax
	testl	%r9d, %r9d
	js	.L385
	cmpb	$0, 16(%rsp)
	jne	.L399
	addq	24(%rsp), %rdx
	pxor	%xmm3, %xmm3
	leaq	-8(%rbp,%rdx,8), %rcx
	movdqa	%xmm3, %xmm2
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L387:
	movdqu	(%rcx,%rdx), %xmm0
	movdqu	0(%r13,%rdx), %xmm1
	subq	$16, %rdx
	palignr	$8, %xmm0, %xmm0
	palignr	$8, %xmm1, %xmm1
	movdqa	%xmm0, %xmm4
	pandn	%xmm1, %xmm0
	pand	%xmm1, %xmm4
	por	%xmm0, %xmm3
	por	%xmm4, %xmm2
	cmpq	%rdx, %r12
	jne	.L387
	movdqa	%xmm3, %xmm0
	movl	40(%rsp), %edx
	psrldq	$8, %xmm0
	por	%xmm0, %xmm3
	movdqa	%xmm2, %xmm0
	psrldq	$8, %xmm0
	movq	%xmm3, %rdi
	por	%xmm0, %xmm2
	movq	%xmm2, %rsi
	cmpl	%edx, 36(%rsp)
	je	.L388
	movslq	44(%rsp), %rdx
.L386:
	addq	%rbp, %rax
	movq	(%rbx,%rdx,8), %rcx
	movq	(%rax,%rdx,8), %rax
	movq	%rax, %rdx
	notq	%rax
	andq	%rcx, %rdx
	andq	%rcx, %rax
	orq	%rdx, %rsi
	orq	%rax, %rdi
.L388:
	testq	%rsi, %rsi
	je	.L385
	testq	%rdi, %rdi
	je	.L385
	addl	$1, (%r8,%r11,4)
	addl	$1, (%r8,%r14,4)
.L385:
	addq	$1, %r11
	cmpq	%r14, %r11
	jne	.L389
	leaq	1(%r11), %r14
	cmpq	64(%rsp), %r14
	jne	.L390
	movl	(%r8), %ecx
	movq	64(%rsp), %rdi
	movl	$1, %eax
	xorl	%esi, %esi
	.p2align 4,,10
	.p2align 3
.L393:
	movl	(%r8,%rax,4), %edx
	cmpl	%edx, %ecx
	jge	.L392
	movl	%edx, %ecx
	movslq	%eax, %rsi
.L392:
	addq	$1, %rax
	cmpq	%rdi, %rax
	jne	.L393
	movq	48(%rsp), %rax
	leaq	(%rax,%rsi,4), %rax
	movq	%rax, 48(%rsp)
.L381:
	movq	48(%rsp), %rax
	movl	(%rax), %eax
	addq	$120, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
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
.L400:
	.cfi_restore_state
	addq	$120, %rsp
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
.L373:
	.cfi_restore_state
	testq	%rax, %rax
	jne	.L445
.L375:
	leaq	0(,%r12,4), %rdi
	movq	%r9, 16(%rsp)
	movq	%r12, bucket_sz(%rip)
	call	nauty_zalloc
	movq	16(%rsp), %r9
	testq	%rax, %rax
	movq	%rax, bucket(%rip)
	jne	.L376
.L372:
	movl	$.LC6, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L380:
	movl	%ebx, %eax
	jmp	.L362
	.p2align 4,,10
	.p2align 3
.L399:
	movslq	%r9d, %rdx
	xorl	%edi, %edi
	xorl	%esi, %esi
	jmp	.L386
.L445:
	movq	bucket(%rip), %rdi
	movq	%r9, 16(%rsp)
	call	free
	movq	16(%rsp), %r9
	jmp	.L375
.L442:
	movq	workperm(%rip), %rdi
	movq	%r9, 8(%rsp)
	call	free
	movq	8(%rsp), %r9
	jmp	.L369
.L443:
	movq	workset(%rip), %rdi
	movq	%r9, 16(%rsp)
	call	free
	movq	16(%rsp), %r9
	jmp	.L371
	.cfi_endproc
.LFE29:
	.size	targetcell, .-targetcell
	.section	.rodata.str1.8
	.align 8
.LC7:
	.string	"Error: densenauty() needs standard options block\n"
	.section	.rodata.str1.1
.LC8:
	.string	"densenauty malloc"
	.text
	.p2align 4
	.globl	densenauty
	.type	densenauty, @function
densenauty:
.LFB30:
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
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	movl	104(%rsp), %ebx
	cmpq	$dispatch_graph, 104(%r8)
	jne	.L463
	movl	4(%r8), %ebp
	movq	%rdi, %r13
	movq	%rsi, %r14
	movq	%rdx, %r15
	movq	%r8, %r12
	testl	%ebp, %ebp
	jne	.L448
	testl	%ebx, %ebx
	jle	.L448
	movslq	96(%rsp), %rdi
	xorl	%r8d, %r8d
	movq	%r13, %r10
	movabsq	$-9223372036854775808, %rax
	salq	$3, %rdi
	cmpl	$1, 96(%rsp)
	je	.L449
	jmp	.L464
	.p2align 4,,10
	.p2align 3
.L465:
	addl	$1, %r8d
	addq	%rdi, %r10
	cmpl	%r8d, %ebx
	je	.L448
	movl	%r8d, %eax
	andl	$63, %eax
	movq	bit(,%rax,8), %rax
.L449:
	movl	%r8d, %edx
	sarl	$6, %edx
	movslq	%edx, %rdx
	andq	(%r10,%rdx,8), %rax
	je	.L465
.L450:
	movl	$1, 4(%r12)
.L448:
	imull	$1000, 96(%rsp), %edx
	movq	dnwork_sz(%rip), %rdi
	movslq	%edx, %rax
	cmpq	%rdi, %rax
	jbe	.L452
	testq	%rdi, %rdi
	jne	.L466
.L453:
	leaq	0(,%rax,8), %rdi
	movq	%r9, 16(%rsp)
	movq	%rcx, 8(%rsp)
	movl	%edx, 4(%rsp)
	movq	%rax, dnwork_sz(%rip)
	call	nauty_zalloc
	movl	4(%rsp), %edx
	movq	8(%rsp), %rcx
	testq	%rax, %rax
	movq	%rax, dnwork(%rip)
	movq	16(%rsp), %r9
	je	.L467
.L454:
	pushq	112(%rsp)
	.cfi_def_cfa_offset 104
	movq	%rcx, %r8
	movq	%r13, %rdi
	xorl	%ecx, %ecx
	pushq	%rbx
	.cfi_def_cfa_offset 112
	movl	112(%rsp), %esi
	pushq	%rsi
	.cfi_def_cfa_offset 120
	movq	%r14, %rsi
	pushq	%rdx
	.cfi_def_cfa_offset 128
	movq	%r15, %rdx
	pushq	%rax
	.cfi_def_cfa_offset 136
	pushq	%r9
	.cfi_def_cfa_offset 144
	movq	%r12, %r9
	call	nauty
	movl	%ebp, 4(%r12)
	addq	$88, %rsp
	.cfi_def_cfa_offset 56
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
	.p2align 4,,10
	.p2align 3
.L466:
	.cfi_def_cfa_offset 96
	movq	dnwork(%rip), %rdi
	movq	%r9, 24(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	movl	%edx, 4(%rsp)
	call	free
	movq	24(%rsp), %r9
	movq	16(%rsp), %rcx
	movq	8(%rsp), %rax
	movl	4(%rsp), %edx
	jmp	.L453
	.p2align 4,,10
	.p2align 3
.L452:
	movq	dnwork(%rip), %rax
	jmp	.L454
	.p2align 4,,10
	.p2align 3
.L464:
	movq	%r13, %r8
	xorl	%edx, %edx
	jmp	.L451
	.p2align 4,,10
	.p2align 3
.L468:
	addl	$1, %edx
	addq	%rdi, %r8
	cmpl	%edx, %ebx
	je	.L448
	movl	%edx, %eax
	andl	$63, %eax
	movq	bit(,%rax,8), %rax
.L451:
	movl	%edx, %r10d
	sarl	$6, %r10d
	movslq	%r10d, %r10
	andq	(%r8,%r10,8), %rax
	je	.L468
	jmp	.L450
.L467:
	movl	$.LC8, %edi
	call	alloc_error
.L463:
	movl	$.LC7, %edi
	movl	$49, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE30:
	.size	densenauty, .-densenauty
	.local	dnwork_sz
	.comm	dnwork_sz,8,8
	.local	dnwork
	.comm	dnwork,8,8
	.local	bucket_sz
	.comm	bucket_sz,8,8
	.local	bucket
	.comm	bucket,8,8
	.local	workperm_sz
	.comm	workperm_sz,8,8
	.local	workperm
	.comm	workperm,8,8
	.local	workset_sz
	.comm	workset_sz,8,8
	.local	workset
	.comm	workset,8,8
	.globl	dispatch_graph
	.data
	.align 32
	.type	dispatch_graph, @object
	.size	dispatch_graph, 88
dispatch_graph:
	.quad	t3_isautom
	.quad	testcanlab
	.quad	updatecan
	.quad	t3_refa
	.quad	refine1
	.quad	t3_cheapautom
	.quad	t3_targetcell
	.quad	naugraph_freedyn
	.quad	naugraph_check
	.quad	0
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
