	.file	"nautil.c"
	.text
	.p2align 4
	.type	sortparallel, @function
sortparallel:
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
	subq	$608, %rsp
	.cfi_def_cfa_offset 664
	movq	%rdi, -48(%rsp)
	movq	%rsi, -104(%rsp)
	movl	%edx, -108(%rsp)
	cmpl	$1, %edx
	je	.L1
	movq	%rdi, -40(%rsp)
	movq	%rdi, %r15
	movl	%edx, -32(%rsp)
	movl	$1, -80(%rsp)
	.p2align 4,,10
	.p2align 3
.L58:
	movl	-80(%rsp), %eax
	movq	-104(%rsp), %r10
	subl	$1, %eax
	movl	%eax, -76(%rsp)
	movq	%r15, %rax
	subq	-48(%rsp), %rax
	addq	%rax, %r10
	cmpl	$10, -108(%rsp)
	movq	%rax, -88(%rsp)
	jle	.L115
	movslq	-108(%rsp), %rcx
	movl	(%r15), %edx
	movl	%ecx, %eax
	leaq	0(,%rcx,4), %r9
	movq	%rcx, -64(%rsp)
	movq	%rcx, %rdi
	sarl	%eax
	leaq	-4(%r9), %rsi
	cltq
	leaq	(%r15,%rsi), %rcx
	leaq	0(,%rax,4), %r11
	movl	(%rcx), %r8d
	movl	(%r15,%rax,4), %eax
	cmpl	$319, %edi
	jg	.L9
	cmpl	%eax, %edx
	jg	.L10
	cmpl	%r8d, %edx
	cmovl	%r8d, %edx
	cmpl	%r8d, %eax
	cmovle	%eax, %edx
.L11:
	cmpq	%rcx, %r15
	jbe	.L19
	movl	$0, -112(%rsp)
	movq	%r10, %r8
	movq	%r15, %rdi
	xorl	%r13d, %r13d
	.p2align 4,,10
	.p2align 3
.L20:
	movl	-108(%rsp), %ebx
	subq	%r15, %rcx
	sarq	$2, %rcx
	leal	-1(%rbx), %eax
	subl	%ecx, %eax
	cmpl	%r13d, %eax
	cmovg	%r13d, %eax
	movl	%eax, %ecx
	movl	%ebx, %eax
	subl	%ecx, %eax
	cltq
	salq	$2, %rax
	leaq	(%r15,%rax), %r11
	addq	%r10, %rax
	testl	%ecx, %ecx
	jle	.L32
	movq	-64(%rsp), %rbx
	movslq	%ecx, %r14
	subq	%r14, %rbx
	leaq	16(,%rbx,4), %rsi
	movq	%rbx, -64(%rsp)
	movq	-88(%rsp), %rbx
	leaq	(%r15,%rsi), %rbp
	subq	$16, %rsi
	leaq	(%rbx,%rsi), %r10
	movq	-104(%rsp), %rbx
	addq	%r15, %rsi
	leaq	(%rbx,%r10), %r9
	leaq	16(%rbx,%r10), %r12
	leaq	16(%r8), %r10
	leaq	16(%rdi), %rbx
	movq	%r10, -72(%rsp)
	leaq	15(%rdi), %r10
	subq	%r8, %r10
	movq	%rbx, -96(%rsp)
	cmpq	$30, %r10
	seta	%r10b
	cmpl	$1, %ecx
	setne	%bl
	andl	%ebx, %r10d
	cmpq	%rsi, -96(%rsp)
	setbe	%bl
	cmpq	%rbp, %rdi
	setnb	-56(%rsp)
	orb	-56(%rsp), %bl
	andl	%r10d, %ebx
	cmpq	%rsi, -72(%rsp)
	setbe	%r10b
	cmpq	%rbp, %r8
	setnb	-56(%rsp)
	orb	-56(%rsp), %r10b
	andl	%ebx, %r10d
	cmpq	%r12, %rsi
	setnb	%bl
	cmpq	%rbp, %r9
	setnb	%bpl
	orl	%ebp, %ebx
	andl	%r10d, %ebx
	cmpq	%r12, %rdi
	setnb	%r10b
	cmpq	%r9, -96(%rsp)
	setbe	%bpl
	orl	%ebp, %r10d
	testb	%r10b, %bl
	je	.L44
	cmpq	%r9, -72(%rsp)
	setbe	%r10b
	cmpq	%r12, %r8
	setnb	%bl
	orb	%r10b, %bl
	je	.L44
	movl	%ecx, %r10d
	cmpl	$3, %ecx
	jle	.L75
	movl	%ecx, %ebx
	movd	%edx, %xmm7
	xorl	%r10d, %r10d
	shrl	$2, %ebx
	pshufd	$0, %xmm7, %xmm1
	salq	$4, %rbx
	.p2align 4,,10
	.p2align 3
.L46:
	movdqu	(%rdi,%r10), %xmm4
	movups	%xmm4, (%rsi,%r10)
	movups	%xmm1, (%rdi,%r10)
	movdqu	(%r8,%r10), %xmm0
	movdqu	(%r9,%r10), %xmm5
	movups	%xmm5, (%r8,%r10)
	movups	%xmm0, (%r9,%r10)
	addq	$16, %r10
	cmpq	%r10, %rbx
	jne	.L46
	movl	%ecx, %ebp
	andl	$-4, %ebp
	movl	%ebp, %ebx
	leaq	0(,%rbx,4), %rsi
	leaq	(%r8,%rsi), %r9
	addq	%rsi, %rax
	addq	%rsi, %r11
	addq	%rdi, %rsi
	cmpl	%ecx, %ebp
	je	.L32
	subl	%ebp, %ecx
	movl	%ecx, %r10d
	cmpl	$1, %ecx
	je	.L48
.L45:
	leaq	0(,%rbx,4), %rcx
	movq	-88(%rsp), %r14
	addq	-64(%rsp), %rbx
	movd	%edx, %xmm7
	addq	%rcx, %rdi
	pshufd	$0xe0, %xmm7, %xmm0
	addq	%r8, %rcx
	movq	(%rdi), %rbp
	leaq	(%r14,%rbx,4), %r8
	addq	-104(%rsp), %r8
	movq	%rbp, (%r15,%rbx,4)
	movq	%xmm0, (%rdi)
	movq	(%rcx), %rdi
	movq	(%r8), %rbx
	movq	%rbx, (%rcx)
	movq	%rdi, (%r8)
	movl	%r10d, %edi
	andl	$-2, %edi
	movl	%edi, %ecx
	salq	$2, %rcx
	addq	%rcx, %r9
	addq	%rcx, %rax
	addq	%rcx, %r11
	addq	%rcx, %rsi
	cmpl	%r10d, %edi
	je	.L32
.L48:
	movl	(%rsi), %ecx
	movl	%ecx, (%r11)
	movl	%edx, (%rsi)
	movl	(%r9), %edx
	movl	(%rax), %ecx
	movl	%ecx, (%r9)
	movl	%edx, (%rax)
.L32:
	cmpl	-112(%rsp), %r13d
	jge	.L116
	movl	-112(%rsp), %edi
	cmpl	$1, %edi
	jle	.L52
	movslq	-76(%rsp), %rax
	salq	$4, %rax
	movl	%edi, -32(%rsp,%rax)
	cmpl	$1, %r13d
	jle	.L113
.L53:
	movslq	-80(%rsp), %rax
	movl	-108(%rsp), %edx
	movl	%r13d, -108(%rsp)
	movq	%rax, %rcx
	subl	%r13d, %edx
	salq	$4, %rax
	leal	1(%rcx), %edi
	movslq	%edx, %rdx
	movl	%r13d, -32(%rsp,%rax)
	movl	%edi, -80(%rsp)
	leaq	(%r15,%rdx,4), %rdx
	movq	%rdx, -40(%rsp,%rax)
	movslq	%ecx, %rax
.L59:
	salq	$4, %rax
	movq	-40(%rsp,%rax), %r15
	jmp	.L58
.L19:
	addq	%r10, %rsi
	movq	%r15, %rbx
	leaq	4(%r10), %rbp
	movq	%rcx, %r9
	movq	%r15, %r12
	movq	%rsi, %r11
	movq	%r10, %r13
	.p2align 4,,10
	.p2align 3
.L22:
	leaq	-4(%rbp), %r8
	movq	%rbx, %rdi
	cmpl	%edx, (%rbx)
	jle	.L24
	cmpq	%rbx, %r9
	jnb	.L25
	jmp	.L117
	.p2align 4,,10
	.p2align 3
.L27:
	jne	.L26
	movl	(%rcx), %eax
	subq	$4, %r11
	subq	$4, %rcx
	movl	%eax, (%r9)
	movl	%edx, 4(%rcx)
	movl	4(%r11), %r14d
	movl	(%rsi), %eax
	movl	%r14d, (%rsi)
	movl	%eax, 4(%r11)
.L26:
	subq	$4, %r9
	subq	$4, %rsi
	cmpq	%rbx, %r9
	jb	.L112
.L25:
	movl	(%r9), %eax
	cmpl	%edx, %eax
	jge	.L27
	cmpq	%rbx, %r9
	jb	.L112
	movl	(%rbx), %edi
	movl	%eax, (%rbx)
	movq	%rbp, %r8
	subq	$4, %r9
	subq	$4, %rsi
	movl	%edi, 4(%r9)
	movl	4(%rsi), %edi
	movl	-4(%rbp), %eax
	movl	%edi, -4(%rbp)
	movl	%eax, 4(%rsi)
	leaq	4(%rbx), %rax
	movq	%rax, %rdi
.L29:
	movq	%rax, %rbx
	addq	$4, %rbp
	cmpq	%r9, %rax
	jbe	.L22
	movq	%rax, %rsi
	movq	%rcx, %r11
	subq	%r12, %rsi
	subq	%r15, %r12
	sarq	$2, %rsi
	sarq	$2, %r12
	cmpl	%r12d, %esi
	movl	%esi, -112(%rsp)
	cmovg	%r12d, %esi
	subq	%r9, %r11
	movq	%r8, %r9
	sarq	$2, %r11
	movl	%r11d, %r13d
	movslq	%esi, %r11
	leaq	0(,%r11,4), %rbx
	subq	%rbx, %rax
	subq	%rbx, %r9
.L23:
	testl	%esi, %esi
	jle	.L20
	movq	-104(%rsp), %rbx
	movq	-88(%rsp), %r14
	leaq	16(%rbx,%r14), %rbp
	leaq	16(%r15), %rbx
	cmpq	%rbx, %r10
	leaq	15(%r15), %r14
	setnb	%bl
	cmpq	%rbp, %r15
	setnb	%r12b
	orl	%ebx, %r12d
	cmpl	$1, %esi
	setne	%bl
	andl	%ebx, %r12d
	leaq	16(%rax), %rbx
	cmpq	%rbx, %r10
	setnb	%bl
	cmpq	%rbp, %rax
	setnb	-96(%rsp)
	orb	-96(%rsp), %bl
	andl	%r12d, %ebx
	leaq	16(%r9), %r12
	cmpq	%r12, %r10
	setnb	%r12b
	cmpq	%rbp, %r9
	setnb	%bpl
	orl	%ebp, %r12d
	andl	%ebx, %r12d
	movq	%r14, %rbx
	subq	%rax, %rbx
	cmpq	$30, %rbx
	seta	%bl
	subq	%r9, %r14
	andl	%r12d, %ebx
	cmpq	$30, %r14
	seta	%bpl
	testb	%bpl, %bl
	je	.L33
	leaq	15(%rax), %rbx
	subq	%r9, %rbx
	cmpq	$30, %rbx
	jbe	.L33
	movl	%esi, -72(%rsp)
	cmpl	$3, %esi
	jle	.L74
	movl	%esi, %ebx
	movd	%edx, %xmm6
	xorl	%r11d, %r11d
	shrl	$2, %ebx
	pshufd	$0, %xmm6, %xmm1
	salq	$4, %rbx
	.p2align 4,,10
	.p2align 3
.L35:
	movdqu	(%rax,%r11), %xmm2
	movups	%xmm2, (%r15,%r11)
	movups	%xmm1, (%rax,%r11)
	movdqu	(%r10,%r11), %xmm0
	movdqu	(%r9,%r11), %xmm3
	movups	%xmm3, (%r10,%r11)
	movups	%xmm0, (%r9,%r11)
	addq	$16, %r11
	cmpq	%r11, %rbx
	jne	.L35
	movl	%esi, %r14d
	andl	$-4, %r14d
	movl	%r14d, %ebx
	leaq	0(,%rbx,4), %r12
	movq	%rbx, -56(%rsp)
	leaq	(%r9,%r12), %r11
	leaq	(%r10,%r12), %rbx
	leaq	(%rax,%r12), %rbp
	addq	%r15, %r12
	movq	%r12, -96(%rsp)
	cmpl	%r14d, %esi
	je	.L20
	subl	%r14d, %esi
	movl	%esi, -72(%rsp)
	cmpl	$1, %esi
	je	.L38
.L34:
	movq	-56(%rsp), %r12
	movq	-88(%rsp), %r14
	movd	%edx, %xmm6
	pshufd	$0xe0, %xmm6, %xmm0
	movq	%r12, %rsi
	salq	$2, %rsi
	addq	%rsi, %rax
	addq	%rsi, %r14
	addq	%r9, %rsi
	addq	-104(%rsp), %r14
	movq	(%rax), %r9
	movq	%r9, (%r15,%r12,4)
	movq	%xmm0, (%rax)
	movq	(%rsi), %r9
	movq	(%r14), %rax
	movq	%r9, (%r14)
	movl	-72(%rsp), %r14d
	movq	%rax, (%rsi)
	movl	%r14d, %esi
	andl	$-2, %esi
	movl	%esi, %eax
	salq	$2, %rax
	addq	%rax, -96(%rsp)
	addq	%rax, %rbx
	addq	%rax, %r11
	addq	%rax, %rbp
	cmpl	%r14d, %esi
	je	.L20
.L38:
	movl	0(%rbp), %eax
	movq	-96(%rsp), %rsi
	movl	%eax, (%rsi)
	movl	%edx, 0(%rbp)
	movl	(%rbx), %eax
	movl	(%r11), %esi
	movl	%esi, (%rbx)
	movl	%eax, (%r11)
	jmp	.L20
	.p2align 4,,10
	.p2align 3
.L24:
	jne	.L21
	movl	(%r12), %eax
	addq	$4, %r13
	addq	$4, %r12
	movl	%eax, (%rbx)
	movl	%edx, -4(%r12)
	movl	-4(%r13), %eax
	movl	-4(%rbp), %edi
	movl	%edi, -4(%r13)
	movl	%eax, -4(%rbp)
.L21:
	leaq	4(%rbx), %rax
	movq	%rbp, %r8
	movq	%rax, %rdi
	jmp	.L29
.L116:
	cmpl	$1, %r13d
	jle	.L56
	movl	-108(%rsp), %edx
	movslq	-76(%rsp), %rax
	subl	%r13d, %edx
	salq	$4, %rax
	cmpl	$1, -112(%rsp)
	movslq	%edx, %rdx
	movl	%r13d, -32(%rsp,%rax)
	leaq	(%r15,%rdx,4), %rdx
	movq	%rdx, -40(%rsp,%rax)
	jle	.L113
.L57:
	movslq	-80(%rsp), %rax
	movl	-112(%rsp), %ecx
	movq	%rax, %rdi
	salq	$4, %rax
	movl	%ecx, -108(%rsp)
	movl	%ecx, -32(%rsp,%rax)
	leal	1(%rdi), %ecx
	movq	%r15, -40(%rsp,%rax)
	movslq	%edi, %rax
	movl	%ecx, -80(%rsp)
	jmp	.L59
.L9:
	movl	4(%r15), %edi
	movl	8(%r15), %ebx
	cmpl	%edx, %edi
	jl	.L12
	cmpl	%edx, %ebx
	cmovge	%ebx, %edx
	cmpl	%ebx, %edi
	cmovg	%edx, %edi
.L13:
	movl	-4(%r15,%r11), %edx
	movl	4(%r15,%r11), %r11d
	cmpl	%eax, %edx
	jg	.L14
	cmpl	%r11d, %edx
	cmovl	%r11d, %edx
	cmpl	%eax, %r11d
	cmovge	%eax, %edx
.L15:
	movl	-12(%r15,%r9), %eax
	movl	-8(%r15,%r9), %r9d
	cmpl	%r9d, %eax
	jg	.L16
	cmpl	%r8d, %eax
	cmovl	%r8d, %eax
	cmpl	%r8d, %r9d
	cmovle	%r9d, %eax
.L17:
	cmpl	%edx, %edi
	jg	.L18
	cmpl	%eax, %edi
	cmovl	%eax, %edi
	cmpl	%eax, %edx
	cmovg	%edi, %edx
	jmp	.L11
.L115:
	movl	-108(%rsp), %eax
	cmpl	$1, %eax
	jle	.L4
	subl	$1, %eax
	movq	%r15, %r11
	movq	%r10, %r9
	xorl	%ecx, %ecx
	movl	%eax, %r12d
	.p2align 4,,10
	.p2align 3
.L8:
	movq	%r11, %rax
	movq	%r9, %rdx
	addq	$4, %r11
	addq	$4, %r9
	movl	4(%rax), %esi
	movl	(%rax), %ebx
	movq	%r11, %r8
	movq	%r9, %rdi
	movl	4(%rdx), %ebp
	cmpl	%esi, %ebx
	jle	.L5
	movl	%ebx, 4(%rax)
	movl	(%rdx), %edi
	movl	%edi, 4(%rdx)
	testl	%ecx, %ecx
	je	.L68
	movl	-4(%rax), %edi
	cmpl	%edi, %esi
	jge	.L61
	movl	%edi, (%rax)
	movl	-4(%rdx), %edi
	movl	%edi, (%rdx)
	cmpl	$1, %ecx
	je	.L68
	movl	-8(%rax), %ebx
	leaq	-4(%rax), %r8
	leaq	-4(%rdx), %rdi
	cmpl	%esi, %ebx
	jle	.L5
	movl	%ebx, -4(%rax)
	movl	-8(%rdx), %edi
	movl	%edi, -4(%rdx)
	cmpl	$2, %ecx
	je	.L68
	movl	-12(%rax), %ebx
	leaq	-8(%rax), %r8
	leaq	-8(%rdx), %rdi
	cmpl	%esi, %ebx
	jle	.L5
	movl	%ebx, -8(%rax)
	movl	-12(%rdx), %edi
	movl	%edi, -8(%rdx)
	cmpl	$3, %ecx
	je	.L68
	movl	-16(%rax), %ebx
	leaq	-12(%rax), %r8
	leaq	-12(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L5
	movl	%ebx, -12(%rax)
	movl	-16(%rdx), %edi
	movl	%edi, -12(%rdx)
	cmpl	$4, %ecx
	je	.L68
	movl	-20(%rax), %ebx
	leaq	-16(%rax), %r8
	leaq	-16(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L5
	movl	%ebx, -16(%rax)
	movl	-20(%rdx), %edi
	movl	%edi, -16(%rdx)
	cmpl	$5, %ecx
	je	.L68
	movl	-24(%rax), %ebx
	leaq	-20(%rax), %r8
	leaq	-20(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L5
	movl	%ebx, -20(%rax)
	movl	-24(%rdx), %edi
	movl	%edi, -20(%rdx)
	cmpl	$6, %ecx
	je	.L68
	movl	-28(%rax), %ebx
	leaq	-24(%rax), %r8
	leaq	-24(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L5
	movl	%ebx, -24(%rax)
	movl	-28(%rdx), %edi
	movl	%edi, -24(%rdx)
	cmpl	$7, %ecx
	je	.L68
	movl	-32(%rax), %ebx
	leaq	-28(%rax), %r8
	leaq	-28(%rdx), %rdi
	cmpl	%esi, %ebx
	jle	.L5
	movl	%ebx, -28(%rax)
	movl	-32(%rdx), %eax
	movq	%r10, %rdi
	movq	%r15, %r8
	movl	%eax, -28(%rdx)
.L5:
	addl	$1, %ecx
	movl	%esi, (%r8)
	movl	%ebp, (%rdi)
	cmpl	%ecx, %r12d
	jne	.L8
.L4:
	movl	-76(%rsp), %eax
	testl	%eax, %eax
	je	.L1
.L54:
	movl	-76(%rsp), %edi
	leal	-1(%rdi), %eax
	movl	%edi, -80(%rsp)
	cltq
	movq	%rax, %rdx
	salq	$4, %rdx
	movl	-32(%rsp,%rdx), %ecx
	movl	%ecx, -108(%rsp)
	jmp	.L59
	.p2align 4,,10
	.p2align 3
.L68:
	movq	%r10, %rdi
	movq	%r15, %r8
	jmp	.L5
.L10:
	cmpl	%r8d, %eax
	cmovl	%r8d, %eax
	cmpl	%r8d, %edx
	cmovg	%eax, %edx
	jmp	.L11
.L18:
	cmpl	%eax, %edx
	cmovl	%eax, %edx
	cmpl	%eax, %edi
	cmovle	%edi, %edx
	jmp	.L11
.L16:
	cmpl	%r8d, %r9d
	cmovl	%r8d, %r9d
	cmpl	%r8d, %eax
	cmovg	%r9d, %eax
	jmp	.L17
.L14:
	cmpl	%eax, %r11d
	cmovge	%r11d, %eax
	cmpl	%r11d, %edx
	cmovg	%eax, %edx
	jmp	.L15
.L12:
	cmpl	%ebx, %edi
	cmovl	%ebx, %edi
	cmpl	%edx, %ebx
	cmovge	%edx, %edi
	jmp	.L13
.L113:
	movl	-80(%rsp), %eax
	movl	%eax, -76(%rsp)
	jmp	.L54
.L56:
	cmpl	$1, -112(%rsp)
	jle	.L4
	movl	-76(%rsp), %eax
	movl	%eax, -80(%rsp)
	jmp	.L57
.L52:
	cmpl	$1, %r13d
	jle	.L4
	movl	-76(%rsp), %eax
	movl	%eax, -80(%rsp)
	jmp	.L53
.L61:
	movq	%rdx, %rdi
	movq	%rax, %r8
	jmp	.L5
.L1:
	addq	$608, %rsp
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
.L44:
	.cfi_restore_state
	xorl	%ecx, %ecx
	.p2align 4,,10
	.p2align 3
.L50:
	movl	(%rdi,%rcx,4), %esi
	movl	%esi, (%r11,%rcx,4)
	movl	%edx, (%rdi,%rcx,4)
	movl	(%r8,%rcx,4), %esi
	movl	(%rax,%rcx,4), %r9d
	movl	%r9d, (%r8,%rcx,4)
	movl	%esi, (%rax,%rcx,4)
	addq	$1, %rcx
	cmpq	%rcx, %r14
	jne	.L50
	jmp	.L32
.L33:
	xorl	%esi, %esi
	.p2align 4,,10
	.p2align 3
.L40:
	movl	(%rax,%rsi,4), %ebx
	movl	%ebx, (%r15,%rsi,4)
	movl	%edx, (%rax,%rsi,4)
	movl	(%r10,%rsi,4), %ebx
	movl	(%r9,%rsi,4), %ebp
	movl	%ebp, (%r10,%rsi,4)
	movl	%ebx, (%r9,%rsi,4)
	addq	$1, %rsi
	cmpq	%rsi, %r11
	jne	.L40
	jmp	.L20
.L75:
	movq	%r8, %r9
	movq	%rdi, %rsi
	xorl	%ebx, %ebx
	jmp	.L45
.L74:
	movq	%r15, -96(%rsp)
	movq	%rax, %rbp
	movq	%r9, %r11
	movq	%r10, %rbx
	movq	$0, -56(%rsp)
	jmp	.L34
.L112:
	movq	%rbx, %rsi
	movq	%r12, %rax
	subq	%r12, %rsi
	subq	%r15, %rax
	sarq	$2, %rsi
	sarq	$2, %rax
	cmpl	%eax, %esi
	movl	%esi, -112(%rsp)
	cmovg	%eax, %esi
	movq	%rcx, %rax
	subq	%r9, %rax
	movq	%r8, %r9
	sarq	$2, %rax
	movslq	%esi, %r11
	leaq	0(,%r11,4), %rbp
	movl	%eax, %r13d
	movq	%rbx, %rax
	subq	%rbp, %rax
	subq	%rbp, %r9
	jmp	.L23
.L117:
	movq	%rbx, %rsi
	movq	%r12, %rax
	subq	%r12, %rsi
	subq	%r15, %rax
	sarq	$2, %rsi
	sarq	$2, %rax
	cmpl	%eax, %esi
	movl	%esi, -112(%rsp)
	cmovg	%eax, %esi
	movq	%rcx, %rax
	subq	%r9, %rax
	movq	%r8, %r9
	sarq	$2, %rax
	movslq	%esi, %r11
	leaq	0(,%r11,4), %rbx
	movl	%eax, %r13d
	movq	%rdi, %rax
	subq	%rbx, %rax
	subq	%rbx, %r9
	jmp	.L23
	.cfi_endproc
.LFE30:
	.size	sortparallel, .-sortparallel
	.p2align 4
	.globl	nextelement
	.type	nextelement, @function
nextelement:
.LFB22:
	.cfi_startproc
	movq	%rdi, %r8
	movl	%edx, %ecx
	cmpl	$1, %esi
	je	.L132
	testl	%edx, %edx
	js	.L133
	movabsq	$9223372036854775807, %rdi
	movl	%edx, %eax
	sarl	$6, %eax
	shrq	%cl, %rdi
	movslq	%eax, %rdx
	andq	(%r8,%rdx,8), %rdi
	jne	.L134
	leal	1(%rax), %edx
	cmpl	%edx, %esi
	je	.L131
.L124:
	movslq	%edx, %rdx
	jmp	.L126
	.p2align 4,,10
	.p2align 3
.L127:
	addq	$1, %rdx
	cmpl	%edx, %esi
	je	.L131
.L126:
	movq	(%r8,%rdx,8), %rdi
	movl	%edx, %eax
	testq	%rdi, %rdi
	je	.L127
	sall	$6, %eax
.L123:
	bsrq	%rdi, %rdi
	xorq	$63, %rdi
	addl	%edi, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L133:
	movq	(%rdi), %rdi
	testq	%rdi, %rdi
	jne	.L129
	movl	$1, %edx
	jmp	.L124
	.p2align 4,,10
	.p2align 3
.L132:
	movq	(%rdi), %rax
	testl	%edx, %edx
	js	.L120
	movabsq	$9223372036854775807, %rdx
	shrq	%cl, %rdx
	andq	%rdx, %rax
.L120:
	testq	%rax, %rax
	je	.L131
	bsrq	%rax, %rax
	xorl	$63, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L131:
	movl	$-1, %eax
	ret
.L134:
	movl	%ecx, %eax
	andl	$-64, %eax
	jmp	.L123
.L129:
	xorl	%eax, %eax
	jmp	.L123
	.cfi_endproc
.LFE22:
	.size	nextelement, .-nextelement
	.p2align 4
	.globl	permset
	.type	permset, @function
permset:
.LFB23:
	.cfi_startproc
	pushq	%r14
	.cfi_def_cfa_offset 16
	.cfi_offset 14, -16
	pushq	%r13
	.cfi_def_cfa_offset 24
	.cfi_offset 13, -24
	pushq	%r12
	.cfi_def_cfa_offset 32
	.cfi_offset 12, -32
	movq	%rdi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 40
	.cfi_offset 6, -40
	movq	%rcx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 48
	.cfi_offset 3, -48
	movq	%rsi, %rbx
	cmpl	$1, %edx
	je	.L157
	movslq	%edx, %r13
	movl	%edx, %r14d
	leaq	0(,%r13,8), %rdx
	leaq	(%rsi,%rdx), %rdi
	cmpq	%rdi, %rsi
	jnb	.L143
	subq	%rdx, %rdi
	xorl	%esi, %esi
	call	memset
.L143:
	xorl	%r9d, %r9d
	testl	%r14d, %r14d
	jle	.L135
	.p2align 4,,10
	.p2align 3
.L145:
	movq	(%r12,%r9,8), %rdx
	movl	%r9d, %r8d
	sall	$6, %r8d
	testq	%rdx, %rdx
	je	.L147
	.p2align 4,,10
	.p2align 3
.L146:
	bsrq	%rdx, %rax
	movq	%rdx, %rdi
	xorq	$63, %rax
	movslq	%eax, %rcx
	addl	%r8d, %eax
	cltq
	movq	bit(,%rcx,8), %rsi
	movl	0(%rbp,%rax,4), %ecx
	xorq	%rsi, %rdx
	movl	%ecx, %eax
	andl	$63, %ecx
	sarl	$6, %eax
	movq	bit(,%rcx,8), %rcx
	cltq
	orq	%rcx, (%rbx,%rax,8)
	cmpq	%rdi, %rsi
	jne	.L146
.L147:
	addq	$1, %r9
	cmpq	%r13, %r9
	jne	.L145
.L135:
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 40
	popq	%rbp
	.cfi_def_cfa_offset 32
	popq	%r12
	.cfi_def_cfa_offset 24
	popq	%r13
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	ret
.L157:
	.cfi_restore_state
	movq	$0, (%rsi)
	movq	(%rdi), %rdx
	xorl	%esi, %esi
	testq	%rdx, %rdx
	je	.L135
	.p2align 4,,10
	.p2align 3
.L137:
	bsrq	%rdx, %rax
	movq	%rdx, %rdi
	xorq	$63, %rax
	cltq
	movq	bit(,%rax,8), %rcx
	movslq	0(%rbp,%rax,4), %rax
	xorq	%rcx, %rdx
	orq	bit(,%rax,8), %rsi
	cmpq	%rdi, %rcx
	jne	.L137
	movq	%rsi, (%rbx)
	popq	%rbx
	.cfi_def_cfa_offset 40
	popq	%rbp
	.cfi_def_cfa_offset 32
	popq	%r12
	.cfi_def_cfa_offset 24
	popq	%r13
	.cfi_def_cfa_offset 16
	popq	%r14
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE23:
	.size	permset, .-permset
	.p2align 4
	.globl	putstring
	.type	putstring, @function
putstring:
.LFB24:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movq	%rdi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	subq	$8, %rsp
	.cfi_def_cfa_offset 32
	movsbl	(%rsi), %edi
	testb	%dil, %dil
	je	.L158
	movq	%rsi, %rbx
	.p2align 4,,10
	.p2align 3
.L160:
	movq	%rbp, %rsi
	addq	$1, %rbx
	call	putc
	movsbl	(%rbx), %edi
	testb	%dil, %dil
	jne	.L160
.L158:
	addq	$8, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE24:
	.size	putstring, .-putstring
	.p2align 4
	.globl	itos
	.type	itos, @function
itos:
.LFB25:
	.cfi_startproc
	movl	%edi, %ecx
	movq	%rsi, %r8
	movl	$-1, %edx
	xorl	%r9d, %r9d
	testl	%edi, %edi
	jns	.L167
	movb	$45, (%rsi)
	negl	%ecx
	xorl	%edx, %edx
	movl	$1, %r9d
.L167:
	addl	$1, %edx
	movl	$3435973837, %r10d
	movslq	%edx, %rdx
	.p2align 4,,10
	.p2align 3
.L168:
	movl	%ecx, %eax
	imulq	%r10, %rax
	shrq	$35, %rax
	leal	(%rax,%rax,4), %edi
	movl	%eax, %esi
	movl	%ecx, %eax
	addl	%edi, %edi
	movl	%esi, %ecx
	movslq	%edx, %rsi
	subl	%edi, %eax
	addl	$48, %eax
	movb	%al, (%r8,%rdx)
	movq	%rdx, %rax
	addq	$1, %rdx
	testl	%ecx, %ecx
	jne	.L168
	movb	$0, (%r8,%rdx)
	leal	1(%rsi), %r10d
	cmpl	%r9d, %esi
	jle	.L188
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	movslq	%r9d, %rcx
	movq	%rdx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	movl	%esi, %ebx
	subl	%r9d, %ebx
	subl	$1, %ebx
	movl	%ebx, %r11d
	shrl	%r11d
	leal	1(%r11), %edi
	subq	%rdi, %rbp
	movq	%rdi, %r11
	addq	%rcx, %rdi
	cmpq	%rdi, %rbp
	setge	%dil
	cmpq	%rdx, %rcx
	setge	%dl
	orb	%dl, %dil
	je	.L173
	cmpl	$29, %ebx
	jbe	.L173
	movl	%r11d, %edx
	addq	%r8, %rcx
	leaq	-15(%r8,%rax), %rax
	movdqa	.LC0(%rip), %xmm2
	shrl	$4, %edx
	leal	-1(%rdx), %edi
	leaq	16(%rcx), %rdx
	salq	$4, %rdi
	addq	%rdx, %rdi
	jmp	.L171
	.p2align 4,,10
	.p2align 3
.L191:
	addq	$16, %rdx
.L171:
	movdqu	(%rcx), %xmm0
	movdqu	(%rax), %xmm1
	subq	$16, %rax
	pshufb	%xmm2, %xmm1
	pshufb	%xmm2, %xmm0
	movups	%xmm1, (%rcx)
	movq	%rdx, %rcx
	movups	%xmm0, 16(%rax)
	cmpq	%rdi, %rdx
	jne	.L191
	movl	%r11d, %eax
	andl	$-16, %eax
	addl	%eax, %r9d
	subl	%eax, %esi
	cmpl	%eax, %r11d
	je	.L166
	movslq	%r9d, %rdx
	movslq	%esi, %rax
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	1(%r9), %edx
	movb	%cl, (%rax)
	leal	-1(%rsi), %eax
	cmpl	%edx, %eax
	jle	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	2(%r9), %edx
	movb	%cl, (%rax)
	leal	-2(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	3(%r9), %edx
	movb	%cl, (%rax)
	leal	-3(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	4(%r9), %edx
	movb	%cl, (%rax)
	leal	-4(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	5(%r9), %edx
	movb	%cl, (%rax)
	leal	-5(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	6(%r9), %edx
	movb	%cl, (%rax)
	leal	-6(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	7(%r9), %edx
	movb	%cl, (%rax)
	leal	-7(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	8(%r9), %edx
	movb	%cl, (%rax)
	leal	-8(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	9(%r9), %edx
	movb	%cl, (%rax)
	leal	-9(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	10(%r9), %edx
	movb	%cl, (%rax)
	leal	-10(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	11(%r9), %edx
	movb	%cl, (%rax)
	leal	-11(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	12(%r9), %edx
	movb	%cl, (%rax)
	leal	-12(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	leal	13(%r9), %edx
	movb	%cl, (%rax)
	leal	-13(%rsi), %eax
	cmpl	%eax, %edx
	jge	.L166
	movslq	%edx, %rdx
	cltq
	addl	$14, %r9d
	subl	$14, %esi
	addq	%r8, %rdx
	addq	%r8, %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %edi
	movb	%dil, (%rdx)
	movb	%cl, (%rax)
	cmpl	%esi, %r9d
	jge	.L166
	movslq	%esi, %rsi
	movslq	%r9d, %r9
	leaq	(%r8,%r9), %rdx
	leaq	(%r8,%rsi), %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %esi
	movb	%sil, (%rdx)
	movb	%cl, (%rax)
.L166:
	movl	%r10d, %eax
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L173:
	.cfi_restore_state
	movzbl	(%r8,%rcx), %eax
	movzbl	(%r8,%rsi), %edx
	movb	%dl, (%r8,%rcx)
	addq	$1, %rcx
	movb	%al, (%r8,%rsi)
	subq	$1, %rsi
	cmpl	%ecx, %esi
	jg	.L173
	jmp	.L166
	.p2align 4,,10
	.p2align 3
.L188:
	.cfi_def_cfa_offset 8
	.cfi_restore 3
	.cfi_restore 6
	movl	%r10d, %eax
	ret
	.cfi_endproc
.LFE25:
	.size	itos, .-itos
	.p2align 4
	.globl	orbjoin
	.type	orbjoin, @function
orbjoin:
.LFB26:
	.cfi_startproc
	movq	%rdi, %rcx
	movq	%rsi, %r11
	testl	%edx, %edx
	jle	.L201
	movslq	%edx, %r10
	xorl	%r9d, %r9d
	jmp	.L198
	.p2align 4,,10
	.p2align 3
.L194:
	addq	$1, %r9
	cmpq	%r10, %r9
	je	.L206
.L198:
	movslq	(%r11,%r9,4), %rsi
	cmpl	%r9d, %esi
	je	.L194
	movl	(%rcx,%r9,4), %eax
	.p2align 4,,10
	.p2align 3
.L195:
	movslq	%eax, %rdx
	leaq	(%rcx,%rdx,4), %rdi
	movl	%eax, %edx
	movl	(%rdi), %eax
	cmpl	%edx, %eax
	jne	.L195
	movl	(%rcx,%rsi,4), %eax
	.p2align 4,,10
	.p2align 3
.L196:
	movslq	%eax, %rsi
	movl	%eax, %r8d
	leaq	(%rcx,%rsi,4), %rsi
	movl	(%rsi), %eax
	cmpl	%r8d, %eax
	jne	.L196
	cmpl	%eax, %edx
	jge	.L197
	addq	$1, %r9
	movl	%edx, (%rsi)
	cmpq	%r10, %r9
	jne	.L198
.L206:
	xorl	%eax, %eax
	xorl	%r8d, %r8d
	.p2align 4,,10
	.p2align 3
.L200:
	movslq	(%rcx,%rax,4), %rdx
	movl	(%rcx,%rdx,4), %edx
	cmpl	%eax, %edx
	movl	%edx, (%rcx,%rax,4)
	sete	%dl
	addq	$1, %rax
	movzbl	%dl, %edx
	addl	%edx, %r8d
	cmpq	%rax, %r10
	jne	.L200
	movl	%r8d, %eax
	ret
	.p2align 4,,10
	.p2align 3
.L197:
	jle	.L194
	movl	%eax, (%rdi)
	jmp	.L194
.L201:
	xorl	%r8d, %r8d
	movl	%r8d, %eax
	ret
	.cfi_endproc
.LFE26:
	.size	orbjoin, .-orbjoin
	.p2align 4
	.globl	fmptn
	.type	fmptn, @function
fmptn:
.LFB29:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movq	%r8, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movq	%rcx, %r13
	movslq	%r9d, %rcx
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	salq	$3, %rcx
	movl	%edx, %r12d
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rsi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rdi, %rbx
	leaq	0(%r13,%rcx), %rdi
	subq	$24, %rsp
	.cfi_def_cfa_offset 80
	movl	80(%rsp), %r15d
	cmpq	%rdi, %r13
	jnb	.L211
	movq	%rcx, %rdx
	subq	%rcx, %rdi
	xorl	%esi, %esi
	movq	%rcx, 8(%rsp)
	call	memset
	movq	8(%rsp), %rcx
.L211:
	leaq	(%r14,%rcx), %rdi
	cmpq	%rdi, %r14
	jnb	.L210
	movq	%rcx, %rdx
	subq	%rcx, %rdi
	xorl	%esi, %esi
	call	memset
.L210:
	xorl	%ecx, %ecx
	testl	%r15d, %r15d
	jg	.L212
	jmp	.L207
	.p2align 4,,10
	.p2align 3
.L222:
	movd	%xmm0, %eax
	andl	$63, %edx
	addl	$1, %ecx
	sarl	$6, %eax
	movq	bit(,%rdx,8), %rdx
	cltq
	salq	$3, %rax
	orq	%rdx, 0(%r13,%rax)
	orq	%rdx, (%r14,%rax)
	cmpl	%ecx, %r15d
	jle	.L207
.L212:
	movslq	%ecx, %rax
	movd	(%rbx,%rax,4), %xmm0
	movd	%xmm0, %edx
	cmpl	%r12d, 0(%rbp,%rax,4)
	jle	.L222
	leal	1(%rcx), %eax
	cltq
	.p2align 4,,10
	.p2align 3
.L216:
	movd	(%rbx,%rax,4), %xmm1
	movl	%eax, %ecx
	addq	$1, %rax
	pminsd	%xmm1, %xmm0
	movd	%xmm0, %edx
	cmpl	%r12d, -4(%rbp,%rax,4)
	jg	.L216
	movd	%xmm0, %eax
	andl	$63, %edx
	addl	$1, %ecx
	sarl	$6, %eax
	movq	bit(,%rdx,8), %rdx
	cltq
	orq	%rdx, (%r14,%rax,8)
	cmpl	%ecx, %r15d
	jg	.L212
.L207:
	addq	$24, %rsp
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
	.cfi_endproc
.LFE29:
	.size	fmptn, .-fmptn
	.p2align 4
	.globl	maketargetcell
	.type	maketargetcell, @function
maketargetcell:
.LFB32:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%r9, %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movq	%rsi, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rdx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%r8, %rbx
	subq	$32, %rsp
	.cfi_def_cfa_offset 88
	movl	136(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 96
	movl	136(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 104
	movl	128(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 112
	movl	128(%rsp), %r9d
	movl	120(%rsp), %r8d
	movl	%ecx, 40(%rsp)
	call	*144(%rsp)
	addq	$32, %rsp
	.cfi_def_cfa_offset 80
	movl	8(%rsp), %ecx
	leal	1(%rax), %r12d
	movl	%eax, %r13d
	movslq	%r12d, %rax
	leaq	0(,%rax,4), %r9
	cmpl	0(%rbp,%rax,4), %ecx
	jge	.L231
	leal	2(%r13), %eax
	cltq
	.p2align 4,,10
	.p2align 3
.L225:
	movl	%eax, %r12d
	addq	$1, %rax
	cmpl	%ecx, -4(%rbp,%rax,4)
	jg	.L225
	movl	%r12d, %eax
	subl	%r13d, %eax
	addl	$1, %eax
.L224:
	movslq	120(%rsp), %rdx
	movl	%eax, (%r15)
	salq	$3, %rdx
	leaq	(%rbx,%rdx), %rdi
	cmpq	%rdi, %rbx
	jnb	.L229
	subq	%rdx, %rdi
	xorl	%esi, %esi
	movq	%r9, 8(%rsp)
	call	memset
	movq	8(%rsp), %r9
.L229:
	cmpl	%r12d, %r13d
	jg	.L228
	movl	%r12d, %r8d
	movslq	%r13d, %rax
	leaq	-4(%r14,%r9), %rcx
	subl	%r13d, %r8d
	addq	%rax, %r8
	leaq	4(%r14,%r8,4), %rsi
	.p2align 4,,10
	.p2align 3
.L230:
	movl	(%rcx), %edx
	addq	$4, %rcx
	movl	%edx, %eax
	andl	$63, %edx
	sarl	$6, %eax
	movq	bit(,%rdx,8), %rdx
	cltq
	orq	%rdx, (%rbx,%rax,8)
	cmpq	%rsi, %rcx
	jne	.L230
.L228:
	movq	80(%rsp), %rax
	movl	%r13d, (%rax)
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
.L231:
	.cfi_restore_state
	movl	$2, %eax
	jmp	.L224
	.cfi_endproc
.LFE32:
	.size	maketargetcell, .-maketargetcell
	.p2align 4
	.globl	shortprune
	.type	shortprune, @function
shortprune:
.LFB33:
	.cfi_startproc
	movq	%rdi, %rcx
	testl	%edx, %edx
	jle	.L236
	leaq	8(%rsi), %rax
	cmpq	%rax, %rdi
	je	.L238
	leal	-1(%rdx), %eax
	cmpl	$1, %eax
	jbe	.L238
	movl	%edx, %edi
	xorl	%eax, %eax
	shrl	%edi
	salq	$4, %rdi
	.p2align 4,,10
	.p2align 3
.L239:
	movdqu	(%rcx,%rax), %xmm0
	movdqu	(%rsi,%rax), %xmm1
	pand	%xmm1, %xmm0
	movups	%xmm0, (%rcx,%rax)
	addq	$16, %rax
	cmpq	%rdi, %rax
	jne	.L239
	movl	%edx, %eax
	andl	$-2, %eax
	andl	$1, %edx
	je	.L236
	movq	(%rsi,%rax,8), %rdx
	andq	%rdx, (%rcx,%rax,8)
	ret
	.p2align 4,,10
	.p2align 3
.L238:
	movl	%edx, %edx
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L241:
	movq	(%rsi,%rax,8), %rdi
	andq	%rdi, (%rcx,%rax,8)
	addq	$1, %rax
	cmpq	%rax, %rdx
	jne	.L241
.L236:
	ret
	.cfi_endproc
.LFE33:
	.size	shortprune, .-shortprune
	.p2align 4
	.globl	breakout
	.type	breakout, @function
breakout:
.LFB34:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%r9, %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movq	%rdi, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movl	%edx, %r13d
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movq	%rsi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movslq	%ecx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movl	%r8d, %ebx
	subq	$8, %rsp
	.cfi_def_cfa_offset 64
	movslq	64(%rsp), %rdx
	salq	$3, %rdx
	leaq	(%r9,%rdx), %rdi
	cmpq	%rdi, %r9
	jnb	.L252
	subq	%rdx, %rdi
	xorl	%esi, %esi
	call	memset
.L252:
	movl	%ebp, %eax
	movl	%ebp, %edx
	sarl	$6, %eax
	andl	$63, %edx
	cltq
	movq	bit(,%rdx,8), %rdx
	orq	%rdx, (%r15,%rax,8)
	leaq	(%r14,%rbp,4), %rax
	movl	%ebx, %edx
	.p2align 4,,10
	.p2align 3
.L253:
	movl	%edx, %ecx
	movl	(%rax), %edx
	addq	$4, %rax
	movl	%ecx, -4(%rax)
	cmpl	%edx, %ebx
	jne	.L253
	movl	%r13d, (%r12,%rbp,4)
	addq	$8, %rsp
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
	.cfi_endproc
.LFE34:
	.size	breakout, .-breakout
	.p2align 4
	.globl	longprune
	.type	longprune, @function
longprune:
.LFB35:
	.cfi_startproc
	cmpq	%rcx, %rdx
	jnb	.L284
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rdi, %r11
	movq	%rdx, %rdi
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movslq	%r8d, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	leaq	0(,%r12,8), %r13
	salq	$4, %r12
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	leaq	8(%r13), %rax
	movq	%rcx, %rbx
	movq	%rax, -32(%rsp)
	movl	%r8d, %eax
	shrl	%eax
	leal	-1(%rax), %r14d
	movl	%r8d, %eax
	andl	$-2, %eax
	addq	$1, %r14
	movslq	%eax, %r15
	movl	%eax, -20(%rsp)
	leal	-1(%r8), %eax
	salq	$4, %r14
	movl	%eax, -24(%rsp)
	salq	$3, %r15
	leaq	2(%rax), %r9
	movq	%rax, -16(%rsp)
	leaq	(%r11,%r15), %rbp
	.p2align 4,,10
	.p2align 3
.L258:
	leaq	0(%r13,%rdi), %r10
	movl	$1, %eax
	testl	%r8d, %r8d
	jg	.L260
	jmp	.L265
	.p2align 4,,10
	.p2align 3
.L259:
	movl	%eax, %ecx
	addq	$1, %rax
	cmpq	%r9, %rax
	je	.L287
.L260:
	movq	-8(%rdi,%rax,8), %rdx
	notq	%rdx
	andq	-8(%rsi,%rax,8), %rdx
	je	.L259
.L265:
	addq	%r12, %rdi
	cmpq	%rdi, %rbx
	ja	.L258
.L288:
	popq	%rbx
	.cfi_remember_state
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
.L287:
	.cfi_restore_state
	cmpl	%ecx, %r8d
	jne	.L265
	movq	-32(%rsp), %rax
	addq	%rdi, %rax
	cmpq	%rax, %r11
	je	.L281
	cmpl	$1, -24(%rsp)
	jbe	.L281
	.p2align 4,,10
	.p2align 3
.L263:
	movdqu	(%r11,%rdx), %xmm0
	movdqu	(%r10,%rdx), %xmm1
	pand	%xmm1, %xmm0
	movups	%xmm0, (%r11,%rdx)
	addq	$16, %rdx
	cmpq	%r14, %rdx
	jne	.L263
	cmpl	%r8d, -20(%rsp)
	je	.L265
	addq	%r12, %rdi
	movq	(%r10,%r15), %rax
	andq	%rax, 0(%rbp)
	cmpq	%rdi, %rbx
	ja	.L258
	jmp	.L288
.L281:
	movq	-16(%rsp), %rcx
	.p2align 4,,10
	.p2align 3
.L272:
	movq	(%r10,%rdx,8), %rax
	andq	%rax, (%r11,%rdx,8)
	movq	%rdx, %rax
	addq	$1, %rdx
	cmpq	%rcx, %rax
	jne	.L272
	addq	%r12, %rdi
	cmpq	%rdi, %rbx
	ja	.L258
	jmp	.L288
.L284:
	.cfi_def_cfa_offset 8
	.cfi_restore 3
	.cfi_restore 6
	.cfi_restore 12
	.cfi_restore 13
	.cfi_restore 14
	.cfi_restore 15
	ret
	.cfi_endproc
.LFE35:
	.size	longprune, .-longprune
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC3:
	.string	"%.0f"
.LC4:
	.string	"%14.12fe%d"
	.text
	.p2align 4
	.globl	writegroupsize
	.type	writegroupsize, @function
writegroupsize:
.LFB36:
	.cfi_startproc
	movl	%esi, %edx
	testl	%esi, %esi
	je	.L290
	movsd	.LC1(%rip), %xmm1
	comisd	%xmm1, %xmm0
	jb	.L292
	.p2align 4,,10
	.p2align 3
.L291:
	divsd	%xmm1, %xmm0
	addl	$1, %edx
	comisd	%xmm1, %xmm0
	jnb	.L291
.L292:
	movl	$.LC4, %esi
	movl	$1, %eax
	jmp	fprintf
	.p2align 4,,10
	.p2align 3
.L290:
	addsd	.LC2(%rip), %xmm0
	movl	$.LC3, %esi
	movl	$1, %eax
	jmp	fprintf
	.cfi_endproc
.LFE36:
	.size	writegroupsize, .-writegroupsize
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC5:
	.string	"Error: WORDSIZE mismatch in nautil.c\n"
	.align 8
.LC6:
	.string	"Error: nautil.c version mismatch\n"
	.text
	.p2align 4
	.globl	nautil_check
	.type	nautil_check, @function
nautil_check:
.LFB37:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	cmpl	$64, %edi
	jne	.L299
	cmpl	$29299, %ecx
	jle	.L300
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 8
	ret
.L299:
	.cfi_restore_state
	movl	$.LC5, %edi
	movl	$37, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
.L300:
	movl	$.LC6, %edi
	movl	$33, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE37:
	.size	nautil_check, .-nautil_check
	.section	.rodata.str1.8
	.align 8
.LC7:
	.string	"Dynamic allocation failed: %s\n"
	.text
	.p2align 4
	.globl	alloc_error
	.type	alloc_error, @function
alloc_error:
.LFB38:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	movq	%rdi, %rdx
	movq	stderr(%rip), %rdi
	xorl	%eax, %eax
	movl	$.LC7, %esi
	call	fprintf
	movl	$2, %edi
	call	exit
	.cfi_endproc
.LFE38:
	.size	alloc_error, .-alloc_error
	.section	.rodata.str1.1
.LC8:
	.string	"\n   "
.LC9:
	.string	"(1)\n"
.LC10:
	.string	"writeperm"
	.text
	.p2align 4
	.globl	writeperm
	.type	writeperm, @function
writeperm:
.LFB27:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movslq	%r8d, %rax
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movq	%rdi, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rax, %rbx
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	movq	%rax, 24(%rsp)
	movq	workperm_sz(%rip), %rax
	movq	%rsi, 8(%rsp)
	movl	%edx, 36(%rsp)
	movl	%ecx, 16(%rsp)
	cmpq	%rax, %rbx
	jbe	.L304
	testq	%rax, %rax
	jne	.L425
.L305:
	movq	24(%rsp), %rax
	leaq	0(,%rax,4), %rdi
	movq	%rax, workperm_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workperm(%rip)
	testq	%rax, %rax
	je	.L426
.L304:
	movl	36(%rsp), %edi
	testl	%edi, %edi
	je	.L427
	testl	%ebx, %ebx
	jle	.L311
	movq	8(%rsp), %rbp
	leal	-1(%rbx), %eax
	xorl	%r12d, %r12d
	leaq	48(%rsp), %r14
	movl	$3435973837, %ebx
	leaq	4(%rbp,%rax,4), %rax
	movq	%rax, 8(%rsp)
	.p2align 4,,10
	.p2align 3
.L326:
	movl	labelorg(%rip), %r8d
	movl	$-1, %eax
	xorl	%esi, %esi
	addl	0(%rbp), %r8d
	jns	.L312
	movb	$45, 48(%rsp)
	negl	%r8d
	xorl	%eax, %eax
	movl	$1, %esi
.L312:
	addl	$1, %eax
	cltq
	.p2align 4,,10
	.p2align 3
.L313:
	movl	%r8d, %edx
	movl	%eax, %r15d
	imulq	%rbx, %rdx
	shrq	$35, %rdx
	leal	(%rdx,%rdx,4), %edi
	movl	%edx, %ecx
	movl	%r8d, %edx
	addl	%edi, %edi
	movl	%ecx, %r8d
	movslq	%eax, %rcx
	subl	%edi, %edx
	movq	%rax, %rdi
	addl	$48, %edx
	movb	%dl, (%r14,%rax)
	addq	$1, %rax
	testl	%r8d, %r8d
	jne	.L313
	movb	$0, 48(%rsp,%rax)
	cmpl	%esi, %r15d
	jle	.L320
	movl	%r15d, %r10d
	movslq	%esi, %rdx
	movq	%rax, %r11
	subl	%esi, %r10d
	subl	$1, %r10d
	movl	%r10d, %r8d
	shrl	%r8d
	leal	1(%r8), %r9d
	subq	%r9, %r11
	movq	%r9, %r8
	addq	%rdx, %r9
	cmpq	%r9, %r11
	setge	%r9b
	cmpq	%rax, %rdx
	setge	%al
	orb	%r9b, %al
	je	.L322
	cmpl	$29, %r10d
	jbe	.L322
	movl	%r8d, %r9d
	leaq	-15(%r14,%rdi), %rdi
	addq	%r14, %rdx
	shrl	$4, %r9d
	leaq	-16(%rdi), %rax
	leal	-1(%r9), %r10d
	movq	%rax, %r9
	salq	$4, %r10
	subq	%r10, %r9
	jmp	.L318
	.p2align 4,,10
	.p2align 3
.L428:
	subq	$16, %rax
.L318:
	movdqu	(%rdx), %xmm0
	movdqu	(%rdi), %xmm1
	addq	$16, %rdx
	pshufb	.LC0(%rip), %xmm1
	pshufb	.LC0(%rip), %xmm0
	movups	%xmm1, -16(%rdx)
	movups	%xmm0, (%rdi)
	movq	%rax, %rdi
	cmpq	%rax, %r9
	jne	.L428
	movl	%r8d, %eax
	andl	$-16, %eax
	addl	%eax, %esi
	subl	%eax, %ecx
	cmpl	%r8d, %eax
	je	.L320
	movslq	%esi, %rdx
	movslq	%ecx, %rax
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	1(%rsi), %edx
	movb	%dil, (%rax)
	leal	-1(%rcx), %eax
	cmpl	%edx, %eax
	jle	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	2(%rsi), %edx
	movb	%dil, (%rax)
	leal	-2(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	3(%rsi), %edx
	movb	%dil, (%rax)
	leal	-3(%rcx), %eax
	cmpl	%edx, %eax
	jle	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	4(%rsi), %edx
	movb	%dil, (%rax)
	leal	-4(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	5(%rsi), %edx
	movb	%dil, (%rax)
	leal	-5(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	6(%rsi), %edx
	movb	%dil, (%rax)
	leal	-6(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	7(%rsi), %edx
	movb	%dil, (%rax)
	leal	-7(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	8(%rsi), %edx
	movb	%dil, (%rax)
	leal	-8(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	9(%rsi), %edx
	movb	%dil, (%rax)
	leal	-9(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	10(%rsi), %edx
	movb	%dil, (%rax)
	leal	-10(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	11(%rsi), %edx
	movb	%dil, (%rax)
	leal	-11(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	12(%rsi), %edx
	movb	%dil, (%rax)
	leal	-12(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	leal	13(%rsi), %edx
	movb	%dil, (%rax)
	leal	-13(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L320
	movslq	%edx, %rdx
	cltq
	addl	$14, %esi
	subl	$14, %ecx
	addq	%r14, %rdx
	addq	%r14, %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %r8d
	movb	%r8b, (%rdx)
	movb	%dil, (%rax)
	cmpl	%ecx, %esi
	jge	.L320
	movslq	%esi, %rsi
	movslq	%ecx, %rcx
	leaq	(%r14,%rsi), %rdx
	leaq	(%r14,%rcx), %rax
	movzbl	(%rdx), %esi
	movzbl	(%rax), %ecx
	movb	%cl, (%rdx)
	movb	%sil, (%rax)
	.p2align 4,,10
	.p2align 3
.L320:
	movl	16(%rsp), %esi
	leal	2(%r15,%r12), %r12d
	testl	%esi, %esi
	jle	.L316
	cmpl	%r12d, 16(%rsp)
	jl	.L429
.L316:
	movq	%r13, %rsi
	movl	$32, %edi
	movq	%r14, %r15
	call	putc
	movzbl	48(%rsp), %eax
	testb	%al, %al
	je	.L328
	.p2align 4,,10
	.p2align 3
.L325:
	movsbl	%al, %edi
	movq	%r13, %rsi
	addq	$1, %r15
	call	putc
	movzbl	(%r15), %eax
	testb	%al, %al
	jne	.L325
.L328:
	addq	$4, %rbp
	cmpq	8(%rsp), %rbp
	jne	.L326
.L311:
	addq	$88, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movq	%r13, %rsi
	movl	$10, %edi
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
	jmp	putc
	.p2align 4,,10
	.p2align 3
.L427:
	.cfi_restore_state
	movl	%ebx, %eax
	subl	$1, %eax
	js	.L329
	movl	%eax, %edx
	cltq
	xorl	%esi, %esi
	leaq	4(,%rdx,4), %r8
	subq	%rdx, %rax
	movq	workperm(%rip), %rdx
	leaq	(%rdx,%rax,4), %rdi
	movq	%r8, %rdx
	call	memset
.L329:
	xorl	%r15d, %r15d
	movl	$3435973837, %r12d
	testl	%ebx, %ebx
	jg	.L364
	jmp	.L309
	.p2align 4,,10
	.p2align 3
.L331:
	addq	$1, %r15
	cmpq	24(%rsp), %r15
	je	.L430
.L364:
	movq	workperm(%rip), %rax
	movl	%r15d, %ebp
	movl	(%rax,%r15,4), %edx
	testl	%edx, %edx
	jne	.L331
	movq	8(%rsp), %rax
	movl	%r15d, 32(%rsp)
	cmpl	%r15d, (%rax,%r15,4)
	je	.L331
	movl	$-1, %eax
	movl	%r15d, %r9d
	addl	labelorg(%rip), %r9d
	jns	.L332
	movb	$45, 48(%rsp)
	negl	%r9d
	xorl	%eax, %eax
	movl	$1, %edx
.L332:
	addl	$1, %eax
	leaq	48(%rsp), %rbx
	cltq
	.p2align 4,,10
	.p2align 3
.L333:
	movl	%r9d, %ecx
	movl	%eax, %edi
	imulq	%r12, %rcx
	shrq	$35, %rcx
	leal	(%rcx,%rcx,4), %r8d
	movl	%ecx, %esi
	movl	%r9d, %ecx
	addl	%r8d, %r8d
	movl	%esi, %r9d
	movslq	%eax, %rsi
	subl	%r8d, %ecx
	movq	%rax, %r8
	addl	$48, %ecx
	movb	%cl, (%rbx,%rax)
	addq	$1, %rax
	testl	%r9d, %r9d
	jne	.L333
	leal	1(%rdi), %ecx
	movq	%r8, 40(%rsp)
	movb	$0, 48(%rsp,%rax)
	movl	%ecx, 20(%rsp)
	cmpl	%edx, %edi
	jle	.L341
	movl	%edi, %r9d
	movslq	%edx, %rcx
	movq	%rax, %r8
	subl	%edx, %r9d
	subl	$1, %r9d
	movl	%r9d, %r10d
	shrl	%r10d
	addl	$1, %r10d
	leaq	(%rcx,%r10), %r14
	subq	%r10, %r8
	movq	%r10, %r11
	cmpq	%r8, %r14
	setle	%r10b
	cmpq	%rcx, %rax
	setle	%al
	orb	%r10b, %al
	je	.L343
	cmpl	$29, %r9d
	jbe	.L343
	movl	%r11d, %r8d
	movq	40(%rsp), %rax
	addq	%rbx, %rcx
	shrl	$4, %r8d
	leal	-1(%r8), %r9d
	leaq	16(%rcx), %r8
	salq	$4, %r9
	leaq	-15(%rbx,%rax), %rax
	addq	%r8, %r9
	jmp	.L339
	.p2align 4,,10
	.p2align 3
.L431:
	addq	$16, %r8
.L339:
	movdqu	(%rcx), %xmm0
	movdqu	(%rax), %xmm1
	subq	$16, %rax
	pshufb	.LC0(%rip), %xmm1
	pshufb	.LC0(%rip), %xmm0
	movups	%xmm1, (%rcx)
	movq	%r8, %rcx
	movups	%xmm0, 16(%rax)
	cmpq	%r9, %r8
	jne	.L431
	movl	%r11d, %eax
	andl	$-16, %eax
	addl	%eax, %edx
	subl	%eax, %esi
	cmpl	%eax, %r11d
	je	.L341
	movslq	%edx, %rcx
	movslq	%esi, %rax
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	1(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-1(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	2(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-2(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	3(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-3(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	4(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-4(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	5(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-5(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	6(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-6(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	7(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-7(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	8(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-8(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	9(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-9(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	10(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-10(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	11(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-11(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	12(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-12(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	leal	13(%rdx), %ecx
	movb	%r8b, (%rax)
	leal	-13(%rsi), %eax
	cmpl	%eax, %ecx
	jge	.L341
	movslq	%ecx, %rcx
	cltq
	addl	$14, %edx
	subl	$14, %esi
	addq	%rbx, %rcx
	addq	%rbx, %rax
	movzbl	(%rcx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rcx)
	movb	%r8b, (%rax)
	cmpl	%esi, %edx
	jge	.L341
	movslq	%esi, %rsi
	movslq	%edx, %rdx
	addq	%rbx, %rdx
	leaq	(%rbx,%rsi), %rax
	movzbl	(%rdx), %ecx
	movzbl	(%rax), %esi
	movb	%sil, (%rdx)
	movb	%cl, (%rax)
	.p2align 4,,10
	.p2align 3
.L341:
	movl	16(%rsp), %ecx
	testl	%ecx, %ecx
	jle	.L337
	cmpl	$3, 36(%rsp)
	jg	.L432
.L337:
	movq	%r13, %rsi
	movl	$40, %edi
	call	putc
	movq	%r15, 40(%rsp)
	movl	36(%rsp), %r14d
	.p2align 4,,10
	.p2align 3
.L363:
	movzbl	48(%rsp), %eax
	movq	%rbx, %r15
	testb	%al, %al
	je	.L349
	.p2align 4,,10
	.p2align 3
.L346:
	movsbl	%al, %edi
	movq	%r13, %rsi
	addq	$1, %r15
	call	putc
	movzbl	(%r15), %eax
	testb	%al, %al
	jne	.L346
.L349:
	movl	20(%rsp), %eax
	movq	8(%rsp), %rsi
	movq	workperm(%rip), %rdx
	leal	1(%rax,%r14), %r14d
	movslq	%ebp, %rax
	movl	(%rsi,%rax,4), %ebp
	movl	$1, (%rdx,%rax,4)
	cmpl	32(%rsp), %ebp
	jne	.L433
	movq	%r13, %rsi
	movl	$41, %edi
	movq	40(%rsp), %r15
	call	putc
	movl	%r14d, %eax
	addl	$1, %eax
	addq	$1, %r15
	movl	%eax, 36(%rsp)
	cmpq	24(%rsp), %r15
	jne	.L364
	.p2align 4,,10
	.p2align 3
.L430:
	movl	36(%rsp), %eax
	testl	%eax, %eax
	jne	.L311
.L309:
	movl	$.LC9, %ebx
	movl	$40, %eax
	.p2align 4,,10
	.p2align 3
.L330:
	movsbl	%al, %edi
	movq	%r13, %rsi
	addq	$1, %rbx
	call	putc
	movzbl	(%rbx), %eax
	testb	%al, %al
	jne	.L330
	addq	$88, %rsp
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
.L343:
	.cfi_restore_state
	movzbl	(%rbx,%rcx), %eax
	movzbl	(%rbx,%rsi), %edx
	movb	%dl, (%rbx,%rcx)
	addq	$1, %rcx
	movb	%al, (%rbx,%rsi)
	subq	$1, %rsi
	cmpl	%esi, %ecx
	jl	.L343
	jmp	.L341
	.p2align 4,,10
	.p2align 3
.L322:
	movzbl	(%r14,%rdx), %eax
	movzbl	(%r14,%rcx), %esi
	movb	%sil, (%r14,%rdx)
	addq	$1, %rdx
	movb	%al, (%r14,%rcx)
	subq	$1, %rcx
	cmpl	%edx, %ecx
	jg	.L322
	jmp	.L320
	.p2align 4,,10
	.p2align 3
.L433:
	xorl	%edi, %edi
	movl	$-1, %eax
	movl	%ebp, %r9d
	addl	labelorg(%rip), %r9d
	jns	.L350
	movb	$45, 48(%rsp)
	negl	%r9d
	xorl	%eax, %eax
	movl	$1, %edi
.L350:
	addl	$1, %eax
	cltq
	.p2align 4,,10
	.p2align 3
.L351:
	movl	%r9d, %edx
	movl	%eax, %esi
	imulq	%r12, %rdx
	shrq	$35, %rdx
	leal	(%rdx,%rdx,4), %r8d
	movl	%edx, %ecx
	movl	%r9d, %edx
	addl	%r8d, %r8d
	movl	%ecx, %r9d
	movslq	%eax, %rcx
	subl	%r8d, %edx
	movq	%rax, %r8
	addl	$48, %edx
	movb	%dl, (%rbx,%rax)
	addq	$1, %rax
	testl	%r9d, %r9d
	jne	.L351
	leal	1(%rsi), %edx
	movb	$0, 48(%rsp,%rax)
	movl	%edx, 20(%rsp)
	cmpl	%edi, %esi
	jle	.L358
	movl	%esi, %r11d
	movslq	%edi, %rdx
	movq	%rax, %r15
	subl	%edi, %r11d
	subl	$1, %r11d
	movl	%r11d, %r9d
	shrl	%r9d
	leal	1(%r9), %r10d
	subq	%r10, %r15
	movq	%r10, %r9
	addq	%rdx, %r10
	cmpq	%r10, %r15
	setge	%r10b
	cmpq	%rax, %rdx
	setge	%al
	orb	%r10b, %al
	je	.L360
	cmpl	$29, %r11d
	jbe	.L360
	leaq	-15(%rbx,%r8), %rax
	movl	%r9d, %r8d
	addq	%rbx, %rdx
	shrl	$4, %r8d
	leal	-1(%r8), %r10d
	leaq	16(%rdx), %r8
	salq	$4, %r10
	addq	%r8, %r10
	jmp	.L356
	.p2align 4,,10
	.p2align 3
.L434:
	addq	$16, %r8
.L356:
	movdqu	(%rdx), %xmm0
	movdqu	(%rax), %xmm1
	subq	$16, %rax
	pshufb	.LC0(%rip), %xmm1
	pshufb	.LC0(%rip), %xmm0
	movups	%xmm1, (%rdx)
	movq	%r8, %rdx
	movups	%xmm0, 16(%rax)
	cmpq	%r8, %r10
	jne	.L434
	movl	%r9d, %eax
	andl	$-16, %eax
	addl	%eax, %edi
	subl	%eax, %ecx
	cmpl	%r9d, %eax
	je	.L358
	movslq	%edi, %rdx
	movslq	%ecx, %rax
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	1(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-1(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	2(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-2(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	3(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-3(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	4(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-4(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	5(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-5(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	6(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-6(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	7(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-7(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	8(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-8(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	9(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-9(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	10(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-10(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	11(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-11(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	12(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-12(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	leal	13(%rdi), %edx
	movb	%r8b, (%rax)
	leal	-13(%rcx), %eax
	cmpl	%eax, %edx
	jge	.L358
	movslq	%edx, %rdx
	cltq
	addl	$14, %edi
	subl	$14, %ecx
	addq	%rbx, %rdx
	addq	%rbx, %rax
	movzbl	(%rdx), %r8d
	movzbl	(%rax), %r9d
	movb	%r9b, (%rdx)
	movb	%r8b, (%rax)
	cmpl	%ecx, %edi
	jge	.L358
	movslq	%edi, %rdi
	movslq	%ecx, %rcx
	leaq	(%rbx,%rdi), %rdx
	leaq	(%rbx,%rcx), %rax
	movzbl	(%rdx), %edi
	movzbl	(%rax), %ecx
	movb	%cl, (%rdx)
	movb	%dil, (%rax)
	.p2align 4,,10
	.p2align 3
.L358:
	movl	16(%rsp), %edx
	testl	%edx, %edx
	jle	.L354
	leal	3(%rsi,%r14), %eax
	cmpl	16(%rsp), %eax
	jg	.L435
.L354:
	movq	%r13, %rsi
	movl	$32, %edi
	call	putc
	jmp	.L363
	.p2align 4,,10
	.p2align 3
.L360:
	movzbl	(%rbx,%rdx), %eax
	movzbl	(%rbx,%rcx), %edi
	movb	%dil, (%rbx,%rdx)
	addq	$1, %rdx
	movb	%al, (%rbx,%rcx)
	subq	$1, %rcx
	cmpl	%ecx, %edx
	jl	.L360
	jmp	.L358
	.p2align 4,,10
	.p2align 3
.L429:
	movl	$.LC8, %r12d
	movl	$10, %eax
	.p2align 4,,10
	.p2align 3
.L324:
	movsbl	%al, %edi
	movq	%r13, %rsi
	addq	$1, %r12
	call	putc
	movzbl	(%r12), %eax
	testb	%al, %al
	jne	.L324
	leal	5(%r15), %r12d
	jmp	.L316
.L435:
	movl	$.LC8, %r15d
	movl	$10, %eax
	.p2align 4,,10
	.p2align 3
.L362:
	movsbl	%al, %edi
	movq	%r13, %rsi
	addq	$1, %r15
	call	putc
	movzbl	(%r15), %eax
	testb	%al, %al
	jne	.L362
	movl	$3, %r14d
	jmp	.L354
.L425:
	movq	workperm(%rip), %rdi
	call	free
	jmp	.L305
.L432:
	movl	36(%rsp), %eax
	leal	6(%rax,%rdi,2), %eax
	cmpl	16(%rsp), %eax
	jle	.L337
	movl	$.LC8, %r14d
	movl	$10, %eax
.L345:
	movsbl	%al, %edi
	movq	%r13, %rsi
	addq	$1, %r14
	call	putc
	movzbl	(%r14), %eax
	testb	%al, %al
	jne	.L345
	movl	$3, 36(%rsp)
	jmp	.L337
.L426:
	movl	$.LC10, %edi
	call	alloc_error
	.cfi_endproc
.LFE27:
	.size	writeperm, .-writeperm
	.p2align 4
	.globl	fmperm
	.type	fmperm, @function
fmperm:
.LFB28:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movslq	%ecx, %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movslq	%r8d, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movq	%r13, %r14
	movq	%rsi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rdx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rdi, %rbx
	subq	$8, %rsp
	.cfi_def_cfa_offset 64
	movq	workperm_sz(%rip), %rax
	cmpq	%rax, %r13
	jbe	.L437
	testq	%rax, %rax
	jne	.L458
.L438:
	leaq	0(,%r13,4), %rdi
	movq	%r13, workperm_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workperm(%rip)
	testq	%rax, %rax
	je	.L459
.L437:
	salq	$3, %r15
	leaq	(%r12,%r15), %rdi
	cmpq	%rdi, %r12
	jnb	.L442
	movq	%r15, %rdx
	subq	%r15, %rdi
	xorl	%esi, %esi
	call	memset
.L442:
	leaq	0(%rbp,%r15), %rdi
	cmpq	%rdi, %rbp
	jnb	.L441
	movq	%r15, %rdx
	subq	%r15, %rdi
	xorl	%esi, %esi
	call	memset
.L441:
	movl	%r14d, %eax
	subl	$1, %eax
	js	.L444
	movl	%eax, %edx
	cltq
	xorl	%esi, %esi
	leaq	4(,%rdx,4), %r8
	subq	%rdx, %rax
	movq	workperm(%rip), %rdx
	leaq	(%rdx,%rax,4), %rdi
	movq	%r8, %rdx
	call	memset
.L444:
	movq	workperm(%rip), %rdi
	xorl	%eax, %eax
	testl	%r14d, %r14d
	jg	.L450
	jmp	.L436
	.p2align 4,,10
	.p2align 3
.L447:
	movl	(%rdi,%rax,4), %ecx
	testl	%ecx, %ecx
	je	.L460
.L448:
	addq	$1, %rax
	cmpq	%rax, %r13
	je	.L436
.L450:
	movl	(%rbx,%rax,4), %edx
	movl	%eax, %r8d
	movl	%eax, %esi
	cmpl	%eax, %edx
	jne	.L447
	movl	%edx, %ecx
	addq	$1, %rax
	andl	$63, %edx
	sarl	$6, %ecx
	movq	bit(,%rdx,8), %rdx
	movslq	%ecx, %rcx
	salq	$3, %rcx
	orq	%rdx, (%r12,%rcx)
	orq	%rdx, 0(%rbp,%rcx)
	cmpq	%rax, %r13
	jne	.L450
.L436:
	addq	$8, %rsp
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
.L460:
	.cfi_restore_state
	movl	$1, (%rdi,%rax,4)
	.p2align 4,,10
	.p2align 3
.L449:
	movslq	%edx, %rcx
	movl	(%rbx,%rcx,4), %edx
	movl	$1, (%rdi,%rcx,4)
	cmpl	%edx, %esi
	jne	.L449
	movl	%r8d, %edx
	andl	$63, %r8d
	sarl	$6, %edx
	movq	bit(,%r8,8), %rcx
	movslq	%edx, %rdx
	orq	%rcx, 0(%rbp,%rdx,8)
	jmp	.L448
	.p2align 4,,10
	.p2align 3
.L458:
	movq	workperm(%rip), %rdi
	call	free
	jmp	.L438
.L459:
	movl	$.LC10, %edi
	call	alloc_error
	.cfi_endproc
.LFE28:
	.size	fmperm, .-fmperm
	.section	.rodata.str1.1
.LC11:
	.string	"doref"
	.text
	.p2align 4
	.globl	doref
	.type	doref, @function
doref:
.LFB31:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movq	%rdx, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movl	%ecx, %r13d
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	movq	workperm_sz(%rip), %rax
	movd	184(%rsp), %xmm0
	movslq	224(%rsp), %rbp
	movq	%rdi, 24(%rsp)
	movaps	%xmm0, 32(%rsp)
	movd	192(%rsp), %xmm0
	movq	152(%rsp), %r15
	movq	176(%rsp), %rbx
	movq	%rsi, 8(%rsp)
	movq	%r8, 16(%rsp)
	movq	%r9, 64(%rsp)
	movaps	%xmm0, 48(%rsp)
	cmpq	%rax, %rbp
	jbe	.L462
	testq	%rax, %rax
	jne	.L509
.L463:
	leaq	0(,%rbp,4), %rdi
	movq	%rbp, workperm_sz(%rip)
	call	nauty_zalloc
	movq	%rax, workperm(%rip)
	testq	%rax, %rax
	je	.L510
.L462:
	cmpl	$1, 216(%rsp)
	movq	(%r15), %rdx
	je	.L511
	testq	%rdx, %rdx
	jne	.L485
	movl	216(%rsp), %eax
	leal	-2(%rax), %ecx
	movl	$1, %eax
	addq	$2, %rcx
	jmp	.L467
	.p2align 4,,10
	.p2align 3
.L468:
	addq	$1, %rax
	cmpq	%rax, %rcx
	je	.L486
.L467:
	movq	(%r15,%rax,8), %rdx
	movl	%eax, %esi
	testq	%rdx, %rdx
	je	.L468
	sall	$6, %esi
.L466:
	bsrq	%rdx, %rdx
	xorl	%eax, %eax
	xorq	$63, %rdx
	leal	(%rsi,%rdx), %ebp
	testl	%ebp, %ebp
	cmovs	%eax, %ebp
.L465:
	movl	224(%rsp), %eax
	movl	%r13d, %ecx
	movq	%r14, %rdx
	pushq	%rax
	.cfi_def_cfa_offset 152
	movl	224(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 160
	pushq	176(%rsp)
	.cfi_def_cfa_offset 168
	pushq	%r15
	.cfi_def_cfa_offset 176
	movq	48(%rsp), %r12
	movq	176(%rsp), %r9
	movq	40(%rsp), %rsi
	movq	56(%rsp), %rdi
	movq	%r12, %r8
	call	*200(%rsp)
	addq	$32, %rsp
	.cfi_def_cfa_offset 144
	testq	%rbx, %rbx
	je	.L469
	movl	(%r12), %r8d
	cmpl	224(%rsp), %r8d
	jge	.L469
	pabsd	32(%rsp), %xmm0
	movd	%xmm0, %eax
	cmpl	%eax, %r13d
	jl	.L469
	pabsd	48(%rsp), %xmm0
	movd	%xmm0, %eax
	cmpl	%eax, %r13d
	jg	.L469
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	%r14, %rdx
	movl	%ebp, %r9d
	movl	%r13d, %ecx
	movl	232(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 160
	movl	232(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 168
	movl	232(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 176
	movl	232(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 184
	pushq	184(%rsp)
	.cfi_def_cfa_offset 192
	movq	72(%rsp), %rdi
	movq	56(%rsp), %rsi
	call	*%rbx
	movslq	264(%rsp), %rdx
	addq	$48, %rsp
	.cfi_def_cfa_offset 144
	salq	$3, %rdx
	leaq	(%r15,%rdx), %rdi
	cmpq	%rdi, %r15
	jnb	.L473
	subq	%rdx, %rdi
	xorl	%esi, %esi
	call	memset
.L473:
	movl	224(%rsp), %eax
	movq	workperm(%rip), %rcx
	leal	-1(%rax), %edx
	movslq	%edx, %rax
	testl	%edx, %edx
	js	.L472
	movq	8(%rsp), %rsi
	movq	144(%rsp), %rdi
	.p2align 4,,10
	.p2align 3
.L476:
	movslq	(%rsi,%rax,4), %rdx
	movl	(%rdi,%rdx,4), %edx
	movl	%edx, (%rcx,%rax,4)
	subq	$1, %rax
	testl	%eax, %eax
	jns	.L476
.L472:
	movq	16(%rsp), %rax
	movq	%r15, %r10
	xorl	%r9d, %r9d
	movl	%r13d, %r15d
	movq	workperm(%rip), %rcx
	xorl	%r8d, %r8d
	movl	(%rax), %eax
	movq	%rcx, %r13
	movl	%eax, 76(%rsp)
	movl	224(%rsp), %eax
	testl	%eax, %eax
	jle	.L475
	.p2align 4,,10
	.p2align 3
.L482:
	movslq	%r9d, %rcx
	leaq	0(,%rcx,4), %rsi
	leaq	0(%r13,%rsi), %rdi
	movl	(%rdi), %r11d
	cmpl	%r15d, (%r14,%rcx,4)
	jle	.L487
	leaq	1(%rcx), %r12
	leaq	4(%rsi), %rax
	movl	%r9d, %ebx
	movl	$1, %edx
	jmp	.L479
	.p2align 4,,10
	.p2align 3
.L488:
	movl	%ebp, %ebx
.L479:
	cmpl	0(%r13,%rax), %r11d
	leal	1(%rbx), %ebp
	cmovne	%r8d, %edx
	addq	$4, %rax
	cmpl	-4(%r14,%rax), %r15d
	jl	.L488
	testl	%edx, %edx
	je	.L512
.L477:
	leal	1(%rbp), %r9d
	cmpl	%r9d, 224(%rsp)
	jg	.L482
	movq	16(%rsp), %r8
	movl	76(%rsp), %eax
	movl	%r15d, %r13d
	cmpl	%eax, (%r8)
	jle	.L475
	movq	64(%rsp), %rax
	movl	%r13d, %ecx
	movq	%r14, %rdx
	movl	$2, (%rax)
	movq	160(%rsp), %rax
	movl	(%rax), %ebx
	movl	224(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 152
	movl	224(%rsp), %eax
	pushq	%rax
	.cfi_def_cfa_offset 160
	pushq	176(%rsp)
	.cfi_def_cfa_offset 168
	pushq	%r10
	.cfi_def_cfa_offset 176
	movq	176(%rsp), %r9
	movq	40(%rsp), %rsi
	movq	56(%rsp), %rdi
	call	*200(%rsp)
	movq	192(%rsp), %rax
	movl	%ebx, %ecx
	addq	$32, %rsp
	.cfi_def_cfa_offset 144
	movabsq	$-9223090553287868407, %rdx
	xorl	$27421, %ecx
	addl	(%rax), %ecx
	andl	$32767, %ecx
	movq	%rcx, %rax
	imulq	%rdx
	leaq	(%rdx,%rcx), %rax
	sarq	$14, %rax
	movq	%rax, %rdx
	salq	$15, %rdx
	subq	%rax, %rdx
	movq	160(%rsp), %rax
	subq	%rdx, %rcx
	movl	%ecx, (%rax)
	jmp	.L461
	.p2align 4,,10
	.p2align 3
.L469:
	movq	64(%rsp), %rax
	movl	$0, (%rax)
.L461:
	addq	$88, %rsp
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
.L511:
	.cfi_restore_state
	testq	%rdx, %rdx
	je	.L486
	bsrq	%rdx, %rbp
	xorl	$63, %ebp
	jmp	.L465
	.p2align 4,,10
	.p2align 3
.L486:
	xorl	%ebp, %ebp
	jmp	.L465
	.p2align 4,,10
	.p2align 3
.L509:
	movq	workperm(%rip), %rdi
	call	free
	jmp	.L463
	.p2align 4,,10
	.p2align 3
.L512:
	movl	%ebp, %edx
	addq	8(%rsp), %rsi
	movl	%r9d, 32(%rsp)
	subl	%r9d, %edx
	movq	%r10, 152(%rsp)
	addl	$1, %edx
	movq	%rcx, 48(%rsp)
	call	sortparallel
	movl	32(%rsp), %r9d
	xorl	%r8d, %r8d
	movq	152(%rsp), %r10
	cmpl	%ebx, %r9d
	jg	.L477
	movq	48(%rsp), %rcx
	subl	%r9d, %ebx
	movq	16(%rsp), %rdx
	leaq	2(%rcx,%rbx), %rcx
	.p2align 4,,10
	.p2align 3
.L481:
	movl	-4(%r13,%r12,4), %eax
	cmpl	%eax, 0(%r13,%r12,4)
	je	.L480
	movl	%r12d, %eax
	movq	%r12, %rsi
	movl	%r15d, -4(%r14,%r12,4)
	sarl	$6, %eax
	andl	$63, %esi
	addl	$1, (%rdx)
	cltq
	movq	bit(,%rsi,8), %rsi
	orq	%rsi, (%r10,%rax,8)
.L480:
	addq	$1, %r12
	cmpq	%r12, %rcx
	jne	.L481
	jmp	.L477
	.p2align 4,,10
	.p2align 3
.L487:
	movl	%r9d, %ebp
	jmp	.L477
.L475:
	movq	64(%rsp), %rax
	movl	$1, (%rax)
	jmp	.L461
.L485:
	xorl	%esi, %esi
	jmp	.L466
.L510:
	movl	$.LC11, %edi
	call	alloc_error
	.cfi_endproc
.LFE31:
	.size	doref, .-doref
	.p2align 4
	.globl	nautil_freedyn
	.type	nautil_freedyn, @function
nautil_freedyn:
.LFB39:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	movq	workperm(%rip), %rdi
	testq	%rdi, %rdi
	je	.L514
	call	free
.L514:
	movq	$0, workperm(%rip)
	movq	$0, workperm_sz(%rip)
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE39:
	.size	nautil_freedyn, .-nautil_freedyn
	.globl	nauty_kill_request
	.bss
	.align 4
	.type	nauty_kill_request, @object
	.size	nauty_kill_request, 4
nauty_kill_request:
	.zero	4
	.globl	labelorg
	.align 4
	.type	labelorg, @object
	.size	labelorg, 4
labelorg:
	.zero	4
	.local	workperm_sz
	.comm	workperm_sz,8,8
	.local	workperm
	.comm	workperm,8,8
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
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC0:
	.byte	15
	.byte	14
	.byte	13
	.byte	12
	.byte	11
	.byte	10
	.byte	9
	.byte	8
	.byte	7
	.byte	6
	.byte	5
	.byte	4
	.byte	3
	.byte	2
	.byte	1
	.byte	0
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC1:
	.long	0
	.long	1076101120
	.align 8
.LC2:
	.long	-1717986918
	.long	1069128089
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
