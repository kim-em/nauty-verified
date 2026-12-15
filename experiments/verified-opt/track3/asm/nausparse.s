	.file	"nausparse.c"
	.text
	.p2align 4
	.type	sortindirect, @function
sortindirect:
.LFB31:
	.cfi_startproc
	cmpl	$1, %edx
	jle	.L109
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movl	%edx, %r15d
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movl	$1, %r14d
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	leal	-1(%r14), %r9d
	movq	%rdi, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movq	%rsi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$544, %rsp
	.cfi_def_cfa_offset 600
	movq	%rdi, -104(%rsp)
	movl	%edx, -96(%rsp)
	cmpl	$10, %r15d
	jle	.L115
	.p2align 4,,10
	.p2align 3
.L3:
	movslq	0(%r13), %rax
	movslq	%r15d, %rbx
	leaq	0(,%rbx,4), %r8
	movq	%rbx, -120(%rsp)
	movl	(%r12,%rax,4), %ecx
	movl	%r15d, %eax
	leaq	-4(%r13,%r8), %rdi
	sarl	%eax
	movslq	(%rdi), %rdx
	cltq
	leaq	0(,%rax,4), %r11
	movslq	0(%r13,%rax,4), %rax
	movl	(%r12,%rdx,4), %esi
	movl	(%r12,%rax,4), %eax
	cmpl	$319, %r15d
	jg	.L9
	cmpl	%eax, %ecx
	jg	.L10
	cmpl	%esi, %ecx
	movl	%esi, %r10d
	cmovge	%ecx, %r10d
	cmpl	%esi, %eax
	cmovle	%eax, %r10d
.L11:
	cmpq	%rdi, %r13
	ja	.L4
	movq	%r13, %r8
	leaq	4(%r13), %rbx
	movq	%rdi, %rax
	movq	%r13, %r11
	.p2align 4,,10
	.p2align 3
.L20:
	movl	(%r8), %esi
	movq	%r8, %rdx
	cmpl	%ecx, %r10d
	jl	.L112
	jne	.L21
	movl	(%r11), %edx
	movl	%esi, (%r11)
	addq	$4, %r11
	movl	%edx, (%r8)
.L21:
	movq	%rbx, %rdx
	addq	$4, %r8
	addq	$4, %rbx
	cmpq	%rdi, %rdx
	jbe	.L116
.L22:
	movq	%r11, %rsi
	movq	%rdx, %r10
	movq	%rdx, %rcx
	subq	%r11, %r10
	subq	%r13, %rsi
	movq	%rax, %r11
	sarq	$2, %r10
	sarq	$2, %rsi
	cmpl	%esi, %r10d
	movl	%r10d, -112(%rsp)
	cmovle	%r10d, %esi
	subq	%rdi, %r11
	sarq	$2, %r11
	movslq	%esi, %r8
	movl	%r11d, -108(%rsp)
	leaq	0(,%r8,4), %rbp
	subq	%rbp, %rcx
	testl	%esi, %esi
	jle	.L28
	movl	$16, %edi
	subq	%rbp, %rdi
	addq	%rdx, %rdi
	cmpq	%rdi, %r13
	leaq	16(%r13), %rdi
	setnb	%bl
	cmpq	%rdi, %rcx
	setnb	%dil
	orb	%bl, %dil
	je	.L29
	cmpl	$1, %esi
	je	.L29
	movl	%esi, %ebx
	cmpl	$3, %esi
	jle	.L73
	movl	%esi, %r8d
	xorl	%edi, %edi
	shrl	$2, %r8d
	salq	$4, %r8
	.p2align 4,,10
	.p2align 3
.L31:
	movdqu	0(%r13,%rdi), %xmm0
	movdqu	(%rcx,%rdi), %xmm1
	movups	%xmm1, 0(%r13,%rdi)
	movups	%xmm0, (%rcx,%rdi)
	addq	$16, %rdi
	cmpq	%rdi, %r8
	jne	.L31
	movl	%esi, %ebx
	andl	$-4, %ebx
	movl	%ebx, %r8d
	leaq	0(,%r8,4), %rdi
	addq	%rdi, %rcx
	addq	%r13, %rdi
	cmpl	%esi, %ebx
	je	.L28
	subl	%ebx, %esi
	movl	%esi, %ebx
	cmpl	$1, %esi
	je	.L33
.L30:
	salq	$2, %r8
	leaq	0(%r13,%r8), %rsi
	subq	%rbp, %r8
	addq	%rdx, %r8
	movq	(%rsi), %rbp
	movq	(%r8), %xmm0
	movq	%xmm0, (%rsi)
	movq	%rbp, (%r8)
	movl	%ebx, %r8d
	andl	$-2, %r8d
	movl	%r8d, %esi
	salq	$2, %rsi
	addq	%rsi, %rcx
	addq	%rsi, %rdi
	cmpl	%r8d, %ebx
	je	.L28
.L33:
	movl	(%rdi), %esi
	movl	(%rcx), %r8d
	movl	%r8d, (%rdi)
	movl	%esi, (%rcx)
.L28:
	subq	%r13, %rax
	leal	-1(%r15), %ecx
	sarq	$2, %rax
	subl	%eax, %ecx
	movl	%r15d, %eax
	cmpl	%r11d, %ecx
	cmovg	%r11d, %ecx
	subl	%ecx, %eax
	cltq
	leaq	0(%r13,%rax,4), %rax
	testl	%ecx, %ecx
	jle	.L43
	movq	-120(%rsp), %rdi
	movslq	%ecx, %rbx
	leaq	16(%rdx), %r8
	subq	%rbx, %rdi
	leaq	0(%r13,%rdi,4), %rsi
	cmpq	%r8, %rsi
	leaq	16(%r13,%rdi,4), %r8
	setnb	%bpl
	cmpq	%r8, %rdx
	setnb	%r8b
	orb	%bpl, %r8b
	je	.L39
	cmpl	$1, %ecx
	je	.L39
	movl	%ecx, %r8d
	cmpl	$3, %ecx
	jle	.L74
	movl	%ecx, %ebx
	xorl	%r8d, %r8d
	shrl	$2, %ebx
	salq	$4, %rbx
	.p2align 4,,10
	.p2align 3
.L41:
	movdqu	(%rdx,%r8), %xmm0
	movdqu	(%rsi,%r8), %xmm2
	movups	%xmm2, (%rdx,%r8)
	movups	%xmm0, (%rsi,%r8)
	addq	$16, %r8
	cmpq	%r8, %rbx
	jne	.L41
	movl	%ecx, %ebp
	andl	$-4, %ebp
	movl	%ebp, %ebx
	leaq	0(,%rbx,4), %rsi
	addq	%rsi, %rax
	addq	%rdx, %rsi
	cmpl	%ecx, %ebp
	je	.L43
	subl	%ebp, %ecx
	movl	%ecx, %r8d
	cmpl	$1, %ecx
	je	.L45
.L40:
	addq	%rbx, %rdi
	leaq	(%rdx,%rbx,4), %rdx
	leaq	0(%r13,%rdi,4), %rcx
	movq	(%rdx), %rdi
	movq	(%rcx), %rbx
	movq	%rbx, (%rdx)
	movq	%rdi, (%rcx)
	movl	%r8d, %ecx
	andl	$-2, %ecx
	movl	%ecx, %edx
	salq	$2, %rdx
	addq	%rdx, %rax
	addq	%rdx, %rsi
	cmpl	%ecx, %r8d
	je	.L43
.L45:
	movl	(%rsi), %edx
	movl	(%rax), %ecx
	movl	%ecx, (%rsi)
	movl	%edx, (%rax)
.L43:
	cmpl	%r11d, %r10d
	jle	.L117
	cmpl	$1, %r10d
	jle	.L49
	movslq	%r9d, %r9
	salq	$4, %r9
	movl	%r10d, -96(%rsp,%r9)
	cmpl	$1, %r11d
	jle	.L113
.L50:
	subl	%r11d, %r15d
	movslq	%r14d, %rax
	movslq	%r15d, %rdx
	salq	$4, %rax
	movl	%r11d, %r15d
	leaq	0(%r13,%rdx,4), %rdx
	movl	%r11d, -96(%rsp,%rax)
	movq	%rdx, -104(%rsp,%rax)
	movslq	%r14d, %rax
	addl	$1, %r14d
.L56:
	salq	$4, %rax
	leal	-1(%r14), %r9d
	movq	-104(%rsp,%rax), %r13
	cmpl	$10, %r15d
	jg	.L3
.L115:
	cmpl	$1, %r15d
	jle	.L4
	movq	%r13, %rdi
	subl	$1, %r15d
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L8:
	movq	%rdi, %rax
	addq	$4, %rdi
	movslq	4(%rax), %rcx
	movslq	(%rax), %r11
	movq	%rdi, %rsi
	movq	%rcx, %r8
	movl	(%r12,%rcx,4), %ecx
	cmpl	(%r12,%r11,4), %ecx
	jge	.L5
	movl	%r11d, 4(%rax)
	testl	%edx, %edx
	je	.L65
	movslq	-4(%rax), %r10
	cmpl	%ecx, (%r12,%r10,4)
	jle	.L58
	movl	%r10d, (%rax)
	cmpl	$1, %edx
	je	.L65
	movslq	-8(%rax), %r11
	leaq	-4(%rax), %rsi
	cmpl	%ecx, (%r12,%r11,4)
	jle	.L5
	movl	%r11d, -4(%rax)
	cmpl	$2, %edx
	je	.L65
	movslq	-12(%rax), %r11
	leaq	-8(%rax), %rsi
	cmpl	(%r12,%r11,4), %ecx
	jge	.L5
	movl	%r11d, -8(%rax)
	cmpl	$3, %edx
	je	.L65
	movslq	-16(%rax), %r11
	leaq	-12(%rax), %rsi
	cmpl	%ecx, (%r12,%r11,4)
	jle	.L5
	movl	%r11d, -12(%rax)
	cmpl	$4, %edx
	je	.L65
	movslq	-20(%rax), %r11
	leaq	-16(%rax), %rsi
	cmpl	%ecx, (%r12,%r11,4)
	jle	.L5
	movl	%r11d, -16(%rax)
	cmpl	$5, %edx
	je	.L65
	movslq	-24(%rax), %r11
	leaq	-20(%rax), %rsi
	cmpl	%ecx, (%r12,%r11,4)
	jle	.L5
	movl	%r11d, -20(%rax)
	cmpl	$6, %edx
	je	.L65
	movslq	-28(%rax), %r11
	leaq	-24(%rax), %rsi
	cmpl	%ecx, (%r12,%r11,4)
	jle	.L5
	movl	%r11d, -24(%rax)
	cmpl	$7, %edx
	je	.L65
	movslq	-32(%rax), %r11
	leaq	-28(%rax), %rsi
	movq	%r11, %r10
	cmpl	%ecx, (%r12,%r11,4)
	jle	.L5
	movl	%r10d, -28(%rax)
	movq	%r13, %rsi
.L5:
	addl	$1, %edx
	movl	%r8d, (%rsi)
	cmpl	%r15d, %edx
	jne	.L8
.L4:
	testl	%r9d, %r9d
	je	.L1
.L51:
	leal	-1(%r9), %eax
	movl	%r9d, %r14d
	cltq
	movq	%rax, %rdx
	salq	$4, %rdx
	movl	-96(%rsp,%rdx), %r15d
	jmp	.L56
	.p2align 4,,10
	.p2align 3
.L26:
	jne	.L25
	movl	(%rax), %esi
	subq	$4, %rax
	movl	%esi, (%rdi)
	movl	%ecx, 4(%rax)
.L25:
	subq	$4, %rdi
.L112:
	cmpq	%rdi, %r8
	ja	.L22
	movslq	(%rdi), %rsi
	movq	%rsi, %rcx
	cmpl	%r10d, (%r12,%rsi,4)
	jge	.L26
	cmpq	%rdi, %r8
	ja	.L22
	movl	(%r8), %edx
	subq	$4, %rdi
	movl	%esi, (%r8)
	addq	$4, %r8
	movl	%edx, 4(%rdi)
	movq	%rbx, %rdx
	addq	$4, %rbx
	cmpq	%rdi, %rdx
	ja	.L22
.L116:
	movslq	(%r8), %rdx
	movl	(%r12,%rdx,4), %ecx
	jmp	.L20
.L9:
	movslq	4(%r13), %rdx
	movslq	8(%r13), %r10
	movl	(%r12,%rdx,4), %edx
	movl	(%r12,%r10,4), %r10d
	cmpl	%ecx, %edx
	jl	.L12
	cmpl	%ecx, %r10d
	movl	%ecx, %ebx
	cmovge	%r10d, %ebx
	cmpl	%r10d, %edx
	cmovg	%ebx, %edx
.L13:
	movslq	-4(%r13,%r11), %r10
	movslq	4(%r13,%r11), %r11
	movl	(%r12,%r10,4), %r10d
	movl	(%r12,%r11,4), %r11d
	cmpl	%eax, %r10d
	jg	.L14
	cmpl	%r11d, %r10d
	cmovl	%r11d, %r10d
	cmpl	%eax, %r11d
	cmovge	%eax, %r10d
.L15:
	movslq	-12(%r13,%r8), %rax
	movslq	-8(%r13,%r8), %r8
	movl	(%r12,%rax,4), %eax
	movl	(%r12,%r8,4), %r8d
	cmpl	%r8d, %eax
	jg	.L16
	cmpl	%esi, %eax
	cmovl	%esi, %eax
	cmpl	%esi, %r8d
	cmovle	%r8d, %eax
.L17:
	cmpl	%r10d, %edx
	jg	.L18
	cmpl	%eax, %edx
	cmovl	%eax, %edx
	cmpl	%eax, %r10d
	cmovg	%edx, %r10d
	jmp	.L11
.L117:
	movl	-108(%rsp), %ebx
	cmpl	$1, %ebx
	jle	.L53
	subl	%ebx, %r15d
	movslq	%r9d, %r9
	movslq	%r15d, %rax
	salq	$4, %r9
	cmpl	$1, -112(%rsp)
	leaq	0(%r13,%rax,4), %rax
	movl	%ebx, -96(%rsp,%r9)
	movq	%rax, -104(%rsp,%r9)
	jle	.L113
.L54:
	movl	-112(%rsp), %ebx
	movslq	%r14d, %rax
	salq	$4, %rax
	movq	%r13, -104(%rsp,%rax)
	movl	%ebx, %r15d
	movl	%ebx, -96(%rsp,%rax)
	movslq	%r14d, %rax
	addl	$1, %r14d
	jmp	.L56
	.p2align 4,,10
	.p2align 3
.L65:
	movq	%r13, %rsi
	jmp	.L5
.L18:
	cmpl	%eax, %r10d
	cmovl	%eax, %r10d
	cmpl	%eax, %edx
	cmovle	%edx, %r10d
	jmp	.L11
.L16:
	cmpl	%esi, %r8d
	cmovl	%esi, %r8d
	cmpl	%esi, %eax
	cmovg	%r8d, %eax
	jmp	.L17
.L14:
	cmpl	%eax, %r11d
	cmovge	%r11d, %eax
	cmpl	%r11d, %r10d
	cmovg	%eax, %r10d
	jmp	.L15
.L12:
	cmpl	%r10d, %edx
	cmovl	%r10d, %edx
	cmpl	%ecx, %r10d
	cmovge	%ecx, %edx
	jmp	.L13
.L10:
	cmpl	%esi, %eax
	cmovl	%esi, %eax
	cmpl	%esi, %ecx
	cmovle	%ecx, %eax
	movl	%eax, %r10d
	jmp	.L11
.L113:
	movl	%r14d, %r9d
	jmp	.L51
.L53:
	cmpl	$1, -112(%rsp)
	jle	.L4
	movl	%r9d, %r14d
	jmp	.L54
.L49:
	cmpl	$1, %r11d
	jle	.L4
	movl	%r9d, %r14d
	jmp	.L50
.L58:
	movq	%rax, %rsi
	jmp	.L5
.L39:
	leaq	(%rdx,%rbx,4), %rdi
	.p2align 4,,10
	.p2align 3
.L47:
	movl	(%rax), %esi
	movl	(%rdx), %ecx
	addq	$4, %rdx
	addq	$4, %rax
	movl	%esi, -4(%rdx)
	movl	%ecx, -4(%rax)
	cmpq	%rdx, %rdi
	jne	.L47
	jmp	.L43
.L29:
	leaq	0(%r13,%r8,4), %r8
	movq	%r13, %rsi
	.p2align 4,,10
	.p2align 3
.L35:
	movl	(%rcx), %ebx
	movl	(%rsi), %edi
	addq	$4, %rsi
	addq	$4, %rcx
	movl	%ebx, -4(%rsi)
	movl	%edi, -4(%rcx)
	cmpq	%r8, %rsi
	jne	.L35
	jmp	.L28
.L1:
	addq	$544, %rsp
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
.L109:
	.cfi_restore 3
	.cfi_restore 6
	.cfi_restore 12
	.cfi_restore 13
	.cfi_restore 14
	.cfi_restore 15
	ret
.L74:
	.cfi_def_cfa_offset 600
	.cfi_offset 3, -56
	.cfi_offset 6, -48
	.cfi_offset 12, -40
	.cfi_offset 13, -32
	.cfi_offset 14, -24
	.cfi_offset 15, -16
	movq	%rdx, %rsi
	xorl	%ebx, %ebx
	jmp	.L40
.L73:
	movq	%r13, %rdi
	xorl	%r8d, %r8d
	jmp	.L30
	.cfi_endproc
.LFE31:
	.size	sortindirect, .-sortindirect
	.p2align 4
	.type	sortints, @function
sortints:
.LFB32:
	.cfi_startproc
	cmpl	$1, %esi
	jle	.L224
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movl	$1, %r11d
	movq	%rdi, %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movl	%esi, %r14d
	leal	-1(%r11), %r9d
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
	subq	$544, %rsp
	.cfi_def_cfa_offset 600
	movq	%rdi, -104(%rsp)
	movl	%esi, -96(%rsp)
	cmpl	$10, %r14d
	jle	.L229
	.p2align 4,,10
	.p2align 3
.L120:
	movslq	%r14d, %rbx
	movl	%r14d, %edx
	movl	(%r15), %eax
	sarl	%edx
	leaq	0(,%rbx,4), %rdi
	movq	%rbx, -120(%rsp)
	movslq	%edx, %rdx
	leaq	-4(%r15,%rdi), %rbp
	leaq	0(,%rdx,4), %r8
	movl	0(%rbp), %esi
	movl	(%r15,%rdx,4), %edx
	cmpl	$319, %r14d
	jg	.L126
	cmpl	%edx, %eax
	jg	.L127
	cmpl	%esi, %eax
	cmovl	%esi, %eax
	cmpl	%esi, %edx
	cmovle	%edx, %eax
.L128:
	cmpq	%rbp, %r15
	ja	.L121
	movq	%r15, %rdi
	leaq	4(%r15), %r10
	movq	%rbp, %rdx
	movq	%r15, %r8
	.p2align 4,,10
	.p2align 3
.L137:
	movq	%rdi, %rcx
	cmpl	%eax, (%rdi)
	jg	.L227
	jne	.L138
	movl	(%r8), %ecx
	addq	$4, %r8
	movl	%ecx, (%rdi)
	movl	%eax, -4(%r8)
.L138:
	movq	%r10, %rcx
.L144:
	addq	$4, %rdi
	addq	$4, %r10
	cmpq	%rbp, %rcx
	jbe	.L137
.L139:
	movq	%r8, %rdi
	movq	%rcx, %r10
	movq	%rdx, %r12
	movq	%rcx, %rsi
	subq	%r8, %r10
	subq	%r15, %rdi
	sarq	$2, %r10
	sarq	$2, %rdi
	cmpl	%edi, %r10d
	movl	%r10d, -112(%rsp)
	cmovle	%r10d, %edi
	subq	%rbp, %r12
	movq	%r12, %r13
	movslq	%edi, %r8
	sarq	$2, %r13
	leaq	0(,%r8,4), %rbx
	movl	%r13d, -108(%rsp)
	subq	%rbx, %rsi
	testl	%edi, %edi
	jle	.L145
	movl	$16, %ebp
	subq	%rbx, %rbp
	addq	%rcx, %rbp
	cmpq	%rbp, %r15
	leaq	16(%r15), %rbp
	setnb	%r12b
	cmpq	%rbp, %rsi
	setnb	%bpl
	orb	%r12b, %bpl
	je	.L146
	cmpl	$1, %edi
	je	.L146
	movl	%edi, %ebp
	cmpl	$3, %edi
	jle	.L189
	movd	%eax, %xmm5
	shrl	$2, %ebp
	xorl	%r8d, %r8d
	pshufd	$0, %xmm5, %xmm0
	salq	$4, %rbp
	.p2align 4,,10
	.p2align 3
.L148:
	movdqu	(%rsi,%r8), %xmm1
	movups	%xmm1, (%r15,%r8)
	movups	%xmm0, (%rsi,%r8)
	addq	$16, %r8
	cmpq	%rbp, %r8
	jne	.L148
	movl	%edi, %ebp
	andl	$-4, %ebp
	movl	%ebp, %r12d
	leaq	0(,%r12,4), %r8
	addq	%r8, %rsi
	addq	%r15, %r8
	cmpl	%ebp, %edi
	je	.L145
	subl	%ebp, %edi
	movl	%edi, %ebp
	cmpl	$1, %edi
	je	.L150
.L147:
	leaq	(%rcx,%r12,4), %rdi
	movd	%eax, %xmm3
	subq	%rbx, %rdi
	pshufd	$0xe0, %xmm3, %xmm0
	movq	(%rdi), %rbx
	movq	%rbx, (%r15,%r12,4)
	movl	%ebp, %ebx
	andl	$-2, %ebx
	movq	%xmm0, (%rdi)
	movl	%ebx, %edi
	salq	$2, %rdi
	addq	%rdi, %rsi
	addq	%rdi, %r8
	cmpl	%ebp, %ebx
	je	.L145
.L150:
	movl	(%rsi), %edi
	movl	%edi, (%r8)
	movl	%eax, (%rsi)
.L145:
	subq	%r15, %rdx
	leal	-1(%r14), %esi
	sarq	$2, %rdx
	subl	%edx, %esi
	movl	%r13d, %edx
	cmpl	%r13d, %esi
	cmovle	%esi, %edx
	movl	%r14d, %esi
	subl	%edx, %esi
	movslq	%esi, %rsi
	leaq	(%r15,%rsi,4), %rdi
	testl	%edx, %edx
	jle	.L160
	movq	-120(%rsp), %rbx
	movslq	%edx, %r8
	leaq	16(%rcx), %rbp
	subq	%r8, %rbx
	leaq	(%r15,%rbx,4), %rsi
	cmpq	%rbp, %rsi
	leaq	16(%r15,%rbx,4), %rbp
	setnb	%r12b
	cmpq	%rbp, %rcx
	setnb	%bpl
	orb	%r12b, %bpl
	je	.L156
	cmpl	$1, %edx
	je	.L156
	movl	%edx, %ebp
	cmpl	$3, %edx
	jle	.L190
	movd	%eax, %xmm6
	shrl	$2, %ebp
	xorl	%r8d, %r8d
	pshufd	$0, %xmm6, %xmm0
	salq	$4, %rbp
	.p2align 4,,10
	.p2align 3
.L158:
	movdqu	(%rcx,%r8), %xmm2
	movups	%xmm2, (%rsi,%r8)
	movups	%xmm0, (%rcx,%r8)
	addq	$16, %r8
	cmpq	%r8, %rbp
	jne	.L158
	movl	%edx, %r12d
	andl	$-4, %r12d
	movl	%r12d, %r8d
	leaq	0(,%r8,4), %rsi
	addq	%rsi, %rdi
	addq	%rcx, %rsi
	cmpl	%edx, %r12d
	je	.L160
	subl	%r12d, %edx
	movl	%edx, %ebp
	cmpl	$1, %edx
	je	.L162
.L157:
	leaq	(%rcx,%r8,4), %rdx
	addq	%rbx, %r8
	movd	%eax, %xmm4
	movq	(%rdx), %rcx
	pshufd	$0xe0, %xmm4, %xmm0
	movq	%rcx, (%r15,%r8,4)
	movl	%ebp, %ecx
	andl	$-2, %ecx
	movq	%xmm0, (%rdx)
	movl	%ecx, %edx
	salq	$2, %rdx
	addq	%rdx, %rdi
	addq	%rdx, %rsi
	cmpl	%ebp, %ecx
	je	.L160
.L162:
	movl	(%rsi), %edx
	movl	%edx, (%rdi)
	movl	%eax, (%rsi)
.L160:
	cmpl	%r13d, %r10d
	jle	.L230
	cmpl	$1, %r10d
	jle	.L166
	movslq	%r9d, %r9
	salq	$4, %r9
	movl	%r10d, -96(%rsp,%r9)
	cmpl	$1, %r13d
	jle	.L228
.L167:
	subl	%r13d, %r14d
	movslq	%r11d, %rax
	movslq	%r14d, %rdx
	salq	$4, %rax
	movl	%r13d, %r14d
	leaq	(%r15,%rdx,4), %rdx
	movl	%r13d, -96(%rsp,%rax)
	movq	%rdx, -104(%rsp,%rax)
	movslq	%r11d, %rax
	addl	$1, %r11d
.L173:
	salq	$4, %rax
	leal	-1(%r11), %r9d
	movq	-104(%rsp,%rax), %r15
	cmpl	$10, %r14d
	jg	.L120
.L229:
	cmpl	$1, %r14d
	jle	.L121
	movq	%r15, %rdi
	subl	$1, %r14d
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L125:
	movq	%rdi, %rax
	addq	$4, %rdi
	movl	4(%rax), %ecx
	movl	(%rax), %r8d
	movq	%rdi, %rsi
	cmpl	%ecx, %r8d
	jle	.L122
	movl	%r8d, 4(%rax)
	testl	%edx, %edx
	je	.L182
	movl	-4(%rax), %esi
	cmpl	%esi, %ecx
	jge	.L175
	movl	%esi, (%rax)
	cmpl	$1, %edx
	je	.L182
	movl	-8(%rax), %r8d
	leaq	-4(%rax), %rsi
	cmpl	%r8d, %ecx
	jge	.L122
	movl	%r8d, -4(%rax)
	cmpl	$2, %edx
	je	.L182
	movl	-12(%rax), %r8d
	leaq	-8(%rax), %rsi
	cmpl	%ecx, %r8d
	jle	.L122
	movl	%r8d, -8(%rax)
	cmpl	$3, %edx
	je	.L182
	movl	-16(%rax), %r8d
	leaq	-12(%rax), %rsi
	cmpl	%ecx, %r8d
	jle	.L122
	movl	%r8d, -12(%rax)
	cmpl	$4, %edx
	je	.L182
	movl	-20(%rax), %r8d
	leaq	-16(%rax), %rsi
	cmpl	%r8d, %ecx
	jge	.L122
	movl	%r8d, -16(%rax)
	cmpl	$5, %edx
	je	.L182
	movl	-24(%rax), %r8d
	leaq	-20(%rax), %rsi
	cmpl	%r8d, %ecx
	jge	.L122
	movl	%r8d, -20(%rax)
	cmpl	$6, %edx
	je	.L182
	movl	-28(%rax), %r8d
	leaq	-24(%rax), %rsi
	cmpl	%r8d, %ecx
	jge	.L122
	movl	%r8d, -24(%rax)
	cmpl	$7, %edx
	je	.L182
	movl	-32(%rax), %r8d
	leaq	-28(%rax), %rsi
	cmpl	%ecx, %r8d
	jle	.L122
	movl	%r8d, -28(%rax)
	movq	%r15, %rsi
.L122:
	addl	$1, %edx
	movl	%ecx, (%rsi)
	cmpl	%edx, %r14d
	jne	.L125
.L121:
	testl	%r9d, %r9d
	je	.L118
.L168:
	leal	-1(%r9), %eax
	movl	%r9d, %r11d
	cltq
	movq	%rax, %rdx
	salq	$4, %rdx
	movl	-96(%rsp,%rdx), %r14d
	jmp	.L173
	.p2align 4,,10
	.p2align 3
.L143:
	jne	.L142
	movl	(%rdx), %esi
	subq	$4, %rdx
	movl	%esi, 0(%rbp)
	movl	%eax, 4(%rdx)
.L142:
	subq	$4, %rbp
.L227:
	cmpq	%rbp, %rdi
	ja	.L139
	movl	0(%rbp), %esi
	cmpl	%eax, %esi
	jge	.L143
	cmpq	%rbp, %rdi
	ja	.L139
	movl	(%rdi), %ecx
	subq	$4, %rbp
	movl	%esi, (%rdi)
	movl	%ecx, 4(%rbp)
	movq	%r10, %rcx
	jmp	.L144
.L126:
	movl	4(%r15), %ecx
	movl	8(%r15), %r10d
	cmpl	%eax, %ecx
	jl	.L129
	cmpl	%eax, %r10d
	cmovge	%r10d, %eax
	cmpl	%r10d, %ecx
	cmovg	%eax, %ecx
.L130:
	movl	-4(%r15,%r8), %eax
	movl	4(%r15,%r8), %r8d
	cmpl	%edx, %eax
	jg	.L131
	cmpl	%r8d, %eax
	cmovl	%r8d, %eax
	cmpl	%edx, %r8d
	cmovge	%edx, %eax
.L132:
	movl	-12(%r15,%rdi), %edx
	movl	-8(%r15,%rdi), %edi
	cmpl	%edi, %edx
	jg	.L133
	cmpl	%esi, %edx
	cmovl	%esi, %edx
	cmpl	%esi, %edi
	cmovle	%edi, %edx
.L134:
	cmpl	%eax, %ecx
	jg	.L135
	cmpl	%edx, %ecx
	cmovl	%edx, %ecx
	cmpl	%edx, %eax
	cmovg	%ecx, %eax
	jmp	.L128
.L230:
	movl	-108(%rsp), %ebx
	cmpl	$1, %ebx
	jle	.L170
	subl	%ebx, %r14d
	movslq	%r9d, %r9
	movslq	%r14d, %rax
	salq	$4, %r9
	cmpl	$1, -112(%rsp)
	leaq	(%r15,%rax,4), %rax
	movl	%ebx, -96(%rsp,%r9)
	movq	%rax, -104(%rsp,%r9)
	jle	.L228
.L171:
	movl	-112(%rsp), %ebx
	movslq	%r11d, %rax
	salq	$4, %rax
	movq	%r15, -104(%rsp,%rax)
	movl	%ebx, %r14d
	movl	%ebx, -96(%rsp,%rax)
	movslq	%r11d, %rax
	addl	$1, %r11d
	jmp	.L173
	.p2align 4,,10
	.p2align 3
.L182:
	movq	%r15, %rsi
	jmp	.L122
.L127:
	cmpl	%esi, %edx
	cmovl	%esi, %edx
	cmpl	%esi, %eax
	cmovg	%edx, %eax
	jmp	.L128
.L135:
	cmpl	%edx, %eax
	cmovl	%edx, %eax
	cmpl	%edx, %ecx
	cmovle	%ecx, %eax
	jmp	.L128
.L133:
	cmpl	%esi, %edi
	cmovl	%esi, %edi
	cmpl	%esi, %edx
	cmovg	%edi, %edx
	jmp	.L134
.L131:
	cmpl	%edx, %r8d
	cmovge	%r8d, %edx
	cmpl	%r8d, %eax
	cmovg	%edx, %eax
	jmp	.L132
.L129:
	cmpl	%r10d, %ecx
	cmovl	%r10d, %ecx
	cmpl	%eax, %r10d
	cmovge	%eax, %ecx
	jmp	.L130
.L228:
	movl	%r11d, %r9d
	jmp	.L168
.L166:
	cmpl	$1, %r13d
	jle	.L121
	movl	%r9d, %r11d
	jmp	.L167
.L170:
	cmpl	$1, -112(%rsp)
	jle	.L121
	movl	%r9d, %r11d
	jmp	.L171
.L175:
	movq	%rax, %rsi
	jmp	.L122
.L156:
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L164:
	movl	(%rcx,%rdx,4), %esi
	movl	%esi, (%rdi,%rdx,4)
	movl	%eax, (%rcx,%rdx,4)
	addq	$1, %rdx
	cmpq	%rdx, %r8
	jne	.L164
	jmp	.L160
.L146:
	xorl	%edi, %edi
	.p2align 4,,10
	.p2align 3
.L152:
	movl	(%rsi,%rdi,4), %ebx
	movl	%ebx, (%r15,%rdi,4)
	movl	%eax, (%rsi,%rdi,4)
	addq	$1, %rdi
	cmpq	%r8, %rdi
	jne	.L152
	jmp	.L145
.L118:
	addq	$544, %rsp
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
.L224:
	.cfi_restore 3
	.cfi_restore 6
	.cfi_restore 12
	.cfi_restore 13
	.cfi_restore 14
	.cfi_restore 15
	ret
.L190:
	.cfi_def_cfa_offset 600
	.cfi_offset 3, -56
	.cfi_offset 6, -48
	.cfi_offset 12, -40
	.cfi_offset 13, -32
	.cfi_offset 14, -24
	.cfi_offset 15, -16
	movq	%rcx, %rsi
	xorl	%r8d, %r8d
	jmp	.L157
.L189:
	movq	%r15, %r8
	xorl	%r12d, %r12d
	jmp	.L147
	.cfi_endproc
.LFE32:
	.size	sortints, .-sortints
	.p2align 4
	.type	sortweights, @function
sortweights:
.LFB33:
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
	jle	.L231
	movq	%rdi, -40(%rsp)
	movq	%rdi, %r15
	movl	%edx, -32(%rsp)
	movl	$1, -80(%rsp)
	.p2align 4,,10
	.p2align 3
.L288:
	movl	-80(%rsp), %eax
	movq	-104(%rsp), %r10
	subl	$1, %eax
	movl	%eax, -76(%rsp)
	movq	%r15, %rax
	subq	-48(%rsp), %rax
	addq	%rax, %r10
	cmpl	$10, -108(%rsp)
	movq	%rax, -88(%rsp)
	jle	.L341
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
	jg	.L239
	cmpl	%eax, %edx
	jg	.L240
	cmpl	%r8d, %edx
	cmovl	%r8d, %edx
	cmpl	%r8d, %eax
	cmovle	%eax, %edx
.L241:
	cmpq	%rcx, %r15
	jbe	.L249
	movl	$0, -112(%rsp)
	movq	%r10, %r8
	movq	%r15, %rdi
	xorl	%r13d, %r13d
	.p2align 4,,10
	.p2align 3
.L250:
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
	jle	.L262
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
	je	.L274
	cmpq	%r9, -72(%rsp)
	setbe	%r10b
	cmpq	%r12, %r8
	setnb	%bl
	orb	%r10b, %bl
	je	.L274
	movl	%ecx, %r10d
	cmpl	$3, %ecx
	jle	.L305
	movl	%ecx, %ebx
	movd	%edx, %xmm7
	xorl	%r10d, %r10d
	shrl	$2, %ebx
	pshufd	$0, %xmm7, %xmm1
	salq	$4, %rbx
	.p2align 4,,10
	.p2align 3
.L276:
	movdqu	(%rdi,%r10), %xmm4
	movups	%xmm4, (%rsi,%r10)
	movups	%xmm1, (%rdi,%r10)
	movdqu	(%r8,%r10), %xmm0
	movdqu	(%r9,%r10), %xmm5
	movups	%xmm5, (%r8,%r10)
	movups	%xmm0, (%r9,%r10)
	addq	$16, %r10
	cmpq	%r10, %rbx
	jne	.L276
	movl	%ecx, %ebp
	andl	$-4, %ebp
	movl	%ebp, %ebx
	leaq	0(,%rbx,4), %rsi
	leaq	(%r8,%rsi), %r9
	addq	%rsi, %rax
	addq	%rsi, %r11
	addq	%rdi, %rsi
	cmpl	%ecx, %ebp
	je	.L262
	subl	%ebp, %ecx
	movl	%ecx, %r10d
	cmpl	$1, %ecx
	je	.L278
.L275:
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
	je	.L262
.L278:
	movl	(%rsi), %ecx
	movl	%ecx, (%r11)
	movl	%edx, (%rsi)
	movl	(%r9), %edx
	movl	(%rax), %ecx
	movl	%ecx, (%r9)
	movl	%edx, (%rax)
.L262:
	cmpl	-112(%rsp), %r13d
	jge	.L342
	movl	-112(%rsp), %edi
	cmpl	$1, %edi
	jle	.L282
	movslq	-76(%rsp), %rax
	salq	$4, %rax
	movl	%edi, -32(%rsp,%rax)
	cmpl	$1, %r13d
	jle	.L340
.L283:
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
.L289:
	salq	$4, %rax
	movq	-40(%rsp,%rax), %r15
	jmp	.L288
.L249:
	addq	%r10, %rsi
	movq	%r15, %rbx
	leaq	4(%r10), %rbp
	movq	%rcx, %r9
	movq	%r15, %r12
	movq	%rsi, %r11
	movq	%r10, %r13
	.p2align 4,,10
	.p2align 3
.L252:
	leaq	-4(%rbp), %r8
	movq	%rbx, %rdi
	cmpl	%edx, (%rbx)
	jle	.L254
	cmpq	%rbx, %r9
	jnb	.L255
	jmp	.L343
	.p2align 4,,10
	.p2align 3
.L257:
	jne	.L256
	movl	(%rcx), %eax
	subq	$4, %r11
	subq	$4, %rcx
	movl	%eax, (%r9)
	movl	%edx, 4(%rcx)
	movl	4(%r11), %r14d
	movl	(%rsi), %eax
	movl	%r14d, (%rsi)
	movl	%eax, 4(%r11)
.L256:
	subq	$4, %r9
	subq	$4, %rsi
	cmpq	%rbx, %r9
	jb	.L339
.L255:
	movl	(%r9), %eax
	cmpl	%edx, %eax
	jge	.L257
	cmpq	%rbx, %r9
	jb	.L339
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
.L259:
	movq	%rax, %rbx
	addq	$4, %rbp
	cmpq	%r9, %rax
	jbe	.L252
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
.L253:
	testl	%esi, %esi
	jle	.L250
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
	je	.L263
	leaq	15(%rax), %rbx
	subq	%r9, %rbx
	cmpq	$30, %rbx
	jbe	.L263
	movl	%esi, -72(%rsp)
	cmpl	$3, %esi
	jle	.L304
	movl	%esi, %ebx
	movd	%edx, %xmm6
	xorl	%r11d, %r11d
	shrl	$2, %ebx
	pshufd	$0, %xmm6, %xmm1
	salq	$4, %rbx
	.p2align 4,,10
	.p2align 3
.L265:
	movdqu	(%rax,%r11), %xmm2
	movups	%xmm2, (%r15,%r11)
	movups	%xmm1, (%rax,%r11)
	movdqu	(%r10,%r11), %xmm0
	movdqu	(%r9,%r11), %xmm3
	movups	%xmm3, (%r10,%r11)
	movups	%xmm0, (%r9,%r11)
	addq	$16, %r11
	cmpq	%r11, %rbx
	jne	.L265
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
	je	.L250
	subl	%r14d, %esi
	movl	%esi, -72(%rsp)
	cmpl	$1, %esi
	je	.L268
.L264:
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
	je	.L250
.L268:
	movl	0(%rbp), %eax
	movq	-96(%rsp), %rsi
	movl	%eax, (%rsi)
	movl	%edx, 0(%rbp)
	movl	(%rbx), %eax
	movl	(%r11), %esi
	movl	%esi, (%rbx)
	movl	%eax, (%r11)
	jmp	.L250
	.p2align 4,,10
	.p2align 3
.L254:
	jne	.L251
	movl	(%r12), %eax
	addq	$4, %r13
	addq	$4, %r12
	movl	%eax, (%rbx)
	movl	%edx, -4(%r12)
	movl	-4(%r13), %eax
	movl	-4(%rbp), %edi
	movl	%edi, -4(%r13)
	movl	%eax, -4(%rbp)
.L251:
	leaq	4(%rbx), %rax
	movq	%rbp, %r8
	movq	%rax, %rdi
	jmp	.L259
.L342:
	cmpl	$1, %r13d
	jle	.L286
	movl	-108(%rsp), %edx
	movslq	-76(%rsp), %rax
	subl	%r13d, %edx
	salq	$4, %rax
	cmpl	$1, -112(%rsp)
	movslq	%edx, %rdx
	movl	%r13d, -32(%rsp,%rax)
	leaq	(%r15,%rdx,4), %rdx
	movq	%rdx, -40(%rsp,%rax)
	jle	.L340
.L287:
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
	jmp	.L289
.L239:
	movl	4(%r15), %edi
	movl	8(%r15), %ebx
	cmpl	%edx, %edi
	jl	.L242
	cmpl	%edx, %ebx
	cmovge	%ebx, %edx
	cmpl	%ebx, %edi
	cmovg	%edx, %edi
.L243:
	movl	-4(%r15,%r11), %edx
	movl	4(%r15,%r11), %r11d
	cmpl	%eax, %edx
	jg	.L244
	cmpl	%r11d, %edx
	cmovl	%r11d, %edx
	cmpl	%eax, %r11d
	cmovge	%eax, %edx
.L245:
	movl	-12(%r15,%r9), %eax
	movl	-8(%r15,%r9), %r9d
	cmpl	%r9d, %eax
	jg	.L246
	cmpl	%r8d, %eax
	cmovl	%r8d, %eax
	cmpl	%r8d, %r9d
	cmovle	%r9d, %eax
.L247:
	cmpl	%edx, %edi
	jg	.L248
	cmpl	%eax, %edi
	cmovl	%eax, %edi
	cmpl	%eax, %edx
	cmovg	%edi, %edx
	jmp	.L241
.L341:
	movl	-108(%rsp), %eax
	cmpl	$1, %eax
	jle	.L234
	subl	$1, %eax
	movq	%r15, %r11
	movq	%r10, %r9
	xorl	%ecx, %ecx
	movl	%eax, %r12d
	.p2align 4,,10
	.p2align 3
.L238:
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
	jle	.L235
	movl	%ebx, 4(%rax)
	movl	(%rdx), %edi
	movl	%edi, 4(%rdx)
	testl	%ecx, %ecx
	je	.L298
	movl	-4(%rax), %edi
	cmpl	%edi, %esi
	jge	.L291
	movl	%edi, (%rax)
	movl	-4(%rdx), %edi
	movl	%edi, (%rdx)
	cmpl	$1, %ecx
	je	.L298
	movl	-8(%rax), %ebx
	leaq	-4(%rax), %r8
	leaq	-4(%rdx), %rdi
	cmpl	%esi, %ebx
	jle	.L235
	movl	%ebx, -4(%rax)
	movl	-8(%rdx), %edi
	movl	%edi, -4(%rdx)
	cmpl	$2, %ecx
	je	.L298
	movl	-12(%rax), %ebx
	leaq	-8(%rax), %r8
	leaq	-8(%rdx), %rdi
	cmpl	%esi, %ebx
	jle	.L235
	movl	%ebx, -8(%rax)
	movl	-12(%rdx), %edi
	movl	%edi, -8(%rdx)
	cmpl	$3, %ecx
	je	.L298
	movl	-16(%rax), %ebx
	leaq	-12(%rax), %r8
	leaq	-12(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L235
	movl	%ebx, -12(%rax)
	movl	-16(%rdx), %edi
	movl	%edi, -12(%rdx)
	cmpl	$4, %ecx
	je	.L298
	movl	-20(%rax), %ebx
	leaq	-16(%rax), %r8
	leaq	-16(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L235
	movl	%ebx, -16(%rax)
	movl	-20(%rdx), %edi
	movl	%edi, -16(%rdx)
	cmpl	$5, %ecx
	je	.L298
	movl	-24(%rax), %ebx
	leaq	-20(%rax), %r8
	leaq	-20(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L235
	movl	%ebx, -20(%rax)
	movl	-24(%rdx), %edi
	movl	%edi, -20(%rdx)
	cmpl	$6, %ecx
	je	.L298
	movl	-28(%rax), %ebx
	leaq	-24(%rax), %r8
	leaq	-24(%rdx), %rdi
	cmpl	%ebx, %esi
	jge	.L235
	movl	%ebx, -24(%rax)
	movl	-28(%rdx), %edi
	movl	%edi, -24(%rdx)
	cmpl	$7, %ecx
	je	.L298
	movl	-32(%rax), %ebx
	leaq	-28(%rax), %r8
	leaq	-28(%rdx), %rdi
	cmpl	%esi, %ebx
	jle	.L235
	movl	%ebx, -28(%rax)
	movl	-32(%rdx), %eax
	movq	%r10, %rdi
	movq	%r15, %r8
	movl	%eax, -28(%rdx)
.L235:
	addl	$1, %ecx
	movl	%esi, (%r8)
	movl	%ebp, (%rdi)
	cmpl	%ecx, %r12d
	jne	.L238
.L234:
	movl	-76(%rsp), %eax
	testl	%eax, %eax
	je	.L231
.L284:
	movl	-76(%rsp), %edi
	leal	-1(%rdi), %eax
	movl	%edi, -80(%rsp)
	cltq
	movq	%rax, %rdx
	salq	$4, %rdx
	movl	-32(%rsp,%rdx), %ecx
	movl	%ecx, -108(%rsp)
	jmp	.L289
	.p2align 4,,10
	.p2align 3
.L298:
	movq	%r10, %rdi
	movq	%r15, %r8
	jmp	.L235
.L240:
	cmpl	%r8d, %eax
	cmovl	%r8d, %eax
	cmpl	%r8d, %edx
	cmovg	%eax, %edx
	jmp	.L241
.L248:
	cmpl	%eax, %edx
	cmovl	%eax, %edx
	cmpl	%eax, %edi
	cmovle	%edi, %edx
	jmp	.L241
.L246:
	cmpl	%r8d, %r9d
	cmovl	%r8d, %r9d
	cmpl	%r8d, %eax
	cmovg	%r9d, %eax
	jmp	.L247
.L244:
	cmpl	%eax, %r11d
	cmovge	%r11d, %eax
	cmpl	%r11d, %edx
	cmovg	%eax, %edx
	jmp	.L245
.L242:
	cmpl	%ebx, %edi
	cmovl	%ebx, %edi
	cmpl	%edx, %ebx
	cmovge	%edx, %edi
	jmp	.L243
.L340:
	movl	-80(%rsp), %eax
	movl	%eax, -76(%rsp)
	jmp	.L284
.L286:
	cmpl	$1, -112(%rsp)
	jle	.L234
	movl	-76(%rsp), %eax
	movl	%eax, -80(%rsp)
	jmp	.L287
.L282:
	cmpl	$1, %r13d
	jle	.L234
	movl	-76(%rsp), %eax
	movl	%eax, -80(%rsp)
	jmp	.L283
.L291:
	movq	%rdx, %rdi
	movq	%rax, %r8
	jmp	.L235
.L231:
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
.L274:
	.cfi_restore_state
	xorl	%ecx, %ecx
	.p2align 4,,10
	.p2align 3
.L280:
	movl	(%rdi,%rcx,4), %esi
	movl	%esi, (%r11,%rcx,4)
	movl	%edx, (%rdi,%rcx,4)
	movl	(%r8,%rcx,4), %esi
	movl	(%rax,%rcx,4), %r9d
	movl	%r9d, (%r8,%rcx,4)
	movl	%esi, (%rax,%rcx,4)
	addq	$1, %rcx
	cmpq	%rcx, %r14
	jne	.L280
	jmp	.L262
.L263:
	xorl	%esi, %esi
	.p2align 4,,10
	.p2align 3
.L270:
	movl	(%rax,%rsi,4), %ebx
	movl	%ebx, (%r15,%rsi,4)
	movl	%edx, (%rax,%rsi,4)
	movl	(%r10,%rsi,4), %ebx
	movl	(%r9,%rsi,4), %ebp
	movl	%ebp, (%r10,%rsi,4)
	movl	%ebx, (%r9,%rsi,4)
	addq	$1, %rsi
	cmpq	%rsi, %r11
	jne	.L270
	jmp	.L250
.L305:
	movq	%r8, %r9
	movq	%rdi, %rsi
	xorl	%ebx, %ebx
	jmp	.L275
.L304:
	movq	%r15, -96(%rsp)
	movq	%rax, %rbp
	movq	%r9, %r11
	movq	%r10, %rbx
	movq	$0, -56(%rsp)
	jmp	.L264
.L339:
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
	jmp	.L253
.L343:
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
	jmp	.L253
	.cfi_endproc
.LFE33:
	.size	sortweights, .-sortweights
	.p2align 4
	.globl	nausparse_freedyn
	.type	nausparse_freedyn, @function
nausparse_freedyn:
.LFB50:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	movq	vmark1(%rip), %rdi
	testq	%rdi, %rdi
	je	.L345
	call	free
.L345:
	movq	vmark2(%rip), %rdi
	movq	$0, vmark1(%rip)
	movq	$0, vmark1_sz(%rip)
	testq	%rdi, %rdi
	je	.L346
	call	free
.L346:
	movq	work1(%rip), %rdi
	movq	$0, vmark2(%rip)
	movq	$0, vmark2_sz(%rip)
	testq	%rdi, %rdi
	je	.L347
	call	free
.L347:
	movq	work2(%rip), %rdi
	movq	$0, work1(%rip)
	movq	$0, work1_sz(%rip)
	testq	%rdi, %rdi
	je	.L348
	call	free
.L348:
	movq	work3(%rip), %rdi
	movq	$0, work2(%rip)
	movq	$0, work2_sz(%rip)
	testq	%rdi, %rdi
	je	.L349
	call	free
.L349:
	movq	work4(%rip), %rdi
	movq	$0, work3(%rip)
	movq	$0, work3_sz(%rip)
	testq	%rdi, %rdi
	je	.L350
	call	free
.L350:
	movq	snwork(%rip), %rdi
	movq	$0, work4(%rip)
	movq	$0, work4_sz(%rip)
	testq	%rdi, %rdi
	je	.L351
	call	free
.L351:
	movq	$0, snwork(%rip)
	movq	$0, snwork_sz(%rip)
	addq	$8, %rsp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE50:
	.size	nausparse_freedyn, .-nausparse_freedyn
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC0:
	.string	"testcanlab_sg"
	.text
	.p2align 4
	.globl	updatecan_sg
	.type	updatecan_sg, @function
updatecan_sg:
.LFB27:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rdi, %r8
	movq	%rsi, %r15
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
	movq	%rdx, %rbx
	movl	%ecx, %edx
	movslq	%r9d, %rcx
	movq	%rcx, %rbp
	subq	$72, %rsp
	.cfi_def_cfa_offset 128
	movq	8(%rdi), %rax
	movq	40(%rdi), %r12
	movq	8(%rsi), %r13
	movq	24(%rsi), %r14
	movq	%rax, (%rsp)
	movq	24(%rdi), %rax
	movq	%rax, 8(%rsp)
	movq	32(%rdi), %rax
	movq	%rax, 16(%rsp)
	movq	32(%rsi), %rax
	movq	%rax, 24(%rsp)
	movq	40(%rsi), %rax
	movq	%rax, 32(%rsp)
	movq	work1_sz(%rip), %rax
	cmpq	%rax, %rcx
	jbe	.L375
	testq	%rax, %rax
	jne	.L407
.L376:
	leaq	0(,%rcx,4), %rdi
	movl	%edx, 56(%rsp)
	movq	%r8, 48(%rsp)
	movq	%rcx, work1_sz(%rip)
	movq	%rcx, 40(%rsp)
	call	nauty_zalloc
	movq	40(%rsp), %rcx
	movq	48(%rsp), %r8
	testq	%rax, %rax
	movq	%rax, work1(%rip)
	movl	56(%rsp), %edx
	je	.L408
.L375:
	movq	(%r8), %rax
	movl	%ebp, 16(%r15)
	movq	%rax, (%r15)
	testl	%ebp, %ebp
	jle	.L377
	movq	work1(%rip), %rdi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L378:
	movslq	(%rbx,%rax,4), %rsi
	movl	%eax, (%rdi,%rsi,4)
	addq	$1, %rax
	cmpq	%rax, %rcx
	jne	.L378
	testl	%edx, %edx
	je	.L390
.L388:
	movslq	%edx, %r10
	movq	work1(%rip), %rdi
	movslq	-4(%r14,%r10,4), %r15
	addq	-8(%r13,%r10,8), %r15
	cmpl	%edx, %ebp
	jle	.L374
	.p2align 4,,10
	.p2align 3
.L386:
	movslq	(%rbx,%r10,4), %rax
	movq	8(%rsp), %rdx
	movq	%r15, 0(%r13,%r10,8)
	movq	(%rsp), %rsi
	movslq	(%rdx,%rax,4), %rdx
	movl	%edx, (%r14,%r10,4)
	movslq	(%rbx,%r10,4), %rax
	movq	(%rsi,%rax,8), %rsi
	testq	%r12, %r12
	je	.L409
	testq	%rdx, %rdx
	je	.L383
	movq	16(%rsp), %rax
	salq	$2, %rsi
	leaq	0(,%r15,4), %r8
	leaq	(%rax,%rsi), %r11
	movq	24(%rsp), %rax
	addq	%r12, %rsi
	leaq	(%rax,%r8), %r9
	addq	32(%rsp), %r8
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L384:
	movslq	(%r11,%rax,4), %rcx
	movl	(%rdi,%rcx,4), %ecx
	movl	%ecx, (%r9,%rax,4)
	movl	(%rsi,%rax,4), %ecx
	movl	%ecx, (%r8,%rax,4)
	addq	$1, %rax
	cmpq	%rdx, %rax
	jne	.L384
.L406:
	addq	%rax, %r15
.L383:
	addq	$1, %r10
	cmpl	%r10d, %ebp
	jg	.L386
.L374:
	addq	$72, %rsp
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
.L390:
	.cfi_restore_state
	xorl	%r15d, %r15d
	xorl	%r10d, %r10d
	jmp	.L386
	.p2align 4,,10
	.p2align 3
.L409:
	testq	%rdx, %rdx
	je	.L383
	movq	16(%rsp), %rax
	leaq	(%rax,%rsi,4), %r8
	movq	24(%rsp), %rax
	leaq	(%rax,%r15,4), %rsi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L385:
	movslq	(%r8,%rax,4), %rcx
	movl	(%rdi,%rcx,4), %ecx
	movl	%ecx, (%rsi,%rax,4)
	addq	$1, %rax
	cmpq	%rdx, %rax
	jne	.L385
	jmp	.L406
.L407:
	movq	%rdi, 40(%rsp)
	movq	work1(%rip), %rdi
	movq	%rcx, 56(%rsp)
	movl	%edx, 48(%rsp)
	call	free
	movq	56(%rsp), %rcx
	movl	48(%rsp), %edx
	movq	40(%rsp), %r8
	jmp	.L376
.L377:
	testl	%edx, %edx
	je	.L374
	jmp	.L388
.L408:
	movl	$.LC0, %edi
	call	alloc_error
	.cfi_endproc
.LFE27:
	.size	updatecan_sg, .-updatecan_sg
	.section	.rodata.str1.1
.LC1:
	.string	"init_sg"
	.text
	.p2align 4
	.globl	init_sg
	.type	init_sg, @function
init_sg:
.LFB34:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	subq	$8, %rsp
	.cfi_def_cfa_offset 32
	movq	40(%rsp), %rax
	movl	(%rax), %eax
	testl	%eax, %eax
	je	.L411
	movq	%rdi, %rbp
	movq	48(%rdx), %rax
	movslq	16(%rdi), %rdi
	movq	%rdx, %rbx
	cmpq	%rax, %rdi
	ja	.L438
.L412:
	movq	56(%rbx), %rax
	cmpq	%rdi, %rax
	jnb	.L415
	testq	%rax, %rax
	jne	.L439
.L416:
	movq	%rdi, 56(%rbx)
	salq	$2, %rdi
	call	nauty_zalloc
	movq	%rax, 24(%rbx)
	testq	%rax, %rax
	je	.L414
.L415:
	movq	0(%rbp), %rdi
	movq	64(%rbx), %rax
	cmpq	%rax, %rdi
	jbe	.L417
	testq	%rax, %rax
	jne	.L440
.L418:
	movq	%rdi, 64(%rbx)
	salq	$2, %rdi
	call	nauty_zalloc
	movq	%rax, 32(%rbx)
	testq	%rax, %rax
	je	.L414
	movq	0(%rbp), %rdi
.L417:
	movl	16(%rbp), %eax
	movq	%rdi, (%rbx)
	movl	%eax, 16(%rbx)
.L411:
	movq	48(%rsp), %rax
	movl	$0, (%rax)
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L438:
	.cfi_restore_state
	testq	%rax, %rax
	jne	.L441
.L413:
	movq	%rdi, 48(%rbx)
	salq	$3, %rdi
	call	nauty_zalloc
	movq	%rax, 8(%rbx)
	testq	%rax, %rax
	je	.L414
	movslq	16(%rbp), %rdi
	jmp	.L412
	.p2align 4,,10
	.p2align 3
.L440:
	movq	32(%rbx), %rdi
	call	free
	movq	0(%rbp), %rdi
	jmp	.L418
	.p2align 4,,10
	.p2align 3
.L441:
	movq	8(%rdx), %rdi
	call	free
	movslq	16(%rbp), %rdi
	jmp	.L413
	.p2align 4,,10
	.p2align 3
.L439:
	movq	24(%rbx), %rdi
	call	free
	movslq	16(%rbp), %rdi
	jmp	.L416
.L414:
	movl	$.LC1, %edi
	call	alloc_error
	.cfi_endproc
.LFE34:
	.size	init_sg, .-init_sg
	.p2align 4
	.globl	cheapautom_sg
	.type	cheapautom_sg, @function
cheapautom_sg:
.LFB38:
	.cfi_startproc
	xorl	%eax, %eax
	testl	%edx, %edx
	jne	.L442
	testl	%ecx, %ecx
	jle	.L449
	xorl	%r9d, %r9d
	movl	%ecx, %r8d
	jmp	.L447
	.p2align 4,,10
	.p2align 3
.L445:
	addl	$1, %edx
	cmpl	%edx, %ecx
	jle	.L452
.L447:
	movslq	%edx, %rax
	subl	$1, %r8d
	cmpl	(%rdi,%rax,4), %esi
	jge	.L445
	addl	$1, %edx
	movslq	%edx, %rax
	.p2align 4,,10
	.p2align 3
.L446:
	movl	%eax, %edx
	addq	$1, %rax
	cmpl	-4(%rdi,%rax,4), %esi
	jl	.L446
	addl	$1, %edx
	addl	$1, %r9d
	cmpl	%edx, %ecx
	jg	.L447
.L452:
	addl	$1, %r9d
	movl	$4, %eax
	cmpl	%eax, %r9d
	cmovl	%eax, %r9d
.L444:
	xorl	%eax, %eax
	cmpl	%r9d, %r8d
	setle	%al
.L442:
	ret
.L449:
	movl	%ecx, %r8d
	movl	$4, %r9d
	jmp	.L444
	.cfi_endproc
.LFE38:
	.size	cheapautom_sg, .-cheapautom_sg
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC2:
	.string	"Error: WORDSIZE mismatch in nausparse.c\n"
	.align 8
.LC3:
	.string	"Error: nausparse.c version mismatch\n"
	.text
	.p2align 4
	.globl	nausparse_check
	.type	nausparse_check, @function
nausparse_check:
.LFB49:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	cmpl	$64, %edi
	jne	.L457
	cmpl	$29299, %ecx
	jle	.L458
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 8
	ret
.L457:
	.cfi_restore_state
	movl	$.LC2, %edi
	movl	$40, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
.L458:
	movl	$.LC3, %edi
	movl	$36, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE49:
	.size	nausparse_check, .-nausparse_check
	.section	.rodata.str1.1
.LC4:
	.string	"bestcell_sg"
	.text
	.p2align 4
	.globl	targetcell_sg
	.type	targetcell_sg, @function
targetcell_sg:
.LFB40:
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
	movq	%rsi, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movq	%rdx, %r12
	movl	%ecx, %edx
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$72, %rsp
	.cfi_def_cfa_offset 128
	movl	128(%rsp), %eax
	movl	144(%rsp), %ebx
	testl	%eax, %eax
	js	.L460
	movslq	%eax, %rcx
	leaq	0(,%rcx,4), %rsi
	cmpl	%edx, (%r12,%rcx,4)
	jg	.L542
.L460:
	cmpl	%r8d, %edx
	jle	.L462
.L543:
	xorl	%eax, %eax
	testl	%ebx, %ebx
	jg	.L464
	jmp	.L459
	.p2align 4,,10
	.p2align 3
.L495:
	addl	$1, %eax
	addq	$4, %r12
	cmpl	%eax, %ebx
	je	.L500
.L464:
	cmpl	(%r12), %edx
	jge	.L495
.L459:
	addq	$72, %rsp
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
.L542:
	.cfi_restore_state
	testl	%eax, %eax
	je	.L500
	cmpl	%edx, -4(%r12,%rsi)
	jle	.L459
	cmpl	%r8d, %edx
	jg	.L543
	.p2align 4,,10
	.p2align 3
.L462:
	movq	8(%rdi), %rax
	movslq	%ebx, %rbp
	movq	%rax, 16(%rsp)
	movq	24(%rdi), %rax
	movq	%rax, 24(%rsp)
	movq	32(%rdi), %rax
	movq	%rax, 32(%rsp)
	movq	work1_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L465
	testq	%rax, %rax
	jne	.L544
.L466:
	leaq	0(,%rbp,4), %rdi
	movl	%edx, 8(%rsp)
	movq	%rbp, work1_sz(%rip)
	call	nauty_zalloc
	movl	8(%rsp), %edx
	testq	%rax, %rax
	movq	%rax, work1(%rip)
	je	.L469
.L465:
	movq	work2_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L467
	testq	%rax, %rax
	jne	.L545
.L468:
	leaq	0(,%rbp,4), %rdi
	movl	%edx, 8(%rsp)
	movq	%rbp, work2_sz(%rip)
	call	nauty_zalloc
	movl	8(%rsp), %edx
	testq	%rax, %rax
	movq	%rax, work2(%rip)
	je	.L469
.L467:
	movq	work3_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L470
	testq	%rax, %rax
	jne	.L546
.L471:
	leaq	0(,%rbp,4), %rdi
	movl	%edx, 8(%rsp)
	movq	%rbp, work3_sz(%rip)
	call	nauty_zalloc
	movl	8(%rsp), %edx
	testq	%rax, %rax
	movq	%rax, work3(%rip)
	je	.L469
.L470:
	movq	work4_sz(%rip), %rax
	cmpq	%rax, %rbp
	ja	.L547
.L472:
	movl	%ebx, %eax
	movq	work1(%rip), %r8
	xorl	%r14d, %r14d
	xorl	%esi, %esi
	shrl	$31, %eax
	movq	work2(%rip), %rbp
	addl	%ebx, %eax
	sarl	%eax
	cltq
	leaq	(%r8,%rax,4), %r15
	testl	%ebx, %ebx
	jg	.L478
	jmp	.L479
	.p2align 4,,10
	.p2align 3
.L475:
	movslq	0(%r13,%rax,4), %rax
	addl	$1, %esi
	movl	%ebx, 0(%rbp,%rax,4)
	cmpl	%esi, %ebx
	jle	.L548
.L478:
	movslq	%esi, %rax
	cmpl	(%r12,%rax,4), %edx
	jge	.L475
	movslq	%r14d, %rdi
	movl	%esi, (%r8,%rdi,4)
	.p2align 4,,10
	.p2align 3
.L476:
	movslq	0(%r13,%rax,4), %rcx
	addq	$1, %rax
	movl	%r14d, 0(%rbp,%rcx,4)
	cmpl	-4(%r12,%rax,4), %edx
	jl	.L476
	movl	%eax, %ecx
	addl	$1, %r14d
	subl	%esi, %ecx
	movl	%eax, %esi
	movl	%ecx, (%r15,%rdi,4)
	cmpl	%esi, %ebx
	jg	.L478
.L548:
	testl	%r14d, %r14d
	je	.L479
	movq	work3(%rip), %r12
	movl	%r14d, %esi
	movq	work4(%rip), %r9
	leal	-1(%r14), %ecx
	leaq	0(,%rsi,4), %rdx
	leaq	(%r12,%rdx), %rax
	cmpq	%rax, %r9
	jnb	.L502
	leaq	(%r9,%rdx), %rax
	cmpq	%rax, %r12
	jb	.L499
.L502:
	movq	%r9, %rdi
	xorl	%esi, %esi
	movq	%r8, 56(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%r9, 8(%rsp)
	movq	%rdx, 40(%rsp)
	call	memset
	movq	40(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r12, %rdi
	call	memset
	movq	8(%rsp), %r9
	movq	48(%rsp), %rcx
	movq	56(%rsp), %r8
.L482:
	leaq	4(%r8,%rcx,4), %rax
	movq	%r9, 40(%rsp)
	movq	%r8, %r11
	movq	%r9, %r10
	movq	%rax, 8(%rsp)
	movq	16(%rsp), %r9
	movl	%r14d, 16(%rsp)
	movq	24(%rsp), %r14
	movq	%r8, 24(%rsp)
	movq	32(%rsp), %r8
	.p2align 4,,10
	.p2align 3
.L484:
	movslq	(%r11), %rax
	movslq	0(%r13,%rax,4), %rdx
	movslq	(%r14,%rdx,4), %rcx
	movq	(%r9,%rdx,8), %rax
	testq	%rcx, %rcx
	je	.L491
	leaq	(%r8,%rax,4), %rdx
	addq	%rcx, %rax
	leaq	(%r8,%rax,4), %rcx
	movq	%rdx, %rsi
	.p2align 4,,10
	.p2align 3
.L487:
	movslq	(%rsi), %rax
	movslq	0(%rbp,%rax,4), %rax
	cmpl	%eax, %ebx
	je	.L486
	addl	$1, (%r12,%rax,4)
.L486:
	addq	$4, %rsi
	cmpq	%rsi, %rcx
	jne	.L487
	.p2align 4,,10
	.p2align 3
.L490:
	movslq	(%rdx), %rax
	movslq	0(%rbp,%rax,4), %rax
	cmpl	%eax, %ebx
	je	.L488
	leaq	(%r12,%rax,4), %rsi
	movl	(%rsi), %edi
	testl	%edi, %edi
	jle	.L489
	cmpl	(%r15,%rax,4), %edi
	jge	.L489
	addl	$1, (%r10)
.L489:
	movl	$0, (%rsi)
.L488:
	addq	$4, %rdx
	cmpq	%rcx, %rdx
	jne	.L490
.L491:
	addq	$4, %r11
	addq	$4, %r10
	cmpq	%r11, 8(%rsp)
	jne	.L484
	movq	40(%rsp), %r9
	movl	16(%rsp), %r14d
	movq	24(%rsp), %r8
	movl	(%r9), %ecx
	cmpl	$1, %r14d
	je	.L492
	leal	-2(%r14), %esi
	movl	$1, %eax
	xorl	%edi, %edi
	addq	$2, %rsi
	.p2align 4,,10
	.p2align 3
.L494:
	movl	(%r9,%rax,4), %edx
	cmpl	%edx, %ecx
	jge	.L493
	movq	%rax, %rdi
	movl	%edx, %ecx
.L493:
	addq	$1, %rax
	cmpq	%rax, %rsi
	jne	.L494
	leaq	(%r8,%rdi,4), %r8
.L492:
	movl	(%r8), %eax
	addq	$72, %rsp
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
.L500:
	.cfi_restore_state
	addq	$72, %rsp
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
	.p2align 4,,10
	.p2align 3
.L547:
	.cfi_restore_state
	testq	%rax, %rax
	jne	.L549
.L473:
	leaq	0(,%rbp,4), %rdi
	movl	%edx, 8(%rsp)
	movq	%rbp, work4_sz(%rip)
	call	nauty_zalloc
	movl	8(%rsp), %edx
	testq	%rax, %rax
	movq	%rax, work4(%rip)
	jne	.L472
.L469:
	movl	$.LC4, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L479:
	movl	%ebx, %eax
	jmp	.L459
.L549:
	movq	work4(%rip), %rdi
	movl	%edx, 8(%rsp)
	call	free
	movl	8(%rsp), %edx
	jmp	.L473
.L544:
	movq	work1(%rip), %rdi
	movl	%edx, 8(%rsp)
	call	free
	movl	8(%rsp), %edx
	jmp	.L466
.L545:
	movq	work2(%rip), %rdi
	movl	%edx, 8(%rsp)
	call	free
	movl	8(%rsp), %edx
	jmp	.L468
.L546:
	movq	work3(%rip), %rdi
	movl	%edx, 8(%rsp)
	call	free
	movl	8(%rsp), %edx
	jmp	.L471
.L499:
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L480:
	movl	$0, (%r9,%rax,4)
	movl	$0, (%r12,%rax,4)
	addq	$1, %rax
	cmpq	%rsi, %rax
	jne	.L480
	jmp	.L482
	.cfi_endproc
.LFE40:
	.size	targetcell_sg, .-targetcell_sg
	.section	.rodata.str1.1
.LC5:
	.string	"preparemarks"
	.text
	.p2align 4
	.globl	isautom_sg
	.type	isautom_sg, @function
isautom_sg:
.LFB24:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movslq	%r8d, %r15
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movl	%edx, %r12d
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rsi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%r15, %rbx
	subq	$72, %rsp
	.cfi_def_cfa_offset 128
	movq	vmark1_sz(%rip), %r9
	movq	8(%rdi), %r14
	movq	24(%rdi), %r10
	movq	32(%rdi), %rcx
	movq	vmark1(%rip), %rdi
	cmpq	%r9, %r15
	jbe	.L551
	testq	%r9, %r9
	jne	.L585
.L552:
	leaq	(%r15,%r15), %rdi
	movq	%rcx, 16(%rsp)
	movq	%r10, 8(%rsp)
	movq	%r15, vmark1_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r10
	movq	16(%rsp), %rcx
	testq	%rax, %rax
	movq	%rax, vmark1(%rip)
	je	.L586
	movl	$32000, %eax
	movq	%r15, %r9
	movw	%ax, vmark1_val(%rip)
.L551:
	testl	%ebx, %ebx
	jle	.L554
	testl	%r12d, %r12d
	leaq	(%r9,%r9), %rax
	movq	vmark1(%rip), %rdi
	movzwl	vmark1_val(%rip), %edx
	setne	%r11b
	movq	%rax, 16(%rsp)
	movq	%r15, %rax
	xorl	%r12d, %r12d
	movq	%r9, 8(%rsp)
	movl	%r11d, %r15d
	xorl	%esi, %esi
	movq	%r14, %r9
	movq	%rax, %r11
.L566:
	movslq	0(%rbp,%r12,4), %rax
	cmpl	%r12d, %eax
	setne	%r13b
	orb	%r15b, %r13b
	je	.L555
	movslq	(%r10,%r12,4), %rbx
	cmpl	%ebx, (%r10,%rax,4)
	jne	.L587
	movq	(%r9,%r12,8), %r14
	movq	(%r9,%rax,8), %r8
	cmpw	$31999, %dx
	jg	.L588
	addl	$1, %edx
.L561:
	testq	%rbx, %rbx
	je	.L567
	leaq	(%rcx,%r14,4), %rax
	addq	%rbx, %r14
	leaq	(%rcx,%r14,4), %r14
	.p2align 4,,10
	.p2align 3
.L563:
	movslq	(%rax), %rsi
	addq	$4, %rax
	movslq	0(%rbp,%rsi,4), %rsi
	movw	%dx, (%rdi,%rsi,2)
	cmpq	%r14, %rax
	jne	.L563
	leaq	(%rcx,%r8,4), %r8
	xorl	%eax, %eax
	jmp	.L565
	.p2align 4,,10
	.p2align 3
.L564:
	addq	$1, %rax
	cmpq	%rbx, %rax
	je	.L567
.L565:
	movslq	(%r8,%rax,4), %rsi
	cmpw	(%rdi,%rsi,2), %dx
	je	.L564
.L584:
	movw	%dx, vmark1_val(%rip)
.L557:
	addq	$72, %rsp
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
	.p2align 4,,10
	.p2align 3
.L567:
	.cfi_restore_state
	movl	%r13d, %esi
.L555:
	addq	$1, %r12
	cmpq	%r12, %r11
	jne	.L566
	testb	%sil, %sil
	je	.L554
	movw	%dx, vmark1_val(%rip)
.L554:
	addq	$72, %rsp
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
.L588:
	.cfi_restore_state
	cmpq	$0, 8(%rsp)
	je	.L562
	movq	16(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r11, 56(%rsp)
	movq	%rcx, 48(%rsp)
	movq	%r10, 40(%rsp)
	movq	%r9, 32(%rsp)
	movq	%r8, 24(%rsp)
	call	memset
	movq	24(%rsp), %r8
	movq	32(%rsp), %r9
	movq	40(%rsp), %r10
	movq	48(%rsp), %rcx
	movq	%rax, %rdi
	movq	56(%rsp), %r11
.L562:
	movl	$1, %edx
	jmp	.L561
	.p2align 4,,10
	.p2align 3
.L585:
	movq	%rcx, 16(%rsp)
	movq	%r10, 8(%rsp)
	call	free
	movq	16(%rsp), %rcx
	movq	8(%rsp), %r10
	jmp	.L552
.L587:
	testb	%sil, %sil
	jne	.L584
	jmp	.L557
.L586:
	movl	$.LC5, %edi
	call	alloc_error
	.cfi_endproc
.LFE24:
	.size	isautom_sg, .-isautom_sg
	.p2align 4
	.globl	testcanlab_sg
	.type	testcanlab_sg, @function
testcanlab_sg:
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
	movq	%rdx, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movslq	%r9d, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$104, %rsp
	.cfi_def_cfa_offset 160
	movq	8(%rdi), %rbx
	movq	work1_sz(%rip), %rax
	movq	32(%rdi), %r14
	movq	32(%rsi), %r15
	movq	%rcx, 88(%rsp)
	movq	%rbx, (%rsp)
	movq	24(%rdi), %rbx
	movl	%r9d, 76(%rsp)
	movq	%rbx, 8(%rsp)
	movq	8(%rsi), %rbx
	movq	%rbx, 16(%rsp)
	movq	24(%rsi), %rbx
	movq	%rbx, 24(%rsp)
	cmpq	%rax, %r12
	jbe	.L590
	testq	%rax, %rax
	jne	.L636
.L591:
	leaq	0(,%r12,4), %rdi
	movq	%r12, work1_sz(%rip)
	call	nauty_zalloc
	movq	%rax, work1(%rip)
	testq	%rax, %rax
	je	.L637
.L590:
	movq	vmark1_sz(%rip), %rax
	movq	vmark1(%rip), %rdi
	movq	%rax, 48(%rsp)
	cmpq	%rax, %r12
	jbe	.L592
	testq	%rax, %rax
	jne	.L638
.L593:
	leaq	(%r12,%r12), %rdi
	movq	%r12, vmark1_sz(%rip)
	call	nauty_zalloc
	movq	%rax, vmark1(%rip)
	testq	%rax, %rax
	je	.L639
	movl	$32000, %esi
	movq	%r12, 48(%rsp)
	movw	%si, vmark1_val(%rip)
.L592:
	movl	76(%rsp), %ecx
	testl	%ecx, %ecx
	jle	.L595
	movq	work1(%rip), %rbx
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L596:
	movslq	0(%r13,%rax,4), %rdx
	movl	%eax, (%rbx,%rdx,4)
	addq	$1, %rax
	cmpq	%rax, %r12
	jne	.L596
	movq	48(%rsp), %rax
	movq	%r12, 40(%rsp)
	xorl	%ebp, %ebp
	xorl	%edx, %edx
	movq	vmark1(%rip), %rdi
	movzwl	vmark1_val(%rip), %ecx
	addq	%rax, %rax
	movl	76(%rsp), %r12d
	movq	%rax, 80(%rsp)
	.p2align 4,,10
	.p2align 3
.L613:
	movq	16(%rsp), %rax
	movq	(%rsp), %rsi
	movl	%ebp, 36(%rsp)
	movq	(%rax,%rbp,8), %r10
	movq	24(%rsp), %rax
	movslq	(%rax,%rbp,4), %r8
	movslq	0(%r13,%rbp,4), %rax
	movq	(%rsi,%rax,8), %r9
	movq	8(%rsp), %rsi
	movl	(%rsi,%rax,4), %eax
	cmpl	%eax, %r8d
	jne	.L640
	cmpw	$31999, %cx
	jg	.L641
	addl	$1, %ecx
.L603:
	testq	%r8, %r8
	je	.L605
	leaq	(%r15,%r10,4), %r11
	addq	%r8, %r10
	movq	%r11, %rax
	leaq	(%r15,%r10,4), %rsi
	.p2align 4,,10
	.p2align 3
.L606:
	movslq	(%rax), %rdx
	addq	$4, %rax
	movw	%cx, (%rdi,%rdx,2)
	cmpq	%rax, %rsi
	jne	.L606
	leaq	(%r14,%r9,4), %rax
	addq	%r8, %r9
	leaq	(%r14,%r9,4), %r10
	movl	%r12d, %r9d
	jmp	.L609
	.p2align 4,,10
	.p2align 3
.L607:
	cmpl	%edx, %r9d
	cmovg	%edx, %r9d
	addq	$4, %rax
	cmpq	%r10, %rax
	je	.L642
.L609:
	movslq	(%rax), %rdx
	movslq	(%rbx,%rdx,4), %rsi
	movq	%rsi, %rdx
	leaq	(%rdi,%rsi,2), %rsi
	cmpw	%cx, (%rsi)
	jne	.L607
	xorl	%edx, %edx
	addq	$4, %rax
	movw	%dx, (%rsi)
	cmpq	%r10, %rax
	jne	.L609
.L642:
	cmpl	%r12d, %r9d
	jne	.L643
.L605:
	addq	$1, %rbp
	movl	$1, %edx
	cmpq	%rbp, 40(%rsp)
	jne	.L613
	movw	%cx, vmark1_val(%rip)
.L595:
	movq	88(%rsp), %rax
	movl	76(%rsp), %ebx
	movl	%ebx, (%rax)
	addq	$104, %rsp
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
	.p2align 4,,10
	.p2align 3
.L641:
	.cfi_restore_state
	cmpq	$0, 48(%rsp)
	je	.L604
	movq	80(%rsp), %rdx
	xorl	%esi, %esi
	movl	%r8d, 72(%rsp)
	movq	%r9, 64(%rsp)
	movq	%r10, 56(%rsp)
	call	memset
	movq	56(%rsp), %r10
	movq	64(%rsp), %r9
	movslq	72(%rsp), %r8
	movq	%rax, %rdi
.L604:
	movl	$1, %ecx
	jmp	.L603
.L643:
	movq	88(%rsp), %rax
	movl	36(%rsp), %ebx
	movw	%cx, vmark1_val(%rip)
	movl	%ebx, (%rax)
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L611:
	movslq	(%r11,%rax,4), %rsi
	cmpw	%cx, (%rdi,%rsi,2)
	jne	.L614
	cmpl	%esi, %r9d
	jg	.L599
.L614:
	addq	$1, %rax
	cmpq	%r8, %rax
	jb	.L611
.L612:
	addq	$104, %rsp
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
.L636:
	.cfi_restore_state
	movq	work1(%rip), %rdi
	call	free
	jmp	.L591
.L640:
	testb	%dl, %dl
	je	.L598
	movw	%cx, vmark1_val(%rip)
.L598:
	movq	88(%rsp), %rbx
	movl	36(%rsp), %edi
	movl	%edi, (%rbx)
	cmpl	%eax, %r8d
	jge	.L612
.L599:
	addq	$104, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movl	$-1, %eax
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
.L638:
	.cfi_restore_state
	call	free
	jmp	.L593
.L637:
	movl	$.LC0, %edi
	call	alloc_error
.L639:
	movl	$.LC5, %edi
	call	alloc_error
	.cfi_endproc
.LFE26:
	.size	testcanlab_sg, .-testcanlab_sg
	.p2align 4
	.globl	aresame_sg
	.type	aresame_sg, @function
aresame_sg:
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
	subq	$56, %rsp
	.cfi_def_cfa_offset 112
	movl	16(%rdi), %ebx
	cmpl	%ebx, 16(%rsi)
	jne	.L645
	movq	(%rdi), %rax
	cmpq	%rax, (%rsi)
	je	.L677
.L645:
	xorl	%eax, %eax
.L644:
	addq	$56, %rsp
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
.L677:
	.cfi_restore_state
	movq	32(%rsi), %rax
	movq	vmark1_sz(%rip), %r14
	movslq	%ebx, %r13
	movq	8(%rdi), %r9
	movq	24(%rdi), %rcx
	movq	32(%rdi), %r15
	movq	8(%rsi), %r10
	movq	%rax, (%rsp)
	movq	24(%rsi), %r8
	movq	vmark1(%rip), %rdi
	cmpq	%r14, %r13
	jbe	.L646
	testq	%r14, %r14
	jne	.L678
.L647:
	leaq	(%r13,%r13), %rdi
	movq	%r8, 32(%rsp)
	movq	%r10, 24(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%r9, 8(%rsp)
	movq	%r13, vmark1_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r9
	movq	16(%rsp), %rcx
	testq	%rax, %rax
	movq	24(%rsp), %r10
	movq	32(%rsp), %r8
	movq	%rax, vmark1(%rip)
	je	.L679
	movl	$32000, %eax
	movq	%r13, %r14
	movw	%ax, vmark1_val(%rip)
.L646:
	testl	%ebx, %ebx
	jle	.L663
	movq	%r14, %rsi
	movq	%r13, %rbx
	movq	vmark1(%rip), %rdi
	movq	%rcx, %r13
	movzwl	vmark1_val(%rip), %edx
	leaq	(%r14,%r14), %r11
	xorl	%ebp, %ebp
	movq	%r8, %r14
	xorl	%eax, %eax
	movq	%rbx, %rcx
	movq	%rsi, %r8
.L656:
	movslq	0(%r13,%rbp,4), %rbx
	cmpl	%ebx, (%r14,%rbp,4)
	jne	.L680
	movq	(%r9,%rbp,8), %r12
	cmpw	$31999, %dx
	jg	.L681
	addl	$1, %edx
.L653:
	testq	%rbx, %rbx
	je	.L662
	leaq	(%r15,%r12,4), %rax
	addq	%rbx, %r12
	leaq	(%r15,%r12,4), %r12
	.p2align 4,,10
	.p2align 3
.L658:
	movslq	(%rax), %rsi
	addq	$4, %rax
	movw	%dx, (%rdi,%rsi,2)
	cmpq	%r12, %rax
	jne	.L658
	movq	(%r10,%rbp,8), %rax
	movq	(%rsp), %rsi
	leaq	(%rsi,%rax,4), %r12
	xorl	%eax, %eax
	jmp	.L661
	.p2align 4,,10
	.p2align 3
.L660:
	addq	$1, %rax
	cmpq	%rbx, %rax
	je	.L662
.L661:
	movslq	(%r12,%rax,4), %rsi
	cmpw	%dx, (%rdi,%rsi,2)
	je	.L660
.L676:
	movw	%dx, vmark1_val(%rip)
	jmp	.L645
	.p2align 4,,10
	.p2align 3
.L662:
	addq	$1, %rbp
	movl	$1, %eax
	cmpq	%rbp, %rcx
	jne	.L656
	movw	%dx, vmark1_val(%rip)
	movl	$1, %eax
	jmp	.L644
	.p2align 4,,10
	.p2align 3
.L681:
	testq	%r8, %r8
	je	.L654
	movq	%r11, %rdx
	xorl	%esi, %esi
	movq	%rcx, 40(%rsp)
	movq	%r8, 32(%rsp)
	movq	%r10, 24(%rsp)
	movq	%r9, 16(%rsp)
	movq	%r11, 8(%rsp)
	call	memset
	movq	8(%rsp), %r11
	movq	16(%rsp), %r9
	movq	24(%rsp), %r10
	movq	32(%rsp), %r8
	movq	%rax, %rdi
	movq	40(%rsp), %rcx
.L654:
	movl	$1, %edx
	jmp	.L653
.L678:
	movq	%r8, 32(%rsp)
	movq	%r10, 24(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%r9, 8(%rsp)
	call	free
	movq	32(%rsp), %r8
	movq	24(%rsp), %r10
	movq	16(%rsp), %rcx
	movq	8(%rsp), %r9
	jmp	.L647
.L680:
	testb	%al, %al
	jne	.L676
	jmp	.L645
.L663:
	movl	$1, %eax
	jmp	.L644
.L679:
	movl	$.LC5, %edi
	call	alloc_error
	.cfi_endproc
.LFE25:
	.size	aresame_sg, .-aresame_sg
	.section	.rodata.str1.1
.LC6:
	.string	"comparelab_tr"
	.text
	.p2align 4
	.globl	comparelab_tr
	.type	comparelab_tr, @function
comparelab_tr:
.LFB28:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movq	%r9, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movq	%r8, %r13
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
	subq	$56, %rsp
	.cfi_def_cfa_offset 112
	movslq	16(%rdi), %r15
	movq	work1_sz(%rip), %rax
	movq	%rdi, 24(%rsp)
	movq	112(%rsp), %rbx
	movq	%rsi, 32(%rsp)
	movq	%r15, %r12
	leaq	0(,%r15,4), %rdx
	movq	%rcx, 40(%rsp)
	cmpq	%rax, %r15
	jbe	.L683
	testq	%rax, %rax
	jne	.L721
.L684:
	movq	%rdx, %rdi
	movq	%rdx, 8(%rsp)
	movq	%r15, work1_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %rdx
	testq	%rax, %rax
	movq	%rax, work1(%rip)
	movq	%rax, %rdi
	je	.L722
.L685:
	xorl	%esi, %esi
	call	memset
	xorl	%ecx, %ecx
	movq	%rax, %rdi
	testl	%r12d, %r12d
	jg	.L686
	jmp	.L701
	.p2align 4,,10
	.p2align 3
.L688:
	addl	%r8d, %ecx
	cmpl	%ecx, %r12d
	jle	.L701
.L686:
	movslq	%ecx, %rdx
	leaq	(%r14,%rdx,4), %r10
	movl	(%r10), %r8d
	cmpl	$1, %r8d
	jne	.L688
	movq	24(%rsp), %r15
	movq	32(%rsp), %rax
	movq	8(%r15), %rsi
	movslq	(%rax,%rdx,4), %r11
	movq	32(%r15), %r9
	movq	(%rsi,%r11,8), %rax
	leaq	(%r9,%rax,4), %rax
	movq	%rax, 16(%rsp)
	movq	24(%r15), %rax
	movq	40(%rsp), %r15
	movl	(%rax,%r11,4), %r11d
	movslq	(%r15,%rdx,4), %rdx
	movl	%r11d, 8(%rsp)
	movq	(%rsi,%rdx,8), %rsi
	cmpl	(%rax,%rdx,4), %r11d
	jl	.L698
	jg	.L682
	testl	%r11d, %r11d
	jle	.L688
	movq	16(%rsp), %r15
	leal	-1(%r11), %r11d
	movq	%r15, %rax
	leaq	4(%r15,%r11,4), %r15
	.p2align 4,,10
	.p2align 3
.L691:
	movslq	(%rax), %rdx
	addq	$4, %rax
	movslq	0(%rbp,%rdx,4), %rdx
	movslq	(%rbx,%rdx,4), %rdx
	addl	$1, (%rdi,%rdx,4)
	cmpq	%rax, %r15
	jne	.L691
	leaq	(%r9,%rsi,4), %rax
	addq	%r11, %rsi
	movl	%r12d, %r11d
	leaq	4(%r9,%rsi,4), %r15
	jmp	.L694
	.p2align 4,,10
	.p2align 3
.L692:
	subl	$1, %edx
	addq	$4, %rax
	movl	%edx, (%rsi)
	cmpq	%rax, %r15
	je	.L723
.L694:
	movslq	(%rax), %rdx
	movslq	0(%r13,%rdx,4), %rdx
	movslq	(%rbx,%rdx,4), %rdx
	leaq	(%rdi,%rdx,4), %rsi
	movq	%rdx, %r9
	movl	(%rsi), %edx
	testl	%edx, %edx
	jne	.L692
	cmpl	%r9d, %r11d
	cmovg	%r9d, %r11d
	addq	$4, %rax
	cmpq	%rax, %r15
	jne	.L694
.L723:
	cmpl	%r11d, %r12d
	jne	.L703
	movl	(%r10), %r8d
	addl	%r8d, %ecx
	cmpl	%ecx, %r12d
	jg	.L686
	.p2align 4,,10
	.p2align 3
.L701:
	xorl	%r8d, %r8d
.L682:
	addq	$56, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movl	%r8d, %eax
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
.L721:
	.cfi_restore_state
	movq	work1(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L684
	.p2align 4,,10
	.p2align 3
.L683:
	movq	work1(%rip), %rdi
	jmp	.L685
.L698:
	movl	$-1, %r8d
	jmp	.L682
.L703:
	movq	16(%rsp), %rsi
	movl	8(%rsp), %r9d
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L697:
	movslq	(%rsi,%rax,4), %rdx
	movslq	0(%rbp,%rdx,4), %rdx
	movslq	(%rbx,%rdx,4), %rcx
	movq	%rcx, %rdx
	movl	(%rdi,%rcx,4), %ecx
	testl	%ecx, %ecx
	je	.L704
	cmpl	%r11d, %edx
	jl	.L698
.L704:
	addq	$1, %rax
	cmpl	%eax, %r9d
	jg	.L697
	jmp	.L682
.L722:
	movl	$.LC6, %edi
	call	alloc_error
	.cfi_endproc
.LFE28:
	.size	comparelab_tr, .-comparelab_tr
	.p2align 4
	.globl	testcanlab_tr
	.type	testcanlab_tr, @function
testcanlab_tr:
.LFB29:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rdi, %rax
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movq	%rdx, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rcx, %rbx
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	movq	8(%rdi), %rdi
	movslq	16(%rax), %rbp
	movq	32(%rax), %r14
	movq	32(%rsi), %r15
	movq	%r8, 72(%rsp)
	movq	%rdi, (%rsp)
	movq	24(%rax), %rdi
	movq	%rbp, %r12
	movq	vmark1_sz(%rip), %rax
	movq	%rdi, 8(%rsp)
	movq	8(%rsi), %rdi
	movq	%rax, 32(%rsp)
	movq	%rdi, 16(%rsp)
	movq	24(%rsi), %rdi
	movq	%rdi, 24(%rsp)
	movq	vmark1(%rip), %rdi
	cmpq	%rax, %rbp
	jbe	.L725
	testq	%rax, %rax
	jne	.L764
.L726:
	leaq	(%rbp,%rbp), %rdi
	movq	%rbp, vmark1_sz(%rip)
	call	nauty_zalloc
	movq	%rax, vmark1(%rip)
	testq	%rax, %rax
	je	.L765
	movl	$32000, %ecx
	movq	%rbp, 32(%rsp)
	movw	%cx, vmark1_val(%rip)
.L725:
	testl	%r12d, %r12d
	jle	.L728
	movq	32(%rsp), %rax
	movq	vmark1(%rip), %rdi
	xorl	%ebp, %ebp
	xorl	%edx, %edx
	movzwl	vmark1_val(%rip), %ecx
	addq	%rax, %rax
	movq	%rax, 64(%rsp)
	.p2align 4,,10
	.p2align 3
.L745:
	movq	16(%rsp), %rax
	movq	(%rsp), %rsi
	movl	%ebp, 56(%rsp)
	movq	(%rax,%rbp,8), %r10
	movq	24(%rsp), %rax
	movslq	(%rax,%rbp,4), %r8
	movslq	0(%r13,%rbp,4), %rax
	movq	(%rsi,%rax,8), %r9
	movq	8(%rsp), %rsi
	movl	(%rsi,%rax,4), %eax
	cmpl	%eax, %r8d
	jne	.L766
	cmpw	$31999, %cx
	jg	.L767
	addl	$1, %ecx
.L735:
	testq	%r8, %r8
	je	.L737
	leaq	(%r15,%r10,4), %r11
	addq	%r8, %r10
	movq	%r11, %rax
	leaq	(%r15,%r10,4), %rsi
	.p2align 4,,10
	.p2align 3
.L738:
	movslq	(%rax), %rdx
	addq	$4, %rax
	movw	%cx, (%rdi,%rdx,2)
	cmpq	%rax, %rsi
	jne	.L738
	leaq	(%r14,%r9,4), %rax
	addq	%r8, %r9
	leaq	(%r14,%r9,4), %r10
	movl	%r12d, %r9d
	jmp	.L741
	.p2align 4,,10
	.p2align 3
.L739:
	cmpl	%edx, %r9d
	cmovg	%edx, %r9d
	addq	$4, %rax
	cmpq	%r10, %rax
	je	.L768
.L741:
	movslq	(%rax), %rdx
	movslq	(%rbx,%rdx,4), %rsi
	movq	%rsi, %rdx
	leaq	(%rdi,%rsi,2), %rsi
	cmpw	%cx, (%rsi)
	jne	.L739
	xorl	%edx, %edx
	addq	$4, %rax
	movw	%dx, (%rsi)
	cmpq	%r10, %rax
	jne	.L741
.L768:
	cmpl	%r12d, %r9d
	jne	.L769
.L737:
	addq	$1, %rbp
	movl	$1, %edx
	cmpl	%ebp, %r12d
	jg	.L745
	movw	%cx, vmark1_val(%rip)
.L728:
	movq	72(%rsp), %rax
	movl	%r12d, (%rax)
	addq	$88, %rsp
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
	.p2align 4,,10
	.p2align 3
.L767:
	.cfi_restore_state
	cmpq	$0, 32(%rsp)
	je	.L736
	movq	64(%rsp), %rdx
	xorl	%esi, %esi
	movl	%r8d, 60(%rsp)
	movq	%r9, 48(%rsp)
	movq	%r10, 40(%rsp)
	call	memset
	movq	40(%rsp), %r10
	movq	48(%rsp), %r9
	movslq	60(%rsp), %r8
	movq	%rax, %rdi
.L736:
	movl	$1, %ecx
	jmp	.L735
.L769:
	movq	72(%rsp), %rax
	movl	56(%rsp), %ebx
	movw	%cx, vmark1_val(%rip)
	movl	%ebx, (%rax)
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L743:
	movslq	(%r11,%rax,4), %rsi
	cmpw	%cx, (%rdi,%rsi,2)
	jne	.L746
	cmpl	%esi, %r9d
	jg	.L731
.L746:
	addq	$1, %rax
	cmpq	%r8, %rax
	jb	.L743
.L744:
	addq	$88, %rsp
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
.L766:
	.cfi_restore_state
	testb	%dl, %dl
	je	.L730
	movw	%cx, vmark1_val(%rip)
.L730:
	movq	72(%rsp), %rbx
	movl	56(%rsp), %edi
	movl	%edi, (%rbx)
	cmpl	%eax, %r8d
	jge	.L744
.L731:
	addq	$88, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movl	$-1, %eax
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
.L764:
	.cfi_restore_state
	call	free
	jmp	.L726
.L765:
	movl	$.LC5, %edi
	call	alloc_error
	.cfi_endproc
.LFE29:
	.size	testcanlab_tr, .-testcanlab_tr
	.p2align 4
	.globl	updatecan_tr
	.type	updatecan_tr, @function
updatecan_tr:
.LFB30:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rdi, %r9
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
	movq	%rdx, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rcx, %rbx
	subq	$72, %rsp
	.cfi_def_cfa_offset 128
	movslq	16(%rdi), %rax
	movq	8(%rdi), %r12
	movq	24(%rdi), %r13
	movq	32(%rdi), %r14
	movq	vmark1_sz(%rip), %rdi
	movq	8(%rsi), %rcx
	movq	%rax, %rdx
	movq	24(%rsi), %r10
	movq	32(%rsi), %r15
	movq	vmark1(%rip), %r11
	cmpq	%rdi, %rax
	jbe	.L771
	testq	%rdi, %rdi
	jne	.L791
.L772:
	leaq	(%rax,%rax), %rdi
	movl	%r8d, 48(%rsp)
	movq	%rsi, 40(%rsp)
	movq	%r9, 32(%rsp)
	movl	%edx, 24(%rsp)
	movq	%r10, 16(%rsp)
	movq	%rcx, 8(%rsp)
	movq	%rax, vmark1_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %rcx
	movq	16(%rsp), %r10
	testq	%rax, %rax
	movq	%rax, vmark1(%rip)
	movl	24(%rsp), %edx
	movq	32(%rsp), %r9
	movq	40(%rsp), %rsi
	movl	48(%rsp), %r8d
	je	.L792
	movl	$32000, %eax
	movw	%ax, vmark1_val(%rip)
.L771:
	movq	(%r9), %rax
	movl	%edx, 16(%rsi)
	xorl	%edi, %edi
	movq	%rax, (%rsi)
	testl	%r8d, %r8d
	jne	.L793
.L774:
	cmpl	%r8d, %edx
	jle	.L770
	subl	%r8d, %edx
	movslq	%r8d, %rax
	subl	$1, %edx
	leaq	0(,%rax,4), %r9
	leaq	(%rcx,%rax,8), %rsi
	addq	%rdx, %rax
	addq	%r9, %rbp
	addq	%r10, %r9
	leaq	8(%rcx,%rax,8), %r11
	.p2align 4,,10
	.p2align 3
.L778:
	movslq	0(%rbp), %rax
	movq	%rdi, (%rsi)
	movslq	0(%r13,%rax,4), %rcx
	movl	%ecx, (%r9)
	movslq	0(%rbp), %rax
	movq	(%r12,%rax,8), %rax
	testq	%rcx, %rcx
	je	.L776
	leaq	(%r14,%rax,4), %r10
	leaq	(%r15,%rdi,4), %r8
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L777:
	movslq	(%r10,%rax,4), %rdx
	movl	(%rbx,%rdx,4), %edx
	movl	%edx, (%r8,%rax,4)
	addq	$1, %rax
	cmpq	%rcx, %rax
	jne	.L777
	addq	%rax, %rdi
.L776:
	addq	$8, %rsi
	addq	$4, %rbp
	addq	$4, %r9
	cmpq	%rsi, %r11
	jne	.L778
.L770:
	addq	$72, %rsp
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
.L793:
	.cfi_restore_state
	movslq	%r8d, %rax
	movslq	-4(%r10,%rax,4), %rdi
	addq	-8(%rcx,%rax,8), %rdi
	jmp	.L774
.L791:
	movq	%r11, %rdi
	movl	%r8d, 60(%rsp)
	movq	%rsi, 48(%rsp)
	movq	%r9, 40(%rsp)
	movl	%eax, 32(%rsp)
	movq	%r10, 24(%rsp)
	movq	%rcx, 16(%rsp)
	movq	%rax, 8(%rsp)
	call	free
	movl	60(%rsp), %r8d
	movq	48(%rsp), %rsi
	movq	40(%rsp), %r9
	movl	32(%rsp), %edx
	movq	24(%rsp), %r10
	movq	16(%rsp), %rcx
	movq	8(%rsp), %rax
	jmp	.L772
.L792:
	movl	$.LC5, %edi
	call	alloc_error
	.cfi_endproc
.LFE30:
	.size	updatecan_tr, .-updatecan_tr
	.section	.rodata.str1.1
.LC7:
	.string	"distvals"
	.text
	.p2align 4
	.globl	distvals
	.type	distvals, @function
distvals:
.LFB36:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movslq	%ecx, %rax
	movslq	%esi, %r15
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
	movq	%rax, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rdx, %rbx
	subq	$24, %rsp
	.cfi_def_cfa_offset 80
	movq	work4_sz(%rip), %rdx
	movq	8(%rdi), %r13
	movq	24(%rdi), %r14
	movq	32(%rdi), %r12
	movq	work4(%rip), %r9
	cmpq	%rdx, %rax
	jbe	.L796
	testq	%rdx, %rdx
	jne	.L825
.L797:
	leaq	0(,%rax,4), %rdi
	movq	%rax, work4_sz(%rip)
	call	nauty_zalloc
	movq	%rax, work4(%rip)
	movq	%rax, %r9
	testq	%rax, %rax
	je	.L798
.L796:
	testl	%ebp, %ebp
	jle	.L826
	leal	-1(%rbp), %eax
	cmpl	$2, %eax
	jbe	.L812
	movl	%ebp, %edx
	movd	%ebp, %xmm1
	movq	%rbx, %rax
	shrl	$2, %edx
	pshufd	$0, %xmm1, %xmm0
	subl	$1, %edx
	salq	$4, %rdx
	leaq	16(%rbx,%rdx), %rdx
	.p2align 4,,10
	.p2align 3
.L802:
	movups	%xmm0, (%rax)
	addq	$16, %rax
	cmpq	%rax, %rdx
	jne	.L802
	movl	%ebp, %eax
	andl	$-4, %eax
	testb	$3, %bpl
	je	.L806
.L801:
	movslq	%eax, %rdx
	movl	%ebp, (%rbx,%rdx,4)
	leaq	0(,%rdx,4), %rcx
	leal	1(%rax), %edx
	cmpl	%edx, %ebp
	jle	.L807
	addl	$2, %eax
	movl	%ebp, 4(%rbx,%rcx)
	cmpl	%eax, %ebp
	jle	.L806
	movl	%ebp, 8(%rbx,%rcx)
.L806:
	movl	%r15d, (%r9)
	movl	$0, (%rbx,%r15,4)
.L804:
	movl	$1, %r10d
	movl	$1, %edi
	.p2align 4,,10
	.p2align 3
.L811:
	movslq	-4(%r9,%r10,4), %rax
	movslq	(%r14,%rax,4), %rcx
	movq	0(%r13,%rax,8), %rdx
	leaq	0(,%rax,4), %r11
	testq	%rcx, %rcx
	je	.L808
	leaq	(%r12,%rdx,4), %rax
	addq	%rcx, %rdx
	leaq	(%r12,%rdx,4), %r8
	.p2align 4,,10
	.p2align 3
.L810:
	movslq	(%rax), %rcx
	movq	%rcx, %rdx
	leaq	(%rbx,%rcx,4), %rcx
	cmpl	%ebp, (%rcx)
	jne	.L809
	movl	(%rbx,%r11), %esi
	addl	$1, %esi
	movl	%esi, (%rcx)
	movslq	%edi, %rcx
	addl	$1, %edi
	movl	%edx, (%r9,%rcx,4)
.L809:
	addq	$4, %rax
	cmpq	%rax, %r8
	jne	.L810
.L808:
	cmpl	%edi, %ebp
	setg	%dl
	cmpl	%r10d, %edi
	setg	%al
	addq	$1, %r10
	testb	%al, %dl
	jne	.L811
.L794:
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
.L825:
	.cfi_restore_state
	movq	work4(%rip), %rdi
	movq	%rax, 8(%rsp)
	call	free
	movq	8(%rsp), %rax
	jmp	.L797
.L826:
	movl	%r15d, (%r9)
	movl	$0, (%rbx,%r15,4)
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
.L812:
	.cfi_restore_state
	xorl	%eax, %eax
	jmp	.L801
.L807:
	movl	%r15d, (%r9)
	movl	$0, (%rbx,%r15,4)
	cmpl	$1, %ebp
	jg	.L804
	jmp	.L794
.L798:
	movl	$.LC7, %edi
	call	alloc_error
	.cfi_endproc
.LFE36:
	.size	distvals, .-distvals
	.section	.rodata.str1.1
.LC8:
	.string	"refine_sg"
	.text
	.p2align 4
	.globl	refine_sg
	.type	refine_sg, @function
refine_sg:
.LFB37:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rsi, %r11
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
	movq	%rdi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$136, %rsp
	.cfi_def_cfa_offset 192
	movq	8(%rdi), %rax
	movslq	216(%rsp), %rbp
	movq	%r8, 96(%rsp)
	movq	%rax, 80(%rsp)
	movq	24(%rdi), %rax
	movl	208(%rsp), %ebx
	movq	%rax, 88(%rsp)
	movq	32(%rdi), %rax
	movq	%rax, 104(%rsp)
	movq	work1_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L828
	testq	%rax, %rax
	jne	.L1066
.L829:
	leaq	0(,%rbp,4), %rdi
	movq	%r11, 8(%rsp)
	movq	%rbp, work1_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r11
	testq	%rax, %rax
	movq	%rax, work1(%rip)
	je	.L832
.L828:
	movq	work2_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L830
	testq	%rax, %rax
	jne	.L1067
.L831:
	leaq	0(,%rbp,4), %rdi
	movq	%r11, 8(%rsp)
	movq	%rbp, work2_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r11
	testq	%rax, %rax
	movq	%rax, work2(%rip)
	je	.L832
.L830:
	movq	work3_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L833
	testq	%rax, %rax
	jne	.L1068
.L834:
	leaq	0(,%rbp,4), %rdi
	movq	%r11, 8(%rsp)
	movq	%rbp, work3_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r11
	testq	%rax, %rax
	movq	%rax, work3(%rip)
	je	.L832
.L833:
	movq	work4_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L835
	testq	%rax, %rax
	jne	.L1069
.L836:
	leaq	0(,%rbp,4), %rdi
	movq	%r11, 8(%rsp)
	movq	%rbp, work4_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r11
	testq	%rax, %rax
	movq	%rax, work4(%rip)
	je	.L832
.L835:
	movq	vmark1_sz(%rip), %rax
	movq	vmark1(%rip), %rdi
	cmpq	%rax, %rbp
	jbe	.L837
	testq	%rax, %rax
	jne	.L1070
.L838:
	leaq	(%rbp,%rbp), %rdi
	movq	%r11, 8(%rsp)
	movq	%rbp, vmark1_sz(%rip)
	call	nauty_zalloc
	movq	8(%rsp), %r11
	testq	%rax, %rax
	movq	%rax, vmark1(%rip)
	je	.L842
	movl	$32000, %r13d
	movw	%r13w, vmark1_val(%rip)
.L837:
	movq	vmark2_sz(%rip), %rax
	movq	vmark2(%rip), %rdi
	cmpq	%rax, %rbp
	jbe	.L840
	testq	%rax, %rax
	jne	.L1071
.L841:
	leaq	(%rbp,%rbp), %rdi
	movq	%r11, 8(%rsp)
	movq	%rbp, vmark2_sz(%rip)
	call	nauty_zalloc
	movq	%rax, vmark2(%rip)
	testq	%rax, %rax
	je	.L842
	movl	$32000, %r11d
	movw	%r11w, vmark2_val(%rip)
	movq	8(%rsp), %r11
.L840:
	movq	96(%rsp), %rax
	xorl	%ebp, %ebp
	movq	%r12, 16(%rsp)
	movl	$-1, %edx
	movq	%r11, 24(%rsp)
	movq	192(%rsp), %r13
	movq	%rbp, %r12
	movslq	(%rax), %rax
	movl	%eax, 40(%rsp)
	movq	%rax, 8(%rsp)
	jmp	.L843
	.p2align 4,,10
	.p2align 3
.L844:
	movq	work2(%rip), %rax
	movl	%edx, (%rax,%r12,4)
	addq	$1, %r12
.L843:
	movl	%ebx, %esi
	movq	%r13, %rdi
	movl	%r12d, %ebp
	call	t3s_cs	/* SF CS (2a): was nextelement */
	movl	%eax, %edx
	testl	%eax, %eax
	jns	.L844
	movl	%r12d, 36(%rsp)
	movq	24(%rsp), %r11
	movq	16(%rsp), %r12
	testl	%ebp, %ebp
	je	.L845
	movq	work1(%rip), %rsi
	movl	216(%rsp), %r10d
	xorl	%edx, %edx
	movl	216(%rsp), %edi
	testl	%r10d, %r10d
	jg	.L854
	jmp	.L855
	.p2align 4,,10
	.p2align 3
.L1072:
	addl	$1, %edx
	movl	%edi, (%rsi,%rax,4)
	cmpl	%edi, %edx
	jge	.L855
.L854:
	movslq	%edx, %rcx
	movslq	(%r11,%rcx,4), %rax
	cmpl	%r15d, (%r14,%rcx,4)
	jle	.L1072
	leal	1(%rdx), %eax
	cltq
	.p2align 4,,10
	.p2align 3
.L853:
	movslq	-4(%r11,%rax,4), %rcx
	movl	%edx, (%rsi,%rcx,4)
	movl	%eax, %ecx
	addq	$1, %rax
	cmpl	%r15d, -8(%r14,%rax,4)
	jg	.L853
	movl	%ecx, %edx
	cmpl	%edi, %edx
	jl	.L854
.L855:
	movq	96(%rsp), %rax
	movl	(%rax), %eax
	cmpl	$2, %r15d
	jg	.L1056
	cmpl	$1, 36(%rsp)
	jne	.L1056
	movq	work2(%rip), %rbx
	movslq	(%rbx), %rsi
	movq	%rbx, 48(%rsp)
	movq	%rsi, %rdx
	cmpl	%r15d, (%r14,%rsi,4)
	jg	.L1073
	movl	216(%rsp), %ebx
	movl	$1, 36(%rsp)
	testl	%ebx, %ebx
	leal	7(%rbx), %ecx
	cmovns	%ebx, %ecx
	sarl	$3, %ecx
	cmpl	%eax, %ecx
	jl	.L1056
	movl	%esi, %eax
	andl	$63, %edx
	movl	%ebx, %ecx
	movq	192(%rsp), %rbx
	sarl	$6, %eax
	movl	(%r11,%rsi,4), %esi
	movq	%r12, %rdi
	movq	%r11, 16(%rsp)
	movq	bit(,%rdx,8), %rdx
	cltq
	movq	work3(%rip), %r13
	xorl	%r12d, %r12d
	notq	%rdx
	andq	%rdx, (%rbx,%rax,8)
	movq	%r13, %rdx
	call	t3s_distvals	/* SQ DV (2a): was distvals */
	movl	216(%rsp), %r8d
	movq	16(%rsp), %r11
	movl	$0, 36(%rsp)
	testl	%r8d, %r8d
	jle	.L1074
	movq	%r13, %rcx
	movl	%r15d, %r8d
	movl	%r12d, %r13d
	movq	%r14, 24(%rsp)
	movq	192(%rsp), %r15
	movq	%r11, %r12
	jmp	.L859
.L957:
	movl	%ebx, %r13d
.L860:
	cmpl	216(%rsp), %r13d
	jge	.L1075
.L859:
	movq	24(%rsp), %r10
	movslq	%r13d, %rdi
	leal	1(%r13), %ebx
	movl	%ebx, 40(%rsp)
	leaq	0(,%rdi,4), %rax
	movl	(%r10,%rdi,4), %edx
	cmpl	%r8d, %edx
	jle	.L957
	movq	8(%rsp), %rsi
	leaq	(%r12,%rax), %r11
	subq	$4, %r10
	addq	$4, %rax
	xorq	$27421, %rsi
	addq	%rdi, %rsi
	andl	$32767, %esi
	movq	%rsi, 8(%rsp)
	movslq	(%r11), %rsi
	movl	(%rcx,%rsi,4), %esi
	jmp	.L861
.L862:
	addq	$4, %rax
	addl	$1, %ebx
	movl	(%r10,%rax), %edx
	cmpl	%r8d, %edx
	jle	.L957
.L861:
	movslq	(%r12,%rax), %rdi
	cmpl	%esi, (%rcx,%rdi,4)
	je	.L862
	cmpl	%edx, %r8d
	jge	.L957
	movslq	40(%rsp), %rdi
	movslq	%ebx, %rax
	movl	%r13d, 64(%rsp)
	movl	%ebx, %ebp
	movl	$2000000002, %r9d
	movq	%rax, %rdx
	movq	%rdi, 56(%rsp)
	jmp	.L867
.L863:
	cmpl	%r10d, %r9d
	je	.L1076
	cmpl	%r10d, %esi
	jle	.L866
	leaq	(%r12,%rdx,4), %rdx
	leal	1(%rbp), %ebx
	movl	40(%rsp), %ebp
	movl	(%rdx), %r9d
	movl	%r9d, (%r12,%rax,4)
	movl	(%r11), %r9d
	movl	%r9d, (%rdx)
	movq	56(%rsp), %rdx
	movl	%esi, %r9d
	movl	%r10d, %esi
	movl	%edi, (%r11)
.L864:
	movq	24(%rsp), %rdi
	addq	$1, %rax
	addl	$1, %r14d
	cmpl	%r8d, -4(%rdi,%rax,4)
	jle	.L1077
.L867:
	movslq	(%r12,%rax,4), %r10
	movl	%eax, 16(%rsp)
	movl	%eax, %r14d
	movq	%r10, %rdi
	movl	(%rcx,%r10,4), %r10d
	cmpl	%r10d, %esi
	jne	.L863
	movslq	%ebx, %r10
	leaq	(%r12,%rdx,4), %rdx
	addl	$1, %ebp
	addl	$1, %ebx
	leaq	(%r12,%r10,4), %r10
	movl	(%r10), %r13d
	movl	%r13d, (%r12,%rax,4)
	movl	(%rdx), %r13d
	movl	%r13d, (%r10)
	movl	%edi, (%rdx)
	movslq	%ebp, %rdx
	jmp	.L864
.L1069:
	movq	work4(%rip), %rdi
	movq	%r11, 8(%rsp)
	call	free
	movq	8(%rsp), %r11
	jmp	.L836
.L1075:
	movq	8(%rsp), %rax
	movl	36(%rsp), %r9d
	movq	%r12, %r11
	movl	%r8d, %r15d
	movq	24(%rsp), %r14
	xorq	$27421, %rax
	movq	%rax, 40(%rsp)
	movq	96(%rsp), %rax
	movl	(%rax), %eax
	testl	%r9d, %r9d
	je	.L857
.L1056:
	movl	%r15d, %ebx
	movq	%r14, %r12
	movq	%r11, %r15
	movl	%ebx, %r11d
	.p2align 4,,10
	.p2align 3
.L858:
	cmpl	%eax, 216(%rsp)
	jle	.L1078
	movq	work2(%rip), %rbx
	movslq	(%rbx), %rax
	movq	%rbx, 64(%rsp)
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	%r11d, (%r12,%rax,4)
	jle	t3s_tp963
	movl	36(%rsp), %edi
	cmpl	$1, %edi
	jle	.L888
	movslq	4(%rbx), %rax
	leaq	4(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$2, %edi
	jle	.L888
	movslq	8(%rbx), %rax
	leaq	8(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$3, %edi
	jle	.L888
	movslq	12(%rbx), %rax
	leaq	12(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$4, %edi
	jle	.L888
	movslq	16(%rbx), %rax
	leaq	16(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$5, %edi
	jle	.L888
	movslq	20(%rbx), %rax
	leaq	20(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$6, %edi
	jle	.L888
	movslq	24(%rbx), %rax
	leaq	24(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$7, %edi
	jle	.L888
	movslq	28(%rbx), %rax
	leaq	28(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$8, %edi
	jle	.L888
	movslq	32(%rbx), %rax
	leaq	32(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
	cmpl	$9, %edi
	jle	.L888
	movslq	36(%rbx), %rax
	leaq	36(%rbx), %rcx
	movq	%rax, %rdx
	leaq	0(,%rax,4), %rbp
	cmpl	(%r12,%rax,4), %r11d
	jge	t3s_tp887
.L888:
	movq	64(%rsp), %rbx
	subl	$1, 36(%rsp)
	movslq	36(%rsp), %rax
	movslq	(%rbx,%rax,4), %rsi
	movq	192(%rsp), %rbx
	movq	%rsi, %rax
	movl	%esi, %ecx
	movl	(%r12,%rsi,4), %edx
	leaq	0(,%rsi,4), %rbp
	andl	$63, %eax
	sarl	$6, %ecx
	movq	bit(,%rax,8), %rax
	movslq	%ecx, %rcx
	notq	%rax
	andq	%rax, (%rbx,%rcx,8)
	movq	8(%rsp), %rax
	xorq	$27421, %rax
	addq	%rsi, %rax
	andl	$32767, %eax
	movq	%rax, 40(%rsp)
	movzwl	vmark1_val(%rip), %eax
	leal	1(%rax), %r9d
	cmpl	%r11d, %edx
	jle	t3s_tp950
	movw	%r9w, vmark1_val(%rip)
	cmpw	$31999, %ax
	jg	.L1079
.L911:
	movq	work4(%rip), %rax
	movq	%rbp, 16(%rsp)
	xorl	%r8d, %r8d
	movq	work1(%rip), %r14
	movq	vmark1(%rip), %r10
	movq	%rax, 24(%rsp)
	movq	work3(%rip), %rbx
	movl	216(%rsp), %r13d
	.p2align 4,,10
	.p2align 3
.L919:
	movq	16(%rsp), %rax
	movq	80(%rsp), %rdi
	movslq	(%r15,%rax), %rax
	movq	(%rdi,%rax,8), %rcx
	movq	88(%rsp), %rdi
	movslq	(%rdi,%rax,4), %rax
	testq	%rax, %rax
	je	.L914
	movq	104(%rsp), %rdi
	addq	%rcx, %rax
	movl	%r11d, 8(%rsp)
	leaq	(%rdi,%rcx,4), %rdx
	leaq	(%rdi,%rax,4), %rbp
	jmp	.L918
	.p2align 4,,10
	.p2align 3
.L916:
	addl	$1, (%rbx,%rsi)
.L915:
	addq	$4, %rdx
	cmpq	%rdx, %rbp
	je	.L1080
.L918:
	movslq	(%rdx), %rax
	movl	(%r14,%rax,4), %ecx
	leaq	0(,%rax,4), %rsi
	cmpl	%ecx, %r13d
	je	.L915
	movslq	%ecx, %rax
	leaq	(%r10,%rax,2), %rdi
	cmpw	%r9w, (%rdi)
	je	.L916
	movq	24(%rsp), %r11
	movw	%r9w, (%rdi)
	salq	$2, %rax
	leal	1(%r8), %edi
	movl	%ecx, (%r11,%r8,4)
	movl	8(%rsp), %r11d
	.p2align 4,,10
	.p2align 3
.L917:
	movslq	(%r15,%rax), %rcx
	addq	$4, %rax
	movl	$0, (%rbx,%rcx,4)
	cmpl	%r11d, -4(%r12,%rax)
	jg	.L917
	movl	%r11d, 8(%rsp)
	movslq	%edi, %r8
	jmp	.L916
	.p2align 4,,10
	.p2align 3
.L1080:
	movl	8(%rsp), %r11d
.L914:
	addq	$4, 16(%rsp)
	movq	16(%rsp), %rax
	cmpl	%r11d, -4(%r12,%rax)
	jg	t3s_ntcount
	movq	40(%rsp), %rax
	movl	%r8d, 116(%rsp)
	xorq	$27421, %rax
	addq	%r8, %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	cmpl	$1, %r8d
	jg	.L1081
	jne	.L1065
.L921:
	movq	$0, 16(%rsp)
	movq	%r12, 48(%rsp)
	movl	%r11d, %r12d
	movq	%r14, %r11
	.p2align 4,,10
	.p2align 3
.L948:
	movq	24(%rsp), %rax
	movq	16(%rsp), %rdi
	movq	8(%rsp), %rsi
	movslq	(%rax,%rdi,4), %rdx
	movq	48(%rsp), %rdi
	xorq	$27421, %rsi
	leaq	0(,%rdx,4), %rax
	addq	%rdx, %rsi
	movl	%edx, 112(%rsp)
	leaq	(%r15,%rax), %r10
	andl	$32767, %esi
	addq	$4, %rax
	movslq	(%r10), %rcx
	movq	%rsi, 8(%rsp)
	leal	1(%rdx), %esi
	movl	%esi, 40(%rsp)
	movl	(%rbx,%rcx,4), %ecx
	cmpl	(%rdi,%rdx,4), %r12d
	jge	.L922
	subq	$4, %rdi
	movl	%esi, %edx
	jmp	.L923
	.p2align 4,,10
	.p2align 3
.L924:
	addq	$4, %rax
	cmpl	%r12d, (%rdi,%rax)
	jle	.L922
.L923:
	movslq	(%r15,%rax), %rsi
	movl	%edx, %ebp
	leal	1(%rdx), %edx
	cmpl	%ecx, (%rbx,%rsi,4)
	je	.L924
	movslq	40(%rsp), %rdi
	movslq	%ebp, %rax
	movq	%r11, 120(%rsp)
	movl	%ebp, %r14d
	movq	%r10, 56(%rsp)
	movq	48(%rsp), %r11
	movl	$2000000002, %r9d
	movq	%rax, %r8
	movq	%rdi, 72(%rsp)
	jmp	.L929
	.p2align 4,,10
	.p2align 3
.L925:
	cmpl	%edx, %r9d
	je	.L1082
	cmpl	%edx, %ecx
	jle	.L928
	leaq	(%r15,%r8,4), %r8
	movq	56(%rsp), %r10
	leal	1(%r14), %ebp
	movl	40(%rsp), %r14d
	movl	(%r8), %r9d
	movl	%r9d, (%r15,%rax,4)
	movl	(%r10), %r9d
	movl	%r9d, (%r8)
	movq	72(%rsp), %r8
	movl	%ecx, %r9d
	movl	%edx, %ecx
	movl	%edi, (%r10)
.L926:
	addq	$1, %rax
	addl	$1, %esi
	cmpl	%r12d, -4(%r11,%rax,4)
	jle	.L1083
.L929:
	movslq	(%r15,%rax,4), %rdx
	movl	%eax, %esi
	movl	%eax, %r13d
	movq	%rdx, %rdi
	movl	(%rbx,%rdx,4), %edx
	cmpl	%edx, %ecx
	jne	.L925
	movslq	%ebp, %rdx
	leaq	(%r15,%r8,4), %r8
	addl	$1, %r14d
	addl	$1, %ebp
	leaq	(%r15,%rdx,4), %rdx
	addl	$1, %esi
	movl	(%rdx), %r10d
	movl	%r10d, (%r15,%rax,4)
	movl	(%r8), %r10d
	addq	$1, %rax
	movl	%r10d, (%rdx)
	movl	%edi, (%r8)
	movslq	%r14d, %r8
	cmpl	%r12d, -4(%r11,%rax,4)
	jg	.L929
.L1083:
	movq	8(%rsp), %rax
	movq	120(%rsp), %r11
	movq	56(%rsp), %r10
	xorq	$27421, %rax
	addq	%rcx, %rax
	andl	$32767, %eax
	xorq	$27421, %rax
	addq	%r8, %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	cmpl	%esi, %r14d
	je	.L922
	cmpl	40(%rsp), %r14d
	jne	.L930
	movslq	(%r10), %rax
	movl	216(%rsp), %edi
	movl	%edi, (%r11,%rax,4)
.L930:
	leal	1(%r14), %eax
	leaq	0(,%r8,4), %rcx
	cmpl	%ebp, %eax
	jne	.L1084
	movslq	(%r15,%r8,4), %rax
	movl	216(%rsp), %edi
	movl	%edi, (%r11,%rax,4)
.L933:
	movq	96(%rsp), %rax
	movq	64(%rsp), %rdi
	movl	%r14d, %r9d
	addl	$1, (%rax)
	movq	48(%rsp), %rax
	movl	%r12d, -4(%rax,%rcx)
	movslq	36(%rsp), %rax
	movq	%rax, %rcx
	leaq	(%rdi,%rax,4), %rax
	movl	112(%rsp), %edi
	leal	1(%rcx), %r8d
	subl	%edi, %r9d
	cmpl	%esi, %ebp
	jne	.L936
	subl	%r14d, %ebp
	cmpl	%r9d, %ebp
	jl	.L937
	movl	%edi, %edx
	movq	192(%rsp), %rsi
	sarl	$6, %edx
	movslq	%edx, %rdx
	leaq	(%rsi,%rdx,8), %rcx
	movl	%edi, %esi
	andl	$63, %esi
	movq	(%rcx), %rdx
	movq	bit(,%rsi,8), %rsi
	testq	%rsi, %rdx
	jne	.L937
	orq	%rsi, %rdx
	movl	%r8d, 36(%rsp)
	movq	%rdx, (%rcx)
	movl	%edi, (%rax)
	.p2align 4,,10
	.p2align 3
.L922:
	addq	$1, 16(%rsp)
	movq	16(%rsp), %rax
	cmpl	%eax, 116(%rsp)
	jg	.L948
	movl	%r12d, %r11d
	movq	48(%rsp), %r12
.L1064:
	movq	8(%rsp), %rax
.L1065:
	xorq	$27421, %rax
	movq	%rax, 40(%rsp)
.L895:
	movq	96(%rsp), %rax
	movl	36(%rsp), %edx
	movl	(%rax), %eax
	testl	%edx, %edx
	jne	.L858
.L857:
	movabsq	$-9223090553287868407, %rdx
	movq	40(%rsp), %rbx
	leaq	(%rbx,%rax), %rcx
	andl	$32767, %ecx
	movq	%rcx, %rax
	imulq	%rdx
	leaq	(%rdx,%rcx), %rax
	sarq	$14, %rax
	movq	%rax, %rdx
	salq	$15, %rdx
	subq	%rax, %rdx
	subl	%edx, %ecx
.L850:
	movq	200(%rsp), %rax
	movl	%ecx, (%rax)
	addq	$136, %rsp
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
.L1082:
	.cfi_restore_state
	movslq	%ebp, %rdx
	addl	$1, %ebp
	leaq	(%r15,%rdx,4), %rdx
	movl	(%rdx), %r10d
	movl	%r10d, (%r15,%rax,4)
	movl	%edi, (%rdx)
	jmp	.L926
	.p2align 4,,10
	.p2align 3
.L928:
	cmpl	%edx, %r9d
	jle	.L926
	leaq	(%r15,%r8,4), %r9
	movl	(%r9), %ebp
	movl	%ebp, (%r15,%rax,4)
	leal	1(%r14), %ebp
	movl	%edi, (%r9)
	movl	%edx, %r9d
	jmp	.L926
.L937:
	movl	%r14d, %edx
	movq	192(%rsp), %rdi
	movl	%r14d, %ecx
	movl	%r8d, 36(%rsp)
	sarl	$6, %edx
	andl	$63, %ecx
	movslq	%edx, %rdx
	movq	bit(,%rcx,8), %rcx
	orq	%rcx, (%rdi,%rdx,8)
	movl	%r14d, (%rax)
	jmp	.L922
.L963:
	movq	%rbx, %rcx
.L887:
	movq	64(%rsp), %rbx
	subl	$1, 36(%rsp)
	movslq	36(%rsp), %rsi
	movl	(%rbx,%rsi,4), %esi
	movq	192(%rsp), %rbx
	movl	%esi, (%rcx)
	movl	%edx, %ecx
	andl	$63, %edx
	movq	bit(,%rdx,8), %rdx
	sarl	$6, %ecx
	movslq	%ecx, %rcx
	notq	%rdx
	andq	%rdx, (%rbx,%rcx,8)
	movq	8(%rsp), %rdx
	xorq	$27421, %rdx
	addq	%rdx, %rax
	andl	$32767, %eax
	movq	%rax, 40(%rsp)
	movzwl	vmark1_val(%rip), %eax
.L950:
	leal	1(%rax), %ebx
	movw	%bx, vmark1_val(%rip)
	cmpw	$31999, %ax
	jg	.L1085
.L889:
	movzwl	vmark2_val(%rip), %eax
	leal	1(%rax), %r13d
	movw	%r13w, vmark2_val(%rip)
	cmpw	$31999, %ax
	jg	.L1086
.L892:
	movslq	(%r15,%rbp), %rax
	movq	80(%rsp), %rsi
	movq	88(%rsp), %rdi
	movq	(%rsi,%rax,8), %rcx
	movslq	(%rdi,%rax,4), %rdx
	movq	40(%rsp), %rax
	xorq	$27421, %rax
	movq	%rax, 8(%rsp)
	testq	%rdx, %rdx
	je	.L895
	movq	work4(%rip), %r9
	movq	104(%rsp), %rsi
	addq	%rcx, %rdx
	movq	vmark2(%rip), %r14
	movq	work1(%rip), %rbp
	movq	%r9, 48(%rsp)
	movq	vmark1(%rip), %rdi
	leaq	(%rsi,%rcx,4), %rax
	leaq	(%rsi,%rdx,4), %rsi
	movl	216(%rsp), %r8d
	xorl	%ecx, %ecx
	.p2align 4,,10
	.p2align 3
.L897:
	movslq	(%rax), %rdx
	movw	%r13w, (%r14,%rdx,2)
	movl	0(%rbp,%rdx,4), %edx
	cmpl	%edx, %r8d
	je	.L896
	movslq	%edx, %r10
	leaq	(%rdi,%r10,2), %r10
	cmpw	%bx, (%r10)
	je	.L896
	movw	%bx, (%r10)
	movslq	%ecx, %r10
	addl	$1, %ecx
	movl	%edx, (%r9,%r10,4)
.L896:
	addq	$4, %rax
	cmpq	%rsi, %rax
	jne	.L897
	movq	8(%rsp), %rax
	movl	%ecx, 56(%rsp)
	addq	%rcx, %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	cmpl	$1, %ecx
	jg	.L1087
	jne	.L1064
.L899:
	movq	work2(%rip), %rax
	movq	work3(%rip), %r9
	movq	$0, 16(%rsp)
	movq	%rax, 72(%rsp)
	.p2align 4,,10
	.p2align 3
.L910:
	movq	16(%rsp), %rbx
	movq	48(%rsp), %rax
	xorl	%r8d, %r8d
	movq	8(%rsp), %rdi
	movslq	(%rax,%rbx,4), %rax
	xorq	$27421, %rdi
	movq	%rax, %rbx
	addq	%rax, %rdi
	movq	%rax, 40(%rsp)
	salq	$2, %rax
	andl	$32767, %edi
	movslq	%ebx, %rcx
.L904:
	movslq	(%r15,%rax), %rdx
	movq	%rdx, %rsi
	cmpw	%r13w, (%r14,%rdx,2)
	je	.L1088
.L900:
	addq	$4, %rax
	movl	%esi, (%r15,%rcx,4)
	leal	1(%rcx), %edx
	cmpl	%r11d, -4(%r12,%rax)
	jle	.L903
	movslq	%edx, %rcx
	movslq	(%r15,%rax), %rdx
	movq	%rdx, %rsi
	cmpw	%r13w, (%r14,%rdx,2)
	jne	.L900
.L1088:
	movslq	%r8d, %rdx
	addq	$4, %rax
	leal	1(%r8), %r10d
	movl	%esi, (%r9,%rdx,4)
	cmpl	-4(%r12,%rax), %r11d
	jge	.L1089
	movl	%r10d, %r8d
	jmp	.L904
	.p2align 4,,10
	.p2align 3
.L903:
	xorq	$27421, %rdi
	leaq	(%rdi,%r8), %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	leal	-1(%r8), %eax
	testl	%r8d, %r8d
	je	.L905
.L952:
	movslq	%edx, %rdi
	cltq
	leaq	0(,%rdi,4), %r10
	movq	%rdi, 24(%rsp)
	leaq	(%r15,%r10), %rdi
	movq	%rdi, 64(%rsp)
	movq	%rdi, %rcx
	.p2align 4,,10
	.p2align 3
.L906:
	movslq	(%r9,%rax,4), %rdi
	subq	$1, %rax
	addq	$4, %rcx
	movl	%edx, 0(%rbp,%rdi,4)
	movl	%edi, -4(%rcx)
	cmpl	$-1, %eax
	jne	.L906
	leal	(%rdx,%r8), %eax
	leal	-1(%rax), %ecx
	cmpl	%edx, %eax
	je	.L905
	cmpl	%ebx, %edx
	je	.L905
	movq	96(%rsp), %rax
	addl	$1, (%rax)
	leal	1(%rbx), %eax
	cmpl	%eax, %edx
	jne	.L907
	movq	40(%rsp), %rax
	movl	216(%rsp), %esi
	movslq	(%r15,%rax,4), %rax
	movl	%esi, 0(%rbp,%rax,4)
.L907:
	cmpl	%ecx, %edx
	jne	.L908
	movq	64(%rsp), %rax
	movl	216(%rsp), %esi
	movslq	(%rax), %rax
	movl	%esi, 0(%rbp,%rax,4)
.L908:
	movq	8(%rsp), %rax
	movq	72(%rsp), %rsi
	movl	%edx, %ecx
	movl	%r11d, -4(%r12,%r10)
	subl	%ebx, %ecx
	xorq	$27421, %rax
	addq	24(%rsp), %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	movslq	36(%rsp), %rax
	movq	%rax, %rdi
	leaq	(%rsi,%rax,4), %rax
	addl	$1, %edi
	movl	%edi, 36(%rsp)
	cmpl	%r8d, %ecx
	jg	.L909
	movl	%ebx, %ecx
	movq	192(%rsp), %rsi
	movl	%ebx, %edi
	sarl	$6, %ecx
	andl	$63, %edi
	movslq	%ecx, %rcx
	movq	bit(,%rdi,8), %rdi
	leaq	(%rsi,%rcx,8), %rsi
	movq	(%rsi), %rcx
	testq	%rdi, %rcx
	jne	.L909
	orq	%rdi, %rcx
	movq	%rcx, (%rsi)
	movl	%ebx, (%rax)
	.p2align 4,,10
	.p2align 3
.L905:
	addq	$1, 16(%rsp)
	movq	16(%rsp), %rax
	cmpl	%eax, 56(%rsp)
	jg	.L910
	jmp	.L1064
	.p2align 4,,10
	.p2align 3
.L909:
	movl	%edx, %ecx
	movq	192(%rsp), %rbx
	movl	%edx, %esi
	sarl	$6, %ecx
	andl	$63, %esi
	movslq	%ecx, %rcx
	movq	bit(,%rsi,8), %rsi
	orq	%rsi, (%rbx,%rcx,8)
	movl	%edx, (%rax)
	jmp	.L905
	.p2align 4,,10
	.p2align 3
.L1089:
	xorq	$27421, %rdi
	movl	%ecx, %edx
	leaq	(%rdi,%r10), %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	movl	%r8d, %eax
	movl	%r10d, %r8d
	jmp	.L952
.L1084:
	cmpl	%ebp, %r14d
	jge	.L933
	leal	-1(%rbp), %edx
	leaq	(%r15,%rcx), %rax
	subl	%r14d, %edx
	addq	%r8, %rdx
	leaq	4(%r15,%rdx,4), %rdi
	.p2align 4,,10
	.p2align 3
.L934:
	movslq	(%rax), %rdx
	addq	$4, %rax
	movl	%r14d, (%r11,%rdx,4)
	cmpq	%rax, %rdi
	jne	.L934
	jmp	.L933
.L936:
	movq	8(%rsp), %rdx
	movslq	%ebp, %rcx
	subl	%ebp, %esi
	movq	%r11, 120(%rsp)
	leaq	(%r15,%rcx,4), %rdi
	movl	%r8d, 72(%rsp)
	xorq	$27421, %rdx
	movl	%r9d, 56(%rsp)
	addq	%rcx, %rdx
	movq	%rax, 40(%rsp)
	andl	$32767, %edx
	movq	%rdx, 8(%rsp)
	movl	%esi, %edx
	movq	%rbx, %rsi
	call	sortindirect
	movq	40(%rsp), %rax
	movl	%r14d, %edx
	movq	192(%rsp), %rdi
	andl	$63, %edx
	movl	56(%rsp), %r9d
	movl	72(%rsp), %r8d
	movq	bit(,%rdx,8), %rdx
	movq	120(%rsp), %r11
	movl	%r14d, (%rax)
	movl	%r14d, %eax
	sarl	$6, %eax
	cltq
	orq	%rdx, (%rdi,%rax,8)
	movl	%ebp, %eax
	subl	$1, %ebp
	subl	%r14d, %eax
	cmpl	%r9d, %eax
	movl	%eax, 40(%rsp)
	jg	.L938
	movl	%r9d, 40(%rsp)
	movl	$-1, %r14d
	cmpl	%ebp, %r13d
	jle	.L1090
.L939:
	movl	%r14d, 72(%rsp)
	movslq	%r8d, %rdi
	movq	96(%rsp), %r10
	movl	%r12d, 56(%rsp)
	movq	8(%rsp), %r8
	movq	192(%rsp), %r12
	.p2align 4,,10
	.p2align 3
.L947:
	movq	48(%rsp), %rax
	movl	56(%rsp), %esi
	leal	1(%rbp), %ecx
	movslq	%ebp, %rdx
	leaq	4(%r15,%rdx,4), %r9
	xorq	$27421, %r8
	movl	%edi, %r14d
	movl	%ecx, %ebp
	movl	%esi, (%rax,%rdx,4)
	movl	%ecx, %eax
	movl	%ecx, %esi
	sarl	$6, %eax
	andl	$63, %esi
	addl	$1, (%r10)
	cltq
	movq	bit(,%rsi,8), %rsi
	orq	%rsi, (%r12,%rax,8)
	leal	1(%rdi), %eax
	movl	%eax, 36(%rsp)
	movq	64(%rsp), %rax
	movl	%ecx, (%rax,%rdi,4)
	movslq	(%r9), %rsi
	movslq	%ecx, %rax
	leaq	0(,%rsi,4), %rdx
	movl	(%rbx,%rsi,4), %esi
	addq	%rsi, %r8
	andl	$32767, %r8d
	cmpl	%ecx, %r13d
	jg	.L941
	jmp	.L942
	.p2align 4,,10
	.p2align 3
.L944:
	leal	1(%rax), %ebp
	addq	$1, %rax
	movl	%ecx, (%r11,%rdx,4)
	cmpl	%eax, %r13d
	jle	.L943
.L941:
	movslq	4(%r15,%rax,4), %rdx
	movl	%eax, %ebp
	cmpl	%esi, (%rbx,%rdx,4)
	je	.L944
.L943:
	movslq	(%r9), %r9
	movl	%ebp, %eax
	subl	%ecx, %eax
	leal	1(%rax), %esi
	leaq	0(,%r9,4), %rdx
	je	.L942
	movl	%ecx, (%r11,%r9,4)
	cmpl	40(%rsp), %esi
	jle	.L946
	movl	%r14d, 72(%rsp)
	movl	%esi, 40(%rsp)
.L946:
	addq	$1, %rdi
	cmpl	%ebp, %r13d
	jg	.L947
	movslq	72(%rsp), %r14
	movl	56(%rsp), %r12d
	movq	%r8, 8(%rsp)
	cmpl	$-1, %r14d
	je	.L922
.L940:
	movl	112(%rsp), %r10d
	movq	192(%rsp), %rsi
	movl	%r10d, %eax
	sarl	$6, %eax
	cltq
	leaq	(%rsi,%rax,8), %rsi
	movl	%r10d, %eax
	andl	$63, %eax
	movq	bit(,%rax,8), %rdi
	movq	%rdi, %rax
	andq	(%rsi), %rax
	jne	.L922
	movq	64(%rsp), %rax
	leaq	(%rax,%r14,4), %rcx
	movq	192(%rsp), %r14
	movl	(%rcx), %edx
	movl	%edx, %eax
	andl	$63, %edx
	movq	bit(,%rdx,8), %rdx
	sarl	$6, %eax
	cltq
	notq	%rdx
	andq	%rdx, (%r14,%rax,8)
	orq	%rdi, (%rsi)
	movl	%r10d, (%rcx)
	jmp	.L922
.L942:
	movl	216(%rsp), %eax
	movl	%eax, (%r11,%rdx)
	jmp	.L946
.L1087:
	movq	48(%rsp), %rdi
	movl	%ecx, %esi
	movl	%r11d, 16(%rsp)
	call	t3s_sortints
	movl	16(%rsp), %r11d
	jmp	.L899
.L1081:
	movq	24(%rsp), %rdi
	movl	%r8d, %esi
	movl	%r11d, 16(%rsp)
	call	t3s_sortints
	movl	16(%rsp), %r11d
	jmp	.L921
.L938:
	movl	%eax, %esi
	movq	8(%rsp), %rax
	xorq	$27421, %rax
	addq	%rsi, %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	cmpl	%ebp, %r13d
	jle	.L966
	movl	36(%rsp), %r14d
	jmp	.L939
.L1086:
	movq	vmark2_sz(%rip), %rax
	testq	%rax, %rax
	je	.L894
	movq	vmark2(%rip), %rdi
	leaq	(%rax,%rax), %rdx
	xorl	%esi, %esi
	movl	%r11d, 8(%rsp)
	call	memset
	movl	8(%rsp), %r11d
.L894:
	movl	$1, %esi
	movl	$1, %r13d
	movw	%si, vmark2_val(%rip)
	jmp	.L892
.L1085:
	movq	vmark1_sz(%rip), %rax
	testq	%rax, %rax
	je	.L891
	movq	vmark1(%rip), %rdi
	leaq	(%rax,%rax), %rdx
	xorl	%esi, %esi
	movl	%r11d, 8(%rsp)
	call	memset
	movl	8(%rsp), %r11d
.L891:
	movl	$1, %edi
	movl	$1, %ebx
	movw	%di, vmark1_val(%rip)
	jmp	.L889
.L1079:
	movq	vmark1_sz(%rip), %rax
	testq	%rax, %rax
	je	.L913
	movq	vmark1(%rip), %rdi
	leaq	(%rax,%rax), %rdx
	xorl	%esi, %esi
	movl	%r11d, 8(%rsp)
	call	memset
	movl	8(%rsp), %r11d
.L913:
	movl	$1, %ecx
	movl	$1, %r9d
	movw	%cx, vmark1_val(%rip)
	jmp	.L911
.L845:
	movq	8(%rsp), %rax
	movq	8(%rsp), %rbx
	movabsq	$-9223090553287868407, %rdx
	imulq	%rdx
	movq	%rbx, %rax
	movl	%ebx, %ecx
	addq	%rdx, %rax
	movq	%rbx, %rdx
	sarq	$63, %rdx
	sarq	$14, %rax
	subq	%rdx, %rax
	movq	%rax, %rdx
	salq	$15, %rdx
	subq	%rax, %rdx
	subl	%edx, %ecx
	jmp	.L850
.L1078:
	movq	8(%rsp), %rbx
	xorq	$27421, %rbx
	movq	%rbx, 40(%rsp)
	jmp	.L857
.L1073:
	movl	%r15d, %ebx
	movl	$1, 36(%rsp)
	movq	%r11, %r15
	movq	%r14, %r12
	movl	%ebx, %r11d
	jmp	.L858
.L1066:
	movq	work1(%rip), %rdi
	movq	%rsi, 8(%rsp)
	call	free
	movq	8(%rsp), %r11
	jmp	.L829
.L1067:
	movq	work2(%rip), %rdi
	movq	%r11, 8(%rsp)
	call	free
	movq	8(%rsp), %r11
	jmp	.L831
.L1068:
	movq	work3(%rip), %rdi
	movq	%r11, 8(%rsp)
	call	free
	movq	8(%rsp), %r11
	jmp	.L834
.L1070:
	movq	%r11, 8(%rsp)
	call	free
	movq	8(%rsp), %r11
	jmp	.L838
.L1071:
	movq	%r11, 8(%rsp)
	call	free
	movq	8(%rsp), %r11
	jmp	.L841
.L966:
	movslq	36(%rsp), %r14
	movl	%r8d, 36(%rsp)
	jmp	.L940
.L1090:
	movl	%r8d, 36(%rsp)
	jmp	.L922
.L866:
	cmpl	%r10d, %r9d
	jle	.L864
	leaq	(%r12,%rdx,4), %r9
	movl	(%r9), %ebx
	movl	%ebx, (%r12,%rax,4)
	leal	1(%rbp), %ebx
	movl	%edi, (%r9)
	movl	%r10d, %r9d
	jmp	.L864
.L1076:
	movslq	%ebx, %r10
	addl	$1, %ebx
	leaq	(%r12,%r10,4), %r10
	movl	(%r10), %r13d
	movl	%r13d, (%r12,%rax,4)
	movl	%edi, (%r10)
	jmp	.L864
.L1077:
	movq	8(%rsp), %rax
	movl	64(%rsp), %r13d
	xorq	$27421, %rax
	addq	%r9, %rax
	andl	$32767, %eax
	xorq	$27421, %rax
	addq	%rdx, %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	cmpl	%r14d, %ebp
	je	.L958
	cmpl	40(%rsp), %ebp
	jne	.L868
	movslq	(%r11), %rsi
	movq	work1(%rip), %rax
	movl	216(%rsp), %edi
	movl	%edi, (%rax,%rsi,4)
.L868:
	leal	1(%rbp), %eax
	leaq	0(,%rdx,4), %rdi
	cmpl	%ebx, %eax
	jne	.L1091
	movslq	(%r12,%rdx,4), %rdx
	movq	work1(%rip), %rax
	movl	216(%rsp), %esi
	movl	%esi, (%rax,%rdx,4)
.L871:
	movq	96(%rsp), %rax
	movq	48(%rsp), %rsi
	movl	%ebp, %r11d
	subl	%r13d, %r11d
	addl	$1, (%rax)
	movq	24(%rsp), %rax
	movl	%r8d, -4(%rax,%rdi)
	movslq	36(%rsp), %rax
	leaq	(%rsi,%rax,4), %r10
	leal	1(%rax), %eax
	cmpl	%r14d, %ebx
	jne	.L874
	movl	%ebx, %edx
	subl	%ebp, %edx
	cmpl	%r11d, %edx
	jl	.L875
	movl	%r13d, %edx
	movl	%r13d, %edi
	sarl	$6, %edx
	andl	$63, %edi
	movslq	%edx, %rdx
	movq	bit(,%rdi,8), %rdi
	leaq	(%r15,%rdx,8), %rsi
	movq	(%rsi), %rdx
	testq	%rdi, %rdx
	jne	.L875
	orq	%rdi, %rdx
	movl	%eax, 36(%rsp)
	movq	%rdx, (%rsi)
	movl	%r13d, (%r10)
	movl	%ebx, %r13d
	jmp	.L860
.L958:
	movl	%ebp, %r13d
	jmp	.L860
.L875:
	movl	%ebp, %edx
	movl	%ebp, %esi
	movl	%eax, 36(%rsp)
	movl	%r14d, %r13d
	sarl	$6, %edx
	andl	$63, %esi
	movslq	%edx, %rdx
	movq	bit(,%rsi,8), %rsi
	orq	%rsi, (%r15,%rdx,8)
	movl	%ebp, (%r10)
	jmp	.L860
.L842:
	movl	$.LC5, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L874:
	movslq	%ebx, %rsi
	movl	%r14d, %edx
	movl	%r8d, 112(%rsp)
	subl	%ebx, %edx
	leaq	(%r12,%rsi,4), %rdi
	movq	%rcx, %rsi
	movl	%eax, 72(%rsp)
	movl	%r11d, 64(%rsp)
	movq	%r10, 40(%rsp)
	movq	%rcx, 56(%rsp)
	call	sortindirect
	movl	%ebp, %edx
	movq	40(%rsp), %r10
	movl	%ebx, %eax
	sarl	$6, %edx
	movl	64(%rsp), %r11d
	movl	%ebp, %esi
	subl	%ebp, %eax
	andl	$63, %esi
	movslq	%edx, %rdx
	movl	%ebp, (%r10)
	subl	$1, %ebx
	movq	56(%rsp), %rcx
	movl	112(%rsp), %r8d
	movl	%eax, 40(%rsp)
	movq	bit(,%rsi,8), %rsi
	orq	%rsi, (%r15,%rdx,8)
	cmpl	%r11d, %eax
	movl	72(%rsp), %eax
	jg	.L876
	movl	%r11d, 40(%rsp)
	movl	$-1, 36(%rsp)
	cmpl	%ebx, 16(%rsp)
	jle	.L1092
.L877:
	movq	work1(%rip), %rdi
	movl	36(%rsp), %ebp
	movslq	%eax, %rsi
	movq	%rdi, 56(%rsp)
.L885:
	movq	24(%rsp), %rax
	movslq	%ebx, %rdi
	movl	%esi, %r11d
	movl	%r8d, (%rax,%rdi,4)
	movq	8(%rsp), %rax
	xorq	$27421, %rax
	addq	%rdi, %rax
	andl	$32767, %eax
	movq	%rax, 8(%rsp)
	movq	96(%rsp), %rax
	addl	$1, (%rax)
	leal	1(%rbx), %eax
	leal	1(%rsi), %ebx
	movl	%eax, %edx
	movl	%eax, %r9d
	movl	%ebx, 36(%rsp)
	movq	48(%rsp), %rbx
	sarl	$6, %edx
	andl	$63, %r9d
	movslq	%edx, %rdx
	movq	bit(,%r9,8), %r9
	orq	%r9, (%r15,%rdx,8)
	leaq	4(%r12,%rdi,4), %r9
	movslq	%eax, %rdx
	movl	%eax, (%rbx,%rsi,4)
	movslq	(%r9), %r10
	movl	%eax, %ebx
	leaq	0(,%r10,4), %rdi
	movl	(%rcx,%r10,4), %r10d
	cmpl	%eax, 16(%rsp)
	jg	.L879
	jmp	.L880
	.p2align 4,,10
	.p2align 3
.L882:
	movq	56(%rsp), %rbx
	movl	%eax, (%rbx,%rdi,4)
	leal	1(%rdx), %ebx
	addq	$1, %rdx
	cmpl	%edx, 16(%rsp)
	jle	.L881
.L879:
	movslq	4(%r12,%rdx,4), %rdi
	movl	%edx, %ebx
	cmpl	%r10d, (%rcx,%rdi,4)
	je	.L882
.L881:
	movslq	(%r9), %r9
	movl	%ebx, %r10d
	subl	%eax, %r10d
	leal	1(%r10), %edx
	leaq	0(,%r9,4), %rdi
	je	.L880
	movq	56(%rsp), %rdi
	movl	%eax, (%rdi,%r9,4)
	cmpl	40(%rsp), %edx
	jle	.L884
	movl	%edx, 40(%rsp)
	movl	%r11d, %ebp
.L884:
	addq	$1, %rsi
	cmpl	%ebx, 16(%rsp)
	jg	.L885
	cmpl	$-1, %ebp
	je	.L962
.L878:
	movl	%r13d, %eax
	sarl	$6, %eax
	cltq
	leaq	(%r15,%rax,8), %rsi
	movl	%r13d, %eax
	andl	$63, %eax
	movq	bit(,%rax,8), %rdi
	movq	%rdi, %rax
	andq	(%rsi), %rax
	jne	.L962
	movq	8(%rsp), %rdx
	movslq	%ebp, %rax
	movq	48(%rsp), %rbx
	xorq	$27421, %rdx
	leaq	(%rbx,%rax,4), %r10
	addq	%rax, %rdx
	andl	$32767, %edx
	movq	%rdx, 8(%rsp)
	movl	(%r10), %edx
	movl	%edx, %eax
	andl	$63, %edx
	movq	bit(,%rdx,8), %rdx
	sarl	$6, %eax
	cltq
	notq	%rdx
	andq	%rdx, (%r15,%rax,8)
	orq	%rdi, (%rsi)
	movl	%r13d, (%r10)
	movl	%r14d, %r13d
	jmp	.L860
.L880:
	movq	56(%rsp), %rax
	movl	216(%rsp), %edx
	movl	%edx, (%rax,%rdi)
	jmp	.L884
.L1092:
	movl	%eax, 36(%rsp)
	movl	%r14d, %r13d
	jmp	.L860
	.p2align 4,,10
	.p2align 3
.L962:
	movl	%r14d, %r13d
	jmp	.L860
.L876:
	cmpl	%ebx, 16(%rsp)
	jg	.L877
	movl	36(%rsp), %ebp
	movl	%eax, 36(%rsp)
	jmp	.L878
	.p2align 4,,10
	.p2align 3
.L1091:
	cmpl	%ebx, %ebp
	jge	.L871
	leal	-1(%rbx), %eax
	movq	work1(%rip), %r10
	leaq	(%r12,%rdi), %rsi
	subl	%ebp, %eax
	addq	%rdx, %rax
	leaq	4(%r12,%rax,4), %rdx
.L872:
	movslq	(%rsi), %rax
	addq	$4, %rsi
	movl	%ebp, (%r10,%rax,4)
	cmpq	%rsi, %rdx
	jne	.L872
	jmp	.L871
.L832:
	movl	$.LC8, %edi
	call	alloc_error
.L1074:
	movl	40(%rsp), %r13d
	xorl	$27421, %r13d
	movslq	%r13d, %rax
	movq	%rax, 40(%rsp)
	movq	96(%rsp), %rax
	movl	(%rax), %eax
	jmp	.L857
	.cfi_endproc
.LFE37:
	.size	refine_sg, .-refine_sg
	.p2align 4
	.globl	sortlists_sg
	.type	sortlists_sg, @function
sortlists_sg:
.LFB41:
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
	subq	$8, %rsp
	.cfi_def_cfa_offset 64
	movq	40(%rdi), %r12
	movq	8(%rdi), %r15
	movq	24(%rdi), %r14
	movq	32(%rdi), %rbp
	movslq	16(%rdi), %r13
	testq	%r12, %r12
	je	.L1105
	testl	%r13d, %r13d
	jle	.L1093
	xorl	%ebx, %ebx
	.p2align 4,,10
	.p2align 3
.L1098:
	movl	(%r14,%rbx,4), %edx
	cmpl	$1, %edx
	jle	.L1097
	movq	(%r15,%rbx,8), %rax
	leaq	0(,%rax,4), %rdi
	leaq	(%r12,%rdi), %rsi
	addq	%rbp, %rdi
	call	sortweights
.L1097:
	addq	$1, %rbx
	cmpq	%rbx, %r13
	jne	.L1098
.L1093:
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
.L1105:
	.cfi_restore_state
	movslq	%r13d, %r12
	xorl	%ebx, %ebx
	testl	%r13d, %r13d
	jle	.L1093
	.p2align 4,,10
	.p2align 3
.L1100:
	movl	(%r14,%rbx,4), %esi
	cmpl	$1, %esi
	jle	.L1099
	movq	(%r15,%rbx,8), %rax
	leaq	0(%rbp,%rax,4), %rdi
	call	sortints
.L1099:
	addq	$1, %rbx
	cmpq	%rbx, %r12
	jne	.L1100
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
.LFE41:
	.size	sortlists_sg, .-sortlists_sg
	.p2align 4
	.globl	cleanup_sg
	.type	cleanup_sg, @function
cleanup_sg:
.LFB35:
	.cfi_startproc
	movq	8(%rsp), %rax
	movq	16(%rsp), %rcx
	movl	(%rax), %eax
	testl	%eax, %eax
	je	.L1106
	testl	$-5, 20(%rcx)
	je	.L1108
.L1106:
	ret
	.p2align 4,,10
	.p2align 3
.L1108:
	movq	%rdx, %rdi
	jmp	sortlists_sg
	.cfi_endproc
.LFE35:
	.size	cleanup_sg, .-cleanup_sg
	.section	.rodata.str1.1
.LC9:
	.string	" :"
.LC10:
	.string	"\n "
	.text
	.p2align 4
	.globl	put_sg
	.type	put_sg, @function
put_sg:
.LFB42:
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
	subq	$72, %rsp
	.cfi_def_cfa_offset 128
	movq	8(%rsi), %rax
	movl	%ecx, 32(%rsp)
	movslq	16(%rsi), %rcx
	movq	%rax, 24(%rsp)
	movq	24(%rsi), %rax
	movl	%edx, 36(%rsp)
	movq	%rax, (%rsp)
	movq	32(%rsi), %rax
	movq	%rcx, 8(%rsp)
	movq	%rax, 40(%rsp)
	testl	%ecx, %ecx
	jle	.L1109
	movq	%rdi, %rbp
	xorl	%ebx, %ebx
	jmp	.L1125
	.p2align 4,,10
	.p2align 3
.L1111:
	addq	$1, %rbx
	cmpq	8(%rsp), %rbx
	je	.L1109
.L1125:
	movq	(%rsp), %rax
	movslq	(%rax,%rbx,4), %r12
	testl	%r12d, %r12d
	je	.L1111
	movl	labelorg(%rip), %edi
	movq	24(%rsp), %rax
	leaq	52(%rsp), %rsi
	addl	%ebx, %edi
	movq	(%rax,%rbx,8), %r15
	call	itos
	leaq	52(%rsp), %rsi
	movq	%rbp, %rdi
	movl	%eax, %r13d
	call	putstring
	movl	$.LC9, %esi
	movq	%rbp, %rdi
	addl	$2, %r13d
	call	putstring
	movl	36(%rsp), %esi
	movq	40(%rsp), %rax
	testl	%esi, %esi
	jne	.L1136
	movl	32(%rsp), %edx
	testl	%edx, %edx
	jne	.L1119
	leaq	(%rax,%r15,4), %r13
	xorl	%r15d, %r15d
	.p2align 4,,10
	.p2align 3
.L1121:
	movl	0(%r13,%r15,4), %edi
	cmpl	%ebx, %edi
	jl	.L1120
	addl	labelorg(%rip), %edi
	leaq	52(%rsp), %rsi
	call	itos
	movq	%rbp, %rsi
	movl	$32, %edi
	call	putc
	leaq	52(%rsp), %rsi
	movq	%rbp, %rdi
	call	putstring
.L1120:
	addq	$1, %r15
	cmpq	%r15, %r12
	jne	.L1121
.L1115:
	movq	%rbp, %rsi
	movl	$10, %edi
	call	putc
.L1138:
	addq	$1, %rbx
	cmpq	8(%rsp), %rbx
	jne	.L1125
.L1109:
	addq	$72, %rsp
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
.L1119:
	.cfi_restore_state
	leaq	(%rax,%r15,4), %rax
	xorl	%r15d, %r15d
	movq	%rax, 16(%rsp)
	jmp	.L1124
	.p2align 4,,10
	.p2align 3
.L1123:
	movq	%rbp, %rsi
	movl	$32, %edi
	leal	1(%r13,%r14), %r13d
	call	putc
	leaq	52(%rsp), %rsi
	movq	%rbp, %rdi
	call	putstring
.L1122:
	addq	$1, %r15
	cmpq	%r12, %r15
	je	.L1115
.L1124:
	movq	16(%rsp), %rax
	movl	(%rax,%r15,4), %edi
	cmpl	%ebx, %edi
	jl	.L1122
	addl	labelorg(%rip), %edi
	leaq	52(%rsp), %rsi
	call	itos
	movl	%eax, %r14d
	leal	1(%r13,%rax), %eax
	cmpl	32(%rsp), %eax
	jl	.L1123
	movl	$.LC10, %esi
	movq	%rbp, %rdi
	movl	$2, %r13d
	call	putstring
	jmp	.L1123
	.p2align 4,,10
	.p2align 3
.L1136:
	movl	32(%rsp), %ecx
	testl	%ecx, %ecx
	je	.L1137
	leaq	(%rax,%r15,4), %rax
	xorl	%r15d, %r15d
	movq	%rax, 16(%rsp)
	.p2align 4,,10
	.p2align 3
.L1117:
	movq	16(%rsp), %rax
	leaq	52(%rsp), %rsi
	movl	(%rax,%r15,4), %edi
	addl	labelorg(%rip), %edi
	call	itos
	movl	%eax, %r14d
	leal	1(%r13,%rax), %eax
	cmpl	%eax, 32(%rsp)
	jle	.L1116
	movq	%rbp, %rsi
	movl	$32, %edi
	addq	$1, %r15
	call	putc
	leaq	52(%rsp), %rsi
	movq	%rbp, %rdi
	leal	1(%r13,%r14), %r13d
	call	putstring
	cmpq	%r12, %r15
	jne	.L1117
	jmp	.L1115
	.p2align 4,,10
	.p2align 3
.L1137:
	leaq	(%rax,%r15,4), %r13
	xorl	%r15d, %r15d
	.p2align 4,,10
	.p2align 3
.L1114:
	movl	labelorg(%rip), %edi
	leaq	52(%rsp), %rsi
	addl	0(%r13,%r15,4), %edi
	addq	$1, %r15
	call	itos
	movq	%rbp, %rsi
	movl	$32, %edi
	call	putc
	leaq	52(%rsp), %rsi
	movq	%rbp, %rdi
	call	putstring
	cmpq	%r15, %r12
	jne	.L1114
	movq	%rbp, %rsi
	movl	$10, %edi
	call	putc
	jmp	.L1138
	.p2align 4,,10
	.p2align 3
.L1116:
	movl	$.LC10, %esi
	movq	%rbp, %rdi
	leal	3(%r14), %r13d
	addq	$1, %r15
	call	putstring
	movq	%rbp, %rsi
	movl	$32, %edi
	call	putc
	leaq	52(%rsp), %rsi
	movq	%rbp, %rdi
	call	putstring
	cmpq	%r12, %r15
	jne	.L1117
	jmp	.L1115
	.cfi_endproc
.LFE42:
	.size	put_sg, .-put_sg
	.section	.rodata.str1.8
	.align 8
.LC11:
	.string	"sg_to_nauty: reqm is impossible\n"
	.section	.rodata.str1.1
.LC12:
	.string	"sg_to_nauty: malloc failed\n"
	.text
	.p2align 4
	.globl	sg_to_nauty
	.type	sg_to_nauty, @function
sg_to_nauty:
.LFB43:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rcx, %rax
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
	subq	$56, %rsp
	.cfi_def_cfa_offset 112
	movq	8(%rdi), %r15
	movq	24(%rdi), %r12
	movq	32(%rdi), %rbp
	movl	16(%rdi), %r13d
	movq	%rsi, 40(%rsp)
	testl	%edx, %edx
	je	.L1140
	movl	%edx, %ebx
	sall	$6, %edx
	cmpl	%r13d, %edx
	jl	.L1154
	cmpq	$0, 40(%rsp)
	movl	%ebx, (%rax)
	je	.L1155
.L1142:
	testl	%r13d, %r13d
	jle	.L1143
	movslq	%ebx, %rbx
	leal	-1(%r13), %eax
	movq	40(%rsp), %r14
	leaq	0(,%rbx,8), %rcx
	leaq	8(%r15,%rax,8), %rax
	movq	%r12, %rbx
	movq	%rcx, 24(%rsp)
	movq	%rcx, %r12
	movq	%rax, 32(%rsp)
	.p2align 4,,10
	.p2align 3
.L1147:
	movq	%r14, %r13
	addq	24(%rsp), %r14
	movq	(%r15), %r10
	movl	(%rbx), %r11d
	cmpq	%r14, %r13
	jnb	.L1144
	movq	%r14, %rdi
	movq	%r12, %rdx
	xorl	%esi, %esi
	movl	%r11d, 20(%rsp)
	subq	%r12, %rdi
	movq	%r10, 8(%rsp)
	call	memset
	movl	20(%rsp), %r11d
	movq	8(%rsp), %r10
.L1144:
	movslq	%r11d, %rax
	testq	%rax, %rax
	je	.L1145
	leaq	0(%rbp,%r10,4), %rsi
	addq	%rax, %r10
	leaq	0(%rbp,%r10,4), %rdi
	.p2align 4,,10
	.p2align 3
.L1146:
	movl	(%rsi), %edx
	addq	$4, %rsi
	movl	%edx, %eax
	andl	$63, %edx
	sarl	$6, %eax
	movq	bit(,%rdx,8), %rdx
	cltq
	orq	%rdx, 0(%r13,%rax,8)
	cmpq	%rdi, %rsi
	jne	.L1146
.L1145:
	addq	$8, %r15
	addq	$4, %rbx
	cmpq	%r15, 32(%rsp)
	jne	.L1147
.L1143:
	movq	40(%rsp), %rax
	addq	$56, %rsp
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
.L1140:
	.cfi_restore_state
	movl	%r13d, %edx
	leal	126(%r13), %ebx
	addl	$63, %edx
	cmovns	%edx, %ebx
	sarl	$6, %ebx
	cmpq	$0, 40(%rsp)
	movl	%ebx, (%rax)
	jne	.L1142
.L1155:
	movslq	%r13d, %rax
	movslq	%ebx, %rdi
	imulq	%rax, %rdi
	salq	$3, %rdi
	call	nauty_zalloc
	movq	%rax, 40(%rsp)
	testq	%rax, %rax
	jne	.L1142
	movl	$.LC12, %edi
	movl	$27, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
.L1154:
	movl	$.LC11, %edi
	movl	$32, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE43:
	.size	sg_to_nauty, .-sg_to_nauty
	.section	.rodata.str1.1
.LC13:
	.string	"copy_sg: malloc failed\n"
.LC15:
	.string	"copy_sg malloc"
	.text
	.p2align 4
	.globl	copy_sg
	.type	copy_sg, @function
copy_sg:
.LFB44:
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
	subq	$56, %rsp
	.cfi_def_cfa_offset 112
	testq	%rsi, %rsi
	je	.L1157
	movq	48(%rsi), %rdi
	movq	%rsi, %r12
.L1158:
	movq	32(%r13), %rax
	movl	16(%r13), %r14d
	movq	8(%r13), %rbp
	movq	24(%r13), %r15
	movq	%rax, 16(%rsp)
	movq	40(%r13), %rax
	movq	%rax, (%rsp)
	testl	%r14d, %r14d
	jle	.L1184
	leal	-1(%r14), %eax
	cmpl	$2, %eax
	jbe	.L1185
	movl	%r14d, %esi
	movdqa	.LC14(%rip), %xmm3
	xorl	%eax, %eax
	pxor	%xmm4, %xmm4
	shrl	$2, %esi
	salq	$4, %rsi
	.p2align 4,,10
	.p2align 3
.L1162:
	movdqu	(%r15,%rax), %xmm0
	movdqu	0(%rbp,%rax,2), %xmm2
	pmovsxdq	%xmm0, %xmm1
	psrldq	$8, %xmm0
	paddq	%xmm1, %xmm2
	movdqu	16(%rbp,%rax,2), %xmm1
	pmovsxdq	%xmm0, %xmm0
	addq	$16, %rax
	paddq	%xmm0, %xmm1
	movdqa	%xmm2, %xmm0
	movdqa	%xmm1, %xmm5
	psubq	%xmm3, %xmm0
	psubq	%xmm3, %xmm5
	pcmpgtq	%xmm5, %xmm0
	pblendvb	%xmm0, %xmm2, %xmm1
	movdqa	%xmm4, %xmm2
	movdqa	%xmm1, %xmm0
	psubq	%xmm3, %xmm2
	psubq	%xmm3, %xmm0
	pcmpgtq	%xmm2, %xmm0
	pblendvb	%xmm0, %xmm1, %xmm4
	cmpq	%rax, %rsi
	jne	.L1162
	movdqa	%xmm4, %xmm1
	movdqa	%xmm4, %xmm2
	movl	%r14d, %eax
	psrldq	$8, %xmm1
	psubq	%xmm3, %xmm2
	andl	$-4, %eax
	movdqa	%xmm1, %xmm0
	psubq	%xmm3, %xmm0
	pcmpgtq	%xmm2, %xmm0
	pblendvb	%xmm0, %xmm1, %xmm4
	movq	%xmm4, %rsi
	testb	$3, %r14b
	je	.L1160
.L1161:
	movslq	%eax, %rbx
	movslq	(%r15,%rbx,4), %r9
	addq	0(%rbp,%rbx,8), %r9
	leaq	0(,%rbx,8), %r10
	leaq	0(,%rbx,4), %r11
	cmpq	%r9, %rsi
	cmovb	%r9, %rsi
	leal	1(%rax), %r9d
	cmpl	%r9d, %r14d
	jle	.L1160
	movslq	4(%r15,%r11), %r9
	addq	8(%rbp,%r10), %r9
	cmpq	%r9, %rsi
	cmovb	%r9, %rsi
	addl	$2, %eax
	cmpl	%eax, %r14d
	jle	.L1160
	movslq	8(%r15,%r11), %rax
	addq	16(%rbp,%r10), %rax
	cmpq	%rax, %rsi
	cmovb	%rax, %rsi
.L1160:
	cmpq	$0, (%rsp)
	movslq	%r14d, %rbx
	je	.L1165
	cmpq	%rbx, %rdi
	jnb	.L1166
	testq	%rdi, %rdi
	jne	.L1230
.L1167:
	movq	%rbx, 48(%r12)
	leaq	0(,%rbx,8), %rdi
	movq	%rsi, 8(%rsp)
	call	nauty_zalloc
	movq	8(%rsp), %rsi
	testq	%rax, %rax
	movq	%rax, 8(%r12)
	je	.L1170
.L1166:
	movq	56(%r12), %rax
	cmpq	%rbx, %rax
	jnb	.L1168
	testq	%rax, %rax
	jne	.L1231
.L1169:
	movq	%rbx, 56(%r12)
	leaq	0(,%rbx,4), %rdi
	movq	%rsi, 8(%rsp)
	call	nauty_zalloc
	movq	8(%rsp), %rsi
	testq	%rax, %rax
	movq	%rax, 24(%r12)
	je	.L1170
.L1168:
	movq	64(%r12), %rax
	leaq	0(,%rsi,4), %rcx
	movq	%rcx, 8(%rsp)
	cmpq	%rsi, %rax
	jnb	.L1171
	testq	%rax, %rax
	jne	.L1232
.L1172:
	movq	%rsi, 64(%r12)
	movq	8(%rsp), %rdi
	movq	%rsi, 24(%rsp)
	call	nauty_zalloc
	movq	24(%rsp), %rsi
	testq	%rax, %rax
	movq	%rax, 32(%r12)
	je	.L1170
.L1171:
	movq	72(%r12), %rax
	cmpq	%rsi, %rax
	jb	.L1233
	movq	40(%r12), %r9
.L1175:
	movq	0(%r13), %rax
	movl	%r14d, 16(%r12)
	movq	%rbp, %rsi
	leaq	0(,%rbx,8), %rdx
	movq	24(%r12), %r11
	movq	32(%r12), %r10
	movq	%r9, 40(%rsp)
	movq	%rax, (%r12)
	movq	8(%r12), %rdi
	movq	%r11, 32(%rsp)
	movq	%r10, 24(%rsp)
	call	memcpy
	movq	32(%rsp), %rdi
	leaq	0(,%rbx,4), %rdx
	movq	%r15, %rsi
	call	memcpy
	movq	8(%rsp), %rbx
	movq	16(%rsp), %rsi
	movq	24(%rsp), %rdi
	movq	%rbx, %rdx
	call	memcpy
	movq	(%rsp), %rsi
	movq	40(%rsp), %rdi
	movq	%rbx, %rdx
	call	memcpy
.L1156:
	addq	$56, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movq	%r12, %rax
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
.L1233:
	.cfi_restore_state
	testq	%rax, %rax
	jne	.L1234
.L1174:
	movq	%rsi, 72(%r12)
	movq	8(%rsp), %rdi
	call	nauty_zalloc
	movq	%rax, 40(%r12)
	movq	%rax, %r9
	testq	%rax, %rax
	jne	.L1175
.L1170:
	movl	$.LC15, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L1165:
	cmpq	%rbx, %rdi
	jnb	.L1176
	testq	%rdi, %rdi
	jne	.L1235
.L1177:
	movq	%rbx, 48(%r12)
	leaq	0(,%rbx,8), %rdi
	movq	%rsi, (%rsp)
	call	nauty_zalloc
	movq	(%rsp), %rsi
	testq	%rax, %rax
	movq	%rax, 8(%r12)
	je	.L1170
.L1176:
	movq	56(%r12), %rax
	cmpq	%rbx, %rax
	jnb	.L1178
	testq	%rax, %rax
	jne	.L1236
.L1179:
	movq	%rbx, 56(%r12)
	leaq	0(,%rbx,4), %rdi
	movq	%rsi, (%rsp)
	call	nauty_zalloc
	movq	(%rsp), %rsi
	testq	%rax, %rax
	movq	%rax, 24(%r12)
	je	.L1170
.L1178:
	movq	64(%r12), %rax
	leaq	0(,%rsi,4), %rcx
	movq	%rcx, (%rsp)
	cmpq	%rsi, %rax
	jnb	.L1180
	testq	%rax, %rax
	jne	.L1237
.L1181:
	movq	%rsi, 64(%r12)
	movq	(%rsp), %rdi
	call	nauty_zalloc
	movq	%rax, 32(%r12)
	testq	%rax, %rax
	je	.L1170
.L1180:
	movq	40(%r12), %rdi
	testq	%rdi, %rdi
	je	.L1182
	call	free
.L1182:
	movq	0(%r13), %rax
	movl	%r14d, 16(%r12)
	movq	%rbp, %rsi
	leaq	0(,%rbx,8), %rdx
	movq	$0, 40(%r12)
	movq	24(%r12), %r9
	movq	32(%r12), %r8
	movq	8(%r12), %rdi
	movq	%rax, (%r12)
	movq	$0, 72(%r12)
	movq	%r9, 24(%rsp)
	movq	%r8, 8(%rsp)
	call	memcpy
	movq	24(%rsp), %rdi
	leaq	0(,%rbx,4), %rdx
	movq	%r15, %rsi
	call	memcpy
	movq	(%rsp), %rdx
	movq	16(%rsp), %rsi
	movq	8(%rsp), %rdi
	call	memcpy
	jmp	.L1156
	.p2align 4,,10
	.p2align 3
.L1157:
	movl	$80, %edi
	call	nauty_zalloc
	movq	%rax, %r12
	testq	%rax, %rax
	je	.L1238
	pxor	%xmm0, %xmm0
	movq	$0, 8(%rax)
	xorl	%edi, %edi
	movq	$0, 40(%rax)
	movups	%xmm0, 24(%rax)
	movups	%xmm0, 48(%rax)
	movups	%xmm0, 64(%rax)
	jmp	.L1158
	.p2align 4,,10
	.p2align 3
.L1234:
	movq	40(%r12), %rdi
	movq	%rsi, 24(%rsp)
	call	free
	movq	24(%rsp), %rsi
	jmp	.L1174
	.p2align 4,,10
	.p2align 3
.L1230:
	movq	8(%r12), %rdi
	movq	%rsi, 8(%rsp)
	call	free
	movq	8(%rsp), %rsi
	jmp	.L1167
	.p2align 4,,10
	.p2align 3
.L1231:
	movq	24(%r12), %rdi
	movq	%rsi, 8(%rsp)
	call	free
	movq	8(%rsp), %rsi
	jmp	.L1169
	.p2align 4,,10
	.p2align 3
.L1232:
	movq	32(%r12), %rdi
	movq	%rsi, 24(%rsp)
	call	free
	movq	24(%rsp), %rsi
	jmp	.L1172
	.p2align 4,,10
	.p2align 3
.L1184:
	xorl	%esi, %esi
	jmp	.L1160
.L1185:
	xorl	%esi, %esi
	xorl	%eax, %eax
	jmp	.L1161
.L1237:
	movq	32(%r12), %rdi
	movq	%rsi, 8(%rsp)
	call	free
	movq	8(%rsp), %rsi
	jmp	.L1181
.L1235:
	movq	8(%r12), %rdi
	movq	%rsi, (%rsp)
	call	free
	movq	(%rsp), %rsi
	jmp	.L1177
.L1236:
	movq	24(%r12), %rdi
	movq	%rsi, (%rsp)
	call	free
	movq	(%rsp), %rsi
	jmp	.L1179
.L1238:
	movl	$.LC13, %edi
	movl	$23, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE44:
	.size	copy_sg, .-copy_sg
	.section	.rodata.str1.1
.LC16:
	.string	"nauty_to_sg: malloc failed\n"
.LC17:
	.string	"nauty_to_sg"
	.text
	.p2align 4
	.globl	nauty_to_sg
	.type	nauty_to_sg, @function
nauty_to_sg:
.LFB45:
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
	movl	%edx, %ebp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movq	%rdi, %rbx
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	testq	%rsi, %rsi
	je	.L1240
	movq	%rsi, %r15
	movq	48(%rsi), %rsi
	movq	%r15, 24(%rsp)
.L1241:
	movslq	%ebp, %r13
	movslq	%ecx, %r14
	xorl	%r12d, %r12d
	leaq	0(,%r14,8), %r15
	movq	%r13, %rax
	imulq	%r15, %rax
	addq	%rbx, %rax
	cmpq	%rax, %rbx
	jnb	.L1243
	.p2align 4,,10
	.p2align 3
.L1244:
	subq	$8, %rax
	xorl	%edx, %edx
	popcntq	(%rax), %rdx
	addq	%rdx, %r12
	cmpq	%rax, %rbx
	jb	.L1244
.L1243:
	movq	24(%rsp), %rax
	movl	%ecx, 16(%rax)
	movq	%r12, (%rax)
	cmpq	%rsi, %r14
	jbe	.L1245
	testq	%rsi, %rsi
	jne	.L1277
.L1246:
	movq	24(%rsp), %rax
	movq	%r15, %rdi
	movl	%ecx, 8(%rsp)
	movq	%r14, 48(%rax)
	call	nauty_zalloc
	movq	24(%rsp), %rcx
	testq	%rax, %rax
	movq	%rax, 8(%rcx)
	movl	8(%rsp), %ecx
	je	.L1249
.L1245:
	movq	24(%rsp), %rax
	movq	56(%rax), %rax
	cmpq	%rax, %r14
	jbe	.L1247
	testq	%rax, %rax
	jne	.L1278
.L1248:
	movq	24(%rsp), %r15
	leaq	0(,%r14,4), %rdi
	movl	%ecx, 8(%rsp)
	movq	%r14, 56(%r15)
	call	nauty_zalloc
	movl	8(%rsp), %ecx
	testq	%rax, %rax
	movq	%rax, 24(%r15)
	je	.L1249
.L1247:
	movq	24(%rsp), %rax
	movq	64(%rax), %rax
	cmpq	%r12, %rax
	jb	.L1279
	movq	24(%rsp), %rax
	movq	32(%rax), %r12
.L1252:
	movq	24(%rsp), %rsi
	movq	8(%rsi), %rax
	movq	24(%rsi), %r14
	testl	%ecx, %ecx
	jle	.L1239
	movl	%ecx, %ecx
	leaq	0(,%r13,8), %rdi
	movq	%rax, %r13
	xorl	%r15d, %r15d
	leaq	(%rax,%rcx,8), %rax
	movq	%rdi, 8(%rsp)
	movq	%rax, 16(%rsp)
	.p2align 4,,10
	.p2align 3
.L1256:
	movq	%r15, 0(%r13)
	movl	$-1, %edx
	jmp	.L1254
	.p2align 4,,10
	.p2align 3
.L1255:
	addq	$1, %r15
	movl	%edx, -4(%r12,%r15,4)
.L1254:
	movl	%ebp, %esi
	movq	%rbx, %rdi
	call	nextelement
	movl	%eax, %edx
	testl	%eax, %eax
	jns	.L1255
	movl	%r15d, %eax
	subl	0(%r13), %eax
	addq	8(%rsp), %rbx
	addq	$8, %r13
	movl	%eax, (%r14)
	addq	$4, %r14
	cmpq	16(%rsp), %r13
	jne	.L1256
.L1239:
	movq	24(%rsp), %rax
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
.L1279:
	.cfi_restore_state
	testq	%rax, %rax
	jne	.L1280
.L1251:
	movq	24(%rsp), %r14
	leaq	0(,%r12,4), %rdi
	movl	%ecx, 8(%rsp)
	movq	%r12, 64(%r14)
	call	nauty_zalloc
	movl	8(%rsp), %ecx
	testq	%rax, %rax
	movq	%rax, 32(%r14)
	movq	%rax, %r12
	jne	.L1252
.L1249:
	movl	$.LC17, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L1240:
	movl	$80, %edi
	movl	%ecx, 8(%rsp)
	call	nauty_zalloc
	movl	8(%rsp), %ecx
	testq	%rax, %rax
	movq	%rax, 24(%rsp)
	je	.L1281
	pxor	%xmm0, %xmm0
	movq	$0, 8(%rax)
	xorl	%esi, %esi
	movq	$0, 40(%rax)
	movups	%xmm0, 24(%rax)
	movups	%xmm0, 48(%rax)
	movups	%xmm0, 64(%rax)
	jmp	.L1241
.L1277:
	movq	8(%rax), %rdi
	movl	%ecx, 8(%rsp)
	call	free
	movl	8(%rsp), %ecx
	jmp	.L1246
.L1278:
	movq	24(%rsp), %rax
	movl	%ecx, 8(%rsp)
	movq	24(%rax), %rdi
	call	free
	movl	8(%rsp), %ecx
	jmp	.L1248
.L1280:
	movq	24(%rsp), %rax
	movl	%ecx, 8(%rsp)
	movq	32(%rax), %rdi
	call	free
	movl	8(%rsp), %ecx
	jmp	.L1251
.L1281:
	movl	$.LC16, %edi
	movl	$27, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE45:
	.size	nauty_to_sg, .-nauty_to_sg
	.section	.rodata.str1.1
.LC18:
	.string	"distances_sg"
	.text
	.p2align 4
	.globl	distances_sg
	.type	distances_sg, @function
distances_sg:
.LFB46:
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
	subq	$104, %rsp
	.cfi_def_cfa_offset 160
	movq	8(%rdi), %rbx
	movq	work1_sz(%rip), %rax
	movslq	192(%rsp), %rbp
	movl	168(%rsp), %r12d
	movl	%ecx, 68(%rsp)
	movq	%rbx, 8(%rsp)
	movq	24(%rdi), %rbx
	movq	%rsi, 40(%rsp)
	movq	%rbx, 16(%rsp)
	movq	32(%rdi), %rbx
	movq	%rdx, 88(%rsp)
	cmpq	%rax, %rbp
	jbe	.L1283
	testq	%rax, %rax
	jne	.L1354
.L1284:
	leaq	0(,%rbp,4), %rdi
	movq	%rbp, work1_sz(%rip)
	call	nauty_zalloc
	movq	%rax, work1(%rip)
	testq	%rax, %rax
	je	.L1287
.L1283:
	movq	work4_sz(%rip), %rax
	cmpq	%rax, %rbp
	jbe	.L1285
	testq	%rax, %rax
	jne	.L1355
.L1286:
	leaq	0(,%rbp,4), %rdi
	movq	%rbp, work4_sz(%rip)
	call	nauty_zalloc
	movq	%rax, work4(%rip)
	testq	%rax, %rax
	je	.L1287
.L1285:
	movq	work3_sz(%rip), %rax
	cmpq	%rax, %rbp
	ja	.L1288
.L1292:
	movl	192(%rsp), %r13d
	subl	$1, %r13d
	js	.L1290
	movl	%r13d, %edx
	movq	160(%rsp), %rdi
	movslq	%r13d, %rax
	xorl	%esi, %esi
	subq	%rdx, %rax
	leaq	4(,%rdx,4), %r8
	leaq	(%rdi,%rax,4), %rdi
	movq	%r8, %rdx
	call	memset
.L1290:
	testl	%r12d, %r12d
	movl	192(%rsp), %edx
	sete	%dil
	cmpl	%r12d, 192(%rsp)
	setl	%al
	orl	%eax, %edi
	testl	%edx, %edx
	jle	.L1282
	movl	%r13d, %edx
	movq	40(%rsp), %r9
	movq	88(%rsp), %r10
	xorl	%eax, %eax
	movq	work1(%rip), %rbp
	movl	68(%rsp), %r11d
	salq	$2, %rdx
	movl	$25434, %esi
	movl	$1, %ecx
	jmp	.L1297
.L1356:
	movl	%ecx, %esi
	addq	$4, %rax
	andl	$3, %esi
	movl	fuzz1(,%rsi,4), %esi
.L1297:
	movslq	(%r9,%rax), %r8
	xorl	%ecx, %esi
	movl	%esi, 0(%rbp,%r8,4)
	xorl	%esi, %esi
	cmpl	%r11d, (%r10,%rax)
	setle	%sil
	addl	%esi, %ecx
	cmpq	%rax, %rdx
	jne	.L1356
	testb	%dil, %dil
	leal	1(%r12), %eax
	cmovne	192(%rsp), %eax
	movq	work4(%rip), %r12
	movq	work3(%rip), %r13
	movzwl	vmark1_val(%rip), %r15d
	xorl	%ecx, %ecx
	xorl	%edx, %edx
	movl	%eax, 4(%rsp)
	movq	vmark1_sz(%rip), %rax
	movq	vmark1(%rip), %r14
	movq	%rax, 72(%rsp)
	addq	%rax, %rax
	movq	%rax, 80(%rsp)
.L1301:
	movslq	%edx, %rax
	movl	%edx, 64(%rsp)
	movl	68(%rsp), %edi
	leaq	0(,%rax,4), %rsi
	movq	%rax, 32(%rsp)
	movq	88(%rsp), %rax
	addq	%rsi, %rax
	cmpl	(%rax), %edi
	jge	.L1303
	movl	68(%rsp), %r8d
	movl	%edx, %edi
	.p2align 4,,10
	.p2align 3
.L1302:
	addq	$4, %rax
	movl	%edi, %r9d
	addl	$1, %edi
	cmpl	%r8d, (%rax)
	jg	.L1302
	movl	%edi, 64(%rsp)
	movl	%r9d, 56(%rsp)
	cmpl	%edx, %edi
	je	.L1303
	jl	.L1303
	addq	40(%rsp), %rsi
	movl	$0, 60(%rsp)
	movq	%rsi, 48(%rsp)
	.p2align 4,,10
	.p2align 3
.L1316:
	movq	40(%rsp), %rax
	movq	32(%rsp), %rdi
	movslq	(%rax,%rdi,4), %rax
	movl	%eax, (%r12)
	movq	%rax, 24(%rsp)
	movl	$0, 0(%r13,%rax,4)
	cmpw	$31999, %r15w
	jg	.L1357
	addl	$1, %r15d
.L1306:
	movq	24(%rsp), %rax
	cmpl	$1, 192(%rsp)
	movw	%r15w, (%r14,%rax,2)
	jle	.L1322
	movl	$1, %r10d
	xorl	%ecx, %ecx
	movl	$1, %edi
	.p2align 4,,10
	.p2align 3
.L1313:
	movslq	-4(%r12,%r10,4), %rdx
	movl	4(%rsp), %eax
	leaq	0(%r13,%rdx,4), %r9
	cmpl	%eax, (%r9)
	jge	.L1358
	movq	16(%rsp), %rsi
	movq	8(%rsp), %rax
	movslq	(%rsi,%rdx,4), %rsi
	movq	(%rax,%rdx,8), %rax
	testq	%rsi, %rsi
	je	.L1310
	leaq	(%rbx,%rax,4), %rdx
	addq	%rsi, %rax
	leaq	(%rbx,%rax,4), %r8
	.p2align 4,,10
	.p2align 3
.L1312:
	movslq	(%rdx), %r11
	leaq	(%r14,%r11,2), %rax
	movq	%r11, %rsi
	cmpw	%r15w, (%rax)
	je	.L1311
	movw	%r15w, (%rax)
	movl	(%r9), %eax
	addl	$1, %eax
	movl	%eax, 0(%r13,%r11,4)
	addl	0(%rbp,%r11,4), %eax
	movl	%eax, %r11d
	andl	$3, %r11d
	xorl	fuzz1(,%r11,4), %eax
	addq	%rax, %rcx
	movslq	%edi, %rax
	addl	$1, %edi
	movl	%esi, (%r12,%rax,4)
	andl	$32767, %ecx
.L1311:
	addq	$4, %rdx
	cmpq	%rdx, %r8
	jne	.L1312
.L1310:
	cmpl	%edi, 192(%rsp)
	setg	%dl
	cmpl	%r10d, %edi
	setg	%al
	addq	$1, %r10
	testb	%al, %dl
	jne	.L1313
	movabsq	$-9223090553287868407, %rax
	imulq	%rcx
	leaq	(%rdx,%rcx), %rax
	sarq	$14, %rax
	movq	%rax, %rdx
	salq	$15, %rdx
	subq	%rax, %rdx
	subl	%edx, %ecx
.L1308:
	movq	160(%rsp), %rax
	movq	24(%rsp), %rdi
	movl	%ecx, (%rax,%rdi,4)
	movq	48(%rsp), %rax
	movq	160(%rsp), %rdi
	movslq	(%rax), %rax
	cmpl	%ecx, (%rdi,%rax,4)
	movl	32(%rsp), %edi
	je	.L1359
	cmpl	%edi, 56(%rsp)
	jl	.L1351
	movl	$1, 60(%rsp)
.L1318:
	addq	$1, 32(%rsp)
	jmp	.L1316
.L1358:
	movabsq	$-9223090553287868407, %rax
	imulq	%rcx
	addq	%rcx, %rdx
	sarq	$14, %rdx
	movq	%rdx, %rax
	salq	$15, %rax
	subq	%rdx, %rax
	subl	%eax, %ecx
	jmp	.L1308
.L1359:
	cmpl	%edi, 56(%rsp)
	jge	.L1318
	movl	60(%rsp), %eax
	testl	%eax, %eax
	jne	.L1351
	movl	$1, %ecx
.L1303:
	movl	64(%rsp), %edx
	addl	$1, %edx
	cmpl	%edx, 192(%rsp)
	jg	.L1301
	testb	%cl, %cl
	je	.L1282
.L1351:
	movw	%r15w, vmark1_val(%rip)
.L1282:
	addq	$104, %rsp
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
.L1357:
	.cfi_restore_state
	cmpq	$0, 72(%rsp)
	je	.L1307
	movq	80(%rsp), %rdx
	xorl	%esi, %esi
	movq	%r14, %rdi
	call	memset
.L1307:
	movl	$1, %r15d
	jmp	.L1306
.L1322:
	xorl	%ecx, %ecx
	jmp	.L1308
.L1288:
	testq	%rax, %rax
	jne	.L1360
.L1291:
	leaq	0(,%rbp,4), %rdi
	movq	%rbp, work3_sz(%rip)
	call	nauty_zalloc
	movq	%rax, work3(%rip)
	testq	%rax, %rax
	jne	.L1292
.L1287:
	movl	$.LC18, %edi
	call	alloc_error
	.p2align 4,,10
	.p2align 3
.L1360:
	movq	work3(%rip), %rdi
	call	free
	jmp	.L1291
.L1354:
	movq	work1(%rip), %rdi
	call	free
	jmp	.L1284
.L1355:
	movq	work4(%rip), %rdi
	call	free
	jmp	.L1286
	.cfi_endproc
.LFE46:
	.size	distances_sg, .-distances_sg
	.section	.rodata.str1.1
.LC19:
	.string	"adjacencies_sg"
	.text
	.p2align 4
	.globl	adjacencies_sg
	.type	adjacencies_sg, @function
adjacencies_sg:
.LFB47:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movq	%rdx, %r9
	movq	%rsi, %r15
	movl	%ecx, %r10d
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
	subq	$24, %rsp
	.cfi_def_cfa_offset 80
	movq	work2_sz(%rip), %rax
	movq	8(%rdi), %r13
	movslq	112(%rsp), %rbp
	movq	80(%rsp), %rbx
	movq	24(%rdi), %r14
	movq	32(%rdi), %r12
	cmpq	%rax, %rbp
	jbe	.L1367
	testq	%rax, %rax
	jne	.L1382
.L1365:
	leaq	0(,%rbp,4), %rdi
	movl	%r10d, 12(%rsp)
	movq	%r9, (%rsp)
	movq	%rbp, work2_sz(%rip)
	call	nauty_zalloc
	movq	(%rsp), %r9
	movl	12(%rsp), %r10d
	testq	%rax, %rax
	movq	%rax, work2(%rip)
	je	.L1383
.L1367:
	movl	112(%rsp), %ecx
	movq	work2(%rip), %rsi
	xorl	%eax, %eax
	movl	$1, %edx
	testl	%ecx, %ecx
	jle	.L1361
	.p2align 4,,10
	.p2align 3
.L1369:
	movslq	(%r15,%rax,4), %rcx
	movl	%edx, (%rsi,%rcx,4)
	cmpl	(%r9,%rax,4), %r10d
	jl	.L1368
	addl	$1, %edx
.L1368:
	movl	$0, (%rbx,%rax,4)
	addq	$1, %rax
	cmpq	%rbp, %rax
	jne	.L1369
	xorl	%r8d, %r8d
	.p2align 4,,10
	.p2align 3
.L1372:
	movl	(%rsi,%r8,4), %ecx
	movslq	(%r14,%r8,4), %rdi
	movl	%ecx, %eax
	andl	$3, %eax
	xorl	fuzz1(,%rax,4), %ecx
	movq	0(%r13,%r8,8), %rax
	testq	%rdi, %rdi
	je	.L1373
	leaq	(%r12,%rax,4), %rdx
	addq	%rdi, %rax
	xorl	%r9d, %r9d
	leaq	(%r12,%rax,4), %rdi
	.p2align 4,,10
	.p2align 3
.L1371:
	movslq	(%rdx), %r10
	addq	$4, %rdx
	movl	(%rsi,%r10,4), %eax
	leaq	(%rbx,%r10,4), %r10
	movl	%eax, %r11d
	andl	$3, %r11d
	xorl	fuzz2(,%r11,4), %eax
	addl	%r9d, %eax
	andl	$32767, %eax
	movl	%eax, %r9d
	movl	(%r10), %eax
	addl	%ecx, %eax
	andl	$32767, %eax
	movl	%eax, (%r10)
	cmpq	%rdx, %rdi
	jne	.L1371
.L1370:
	addl	(%rbx,%r8,4), %r9d
	andl	$32767, %r9d
	movl	%r9d, (%rbx,%r8,4)
	addq	$1, %r8
	cmpq	%rbp, %r8
	jne	.L1372
.L1361:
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
.L1373:
	.cfi_restore_state
	xorl	%r9d, %r9d
	jmp	.L1370
.L1382:
	movq	work2(%rip), %rdi
	movl	%ecx, 12(%rsp)
	movq	%rdx, (%rsp)
	call	free
	movl	12(%rsp), %r10d
	movq	(%rsp), %r9
	jmp	.L1365
.L1383:
	movl	$.LC19, %edi
	call	alloc_error
	.cfi_endproc
.LFE47:
	.size	adjacencies_sg, .-adjacencies_sg
	.section	.rodata.str1.8
	.align 8
.LC20:
	.string	"Error: sparsenauty() needs standard options block\n"
	.section	.rodata.str1.1
.LC21:
	.string	"densenauty malloc"
	.text
	.p2align 4
	.globl	sparsenauty
	.type	sparsenauty, @function
sparsenauty:
.LFB48:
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
	subq	$56, %rsp
	.cfi_def_cfa_offset 112
	movq	%r9, 8(%rsp)
	cmpq	$dispatch_sparse, 104(%r8)
	jne	.L1402
	movq	%r8, %rbx
	movl	16(%rdi), %r8d
	movq	%rdi, %r13
	movq	%rsi, %r14
	movl	4(%rbx), %ebp
	movq	%rdx, %r15
	movq	%rcx, %r10
	leal	-1(%r8), %r12d
	sarl	$6, %r12d
	addl	$1, %r12d
	testl	%ebp, %ebp
	jne	.L1386
	movq	8(%rdi), %rdi
	movq	24(%r13), %r9
	movq	32(%r13), %rsi
	testl	%r8d, %r8d
	jle	.L1386
	movslq	%r8d, %r11
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L1391:
	movq	(%rdi,%rdx,8), %rax
	movslq	(%r9,%rdx,4), %rcx
	addq	%rax, %rcx
	leaq	(%rsi,%rax,4), %rax
	leaq	(%rsi,%rcx,4), %rcx
	cmpq	%rax, %rcx
	ja	.L1389
	jmp	.L1387
	.p2align 4,,10
	.p2align 3
.L1403:
	addq	$4, %rax
	cmpq	%rax, %rcx
	jbe	.L1387
.L1389:
	cmpl	%edx, (%rax)
	jne	.L1403
	cmpq	%rax, %rcx
	ja	.L1390
.L1387:
	addq	$1, %rdx
	cmpq	%rdx, %r11
	jne	.L1391
.L1386:
	imull	$1000, %r12d, %edx
	movq	snwork_sz(%rip), %rcx
	movslq	%edx, %rax
	cmpq	%rcx, %rax
	jbe	.L1392
	testq	%rcx, %rcx
	jne	.L1404
.L1393:
	leaq	0(,%rax,8), %rdi
	movq	%r10, 32(%rsp)
	movl	%r8d, 24(%rsp)
	movl	%edx, 20(%rsp)
	movq	%rax, snwork_sz(%rip)
	call	nauty_zalloc
	movl	20(%rsp), %edx
	movl	24(%rsp), %r8d
	testq	%rax, %rax
	movq	%rax, snwork(%rip)
	movq	32(%rsp), %r10
	je	.L1405
.L1394:
	pushq	112(%rsp)
	.cfi_def_cfa_offset 120
	movq	%rbx, %r9
	movq	%r14, %rsi
	movq	%r13, %rdi
	pushq	%r8
	.cfi_def_cfa_offset 128
	xorl	%ecx, %ecx
	movq	%r10, %r8
	pushq	%r12
	.cfi_def_cfa_offset 136
	pushq	%rdx
	.cfi_def_cfa_offset 144
	movq	%r15, %rdx
	pushq	%rax
	.cfi_def_cfa_offset 152
	pushq	48(%rsp)
	.cfi_def_cfa_offset 160
	call	nauty
	movl	%ebp, 4(%rbx)
	addq	$104, %rsp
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
.L1404:
	.cfi_def_cfa_offset 112
	movq	snwork(%rip), %rdi
	movq	%r10, 40(%rsp)
	movl	%r8d, 32(%rsp)
	movq	%rax, 24(%rsp)
	movl	%edx, 20(%rsp)
	call	free
	movq	40(%rsp), %r10
	movl	32(%rsp), %r8d
	movq	24(%rsp), %rax
	movl	20(%rsp), %edx
	jmp	.L1393
.L1392:
	movq	snwork(%rip), %rax
	jmp	.L1394
.L1390:
	movl	$1, 4(%rbx)
	jmp	.L1386
.L1402:
	movl	$.LC20, %edi
	movl	$50, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
.L1405:
	movl	$.LC21, %edi
	call	alloc_error
	.cfi_endproc
.LFE48:
	.size	sparsenauty, .-sparsenauty
	.data
	.align 2
	.type	vmark2_val, @object
	.size	vmark2_val, 2
vmark2_val:
	.value	32000
	.align 2
	.type	vmark1_val, @object
	.size	vmark1_val, 2
vmark1_val:
	.value	32000
	.local	snwork_sz
	.comm	snwork_sz,8,8
	.local	snwork
	.comm	snwork,8,8
	.local	work4_sz
	.comm	work4_sz,8,8
	.local	work4
	.comm	work4,8,8
	.local	work3_sz
	.comm	work3_sz,8,8
	.local	work3
	.comm	work3,8,8
	.local	work2_sz
	.comm	work2_sz,8,8
	.local	work2
	.comm	work2,8,8
	.local	work1_sz
	.comm	work1_sz,8,8
	.local	work1
	.comm	work1,8,8
	.local	vmark2_sz
	.comm	vmark2_sz,8,8
	.local	vmark2
	.comm	vmark2,8,8
	.local	vmark1_sz
	.comm	vmark1_sz,8,8
	.local	vmark1
	.comm	vmark1,8,8
	.globl	dispatch_sparse
	.align 32
	.type	dispatch_sparse, @object
	.size	dispatch_sparse, 88
dispatch_sparse:
	.quad	t3s_isautom
	.quad	testcanlab_sg
	.quad	updatecan_sg
	.quad	refine_sg
	.quad	refine_sg
	.quad	t3s_cheapautom2
	.quad	t3s_targetcell
	.quad	nausparse_freedyn
	.quad	nausparse_check
	.quad	init_sg
	.quad	0
	.section	.rodata
	.align 16
	.type	fuzz2, @object
	.size	fuzz2, 16
fuzz2:
	.long	3418
	.long	28830
	.long	15187
	.long	25887
	.align 16
	.type	fuzz1, @object
	.size	fuzz1, 16
fuzz1:
	.long	16225
	.long	25434
	.long	2735
	.long	11534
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
.LC14:
	.quad	-9223372036854775808
	.quad	-9223372036854775808
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
