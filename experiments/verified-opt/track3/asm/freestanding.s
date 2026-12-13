	.file	"freestanding.c"
	.text
	.p2align 4
	.globl	nv_write
	.type	nv_write, @function
nv_write:
.LFB5:
	.cfi_startproc
	movq	outlen(%rip), %r8
	movq	%rdi, %r9
	leaq	1(%r8), %rax
	cmpq	$65512, %r8
	jbe	.L3
	movl	$outbuf, %esi
	movl	$1, %edi
	.p2align 4,,10
	.p2align 3
.L2:
	movq	%rdi, %rax
	movq	%r8, %rdx
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L2
	testq	%rax, %rax
	jle	.L64
	addq	%rax, %rsi
	subq	%rax, %r8
	jne	.L2
	movl	$1, %eax
.L3:
	movq	%r9, %rdi
	testq	%r9, %r9
	js	.L65
.L8:
	movabsq	$-3689348814741910323, %r11
	movl	$1, %ecx
	.p2align 4,,10
	.p2align 3
.L9:
	movq	%rdi, %rax
	movl	%ecx, %r10d
	movl	%ecx, %r9d
	mulq	%r11
	movq	%rdi, %rax
	shrq	$3, %rdx
	leaq	(%rdx,%rdx,4), %rsi
	addq	%rsi, %rsi
	subq	%rsi, %rax
	addl	$48, %eax
	movb	%al, -41(%rsp,%rcx)
	movq	%rdi, %rax
	addq	$1, %rcx
	movq	%rdx, %rdi
	cmpq	$9, %rax
	ja	.L9
	leal	-1(%r10), %eax
	movl	%eax, %ecx
	cmpl	$14, %eax
	jle	.L13
	movslq	%r10d, %rax
	subl	$16, %r9d
	leaq	16(%r8), %rdx
	movdqu	-56(%rsp,%rax), %xmm0
	pshufb	.LC0(%rip), %xmm0
	movups	%xmm0, outbuf(%r8)
	cmpl	$16, %r10d
	je	.L11
	leal	-1(%r9), %eax
.L10:
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-2(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+1(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-3(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+2(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-4(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+3(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-5(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+4(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-6(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+5(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-7(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+6(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-8(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+7(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-9(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+8(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-10(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+9(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-11(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+10(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-12(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+11(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-13(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+12(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-14(%r9), %eax
	movslq	%eax, %rsi
	movzbl	-40(%rsp,%rsi), %esi
	movb	%sil, outbuf+13(%rdx)
	testl	%eax, %eax
	je	.L11
	leal	-15(%r9), %eax
	cltq
	movzbl	-40(%rsp,%rax), %eax
	movb	%al, outbuf+14(%rdx)
.L11:
	movslq	%ecx, %rax
	addq	%r8, %rax
	leaq	2(%rax), %rdx
	movb	$10, outbuf+1(%rax)
	movq	%rdx, outlen(%rip)
	ret
	.p2align 4,,10
	.p2align 3
.L65:
	movb	$45, outbuf(%r8)
	negq	%rdi
	movq	%rax, %r8
	jmp	.L8
.L64:
	movl	$60, %r8d
	movl	$1, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L6:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L6
.L13:
	movq	%r8, %rdx
	jmp	.L10
	.cfi_endproc
.LFE5:
	.size	nv_write, .-nv_write
	.p2align 4
	.globl	nv_read
	.type	nv_read, @function
nv_read:
.LFB9:
	.cfi_startproc
	movq	inpos(%rip), %r8
	movq	inlen(%rip), %rax
	movl	$inbuf, %esi
	xorl	%edi, %edi
	movl	$65536, %edx
	.p2align 4,,10
	.p2align 3
.L113:
	cmpq	%rax, %r8
	je	.L67
	movq	%r8, %rcx
	addq	$1, %r8
.L68:
	movzbl	inbuf(%rcx), %ecx
	movq	%r8, inpos(%rip)
	leal	-9(%rcx), %r10d
	movl	%ecx, %r9d
	cmpl	$4, %r10d
	jbe	.L113
	cmpl	$32, %ecx
	je	.L113
	subl	$43, %r9d
	andl	$253, %r9d
	je	.L73
	subl	$48, %ecx
	xorl	%r9d, %r9d
.L74:
	cmpl	$9, %ecx
	ja	.L80
	xorl	%r8d, %r8d
	movl	$inbuf, %esi
	xorl	%edi, %edi
	movl	$65536, %edx
	movq	inpos(%rip), %rax
	jmp	.L81
	.p2align 4,,10
	.p2align 3
.L92:
	movzbl	inbuf(%rax), %ecx
	subl	$48, %ecx
	cmpl	$9, %ecx
	ja	.L96
.L121:
	addq	$1, %rax
	movq	%rax, inpos(%rip)
.L81:
	leaq	(%r8,%r8,4), %r8
	movslq	%ecx, %rcx
	cmpq	%rax, inlen(%rip)
	leaq	(%rcx,%r8,2), %r8
	jne	.L92
	movl	ineof(%rip), %eax
	testl	%eax, %eax
	jne	.L96
	.p2align 4,,10
	.p2align 3
.L94:
	movq	%rdi, %rax
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L94
	testq	%rax, %rax
	jle	.L123
	movq	%rax, inlen(%rip)
	xorl	%eax, %eax
	movzbl	inbuf(%rax), %ecx
	movq	%rdi, inpos(%rip)
	subl	$48, %ecx
	cmpl	$9, %ecx
	jbe	.L121
.L96:
	movq	%r8, %rax
	negq	%rax
	testl	%r9d, %r9d
	cmove	%r8, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L67:
	movl	ineof(%rip), %ecx
	testl	%ecx, %ecx
	jne	.L80
	.p2align 4,,10
	.p2align 3
.L70:
	movq	%rdi, %rax
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L70
	testq	%rax, %rax
	jle	.L122
	movq	%rax, inlen(%rip)
	movl	$1, %r8d
	xorl	%ecx, %ecx
	jmp	.L68
	.p2align 4,,10
	.p2align 3
.L73:
	xorl	%r9d, %r9d
	cmpl	$45, %ecx
	sete	%r9b
	cmpq	%rax, %r8
	je	.L75
	leaq	1(%r8), %rax
.L76:
	movzbl	inbuf(%r8), %ecx
	movq	%rax, inpos(%rip)
	subl	$48, %ecx
	jmp	.L74
.L75:
	movl	ineof(%rip), %edx
	testl	%edx, %edx
	jne	.L80
	movl	$inbuf, %esi
	xorl	%edi, %edi
	movl	$65536, %edx
	.p2align 4,,10
	.p2align 3
.L78:
	movq	%rdi, %rax
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L78
	testq	%rax, %rax
	jle	.L122
	movq	%rax, inlen(%rip)
	xorl	%r8d, %r8d
	movl	$1, %eax
	jmp	.L76
.L123:
	movl	$1, ineof(%rip)
	jmp	.L96
.L122:
	movl	$1, ineof(%rip)
.L80:
	movq	outlen(%rip), %rdx
	movl	$outbuf, %esi
	movl	$1, %edi
	testq	%rdx, %rdx
	je	.L87
.L82:
	movq	%rdi, %rax
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L82
	testq	%rax, %rax
	jle	.L124
	addq	%rax, %rsi
	subq	%rax, %rdx
	jne	.L82
.L87:
	movl	$msg.0, %esi
	movl	$22, %edx
	movl	$2, %edi
	movq	$0, outlen(%rip)
	movl	$1, %r8d
.L83:
	movq	%r8, %rax
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L83
	testq	%rax, %rax
	jle	.L125
	addq	%rax, %rsi
	subq	%rax, %rdx
	jne	.L83
	movl	$60, %r8d
	movl	$2, %edi
	xorl	%edx, %edx
.L91:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L91
.L124:
	movl	$60, %r8d
	movl	$1, %edi
	xorl	%edx, %edx
.L86:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L86
.L125:
	movl	$60, %r8d
	movl	$1, %edi
	xorl	%edx, %edx
.L90:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L90
	.cfi_endproc
.LFE9:
	.size	nv_read, .-nv_read
	.p2align 4
	.globl	memset
	.type	memset, @function
memset:
.LFB10:
	.cfi_startproc
	movq	%rdi, %r8
	movl	%esi, %ecx
	testq	%rdx, %rdx
	je	.L146
	movq	%rdi, %rax
	testb	$7, %dil
	jne	.L131
	jmp	.L128
	.p2align 4,,10
	.p2align 3
.L129:
	testb	$7, %al
	je	.L128
.L131:
	addq	$1, %rax
	movb	%cl, -1(%rax)
	subq	$1, %rdx
	jne	.L129
.L146:
	movq	%r8, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L128:
	cmpq	$7, %rdx
	jbe	.L130
	movabsq	$72340172838076673, %rcx
	movzbl	%sil, %edi
	imulq	%rcx, %rdi
	leaq	-8(%rdx), %rcx
	movq	%rcx, %r10
	shrq	$3, %r10
	addq	$1, %r10
	cmpq	$7, %rcx
	jbe	.L139
	movq	%r10, %r9
	movq	%rdi, %xmm1
	movq	%rax, %rcx
	shrq	%r9
	movddup	%xmm1, %xmm0
	salq	$4, %r9
	addq	%rax, %r9
	.p2align 4,,10
	.p2align 3
.L133:
	movups	%xmm0, (%rcx)
	addq	$16, %rcx
	cmpq	%rcx, %r9
	jne	.L133
	movq	%r10, %r9
	andq	$-2, %r9
	leaq	(%rax,%r9,8), %rcx
	cmpq	%r9, %r10
	je	.L134
.L132:
	movq	%rdi, (%rcx)
.L134:
	leaq	(%rax,%r10,8), %rax
	andl	$7, %edx
	je	.L146
.L130:
	movb	%sil, (%rax)
	cmpq	$1, %rdx
	je	.L146
	movb	%sil, 1(%rax)
	cmpq	$2, %rdx
	je	.L146
	movb	%sil, 2(%rax)
	cmpq	$3, %rdx
	je	.L146
	movb	%sil, 3(%rax)
	cmpq	$4, %rdx
	je	.L146
	movb	%sil, 4(%rax)
	subq	$5, %rdx
	je	.L146
	movb	%sil, 5(%rax)
	cmpq	$1, %rdx
	je	.L146
	movb	%sil, 6(%rax)
	movq	%r8, %rax
	ret
.L139:
	movq	%rax, %rcx
	jmp	.L132
	.cfi_endproc
.LFE10:
	.size	memset, .-memset
	.p2align 4
	.globl	memcpy
	.type	memcpy, @function
memcpy:
.LFB11:
	.cfi_startproc
	movq	%rdi, %r8
	movq	%rsi, %rcx
	cmpq	$7, %rdx
	jbe	.L169
	leaq	8(%rsi), %rax
	leaq	-8(%rdx), %rdi
	cmpq	%rax, %r8
	je	.L163
	cmpq	$23, %rdi
	jbe	.L163
	movq	%rdi, %r9
	xorl	%eax, %eax
	shrq	$3, %r9
	addq	$1, %r9
	movq	%r9, %rsi
	shrq	%rsi
	salq	$4, %rsi
	.p2align 4,,10
	.p2align 3
.L164:
	movdqu	(%rcx,%rax), %xmm0
	movups	%xmm0, (%r8,%rax)
	addq	$16, %rax
	cmpq	%rax, %rsi
	jne	.L164
	movq	%r9, %r10
	andq	$-2, %r10
	leaq	0(,%r10,8), %rax
	leaq	(%r8,%rax), %rsi
	addq	%rcx, %rax
	cmpq	%r10, %r9
	je	.L167
	movq	(%rax), %rax
	movq	%rax, (%rsi)
.L167:
	shrq	$3, %rdi
	andl	$7, %edx
	leaq	8(,%rdi,8), %rsi
	leaq	(%r8,%rsi), %rax
	addq	%rsi, %rcx
.L162:
	testq	%rdx, %rdx
	je	.L168
	movzbl	(%rcx), %esi
	movb	%sil, (%rax)
	cmpq	$1, %rdx
	je	.L168
	movzbl	1(%rcx), %esi
	movb	%sil, 1(%rax)
	cmpq	$2, %rdx
	je	.L168
	movzbl	2(%rcx), %esi
	movb	%sil, 2(%rax)
	cmpq	$3, %rdx
	je	.L168
	movzbl	3(%rcx), %esi
	movb	%sil, 3(%rax)
	cmpq	$4, %rdx
	je	.L168
	movzbl	4(%rcx), %esi
	movb	%sil, 4(%rax)
	subq	$5, %rdx
	je	.L168
	movzbl	5(%rcx), %esi
	movb	%sil, 5(%rax)
	cmpq	$1, %rdx
	je	.L168
	movzbl	6(%rcx), %edx
	movb	%dl, 6(%rax)
.L168:
	movq	%r8, %rax
	ret
	.p2align 4,,10
	.p2align 3
.L163:
	movq	%rdi, %rax
	shrq	$3, %rax
	leaq	8(,%rax,8), %r9
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L166:
	movq	(%rcx,%rax), %rsi
	movq	%rsi, (%r8,%rax)
	addq	$8, %rax
	cmpq	%r9, %rax
	jne	.L166
	jmp	.L167
	.p2align 4,,10
	.p2align 3
.L169:
	movq	%rdi, %rax
	jmp	.L162
	.cfi_endproc
.LFE11:
	.size	memcpy, .-memcpy
	.p2align 4
	.globl	malloc
	.type	malloc, @function
malloc:
.LFB12:
	.cfi_startproc
	movq	arena(%rip), %rax
	movq	arena_end(%rip), %rdx
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	leaq	15(%rdi), %rbx
	subq	%rax, %rdx
	andq	$-16, %rbx
	jne	.L200
	movl	$16, %ebx
	cmpq	$15, %rdx
	ja	.L202
	movl	$4194304, %esi
	movl	$16, %ebx
	movl	$4194304, %ebp
.L201:
	movl	$34, %r10d
	xorl	%r9d, %r9d
	movl	$9, %eax
	xorl	%edi, %edi
	movq	$-1, %r8
	movl	$3, %edx
#APP
# 42 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	leaq	4095(%rax), %rdx
	cmpq	$4094, %rdx
	jbe	.L206
	addq	%rax, %rbp
	movq	%rbp, arena_end(%rip)
.L202:
	addq	%rax, %rbx
	movq	%rbx, arena(%rip)
.L199:
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L200:
	.cfi_restore_state
	cmpq	%rdx, %rbx
	jbe	.L202
	cmpq	$4194304, %rbx
	jbe	.L205
	leaq	4095(%rbx), %rbp
	andq	$-4096, %rbp
	movq	%rbp, %rsi
	jmp	.L201
	.p2align 4,,10
	.p2align 3
.L205:
	movl	$4194304, %esi
	movl	$4194304, %ebp
	jmp	.L201
	.p2align 4,,10
	.p2align 3
.L206:
	xorl	%eax, %eax
	jmp	.L199
	.cfi_endproc
.LFE12:
	.size	malloc, .-malloc
	.p2align 4
	.globl	calloc
	.type	calloc, @function
calloc:
.LFB13:
	.cfi_startproc
	movq	arena(%rip), %rcx
	movq	arena_end(%rip), %rdx
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	testq	%rsi, %rsi
	je	.L209
	movq	%rdi, %rax
	mulq	%rsi
	jo	.L216
	movq	arena_end(%rip), %rdx
	movq	%rax, %rbx
	leaq	15(%rax), %rbp
	movq	arena(%rip), %rax
	movq	%rdx, %r8
	movq	%rax, %rcx
	subq	%rax, %r8
	andq	$-16, %rbp
	je	.L209
	cmpq	%rbp, %r8
	jnb	.L214
	cmpq	$4194304, %rbp
	jbe	.L229
	leaq	4095(%rbp), %r12
	andq	$-4096, %r12
	movq	%r12, %rsi
.L215:
	movl	$34, %r10d
	xorl	%r9d, %r9d
	movl	$9, %eax
	xorl	%edi, %edi
	movq	$-1, %r8
	movl	$3, %edx
#APP
# 42 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	leaq	4095(%rax), %rdx
	cmpq	$4094, %rdx
	jbe	.L216
	addq	%rax, %r12
	movq	%r12, arena_end(%rip)
.L227:
	addq	%rax, %rbp
	movq	%rbp, arena(%rip)
	testq	%rax, %rax
	je	.L216
	testq	%rbx, %rbx
	je	.L208
.L226:
	movq	%rax, %rdx
	testb	$7, %al
	jne	.L220
	jmp	.L217
	.p2align 4,,10
	.p2align 3
.L218:
	testb	$7, %dl
	je	.L217
.L220:
	addq	$1, %rdx
	movb	$0, -1(%rdx)
	subq	$1, %rbx
	jne	.L218
.L208:
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L214:
	.cfi_restore_state
	addq	%rax, %rbp
	movq	%rbp, arena(%rip)
	testq	%rax, %rax
	jne	.L226
.L216:
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	xorl	%eax, %eax
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L209:
	.cfi_restore_state
	movq	%rsi, %rbx
	subq	%rcx, %rdx
	movq	%rcx, %rax
	movl	$16, %ebp
	imulq	%rdi, %rbx
	cmpq	$15, %rdx
	ja	.L227
	movl	$4194304, %esi
	movl	$16, %ebp
	movl	$4194304, %r12d
	jmp	.L215
	.p2align 4,,10
	.p2align 3
.L217:
	cmpq	$7, %rbx
	jbe	.L219
	leaq	-8(%rbx), %rcx
	movq	%rcx, %rdi
	shrq	$3, %rdi
	addq	$1, %rdi
	cmpq	$7, %rcx
	movq	%rdx, %rcx
	jbe	.L221
	movq	%rdi, %rsi
	pxor	%xmm0, %xmm0
	shrq	%rsi
	salq	$4, %rsi
	addq	%rdx, %rsi
	.p2align 4,,10
	.p2align 3
.L222:
	movups	%xmm0, (%rcx)
	addq	$16, %rcx
	cmpq	%rcx, %rsi
	jne	.L222
	movq	%rdi, %rsi
	andq	$-2, %rsi
	leaq	(%rdx,%rsi,8), %rcx
	cmpq	%rsi, %rdi
	je	.L223
.L221:
	movq	$0, (%rcx)
.L223:
	leaq	(%rdx,%rdi,8), %rdx
	andl	$7, %ebx
	je	.L208
.L219:
	movb	$0, (%rdx)
	cmpq	$1, %rbx
	je	.L208
	movb	$0, 1(%rdx)
	cmpq	$2, %rbx
	je	.L208
	movb	$0, 2(%rdx)
	cmpq	$3, %rbx
	je	.L208
	movb	$0, 3(%rdx)
	cmpq	$4, %rbx
	je	.L208
	movb	$0, 4(%rdx)
	subq	$5, %rbx
	je	.L208
	movb	$0, 5(%rdx)
	cmpq	$1, %rbx
	je	.L208
	movb	$0, 6(%rdx)
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
.L229:
	.cfi_restore_state
	movl	$4194304, %esi
	movl	$4194304, %r12d
	jmp	.L215
	.cfi_endproc
.LFE13:
	.size	calloc, .-calloc
	.p2align 4
	.globl	free
	.type	free, @function
free:
.LFB14:
	.cfi_startproc
	ret
	.cfi_endproc
.LFE14:
	.size	free, .-free
	.p2align 4
	.globl	exit
	.type	exit, @function
exit:
.LFB15:
	.cfi_startproc
	movq	outlen(%rip), %rdx
	movl	%edi, %r8d
	movl	$outbuf, %esi
	movl	$1, %edi
	testq	%rdx, %rdx
	je	.L271
	.p2align 4,,10
	.p2align 3
.L266:
	movq	%rdi, %rax
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L266
	testq	%rax, %rax
	jle	.L280
	addq	%rax, %rsi
	subq	%rax, %rdx
	jne	.L266
.L271:
	movq	$0, outlen(%rip)
	movslq	%r8d, %rdi
	xorl	%edx, %edx
	movl	$60, %r8d
	.p2align 4,,10
	.p2align 3
.L267:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L267
.L280:
	movl	$60, %r8d
	movl	$1, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L270:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L270
	.cfi_endproc
.LFE15:
	.size	exit, .-exit
	.p2align 4
	.globl	fprintf
	.type	fprintf, @function
fprintf:
.LFB17:
	.cfi_startproc
	movl	$60, %r8d
	movl	$127, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L282:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L282
	.cfi_endproc
.LFE17:
	.size	fprintf, .-fprintf
	.p2align 4
	.globl	fwrite
	.type	fwrite, @function
fwrite:
.LFB18:
	.cfi_startproc
	movl	$60, %r8d
	movl	$127, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L284:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L284
	.cfi_endproc
.LFE18:
	.size	fwrite, .-fwrite
	.p2align 4
	.globl	putc
	.type	putc, @function
putc:
.LFB19:
	.cfi_startproc
	movl	$60, %r8d
	movl	$127, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L286:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L286
	.cfi_endproc
.LFE19:
	.size	putc, .-putc
	.p2align 4
	.globl	fputc
	.type	fputc, @function
fputc:
.LFB24:
	.cfi_startproc
	movl	$60, %r8d
	movl	$127, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L288:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L288
	.cfi_endproc
.LFE24:
	.size	fputc, .-fputc
	.p2align 4
	.globl	gettimeofday
	.type	gettimeofday, @function
gettimeofday:
.LFB21:
	.cfi_startproc
	movl	$60, %r8d
	movl	$127, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L290:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L290
	.cfi_endproc
.LFE21:
	.size	gettimeofday, .-gettimeofday
	.p2align 4
	.globl	nv_start
	.type	nv_start, @function
nv_start:
.LFB22:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	call	main
	movl	$outbuf, %esi
	movl	$1, %edi
	movq	outlen(%rip), %rdx
	movl	%eax, %r8d
	testq	%rdx, %rdx
	je	.L297
	.p2align 4,,10
	.p2align 3
.L292:
	movq	%rdi, %rax
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	cmpq	$-4, %rax
	je	.L292
	testq	%rax, %rax
	jle	.L307
	addq	%rax, %rsi
	subq	%rax, %rdx
	jne	.L292
.L297:
	movq	$0, outlen(%rip)
	movslq	%r8d, %rdi
	xorl	%edx, %edx
	movl	$60, %r8d
	.p2align 4,,10
	.p2align 3
.L293:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L293
.L307:
	movl	$60, %r8d
	movl	$1, %edi
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L296:
	movq	%r8, %rax
	movq	%rdx, %rsi
#APP
# 32 "/local/home/kmorrsn/nauty-verified.worktrees/opt-track3/experiments/verified-opt/track4/freestanding.c" 1
	syscall
# 0 "" 2
#NO_APP
	jmp	.L296
	.cfi_endproc
.LFE22:
	.size	nv_start, .-nv_start
	.section	.rodata
	.align 16
	.type	msg.0, @object
	.size	msg.0, 23
msg.0:
	.string	"nv_read: end of input\n"
	.local	arena_end
	.comm	arena_end,8,8
	.local	arena
	.comm	arena,8,8
	.local	ineof
	.comm	ineof,4,4
	.local	inlen
	.comm	inlen,8,8
	.local	inpos
	.comm	inpos,8,8
	.local	inbuf
	.comm	inbuf,65536,32
	.local	outlen
	.comm	outlen,8,8
	.local	outbuf
	.comm	outbuf,65536,32
	.globl	stderr
	.bss
	.align 8
	.type	stderr, @object
	.size	stderr, 8
stderr:
	.zero	8
	.globl	stdout
	.align 8
	.type	stdout, @object
	.size	stdout, 8
stdout:
	.zero	8
	.globl	stdin
	.align 8
	.type	stdin, @object
	.size	stdin, 8
stdin:
	.zero	8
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
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
