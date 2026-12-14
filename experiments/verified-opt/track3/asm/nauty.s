	.file	"nauty.c"
	.text
	.section	.rodata.str1.1,"aMS",@progbits,1
.LC0:
	.string	"level "
.LC1:
	.string	":  "
.LC2:
	.string	" cell"
.LC3:
	.string	"; "
.LC4:
	.string	"s; "
.LC5:
	.string	" orbit"
.LC6:
	.string	" fixed; index "
.LC7:
	.string	"/"
.LC8:
	.string	"\n"
	.text
	.p2align 4
	.type	writemarker, @function
writemarker:
.LFB28:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	movl	%edi, %r15d
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	movl	%ecx, %r14d
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movl	%r9d, %r13d
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movl	%edx, %r12d
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movl	%r8d, %ebp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movl	%esi, %ebx
	movl	$.LC0, %esi
	subq	$40, %rsp
	.cfi_def_cfa_offset 96
	movq	outfile(%rip), %rdi
	call	putstring
	movq	%rsp, %rsi
	movl	%r15d, %edi
	call	itos
	movq	outfile(%rip), %rdi
	movq	%rsp, %rsi
	call	putstring
	movq	outfile(%rip), %rdi
	movl	$.LC1, %esi
	call	putstring
	cmpl	%ebp, %r13d
	jne	.L9
.L2:
	movq	%rsp, %rsi
	movl	%ebp, %edi
	call	itos
	movq	outfile(%rip), %rdi
	movq	%rsp, %rsi
	call	putstring
	movq	outfile(%rip), %rdi
	movl	$.LC5, %esi
	call	putstring
	cmpl	$1, %ebp
	je	.L10
	movq	outfile(%rip), %rdi
	movl	$.LC4, %esi
	call	putstring
.L5:
	addl	labelorg(%rip), %ebx
	movq	%rsp, %rsi
	movl	%ebx, %edi
	call	itos
	movq	outfile(%rip), %rdi
	movq	%rsp, %rsi
	call	putstring
	movq	outfile(%rip), %rdi
	movl	$.LC6, %esi
	call	putstring
	movq	%rsp, %rsi
	movl	%r12d, %edi
	call	itos
	movq	outfile(%rip), %rdi
	movq	%rsp, %rsi
	call	putstring
	cmpl	%r14d, %r12d
	je	.L6
	movq	outfile(%rip), %rdi
	movl	$.LC7, %esi
	call	putstring
	movq	%rsp, %rsi
	movl	%r14d, %edi
	call	itos
	movq	outfile(%rip), %rdi
	movq	%rsp, %rsi
	call	putstring
.L6:
	movq	outfile(%rip), %rdi
	movl	$.LC8, %esi
	call	putstring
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
.L9:
	.cfi_restore_state
	movq	%rsp, %rsi
	movl	%r13d, %edi
	call	itos
	movq	outfile(%rip), %rdi
	movq	%rsp, %rsi
	call	putstring
	movq	outfile(%rip), %rdi
	movl	$.LC2, %esi
	call	putstring
	cmpl	$1, %r13d
	je	.L11
	movq	outfile(%rip), %rdi
	movl	$.LC4, %esi
	call	putstring
	jmp	.L2
	.p2align 4,,10
	.p2align 3
.L10:
	movq	outfile(%rip), %rdi
	movl	$.LC3, %esi
	call	putstring
	jmp	.L5
	.p2align 4,,10
	.p2align 3
.L11:
	movq	outfile(%rip), %rdi
	movl	$.LC3, %esi
	call	putstring
	jmp	.L2
	.cfi_endproc
.LFE28:
	.size	writemarker, .-writemarker
	.section	.rodata.str1.1
.LC9:
	.string	"tcell"
	.text
	.p2align 4
	.type	othernode0, @function
othernode0:
.LFB24:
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
	movq	%rdi, %r12
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movq	%rsi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movl	%edx, %ebx
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	movq	(%r8), %r14
	movl	%ecx, 44(%rsp)
	testq	%r14, %r14
	je	.L13
	movq	8(%r14), %r13
.L14:
	movl	nauty_kill_request(%rip), %r15d
	testl	%r15d, %r15d
	jne	.L110
	movq	stats(%rip), %rax
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	%rbp, %rdx
	movl	%ebx, %ecx
	movq	g(%rip), %rdi
	movq	%r12, %rsi
	addq	$1, 24(%rax)
	movl	n(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 160
	movl	m(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 168
	movl	digraph(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 176
	movl	invararg(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 184
	movl	maxinvarlevel(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 192
	movl	mininvarlevel(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 200
	pushq	invarproc(%rip)
	.cfi_def_cfa_offset 208
	pushq	dispatch+24(%rip)
	.cfi_def_cfa_offset 216
	leaq	132(%rsp), %rax
	pushq	%rax
	.cfi_def_cfa_offset 224
	pushq	active(%rip)
	.cfi_def_cfa_offset 232
	pushq	workperm(%rip)
	.cfi_def_cfa_offset 240
	leaq	168(%rsp), %r9
	leaq	140(%rsp), %r8
	call	doref
	movl	168(%rsp), %edx
	movl	156(%rsp), %eax
	addq	$96, %rsp
	.cfi_def_cfa_offset 144
	testl	%edx, %edx
	jle	.L19
	addq	$1, invapplics(%rip)
	cmpl	$2, %edx
	je	.L159
.L19:
	movl	eqlev_first(%rip), %ecx
	leal	-1(%rbx), %edi
	movl	%edi, 40(%rsp)
	cmpl	%ecx, %edi
	je	.L160
.L21:
	movl	getcanon(%rip), %esi
	testl	%esi, %esi
	je	.L107
	movl	40(%rsp), %edi
	cmpl	eqlev_canon(%rip), %edi
	je	.L161
	movl	comp_canon(%rip), %edi
	testl	%edi, %edi
	jle	.L107
	movq	canoncode(%rip), %rdi
	movslq	%ebx, %rdx
	leaq	(%rdi,%rdx,2), %rdx
.L26:
	movw	%ax, (%rdx)
.L107:
	movl	n(%rip), %edx
	movl	44(%rsp), %r8d
	movl	$-1, 68(%rsp)
	movl	%edx, %r9d
	cmpl	%edx, %r8d
	jl	.L162
.L27:
	movq	usernodeproc(%rip), %r10
	testq	%r10, %r10
	je	.L34
	movl	n(%rip), %edx
	movl	68(%rsp), %r9d
.L108:
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	cwtl
	movq	g(%rip), %rdi
	movl	%ebx, %ecx
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movl	m(%rip), %edx
	movq	%r12, %rsi
	pushq	%rdx
	.cfi_def_cfa_offset 168
	movq	%rbp, %rdx
	pushq	%rax
	.cfi_def_cfa_offset 176
	call	*%r10
	movl	76(%rsp), %r8d
	addq	$32, %rsp
	.cfi_def_cfa_offset 144
.L34:
	cmpl	eqlev_first(%rip), %ebx
	je	.L35
	movl	getcanon(%rip), %eax
	testl	%eax, %eax
	je	.L36
.L109:
	movl	comp_canon(%rip), %ecx
	testl	%ecx, %ecx
	js	.L36
	cmpl	%r8d, n(%rip)
	jne	.L39
.L106:
	movl	$0, 76(%rsp)
	testl	%ecx, %ecx
	jne	.L44
	cmpl	canonlevel(%rip), %ebx
	movl	n(%rip), %r9d
	jge	.L45
	movl	$1, comp_canon(%rip)
	movq	stats(%rip), %rdx
.L46:
	cmpl	40(%rdx), %ebx
	jle	.L52
	movl	%ebx, 40(%rdx)
.L52:
	addq	$1, 56(%rdx)
	testl	%r9d, %r9d
	jle	.L76
	movq	canonlab(%rip), %rdx
	leaq	4(%r12), %rcx
	movq	%rdx, %rax
	subq	%rcx, %rax
	cmpq	$8, %rax
	jbe	.L73
	leal	-1(%r9), %eax
	cmpl	$2, %eax
	jbe	.L73
	movl	%r9d, %ecx
	xorl	%eax, %eax
	shrl	$2, %ecx
	salq	$4, %rcx
	.p2align 4,,10
	.p2align 3
.L74:
	movdqu	(%r12,%rax), %xmm0
	movups	%xmm0, (%rdx,%rax)
	addq	$16, %rax
	cmpq	%rax, %rcx
	jne	.L74
	movl	%r9d, %eax
	andl	$-4, %eax
	testb	$3, %r9b
	je	.L76
	movl	%eax, %esi
	movl	(%r12,%rsi,4), %edi
	leaq	0(,%rsi,4), %rcx
	movl	%edi, (%rdx,%rsi,4)
	leal	1(%rax), %esi
	cmpl	%esi, %r9d
	jle	.L76
	movl	4(%r12,%rcx), %esi
	addl	$2, %eax
	movl	%esi, 4(%rdx,%rcx)
	cmpl	%eax, %r9d
	jle	.L76
	movl	8(%r12,%rcx), %eax
	movl	%eax, 8(%rdx,%rcx)
.L76:
	movq	canoncode(%rip), %rcx
	movslq	%ebx, %rdx
	movl	$32767, %esi
	movl	getcanon(%rip), %edi
	addq	$1, %rdx
	movl	%ebx, gca_canon(%rip)
	movw	%si, (%rcx,%rdx,2)
	movl	76(%rsp), %ecx
	leaq	(%rdx,%rdx), %rax
	movl	%ebx, eqlev_canon(%rip)
	movl	%ebx, canonlevel(%rip)
	movl	$0, comp_canon(%rip)
	movl	%ecx, samerows(%rip)
	testl	%edi, %edi
	je	.L80
	cmpq	$0, usercanonproc(%rip)
	movq	%rax, 8(%rsp)
	je	.L80
	movl	m(%rip), %r8d
	movq	canonlab(%rip), %rdx
	movq	canong(%rip), %rsi
	movq	g(%rip), %rdi
	call	*dispatch+16(%rip)
	movq	8(%rsp), %rax
	movq	canoncode(%rip), %rcx
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movl	n(%rip), %edx
	movl	m(%rip), %r9d
	movswl	-2(%rcx,%rax), %r8d
	movq	stats(%rip), %rax
	movl	%edx, samerows(%rip)
	movq	canonlab(%rip), %rsi
	movq	56(%rax), %rcx
	movq	g(%rip), %rdi
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movq	canong(%rip), %rdx
	call	*usercanonproc(%rip)
	popq	%r11
	.cfi_def_cfa_offset 152
	popq	%rdx
	.cfi_def_cfa_offset 144
	testl	%eax, %eax
	je	.L80
	movl	$-11, %eax
	.p2align 4,,10
	.p2align 3
.L64:
	cmpl	%eax, %ebx
	jle	.L39
.L114:
	movl	%eax, 40(%rsp)
.L12:
	movl	40(%rsp), %eax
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
.L162:
	.cfi_restore_state
	cmpl	%ecx, %ebx
	je	.L28
	testl	%esi, %esi
	jne	.L163
	movq	usernodeproc(%rip), %r10
	movl	$-1, %r9d
	testq	%r10, %r10
	jne	.L108
	.p2align 4,,10
	.p2align 3
.L36:
	movq	stats(%rip), %rax
	cmpl	40(%rax), %ebx
	jle	.L50
.L49:
	movl	%ebx, 40(%rax)
.L50:
	addq	$1, 32(%rax)
.L80:
	movl	noncheaplevel(%rip), %edx
	cmpl	%edx, %ebx
	je	.L81
	movq	fmptr(%rip), %rcx
	cmpq	worktop(%rip), %rcx
	movl	m(%rip), %r9d
	je	.L164
.L82:
	movl	n(%rip), %esi
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movslq	%r9d, %rax
	movq	%r12, %rdi
	leaq	(%rcx,%rax,8), %r8
	movl	$1, %r15d
	pushq	%rsi
	.cfi_def_cfa_offset 160
	movq	%rbp, %rsi
	call	fmptn
	movl	m(%rip), %eax
	movl	noncheaplevel(%rip), %edx
	popq	%r9
	.cfi_def_cfa_offset 152
	popq	%r10
	.cfi_def_cfa_offset 144
	addl	%eax, %eax
	cltq
	salq	$3, %rax
	addq	%rax, fmptr(%rip)
.L81:
	movl	allsamelevel(%rip), %ecx
	movl	eqlev_canon(%rip), %eax
	leal	-1(%rcx), %esi
	cmpl	%eax, %ecx
	leal	-1(%rdx), %ecx
	cmovg	%esi, %eax
	cmpl	%edx, %eax
	cmovge	%ecx, %eax
	testl	%r15d, %r15d
	je	.L64
	cmpl	%eax, gca_first(%rip)
	je	.L64
.L158:
	movl	$1, needshortprune(%rip)
	cmpl	%eax, %ebx
	jg	.L114
	.p2align 4,,10
	.p2align 3
.L39:
	movl	needshortprune(%rip), %r8d
	testl	%r8d, %r8d
	jne	.L165
.L85:
	movl	n(%rip), %ecx
	movl	digraph(%rip), %edx
	movl	%ebx, %esi
	movq	%rbp, %rdi
	call	*dispatch+40(%rip)
	testl	%eax, %eax
	jne	.L86
	leal	1(%rbx), %eax
	movl	%eax, noncheaplevel(%rip)
.L86:
	movl	m(%rip), %esi
	movl	$-1, %edx
	movq	%r13, %rdi
	call	nextelement
	movl	%eax, 8(%rsp)
	movl	%eax, %r15d
	testl	%eax, %eax
	js	.L12
	leal	1(%rbx), %eax
	movq	%r14, 32(%rsp)
	movq	%r12, %r14
	movl	%eax, %r12d
.L102:
	movl	m(%rip), %eax
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movl	%r15d, %r8d
	movl	%r12d, %edx
	movq	active(%rip), %r9
	movq	%rbp, %rsi
	movq	%r14, %rdi
	pushq	%rax
	.cfi_def_cfa_offset 160
	movl	84(%rsp), %ecx
	call	breakout
	movl	%r15d, %r9d
	movl	%r15d, %edx
	movq	48(%rsp), %r8
	sarl	$6, %r9d
	andl	$63, %edx
	movq	%rbp, %rsi
	movq	%r14, %rdi
	movslq	%r9d, %r9
	movq	bit(,%rdx,8), %r11
	movl	%r12d, %edx
	salq	$3, %r9
	movq	%r9, %rax
	addq	fixedpts(%rip), %rax
	movq	%r9, 40(%rsp)
	orq	%r11, (%rax)
	movl	60(%rsp), %eax
	movq	%r11, 32(%rsp)
	leal	1(%rax), %ecx
	call	othernode0
	movq	32(%rsp), %r11
	movq	40(%rsp), %r9
	addq	fixedpts(%rip), %r9
	notq	%r11
	andq	%r11, (%r9)
	popq	%rsi
	.cfi_def_cfa_offset 152
	popq	%rdi
	.cfi_def_cfa_offset 144
	cmpl	%eax, %ebx
	jg	.L114
	movl	needshortprune(%rip), %ecx
	testl	%ecx, %ecx
	jne	.L166
	movl	m(%rip), %r8d
	cmpl	%r15d, 8(%rsp)
	je	.L167
.L89:
	movl	n(%rip), %edx
	testl	%edx, %edx
	jle	.L96
	subl	$1, %edx
	movq	%rbp, %rax
	leaq	0(%rbp,%rdx,4), %rcx
	jmp	.L95
	.p2align 4,,10
	.p2align 3
.L115:
	movq	%rdx, %rax
.L95:
	cmpl	(%rax), %ebx
	jge	.L94
	movl	$2000000002, (%rax)
.L94:
	leaq	4(%rax), %rdx
	cmpq	%rax, %rcx
	jne	.L115
.L96:
	cmpl	noncheaplevel(%rip), %ebx
	jge	.L93
	movl	%r12d, noncheaplevel(%rip)
.L93:
	cmpl	eqlev_first(%rip), %ebx
	jge	.L97
	movl	%ebx, eqlev_first(%rip)
.L97:
	movl	getcanon(%rip), %eax
	testl	%eax, %eax
	je	.L99
	cmpl	gca_canon(%rip), %ebx
	jge	.L100
	movl	%ebx, gca_canon(%rip)
.L100:
	cmpl	eqlev_canon(%rip), %ebx
	jg	.L99
	movl	%ebx, eqlev_canon(%rip)
	movl	$0, comp_canon(%rip)
.L99:
	movl	m(%rip), %esi
	movl	%r15d, %edx
	movq	%r13, %rdi
	call	nextelement
	movl	%eax, %r15d
	testl	%eax, %eax
	jns	.L102
	jmp	.L12
	.p2align 4,,10
	.p2align 3
.L166:
	movslq	m(%rip), %rax
	movq	%r13, %rdi
	movq	fmptr(%rip), %rsi
	movl	$0, needshortprune(%rip)
	movq	%rax, %rdx
	salq	$3, %rax
	subq	%rax, %rsi
	call	shortprune
	movl	m(%rip), %r8d
	cmpl	%r15d, 8(%rsp)
	jne	.L89
.L167:
	movq	workspace(%rip), %rdx
	movq	fmptr(%rip), %rcx
	movq	%r13, %rdi
	movq	fixedpts(%rip), %rsi
	call	longprune
	movl	doschreier(%rip), %edx
	testl	%edx, %edx
	je	.L89
	movl	n(%rip), %r9d
	movq	%r13, %rcx
	movl	$gens, %edx
	movl	m(%rip), %r8d
	movq	gp(%rip), %rsi
	movq	fixedpts(%rip), %rdi
.ifdef .Lt3_sparse	# the sparse ELF (build.sh: as --defsym .Lt3_sparse=1)
	call	0x40f9c0	# track 4's sparse pruneset (schreier.o; unreachable, track4/STATUS.md)
.else
	call	0x40bb50	# track 4's pruneset (schreier.o; unreachable, track4/STATUS.md)
.endif
	jmp	.L89
	.p2align 4,,10
	.p2align 3
.L35:
	cmpl	%r8d, n(%rip)
	jne	.L39
	movq	workperm(%rip), %rdi
	movq	firstlab(%rip), %r9
	movslq	%r8d, %rsi
	xorl	%eax, %eax
	testl	%r8d, %r8d
	jle	.L105
	.p2align 4,,10
	.p2align 3
.L40:
	movl	(%r12,%rax,4), %ecx
	movslq	(%r9,%rax,4), %rdx
	addq	$1, %rax
	movl	%ecx, (%rdi,%rdx,4)
	cmpq	%rax, %rsi
	jne	.L40
.L105:
	movl	noncheaplevel(%rip), %eax
	cmpl	%eax, gca_first(%rip)
	movl	m(%rip), %ecx
	jl	.L168
	movq	stats(%rip), %rax
	cmpl	40(%rax), %ebx
	jle	.L55
	movl	%ebx, 40(%rax)
.L55:
	movq	fmptr(%rip), %rsi
	cmpq	worktop(%rip), %rsi
	je	.L169
.L60:
	movslq	%ecx, %rax
	leaq	(%rsi,%rax,8), %rdx
	call	fmperm
	movl	m(%rip), %eax
	movl	writeautoms(%rip), %r11d
	addl	%eax, %eax
	cltq
	salq	$3, %rax
	addq	%rax, fmptr(%rip)
	testl	%r11d, %r11d
	jne	.L170
.L61:
	movq	orbits(%rip), %rdi
	movl	n(%rip), %edx
	movq	workperm(%rip), %rsi
	movq	stats(%rip), %r15
	call	orbjoin
	movq	userautomproc(%rip), %r10
	movl	%eax, 12(%r15)
	movq	stats(%rip), %rax
	movl	16(%rax), %edi
	addl	$1, %edi
	movl	%edi, 16(%rax)
	testq	%r10, %r10
	je	.L62
	movl	12(%rax), %ecx
	movl	n(%rip), %r9d
	movl	stabvertex(%rip), %r8d
	movq	orbits(%rip), %rdx
	movq	workperm(%rip), %rsi
	call	*%r10
.L62:
	movl	doschreier(%rip), %r10d
	testl	%r10d, %r10d
	jne	.L171
.L63:
	movl	gca_first(%rip), %eax
	jmp	.L64
	.p2align 4,,10
	.p2align 3
.L160:
	movq	firstcode(%rip), %rsi
	movslq	%ebx, %rdx
	cmpw	%ax, (%rsi,%rdx,2)
	jne	.L21
	movl	%ebx, eqlev_first(%rip)
	movl	%ebx, %ecx
	jmp	.L21
.L165:
	movslq	m(%rip), %rax
	movq	%r13, %rdi
	movq	fmptr(%rip), %rsi
	movl	$0, needshortprune(%rip)
	movq	%rax, %rdx
	salq	$3, %rax
	subq	%rax, %rsi
	call	shortprune
	jmp	.L85
.L159:
	addq	$1, invsuccesses(%rip)
	cmpl	%ebx, invarsuclevel(%rip)
	jle	.L19
	movl	%ebx, invarsuclevel(%rip)
	jmp	.L19
.L163:
	movl	comp_canon(%rip), %ecx
	testl	%ecx, %ecx
	js	.L172
.L30:
	movl	m(%rip), %edx
	movl	%eax, 8(%rsp)
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movl	%ebx, %ecx
	pushq	%r9
	.cfi_def_cfa_offset 160
	movq	g(%rip), %rdi
	movq	%r13, %r8
	movq	%r12, %rsi
	pushq	%rdx
	.cfi_def_cfa_offset 168
	movl	digraph(%rip), %edx
	pushq	dispatch+48(%rip)
	.cfi_def_cfa_offset 176
	pushq	$-1
	.cfi_def_cfa_offset 184
	pushq	%rdx
	.cfi_def_cfa_offset 192
	movl	tc_level(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 200
	leaq	124(%rsp), %rdx
	pushq	%rdx
	.cfi_def_cfa_offset 208
	movq	%rbp, %rdx
	leaq	128(%rsp), %r9
	call	maketargetcell
	movl	72(%rsp), %eax
	addq	$64, %rsp
	.cfi_def_cfa_offset 144
.L33:
	movq	stats(%rip), %rdx
	movslq	64(%rsp), %rcx
	movl	44(%rsp), %r8d
	addq	%rcx, 48(%rdx)
	jmp	.L27
.L164:
	leal	(%r9,%r9), %eax
	cltq
	salq	$3, %rax
	subq	%rax, %rcx
	movq	%rcx, fmptr(%rip)
	jmp	.L82
.L13:
	movl	$16, %edi
	movq	%r8, %r15
	call	nauty_zalloc
	movq	%rax, %r14
	testq	%rax, %rax
	je	.L16
	movslq	alloc_m(%rip), %rdi
	salq	$3, %rdi
	call	nauty_zalloc
	movq	%rax, 8(%r14)
	movq	%rax, %r13
	testq	%rax, %rax
	je	.L16
	movq	%r14, (%r15)
	movq	$0, (%r14)
	jmp	.L14
.L161:
	movq	canoncode(%rip), %rdi
	movslq	%ebx, %rdx
	leaq	(%rdi,%rdx,2), %rdx
	cmpw	%ax, (%rdx)
	jle	.L24
	movl	$-1, comp_canon(%rip)
	jmp	.L107
.L28:
	testl	%esi, %esi
	je	.L32
	movl	comp_canon(%rip), %edx
	testl	%edx, %edx
	jns	.L30
.L32:
	movl	m(%rip), %edx
	movl	%eax, 16(%rsp)
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movl	%ebx, %ecx
	pushq	%r9
	.cfi_def_cfa_offset 160
	movslq	%ebx, %r10
	movq	g(%rip), %rdi
	movq	%r13, %r8
	pushq	%rdx
	.cfi_def_cfa_offset 168
	movq	firsttc(%rip), %rdx
	movq	%r12, %rsi
	pushq	dispatch+48(%rip)
	.cfi_def_cfa_offset 176
	movl	(%rdx,%r10,4), %edx
	movq	%r10, 40(%rsp)
	pushq	%rdx
	.cfi_def_cfa_offset 184
	movl	digraph(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 192
	movl	tc_level(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 200
	leaq	124(%rsp), %rdx
	pushq	%rdx
	.cfi_def_cfa_offset 208
	movq	%rbp, %rdx
	leaq	128(%rsp), %r9
	call	maketargetcell
	movq	firsttc(%rip), %rdx
	addq	$64, %rsp
	.cfi_def_cfa_offset 144
	movq	8(%rsp), %r10
	movl	68(%rsp), %eax
	cmpl	%eax, (%rdx,%r10,4)
	movl	16(%rsp), %eax
	je	.L33
	movl	40(%rsp), %edi
	movl	%edi, eqlev_first(%rip)
	jmp	.L33
.L24:
	jge	.L25
	movl	$1, comp_canon(%rip)
	jmp	.L26
.L172:
	movq	usernodeproc(%rip), %r10
	movl	$-1, %r9d
	testq	%r10, %r10
	jne	.L108
	jmp	.L109
.L25:
	movl	$0, comp_canon(%rip)
	movl	%ebx, eqlev_canon(%rip)
	jmp	.L107
.L44:
	movq	stats(%rip), %rax
	movl	n(%rip), %r9d
	movl	40(%rax), %esi
	movq	%rax, %rdx
	testl	%ecx, %ecx
	jg	.L46
	cmpl	%esi, %ebx
	jg	.L49
	jmp	.L50
.L168:
	movq	%rdi, %rsi
	movl	digraph(%rip), %edx
	movq	g(%rip), %rdi
	call	*dispatch(%rip)
	testl	%eax, %eax
	je	.L173
	movq	stats(%rip), %rax
	movl	n(%rip), %r8d
	movq	workperm(%rip), %rdi
	cmpl	40(%rax), %ebx
	jle	.L157
	movl	%ebx, 40(%rax)
.L157:
	movl	m(%rip), %ecx
	jmp	.L55
.L173:
	movl	getcanon(%rip), %eax
	testl	%eax, %eax
	je	.L36
	movl	comp_canon(%rip), %ecx
	jmp	.L106
	.p2align 4,,10
	.p2align 3
.L170:
	movl	n(%rip), %r8d
	movl	linelength(%rip), %ecx
	movl	cartesian(%rip), %edx
	movq	workperm(%rip), %rsi
	movq	outfile(%rip), %rdi
	call	writeperm
	jmp	.L61
.L171:
	movl	n(%rip), %ecx
	movl	$gens, %esi
	movl	$gp, %edi
	movq	workperm(%rip), %rdx
.ifdef .Lt3_sparse	# the sparse ELF (build.sh: as --defsym .Lt3_sparse=1)
	call	0x40e510	# track 4's sparse addgenerator (schreier.o; unreachable, track4/STATUS.md)
.else
	call	0x40a6a0	# track 4's addgenerator (schreier.o; unreachable, track4/STATUS.md)
.endif
	jmp	.L63
.L169:
	leal	(%rcx,%rcx), %eax
	cltq
	salq	$3, %rax
	subq	%rax, %rsi
	movq	%rsi, fmptr(%rip)
	jmp	.L60
.L73:
	movl	%r9d, %esi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L78:
	movl	(%r12,%rax,4), %ecx
	movl	%ecx, (%rdx,%rax,4)
	addq	$1, %rax
	cmpq	%rax, %rsi
	jne	.L78
	jmp	.L76
.L45:
	movl	m(%rip), %r8d
	movl	samerows(%rip), %ecx
	movq	canonlab(%rip), %rdx
	movq	canong(%rip), %rsi
	movq	g(%rip), %rdi
	call	*dispatch+16(%rip)
	movl	n(%rip), %r9d
	movq	%r12, %rdx
	leaq	76(%rsp), %rcx
	movl	m(%rip), %r8d
	movq	canong(%rip), %rsi
	movl	%r9d, samerows(%rip)
	movq	g(%rip), %rdi
	call	*dispatch+8(%rip)
	movl	%eax, comp_canon(%rip)
	movl	%eax, %ecx
	testl	%eax, %eax
	jne	.L44
	movl	n(%rip), %r8d
	movq	workperm(%rip), %rdi
	testl	%r8d, %r8d
	jle	.L47
	movq	canonlab(%rip), %r9
	movslq	%r8d, %rsi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L48:
	movl	(%r12,%rax,4), %ecx
	movslq	(%r9,%rax,4), %rdx
	addq	$1, %rax
	movl	%ecx, (%rdi,%rdx,4)
	cmpq	%rax, %rsi
	jne	.L48
.L47:
	movq	stats(%rip), %rax
	cmpl	40(%rax), %ebx
	jle	.L59
	movl	%ebx, 40(%rax)
.L59:
	movq	fmptr(%rip), %rsi
	cmpq	worktop(%rip), %rsi
	movl	m(%rip), %ecx
	je	.L174
.L65:
	movslq	%ecx, %rax
	leaq	(%rsi,%rax,8), %rdx
	call	fmperm
	movq	stats(%rip), %r15
	movl	m(%rip), %eax
	movl	n(%rip), %edx
	movq	workperm(%rip), %rsi
	movl	12(%r15), %ecx
	movq	orbits(%rip), %rdi
	addl	%eax, %eax
	cltq
	movl	%ecx, 8(%rsp)
	salq	$3, %rax
	addq	%rax, fmptr(%rip)
	call	orbjoin
	movl	8(%rsp), %ecx
	movl	%eax, 12(%r15)
	movq	stats(%rip), %rax
	cmpl	12(%rax), %ecx
	je	.L175
	movl	writeautoms(%rip), %r9d
	testl	%r9d, %r9d
	jne	.L176
.L67:
	movl	16(%rax), %edi
	movq	userautomproc(%rip), %r10
	addl	$1, %edi
	movl	%edi, 16(%rax)
	testq	%r10, %r10
	je	.L68
	movl	12(%rax), %ecx
	movl	n(%rip), %r9d
	movl	stabvertex(%rip), %r8d
	movq	orbits(%rip), %rdx
	movq	workperm(%rip), %rsi
	call	*%r10
.L68:
	movl	doschreier(%rip), %r8d
	testl	%r8d, %r8d
	jne	.L177
.L69:
	movl	gca_first(%rip), %ecx
	movslq	cosetindex(%rip), %rdi
	movq	orbits(%rip), %rsi
	movl	%ecx, %eax
	cmpl	(%rsi,%rdi,4), %edi
	jg	.L64
	movl	gca_canon(%rip), %eax
	cmpl	%ecx, %eax
	jne	.L158
	jmp	.L64
.L174:
	leal	(%rcx,%rcx), %eax
	cltq
	salq	$3, %rax
	subq	%rax, %rsi
	movq	%rsi, fmptr(%rip)
	jmp	.L65
.L176:
	movl	n(%rip), %r8d
	movl	linelength(%rip), %ecx
	movl	cartesian(%rip), %edx
	movq	workperm(%rip), %rsi
	movq	outfile(%rip), %rdi
	call	writeperm
	movq	stats(%rip), %rax
	jmp	.L67
.L177:
	movl	n(%rip), %ecx
	movl	$gens, %esi
	movl	$gp, %edi
	movq	workperm(%rip), %rdx
.ifdef .Lt3_sparse	# the sparse ELF (build.sh: as --defsym .Lt3_sparse=1)
	call	0x40e510	# track 4's sparse addgenerator (schreier.o; unreachable, track4/STATUS.md)
.else
	call	0x40a6a0	# track 4's addgenerator (schreier.o; unreachable, track4/STATUS.md)
.endif
	jmp	.L69
.L175:
	movl	gca_canon(%rip), %eax
	cmpl	gca_first(%rip), %eax
	jne	.L158
	jmp	.L64
.L110:
	movl	$-12, 40(%rsp)
	jmp	.L12
.L16:
	movl	$.LC9, %edi
	call	alloc_error
	.cfi_endproc
.LFE24:
	.size	othernode0, .-othernode0
	.p2align 4
	.type	firstpathnode0, @function
firstpathnode0:
.LFB23:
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
	movl	%edx, %ebx
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	movq	(%r8), %rax
	movl	%ecx, 60(%rsp)
	movq	%rax, 32(%rsp)
	testq	%rax, %rax
	je	.L179
	movq	8(%rax), %r15
.L180:
	movq	stats(%rip), %rax
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movl	%ebx, %ecx
	movq	%r14, %rdx
	movq	g(%rip), %rdi
	movq	%r13, %rsi
	movslq	%ebx, %rbp
	addq	$1, 24(%rax)
	movl	n(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 160
	movl	m(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 168
	movl	digraph(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 176
	movl	invararg(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 184
	movl	maxinvarlevel(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 192
	movl	mininvarlevel(%rip), %eax
	pushq	%rax
	.cfi_def_cfa_offset 200
	pushq	invarproc(%rip)
	.cfi_def_cfa_offset 208
	pushq	dispatch+24(%rip)
	.cfi_def_cfa_offset 216
	leaq	148(%rsp), %rax
	pushq	%rax
	.cfi_def_cfa_offset 224
	pushq	active(%rip)
	.cfi_def_cfa_offset 232
	pushq	workperm(%rip)
	.cfi_def_cfa_offset 240
	leaq	168(%rsp), %r9
	leaq	156(%rsp), %r8
	call	doref
	movq	firstcode(%rip), %rdx
	leaq	(%rbp,%rbp), %rax
	movl	172(%rsp), %ecx
	movq	%rax, 104(%rsp)
	movw	%cx, (%rdx,%rbp,2)
	movl	168(%rsp), %edx
	addq	$96, %rsp
	.cfi_def_cfa_offset 144
	testl	%edx, %edx
	jle	.L184
	addq	$1, invapplics(%rip)
	cmpl	$2, %edx
	je	.L288
.L184:
	movl	$-1, 68(%rsp)
	movl	n(%rip), %ecx
	movl	$-1, %r9d
	cmpl	%ecx, 60(%rsp)
	je	.L188
	movl	m(%rip), %edx
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	%r15, %r8
	movq	%r13, %rsi
	pushq	%rcx
	.cfi_def_cfa_offset 160
	movq	g(%rip), %rdi
	movl	%ebx, %ecx
	pushq	%rdx
	.cfi_def_cfa_offset 168
	movl	digraph(%rip), %edx
	pushq	dispatch+48(%rip)
	.cfi_def_cfa_offset 176
	pushq	$-1
	.cfi_def_cfa_offset 184
	pushq	%rdx
	.cfi_def_cfa_offset 192
	movl	tc_level(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 200
	leaq	124(%rsp), %rdx
	pushq	%rdx
	.cfi_def_cfa_offset 208
	movq	%r14, %rdx
	leaq	128(%rsp), %r9
	call	maketargetcell
	movq	stats(%rip), %rdx
	movslq	128(%rsp), %rcx
	movl	132(%rsp), %r9d
	addq	$64, %rsp
	.cfi_def_cfa_offset 144
	addq	%rcx, 48(%rdx)
	movl	n(%rip), %ecx
.L188:
	movq	firsttc(%rip), %rdx
	movq	usernodeproc(%rip), %r10
	leaq	0(,%rbp,4), %r12
	movl	%r9d, (%rdx,%rbp,4)
	testq	%r10, %r10
	je	.L189
	movl	m(%rip), %edx
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	g(%rip), %rdi
	movq	%r13, %rsi
	pushq	%rcx
	.cfi_def_cfa_offset 160
	movl	%ebx, %ecx
	pushq	%rdx
	.cfi_def_cfa_offset 168
	movq	firstcode(%rip), %rdx
	movswl	(%rdx,%rbp,2), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 176
	movq	%r14, %rdx
	movl	92(%rsp), %r8d
	call	*%r10
	movl	n(%rip), %ecx
	addq	$32, %rsp
	.cfi_def_cfa_offset 144
.L189:
	cmpl	%ecx, 60(%rsp)
	je	.L289
	movl	nauty_kill_request(%rip), %eax
	movl	%eax, 56(%rsp)
	testl	%eax, %eax
	jne	.L251
	cmpl	%ebx, noncheaplevel(%rip)
	jge	.L290
.L220:
	movl	m(%rip), %esi
	movl	$-1, %edx
	movq	%r15, %rdi
	xorl	%ebp, %ebp
	call	nextelement
	movl	%eax, 8(%rsp)
	movl	%eax, %r12d
	testl	%eax, %eax
	js	.L252
	leal	1(%rbx), %eax
	movq	%r13, 16(%rsp)
	movl	%eax, 28(%rsp)
	jmp	.L236
	.p2align 4,,10
	.p2align 3
.L223:
	cmpl	%eax, 8(%rsp)
	movl	m(%rip), %esi
	movl	%r12d, %edx
	movq	%r15, %rdi
	sete	%al
	movzbl	%al, %eax
	addl	%eax, %ebp
	call	nextelement
	movl	%eax, %r12d
	testl	%eax, %eax
	js	.L291
.L236:
	movq	orbits(%rip), %rax
	movslq	%r12d, %r13
	movl	m(%rip), %edx
	movl	(%rax,%r13,4), %eax
	cmpl	%r12d, %eax
	jne	.L223
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	active(%rip), %r9
	movl	%r12d, %r8d
	movq	%r14, %rsi
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movl	84(%rsp), %ecx
	movl	44(%rsp), %edx
	movq	32(%rsp), %rdi
	call	breakout
	movl	%r12d, %r9d
	movl	%r12d, %edx
	movq	%r14, %rsi
	sarl	$6, %r9d
	movq	fixedpts(%rip), %rax
	andl	$63, %edx
	movl	%r12d, cosetindex(%rip)
	movslq	%r9d, %r9
	movq	bit(,%rdx,8), %r11
	salq	$3, %r9
	addq	%r9, %rax
	orq	%r11, (%rax)
	popq	%rdi
	.cfi_def_cfa_offset 152
	popq	%r8
	.cfi_def_cfa_offset 144
	movl	60(%rsp), %eax
	cmpl	%r12d, 8(%rsp)
	movq	32(%rsp), %r8
	movq	%r11, 48(%rsp)
	movq	%r9, 40(%rsp)
	movl	28(%rsp), %edx
	leal	1(%rax), %ecx
	movq	16(%rsp), %rdi
	je	.L292
	call	othernode0
	addl	$1, 56(%rsp)
	movq	48(%rsp), %r11
	movq	40(%rsp), %r9
.L225:
	addq	fixedpts(%rip), %r9
	notq	%r11
	andq	%r11, (%r9)
	cmpl	%ebx, %eax
	jl	.L178
	movl	needshortprune(%rip), %esi
	testl	%esi, %esi
	jne	.L293
.L226:
	movl	n(%rip), %edx
	testl	%edx, %edx
	jle	.L232
	subl	$1, %edx
	movq	%r14, %rax
	leaq	(%r14,%rdx,4), %rcx
	jmp	.L231
	.p2align 4,,10
	.p2align 3
.L253:
	movq	%rdx, %rax
.L231:
	cmpl	(%rax), %ebx
	jge	.L230
	movl	$2000000002, (%rax)
.L230:
	leaq	4(%rax), %rdx
	cmpq	%rcx, %rax
	jne	.L253
.L232:
	cmpl	noncheaplevel(%rip), %ebx
	jge	.L229
	movl	28(%rsp), %eax
	movl	%eax, noncheaplevel(%rip)
.L229:
	cmpl	eqlev_first(%rip), %ebx
	jge	.L233
	movl	%ebx, eqlev_first(%rip)
.L233:
	movq	orbits(%rip), %rax
	movl	getcanon(%rip), %ecx
	movl	(%rax,%r13,4), %eax
	testl	%ecx, %ecx
	je	.L223
	cmpl	gca_canon(%rip), %ebx
	jge	.L234
	movl	%ebx, gca_canon(%rip)
.L234:
	cmpl	eqlev_canon(%rip), %ebx
	jg	.L223
	movl	%ebx, eqlev_canon(%rip)
	movl	$0, comp_canon(%rip)
	jmp	.L223
	.p2align 4,,10
	.p2align 3
.L291:
	pxor	%xmm0, %xmm0
	movq	16(%rsp), %r13
	cvtsi2sdl	%ebp, %xmm0
.L222:
	movq	stats(%rip), %rax
	movsd	.LC11(%rip), %xmm1
	mulsd	(%rax), %xmm0
	comisd	%xmm1, %xmm0
	jnb	.L237
	movl	64(%rsp), %ecx
	movsd	%xmm0, (%rax)
	cmpl	%ebp, %ecx
	je	.L294
.L239:
	movl	domarkers(%rip), %edx
	testl	%edx, %edx
	jne	.L295
.L240:
	movq	userlevelproc(%rip), %rax
	testq	%rax, %rax
	je	.L217
	movl	n(%rip), %edx
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	%r14, %rsi
	movq	stats(%rip), %r8
	movq	orbits(%rip), %rcx
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movl	72(%rsp), %edi
	pushq	%rdi
	.cfi_def_cfa_offset 168
	movl	84(%rsp), %edx
	movq	%r13, %rdi
	pushq	%rdx
	.cfi_def_cfa_offset 176
	movl	96(%rsp), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 184
	movl	%ebx, %edx
	pushq	%rbp
	.cfi_def_cfa_offset 192
	movl	56(%rsp), %r9d
	call	*%rax
	addq	$48, %rsp
	.cfi_def_cfa_offset 144
.L217:
	leal	-1(%rbx), %eax
.L178:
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
.L290:
	.cfi_restore_state
	movl	digraph(%rip), %edx
	movl	%ebx, %esi
	movq	%r14, %rdi
	call	*dispatch+40(%rip)
	testl	%eax, %eax
	jne	.L220
	leal	1(%rbx), %eax
	movl	%eax, noncheaplevel(%rip)
	jmp	.L220
	.p2align 4,,10
	.p2align 3
.L237:
	divsd	%xmm1, %xmm0
	movl	64(%rsp), %ecx
	addl	$10, 8(%rax)
	movsd	%xmm0, (%rax)
	cmpl	%ebp, %ecx
	jne	.L239
.L294:
	leal	1(%rbx), %edx
	cmpl	allsamelevel(%rip), %edx
	jne	.L239
	movl	%ebx, allsamelevel(%rip)
	jmp	.L239
	.p2align 4,,10
	.p2align 3
.L288:
	movl	mininvarlevel(%rip), %eax
	addq	$1, invsuccesses(%rip)
	testl	%eax, %eax
	js	.L296
.L186:
	movl	maxinvarlevel(%rip), %eax
	testl	%eax, %eax
	js	.L297
.L187:
	cmpl	%ebx, invarsuclevel(%rip)
	jle	.L184
	movl	%ebx, invarsuclevel(%rip)
	jmp	.L184
	.p2align 4,,10
	.p2align 3
.L292:
	call	firstpathnode0
	movl	8(%rsp), %edi
	movl	%ebx, gca_first(%rip)
	movl	$1, 56(%rsp)
	movq	40(%rsp), %r9
	movl	%edi, stabvertex(%rip)
	movq	48(%rsp), %r11
	jmp	.L225
	.p2align 4,,10
	.p2align 3
.L293:
	movslq	m(%rip), %rax
	movq	%r15, %rdi
	movq	fmptr(%rip), %rsi
	movl	$0, needshortprune(%rip)
	movq	%rax, %rdx
	salq	$3, %rax
	subq	%rax, %rsi
	call	shortprune
	jmp	.L226
	.p2align 4,,10
	.p2align 3
.L179:
	movl	$16, %edi
	movq	%r8, %rbp
	call	nauty_zalloc
	movq	%rax, 32(%rsp)
	testq	%rax, %rax
	je	.L182
	movslq	alloc_m(%rip), %rdi
	salq	$3, %rdi
	call	nauty_zalloc
	movq	%rax, %r15
	movq	32(%rsp), %rax
	movq	%r15, 8(%rax)
	testq	%r15, %r15
	je	.L182
	movq	%rax, 0(%rbp)
	movq	$0, (%rax)
	jmp	.L180
	.p2align 4,,10
	.p2align 3
.L295:
	movl	60(%rsp), %r9d
	movl	12(%rax), %r8d
	movl	%ebp, %edx
	movl	%ebx, %edi
	movl	8(%rsp), %esi
	call	writemarker
	jmp	.L240
	.p2align 4,,10
	.p2align 3
.L289:
	movq	stats(%rip), %r8
	movq	firstcode(%rip), %rsi
	movl	$32767, %r15d
	movl	%ebx, eqlev_first(%rip)
	movq	8(%rsp), %rax
	movq	firsttc(%rip), %rdx
	movl	%ebx, allsamelevel(%rip)
	movl	%ebx, 40(%r8)
	movl	%ebx, gca_first(%rip)
	movw	%r15w, 2(%rsi,%rax)
	movl	getcanon(%rip), %r15d
	movl	$-1, 4(%rdx,%r12)
	testl	%ecx, %ecx
	jle	.L191
	movq	firstlab(%rip), %rdx
	leal	-1(%rcx), %edi
	leaq	4(%r13), %r9
	cmpl	$2, %edi
	movq	%rdx, %rdi
	seta	%r12b
	subq	%r9, %rdi
	cmpq	$8, %rdi
	jbe	.L192
	testb	%r12b, %r12b
	je	.L192
	movl	%ecx, %r10d
	xorl	%edi, %edi
	shrl	$2, %r10d
	salq	$4, %r10
	.p2align 4,,10
	.p2align 3
.L193:
	movdqu	0(%r13,%rdi), %xmm2
	movups	%xmm2, (%rdx,%rdi)
	addq	$16, %rdi
	cmpq	%r10, %rdi
	jne	.L193
	movl	%ecx, %edi
	andl	$-4, %edi
	testb	$3, %cl
	je	.L196
	movl	%edi, %r11d
	movl	0(%r13,%r11,4), %eax
	leaq	0(,%r11,4), %r10
	movl	%eax, (%rdx,%r11,4)
	leal	1(%rdi), %r11d
	cmpl	%ecx, %r11d
	jge	.L196
	movl	4(%r13,%r10), %r11d
	addl	$2, %edi
	movl	%r11d, 4(%rdx,%r10)
	cmpl	%edi, %ecx
	jle	.L196
	movl	8(%r13,%r10), %edi
	movl	%edi, 8(%rdx,%r10)
.L196:
	testl	%r15d, %r15d
	je	.L245
	movq	canonlab(%rip), %rdi
	movl	%ebx, gca_canon(%rip)
	movl	%ebx, eqlev_canon(%rip)
	movq	%rdi, %rdx
	movl	%ebx, canonlevel(%rip)
	movl	$0, comp_canon(%rip)
	subq	%r9, %rdx
	movl	$0, samerows(%rip)
	cmpq	$8, %rdx
	jbe	.L243
	testb	%r12b, %r12b
	je	.L243
	movl	%ecx, %r9d
	xorl	%edx, %edx
	shrl	$2, %r9d
	salq	$4, %r9
	.p2align 4,,10
	.p2align 3
.L200:
	movdqu	0(%r13,%rdx), %xmm3
	movups	%xmm3, (%rdi,%rdx)
	addq	$16, %rdx
	cmpq	%r9, %rdx
	jne	.L200
	movl	%ecx, %edx
	andl	$-4, %edx
	testb	$3, %cl
	je	.L246
	movl	%edx, %r10d
	movl	0(%r13,%r10,4), %r11d
	leaq	0(,%r10,4), %r9
	movl	%r11d, (%rdi,%r10,4)
	leal	1(%rdx), %r10d
	cmpl	%ecx, %r10d
	jge	.L246
	movl	4(%r13,%r9), %r10d
	addl	$2, %edx
	movl	%r10d, 4(%rdi,%r9)
	cmpl	%ecx, %edx
	jge	.L246
	movl	8(%r13,%r9), %edx
	movl	%edx, 8(%rdi,%r9)
.L246:
	movq	canoncode(%rip), %rdi
	testl	%ebx, %ebx
	js	.L209
	leaq	2(%rsi), %r9
	movq	%rdi, %rdx
	subq	%r9, %rdx
	cmpq	$12, %rdx
	jbe	.L205
	cmpl	$2, %ebx
	jbe	.L205
	leal	1(%rbx), %r10d
	cmpl	$6, %ebx
	jbe	.L206
	movl	%r10d, %r9d
	xorl	%edx, %edx
	shrl	$3, %r9d
	salq	$4, %r9
	.p2align 4,,10
	.p2align 3
.L207:
	movdqu	(%rsi,%rdx), %xmm4
	movups	%xmm4, (%rdi,%rdx)
	addq	$16, %rdx
	cmpq	%r9, %rdx
	jne	.L207
	movl	%r10d, %edx
	andl	$-8, %edx
	movl	%edx, %r9d
	cmpl	%r10d, %edx
	je	.L209
	movl	%ebx, %r11d
	subl	%edx, %r11d
	leal	1(%r11), %r10d
	cmpl	$2, %r11d
	jbe	.L211
.L248:
	movq	(%rsi,%rdx,2), %r11
	movq	%r11, (%rdi,%rdx,2)
	movl	%r10d, %edx
	andl	$-4, %edx
	addl	%edx, %r9d
	cmpl	%r10d, %edx
	je	.L209
.L211:
	movslq	%r9d, %r10
	movzwl	(%rsi,%r10,2), %r11d
	leaq	(%r10,%r10), %rdx
	movw	%r11w, (%rdi,%r10,2)
	leal	1(%r9), %r10d
	cmpl	%r10d, %ebx
	jl	.L209
	movzwl	2(%rsi,%rdx), %r10d
	addl	$2, %r9d
	movw	%r10w, 2(%rdi,%rdx)
	cmpl	%r9d, %ebx
	jl	.L209
	movzwl	4(%rsi,%rdx), %esi
	movw	%si, 4(%rdi,%rdx)
.L209:
	movq	8(%rsp), %rax
	movq	userlevelproc(%rip), %r10
	movl	$32767, %r12d
	movw	%r12w, 2(%rdi,%rax)
	movq	$1, 56(%r8)
	testq	%r10, %r10
	je	.L204
.L203:
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	xorl	%r9d, %r9d
	movl	%ebx, %edx
	movq	%r14, %rsi
	pushq	%rcx
	.cfi_def_cfa_offset 160
	movq	%r13, %rdi
	pushq	$0
	.cfi_def_cfa_offset 168
	pushq	%rcx
	.cfi_def_cfa_offset 176
	movq	orbits(%rip), %rcx
	pushq	$1
	.cfi_def_cfa_offset 184
	pushq	$1
	.cfi_def_cfa_offset 192
	call	*%r10
	movl	getcanon(%rip), %r11d
	addq	$48, %rsp
	.cfi_def_cfa_offset 144
	testl	%r11d, %r11d
	je	.L217
.L204:
	cmpq	$0, usercanonproc(%rip)
	je	.L217
	movl	n(%rip), %r9d
	movl	m(%rip), %r8d
	movl	samerows(%rip), %ecx
	movq	canonlab(%rip), %rdx
	movq	canong(%rip), %rsi
	movq	g(%rip), %rdi
	call	*dispatch+16(%rip)
	movl	n(%rip), %edx
	movq	canoncode(%rip), %rcx
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	stats(%rip), %rax
	movl	m(%rip), %r9d
	movswl	(%rcx,%rbp,2), %r8d
	movl	%edx, samerows(%rip)
	movq	56(%rax), %rcx
	movq	canonlab(%rip), %rsi
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movq	g(%rip), %rdi
	movq	canong(%rip), %rdx
	call	*usercanonproc(%rip)
	popq	%r9
	.cfi_def_cfa_offset 152
	popq	%r10
	.cfi_def_cfa_offset 144
	testl	%eax, %eax
	je	.L217
	movl	$-11, %eax
	jmp	.L178
	.p2align 4,,10
	.p2align 3
.L297:
	movl	%ebx, maxinvarlevel(%rip)
	jmp	.L187
.L296:
	movl	%ebx, mininvarlevel(%rip)
	jmp	.L186
	.p2align 4,,10
	.p2align 3
.L245:
	movq	userlevelproc(%rip), %r10
	testq	%r10, %r10
	jne	.L203
	jmp	.L217
.L252:
	pxor	%xmm0, %xmm0
	jmp	.L222
.L191:
	testl	%r15d, %r15d
	je	.L245
	movl	%ebx, gca_canon(%rip)
	movl	%ebx, eqlev_canon(%rip)
	movl	%ebx, canonlevel(%rip)
	movl	$0, comp_canon(%rip)
	movl	$0, samerows(%rip)
	jmp	.L246
.L192:
	movl	%ecx, %r11d
	xorl	%edi, %edi
	.p2align 4,,10
	.p2align 3
.L195:
	movl	0(%r13,%rdi,4), %eax
	movl	%eax, (%rdx,%rdi,4)
	addq	$1, %rdi
	cmpq	%r11, %rdi
	jne	.L195
	jmp	.L196
.L243:
	movl	%ecx, %r10d
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L198:
	movl	0(%r13,%rdx,4), %eax
	movl	%eax, (%rdi,%rdx,4)
	addq	$1, %rdx
	cmpq	%rdx, %r10
	jne	.L198
	jmp	.L246
.L205:
	leaq	2(%rbp,%rbp), %r10
	xorl	%edx, %edx
	.p2align 4,,10
	.p2align 3
.L213:
	movzwl	(%rsi,%rdx), %eax
	movw	%ax, (%rdi,%rdx)
	addq	$2, %rdx
	cmpq	%rdx, %r10
	jne	.L213
	jmp	.L209
.L251:
	movl	$-12, %eax
	jmp	.L178
.L206:
	xorl	%r9d, %r9d
	xorl	%edx, %edx
	jmp	.L248
.L182:
	movl	$.LC9, %edi
	call	alloc_error
	.cfi_endproc
.LFE23:
	.size	firstpathnode0, .-firstpathnode0
	.section	.rodata.str1.8,"aMS",@progbits,1
	.align 8
.LC12:
	.string	"Error: WORDSIZE mismatch in nauty.c\n"
	.align 8
.LC13:
	.string	"Error: nauty.c version mismatch\n"
	.align 8
.LC14:
	.string	"*** Warning: program with TLS calling nauty without TLS ***\n"
	.text
	.p2align 4
	.globl	nauty_check
	.type	nauty_check, @function
nauty_check:
.LFB29:
	.cfi_startproc
	subq	$8, %rsp
	.cfi_def_cfa_offset 16
	cmpl	$64, %edi
	jne	.L303
	cmpl	$29299, %ecx
	jle	.L304
	andl	$1, %ecx
	jne	.L305
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 8
	ret
	.p2align 4,,10
	.p2align 3
.L305:
	.cfi_restore_state
	movl	$60, %edx
	movl	$1, %esi
	movl	$.LC14, %edi
	movq	stderr(%rip), %rcx
	addq	$8, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 8
	jmp	fwrite
.L304:
	.cfi_restore_state
	movl	$.LC13, %edi
	movl	$32, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
.L303:
	movl	$.LC12, %edi
	movl	$36, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.cfi_endproc
.LFE29:
	.size	nauty_check, .-nauty_check
	.p2align 4
	.globl	extra_autom
	.type	extra_autom, @function
extra_autom:
.LFB30:
	.cfi_startproc
	movl	writeautoms(%rip), %eax
	pushq	%r12
	.cfi_def_cfa_offset 16
	.cfi_offset 12, -16
	pushq	%rbp
	.cfi_def_cfa_offset 24
	.cfi_offset 6, -24
	movq	%rdi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 32
	.cfi_offset 3, -32
	movl	%esi, %ebx
	testl	%eax, %eax
	jne	.L310
.L307:
	movq	orbits(%rip), %rdi
	movq	stats(%rip), %r12
	movl	%ebx, %edx
	movq	%rbp, %rsi
	call	orbjoin
	movq	userautomproc(%rip), %r10
	movl	%eax, 12(%r12)
	movq	stats(%rip), %rax
	movl	16(%rax), %edx
	leal	1(%rdx), %edi
	movl	%edi, 16(%rax)
	testq	%r10, %r10
	je	.L306
	movl	%ebx, %r9d
	movq	%rbp, %rsi
	popq	%rbx
	.cfi_remember_state
	.cfi_def_cfa_offset 24
	movl	12(%rax), %ecx
	popq	%rbp
	.cfi_def_cfa_offset 16
	movl	stabvertex(%rip), %r8d
	movq	orbits(%rip), %rdx
	popq	%r12
	.cfi_def_cfa_offset 8
	jmp	*%r10
	.p2align 4,,10
	.p2align 3
.L310:
	.cfi_restore_state
	movl	%esi, %r8d
	movl	linelength(%rip), %ecx
	movq	%rdi, %rsi
	movl	cartesian(%rip), %edx
	movq	outfile(%rip), %rdi
	call	writeperm
	jmp	.L307
	.p2align 4,,10
	.p2align 3
.L306:
	popq	%rbx
	.cfi_def_cfa_offset 24
	popq	%rbp
	.cfi_def_cfa_offset 16
	popq	%r12
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE30:
	.size	extra_autom, .-extra_autom
	.p2align 4
	.globl	extra_level
	.type	extra_level, @function
extra_level:
.LFB31:
	.cfi_startproc
	pushq	%r15
	.cfi_def_cfa_offset 16
	.cfi_offset 15, -16
	pxor	%xmm0, %xmm0
	movl	%r8d, %r15d
	pushq	%r14
	.cfi_def_cfa_offset 24
	.cfi_offset 14, -24
	cvtsi2sdl	%r9d, %xmm0
	movq	%rdx, %r14
	pushq	%r13
	.cfi_def_cfa_offset 32
	.cfi_offset 13, -32
	movq	%rsi, %r13
	pushq	%r12
	.cfi_def_cfa_offset 40
	.cfi_offset 12, -40
	movl	%edi, %r12d
	pushq	%rbp
	.cfi_def_cfa_offset 48
	.cfi_offset 6, -48
	movl	%ecx, %ebp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	movl	%r9d, %ebx
	subq	$8, %rsp
	.cfi_def_cfa_offset 64
	movq	stats(%rip), %rax
	movsd	.LC11(%rip), %xmm1
	mulsd	(%rax), %xmm0
	comisd	%xmm1, %xmm0
	jnb	.L312
	movl	domarkers(%rip), %edx
	movsd	%xmm0, (%rax)
	testl	%edx, %edx
	jne	.L320
.L314:
	movq	userlevelproc(%rip), %rax
	testq	%rax, %rax
	je	.L311
	subq	$8, %rsp
	.cfi_def_cfa_offset 72
	movl	%r15d, %r9d
	movq	%r14, %rsi
	movq	%r13, %rdi
	movl	88(%rsp), %edx
	movq	stats(%rip), %r8
	pushq	%rdx
	.cfi_def_cfa_offset 80
	movl	88(%rsp), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 88
	movl	%r12d, %edx
	pushq	%rbp
	.cfi_def_cfa_offset 96
	movl	96(%rsp), %ecx
	pushq	%rcx
	.cfi_def_cfa_offset 104
	movq	orbits(%rip), %rcx
	pushq	%rbx
	.cfi_def_cfa_offset 112
	call	*%rax
	addq	$48, %rsp
	.cfi_def_cfa_offset 64
.L311:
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
.L312:
	.cfi_restore_state
	divsd	%xmm1, %xmm0
	movl	domarkers(%rip), %edx
	addl	$10, 8(%rax)
	movsd	%xmm0, (%rax)
	testl	%edx, %edx
	je	.L314
.L320:
	movl	12(%rax), %r8d
	movl	64(%rsp), %ecx
	movl	%ebp, %r9d
	movl	%ebx, %edx
	movl	%r15d, %esi
	movl	%r12d, %edi
	call	writemarker
	jmp	.L314
	.cfi_endproc
.LFE31:
	.size	extra_level, .-extra_level
	.p2align 4
	.globl	nauty_freedyn
	.type	nauty_freedyn, @function
nauty_freedyn:
.LFB32:
	.cfi_startproc
	pushq	%rbp
	.cfi_def_cfa_offset 16
	.cfi_offset 6, -16
	pushq	%rbx
	.cfi_def_cfa_offset 24
	.cfi_offset 3, -24
	subq	$8, %rsp
	.cfi_def_cfa_offset 32
	movq	tcnode0(%rip), %rbx
	testq	%rbx, %rbx
	je	.L322
	.p2align 4,,10
	.p2align 3
.L323:
	movq	%rbx, %rbp
	movq	(%rbx), %rbx
	movq	8(%rbp), %rdi
	call	free
	movq	%rbp, %rdi
	call	free
	testq	%rbx, %rbx
	jne	.L323
.L322:
	movq	firsttc(%rip), %rdi
	movl	$0, alloc_m(%rip)
	movq	$0, tcnode0(%rip)
	testq	%rdi, %rdi
	je	.L324
	call	free
.L324:
	movq	canoncode(%rip), %rdi
	movq	$0, firsttc(%rip)
	movq	$0, firsttc_sz(%rip)
	testq	%rdi, %rdi
	je	.L325
	call	free
.L325:
	movq	firstcode(%rip), %rdi
	movq	$0, canoncode(%rip)
	movq	$0, canoncode_sz(%rip)
	testq	%rdi, %rdi
	je	.L326
	call	free
.L326:
	movq	workperm(%rip), %rdi
	movq	$0, firstcode(%rip)
	movq	$0, firstcode_sz(%rip)
	testq	%rdi, %rdi
	je	.L327
	call	free
.L327:
	movq	canonlab(%rip), %rdi
	movq	$0, workperm(%rip)
	movq	$0, workperm_sz(%rip)
	testq	%rdi, %rdi
	je	.L328
	call	free
.L328:
	movq	firstlab(%rip), %rdi
	movq	$0, canonlab(%rip)
	movq	$0, canonlab_sz(%rip)
	testq	%rdi, %rdi
	je	.L329
	call	free
.L329:
	movq	defltwork(%rip), %rdi
	movq	$0, firstlab(%rip)
	movq	$0, firstlab_sz(%rip)
	testq	%rdi, %rdi
	je	.L330
	call	free
.L330:
	movq	fixedpts(%rip), %rdi
	movq	$0, defltwork(%rip)
	movq	$0, defltwork_sz(%rip)
	testq	%rdi, %rdi
	je	.L331
	call	free
.L331:
	movq	active(%rip), %rdi
	movq	$0, fixedpts(%rip)
	movq	$0, fixedpts_sz(%rip)
	testq	%rdi, %rdi
	je	.L332
	call	free
.L332:
	movq	$0, active(%rip)
	movq	$0, active_sz(%rip)
	addq	$8, %rsp
	.cfi_def_cfa_offset 24
	popq	%rbx
	.cfi_def_cfa_offset 16
	popq	%rbp
	.cfi_def_cfa_offset 8
	ret
	.cfi_endproc
.LFE32:
	.size	nauty_freedyn, .-nauty_freedyn
	.section	.rodata.str1.8
	.align 8
.LC16:
	.string	">E nauty: null dispatch vector\n"
	.section	.rodata.str1.1
.LC17:
	.string	"Maybe you need to recompile\n"
.LC18:
	.string	">E bad dispatch vector\n"
	.section	.rodata.str1.8
	.align 8
.LC19:
	.string	"nauty: need m <= %d, but m=%d\n\n"
	.align 8
.LC20:
	.string	"nauty: need n <= min(%d,%d*m), but n=%d\n\n"
	.section	.rodata.str1.1
.LC23:
	.string	"nauty"
	.section	.rodata.str1.8
	.align 8
.LC24:
	.string	"nauty: canong=NULL but options.getcanon=TRUE\n\n"
	.text
	.p2align 4
	.globl	nauty
	.type	nauty, @function
nauty:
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
	movq	%rsi, %rbp
	pushq	%rbx
	.cfi_def_cfa_offset 56
	.cfi_offset 3, -56
	subq	$88, %rsp
	.cfi_def_cfa_offset 144
	movq	152(%rsp), %rax
	movq	%r8, 40(%rsp)
	movq	%rdi, 24(%rsp)
	movq	144(%rsp), %r12
	movq	%rax, 48(%rsp)
	movl	160(%rsp), %eax
	movl	168(%rsp), %esi
	movl	176(%rsp), %r8d
	movl	%eax, 36(%rsp)
	movq	104(%r9), %rax
	movq	184(%rsp), %r15
	testq	%rax, %rax
	je	.L593
	movdqu	(%rax), %xmm4
	movdqu	16(%rax), %xmm5
	movq	%rdx, %rbx
	movq	%rcx, %r13
	movdqu	32(%rax), %xmm6
	movdqu	48(%rax), %xmm7
	movq	%r9, %r14
	movdqu	64(%rax), %xmm3
	movq	80(%rax), %rax
	movaps	%xmm4, dispatch(%rip)
	movaps	%xmm5, dispatch+16(%rip)
	movq	%rax, dispatch+80(%rip)
	movq	40(%r9), %rax
	movaps	%xmm6, dispatch+32(%rip)
	movaps	%xmm7, dispatch+48(%rip)
	movaps	%xmm3, dispatch+64(%rip)
	testq	%rax, %rax
	je	.L367
.L591:
	movq	%rax, dispatch+24(%rip)
.L368:
	cmpq	$0, dispatch+16(%rip)
	je	.L370
	cmpq	$0, dispatch+48(%rip)
	je	.L370
	cmpq	$0, dispatch+40(%rip)
	je	.L370
	cmpl	$31250001, %esi
	jg	.L594
	cmpl	$2000000000, %r8d
	jg	.L372
	movl	%esi, %eax
	sall	$6, %eax
	cmpl	%r8d, %eax
	jl	.L372
	testl	%r8d, %r8d
	jne	.L374
	pxor	%xmm0, %xmm0
	movq	.LC21(%rip), %rax
	movl	$1, 40(%r12)
	movups	%xmm0, 8(%r12)
	movl	(%r14), %r13d
	movdqa	.LC22(%rip), %xmm0
	movq	%rax, (%r12)
	xorl	%eax, %eax
	testl	%r13d, %r13d
	movups	%xmm0, 24(%r12)
	setne	%al
	movq	$0, 48(%r12)
	movq	%rax, 56(%r12)
	movq	dispatch+72(%rip), %rax
	movq	$0, 64(%r12)
	movq	$0, 72(%r12)
	movl	$0, 80(%r12)
	movq	$0, canong(%rip)
	movq	$0, g(%rip)
	movl	$0, 76(%rsp)
	testq	%rax, %rax
	je	.L595
	movl	n(%rip), %edx
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movq	%rbx, %r9
	movq	%rbp, %r8
	movl	$canong, %ecx
	movl	$g, %esi
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movl	m(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 168
	leaq	100(%rsp), %rdx
	pushq	%rdx
	.cfi_def_cfa_offset 176
	movq	%r15, %rdx
	pushq	%r14
	.cfi_def_cfa_offset 184
	pushq	active(%rip)
	.cfi_def_cfa_offset 192
	movq	72(%rsp), %rdi
	call	*%rax
	movl	124(%rsp), %eax
	addq	$48, %rsp
	.cfi_def_cfa_offset 144
	testl	%eax, %eax
	je	.L590
	movq	stats(%rip), %rdx
	movl	%eax, 20(%rdx)
.L590:
	movq	g(%rip), %rdx
	movq	canong(%rip), %rax
	testq	%rdx, %rdx
	je	.L596
.L379:
	testq	%rax, %rax
	je	.L376
.L380:
	movq	dispatch+80(%rip), %rax
	testq	%rax, %rax
	je	.L365
	movq	%rbx, %r9
	movq	%rbp, %r8
	movl	$canong, %ecx
	movl	$g, %esi
	movl	n(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 152
	movl	m(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movq	%r15, %rdx
	pushq	%r12
	.cfi_def_cfa_offset 168
	pushq	%r14
	.cfi_def_cfa_offset 176
	movq	56(%rsp), %rdi
	call	*%rax
	addq	$32, %rsp
	.cfi_def_cfa_offset 144
.L365:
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
.L372:
	.cfi_restore_state
	movl	$1, 20(%r12)
	movq	stderr(%rip), %rdi
	addq	$88, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	xorl	%eax, %eax
	popq	%rbx
	.cfi_def_cfa_offset 48
	movl	$64, %ecx
	popq	%rbp
	.cfi_def_cfa_offset 40
	movl	$2000000000, %edx
	popq	%r12
	.cfi_def_cfa_offset 32
	movl	$.LC20, %esi
	popq	%r13
	.cfi_def_cfa_offset 24
	popq	%r14
	.cfi_def_cfa_offset 16
	popq	%r15
	.cfi_def_cfa_offset 8
	jmp	fprintf
	.p2align 4,,10
	.p2align 3
.L367:
	.cfi_restore_state
	movq	dispatch+32(%rip), %rax
	testq	%rax, %rax
	je	.L369
	cmpl	$1, %esi
	je	.L591
.L369:
	cmpq	$0, dispatch+24(%rip)
	jne	.L368
.L370:
	movl	$.LC18, %edi
	movl	$23, %edx
	movl	$1, %esi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$1, %edi
	call	exit
	.p2align 4,,10
	.p2align 3
.L374:
	movl	$29300, %ecx
	movl	%r8d, %edx
	movl	$64, %edi
	movl	%esi, m(%rip)
	movl	%r8d, n(%rip)
	call	nautil_check
	movq	dispatch+64(%rip), %rax
	testq	%rax, %rax
	je	.L383
	movl	n(%rip), %edx
	movl	m(%rip), %esi
	movl	$29300, %ecx
	movl	$64, %edi
	call	*%rax
.L383:
	movl	m(%rip), %eax
	movq	defltwork_sz(%rip), %rdx
	movl	%eax, 56(%rsp)
	addl	%eax, %eax
	cltq
	cmpq	%rdx, %rax
	jbe	.L384
	testq	%rdx, %rdx
	jne	.L597
.L385:
	leaq	0(,%rax,8), %rdi
	movq	%rax, defltwork_sz(%rip)
	call	nauty_zalloc
	movq	%rax, defltwork(%rip)
	testq	%rax, %rax
	je	.L388
.L384:
	movslq	56(%rsp), %rdx
	movq	fixedpts_sz(%rip), %rax
	cmpq	%rax, %rdx
	jbe	.L386
	testq	%rax, %rax
	jne	.L598
.L387:
	leaq	0(,%rdx,8), %rdi
	movq	%rdx, fixedpts_sz(%rip)
	movq	%rdx, 8(%rsp)
	call	nauty_zalloc
	movq	8(%rsp), %rdx
	testq	%rax, %rax
	movq	%rax, fixedpts(%rip)
	je	.L388
.L386:
	movq	active_sz(%rip), %rax
	cmpq	%rax, %rdx
	jbe	.L389
	testq	%rax, %rax
	jne	.L599
.L390:
	leaq	0(,%rdx,8), %rdi
	movq	%rdx, active_sz(%rip)
	call	nauty_zalloc
	movq	%rax, active(%rip)
	testq	%rax, %rax
	je	.L388
.L389:
	movslq	n(%rip), %rdx
	movq	workperm_sz(%rip), %rax
	movl	%edx, 60(%rsp)
	cmpq	%rax, %rdx
	jbe	.L391
	testq	%rax, %rax
	jne	.L600
.L392:
	leaq	0(,%rdx,4), %rdi
	movq	%rdx, workperm_sz(%rip)
	movq	%rdx, 8(%rsp)
	call	nauty_zalloc
	movq	8(%rsp), %rdx
	testq	%rax, %rax
	movq	%rax, workperm(%rip)
	je	.L388
.L391:
	movq	firstlab_sz(%rip), %rax
	cmpq	%rax, %rdx
	jbe	.L393
	testq	%rax, %rax
	jne	.L601
.L394:
	leaq	0(,%rdx,4), %rdi
	movq	%rdx, firstlab_sz(%rip)
	movq	%rdx, 8(%rsp)
	call	nauty_zalloc
	movq	8(%rsp), %rdx
	testq	%rax, %rax
	movq	%rax, firstlab(%rip)
	je	.L388
.L393:
	movq	canonlab_sz(%rip), %rax
	cmpq	%rax, %rdx
	jbe	.L395
	testq	%rax, %rax
	jne	.L602
.L396:
	leaq	0(,%rdx,4), %rdi
	movq	%rdx, canonlab_sz(%rip)
	call	nauty_zalloc
	movq	%rax, canonlab(%rip)
	testq	%rax, %rax
	je	.L388
.L395:
	movl	60(%rsp), %eax
	leal	2(%rax), %edx
	movq	firstcode_sz(%rip), %rax
	movslq	%edx, %rdx
	cmpq	%rax, %rdx
	jbe	.L397
	testq	%rax, %rax
	jne	.L603
.L398:
	leaq	(%rdx,%rdx), %rdi
	movq	%rdx, firstcode_sz(%rip)
	movq	%rdx, 8(%rsp)
	call	nauty_zalloc
	movq	8(%rsp), %rdx
	testq	%rax, %rax
	movq	%rax, firstcode(%rip)
	je	.L388
.L397:
	movq	canoncode_sz(%rip), %rax
	cmpq	%rax, %rdx
	jbe	.L399
	testq	%rax, %rax
	jne	.L604
.L400:
	leaq	(%rdx,%rdx), %rdi
	movq	%rdx, canoncode_sz(%rip)
	movq	%rdx, 8(%rsp)
	call	nauty_zalloc
	movq	8(%rsp), %rdx
	testq	%rax, %rax
	movq	%rax, canoncode(%rip)
	je	.L388
.L399:
	movq	firsttc_sz(%rip), %rax
	cmpq	%rax, %rdx
	jbe	.L401
	testq	%rax, %rax
	jne	.L605
.L402:
	leaq	0(,%rdx,4), %rdi
	movq	%rdx, firsttc_sz(%rip)
	call	nauty_zalloc
	movq	%rax, firsttc(%rip)
	testq	%rax, %rax
	je	.L388
.L401:
	movl	56(%rsp), %eax
	cmpl	alloc_m(%rip), %eax
	jle	.L403
	movq	tcnode0(%rip), %rax
	testq	%rax, %rax
	je	.L405
	.p2align 4,,10
	.p2align 3
.L404:
	movq	%rax, %r8
	movq	(%rax), %rax
	movq	8(%r8), %rdi
	movq	%r8, 8(%rsp)
	movq	%rax, 16(%rsp)
	call	free
	movq	8(%rsp), %rdi
	call	free
	movq	16(%rsp), %rax
	testq	%rax, %rax
	jne	.L404
.L405:
	movq	$0, tcnode0(%rip)
	movl	56(%rsp), %eax
	movl	%eax, alloc_m(%rip)
.L403:
	movl	8(%r14), %edx
	movq	40(%rsp), %rax
	movq	%r12, stats(%rip)
	movl	(%r14), %ecx
	movl	%edx, writeautoms(%rip)
	movl	12(%r14), %edx
	movq	%rax, orbits(%rip)
	movl	4(%r14), %eax
	movl	%edx, domarkers(%rip)
	movl	20(%r14), %edx
	movl	%ecx, getcanon(%rip)
	movl	%edx, cartesian(%rip)
	movl	112(%r14), %edx
	movl	%eax, digraph(%rip)
	movl	%edx, doschreier(%rip)
	testl	%edx, %edx
	jne	.L606
.L406:
	movl	24(%r14), %edx
	movl	%edx, linelength(%rip)
	xorl	%edx, %edx
	testl	%eax, %eax
	je	.L607
.L407:
	movq	32(%r14), %rax
	movl	%edx, tc_level(%rip)
	movl	96(%r14), %edx
	testq	%rax, %rax
	cmove	stdout(%rip), %rax
	movq	%rax, outfile(%rip)
	movq	64(%r14), %rax
	movq	%rax, usernodeproc(%rip)
	movq	48(%r14), %rax
	movq	%rax, userautomproc(%rip)
	movq	56(%r14), %rax
	movq	%rax, userlevelproc(%rip)
	movq	72(%r14), %rax
	movq	%rax, usercanonproc(%rip)
	movq	80(%r14), %rax
	movq	%rax, invarproc(%rip)
	movl	92(%r14), %eax
	testl	%eax, %eax
	js	.L608
	movl	%eax, mininvarlevel(%rip)
	testl	%edx, %edx
	js	.L609
.L411:
	movl	100(%r14), %eax
	movl	%edx, maxinvarlevel(%rip)
	movl	%eax, invararg(%rip)
	testq	%r15, %r15
	jne	.L413
	testl	%ecx, %ecx
	jne	.L610
.L413:
	movslq	n(%rip), %rax
	movl	16(%r14), %ecx
	movq	%rax, %r8
	leaq	-4(%rbx,%rax,4), %rsi
	testl	%ecx, %ecx
	je	.L414
	testl	%eax, %eax
	jle	.L421
	leaq	4(%rbp), %rdx
	movq	%rbx, %rax
	subq	%rdx, %rax
	cmpq	$8, %rax
	jbe	.L418
	leal	-1(%r8), %eax
	cmpl	$3, %eax
	jbe	.L418
	movl	%r8d, %edx
	movdqa	.LC15(%rip), %xmm0
	xorl	%eax, %eax
	movdqa	.LC25(%rip), %xmm2
	shrl	$2, %edx
	movdqa	.LC26(%rip), %xmm3
	salq	$4, %rdx
	.p2align 4,,10
	.p2align 3
.L419:
	movdqa	%xmm0, %xmm1
	paddd	%xmm2, %xmm0
	movups	%xmm1, 0(%rbp,%rax)
	movups	%xmm3, (%rbx,%rax)
	addq	$16, %rax
	cmpq	%rax, %rdx
	jne	.L419
	movl	%r8d, %eax
	andl	$-4, %eax
	testb	$3, %r8b
	je	.L421
	movl	%eax, %ecx
	movl	%eax, 0(%rbp,%rcx,4)
	leaq	0(,%rcx,4), %rdx
	movl	$2000000002, (%rbx,%rcx,4)
	leal	1(%rax), %ecx
	cmpl	%r8d, %ecx
	jge	.L421
	addl	$2, %eax
	movl	%ecx, 4(%rbp,%rdx)
	movl	$2000000002, 4(%rbx,%rdx)
	cmpl	%eax, %r8d
	jle	.L421
	movl	%eax, 8(%rbp,%rdx)
	movl	$2000000002, 8(%rbx,%rdx)
.L421:
	movslq	m(%rip), %rdx
	movq	active(%rip), %r12
	movl	$0, (%rsi)
	movq	%rdx, %r9
	salq	$3, %rdx
	leaq	(%r12,%rdx), %rdi
	cmpq	%rdi, %r12
	jnb	.L417
	subq	%rdx, %rdi
	xorl	%esi, %esi
	movl	%r9d, 16(%rsp)
	movl	%r8d, 8(%rsp)
	call	memset
	movl	8(%rsp), %r8d
	movl	16(%rsp), %r9d
.L417:
	btsq	$63, (%r12)
	movl	$1, %r12d
.L425:
	movq	dispatch+72(%rip), %rax
	movl	$0, 76(%rsp)
	movq	$0, canong(%rip)
	movq	$0, g(%rip)
	testq	%rax, %rax
	je	.L442
	subq	$8, %rsp
	.cfi_def_cfa_offset 152
	movl	$canong, %ecx
	movl	$g, %esi
	pushq	%r8
	.cfi_def_cfa_offset 160
	movq	%rbp, %r8
	pushq	%r9
	.cfi_def_cfa_offset 168
	movq	%rbx, %r9
	leaq	100(%rsp), %rdx
	pushq	%rdx
	.cfi_def_cfa_offset 176
	movq	%r15, %rdx
	pushq	%r14
	.cfi_def_cfa_offset 184
	pushq	active(%rip)
	.cfi_def_cfa_offset 192
	movq	72(%rsp), %rdi
	call	*%rax
	movl	124(%rsp), %eax
	addq	$48, %rsp
	.cfi_def_cfa_offset 144
	testl	%eax, %eax
	jne	.L443
	cmpq	$0, g(%rip)
	movq	canong(%rip), %rax
	movl	n(%rip), %r8d
	je	.L611
.L445:
	testq	%rax, %rax
	je	.L446
.L447:
	movl	doschreier(%rip), %ecx
	testl	%ecx, %ecx
	jne	.L612
.L448:
	testl	%r8d, %r8d
	jle	.L455
	leal	-1(%r8), %eax
	movq	orbits(%rip), %rcx
	cmpl	$2, %eax
	jbe	.L477
	movl	%r8d, %edx
	movdqa	.LC15(%rip), %xmm0
	movdqa	.LC25(%rip), %xmm2
	movq	%rcx, %rax
	shrl	$2, %edx
	subl	$1, %edx
	salq	$4, %rdx
	leaq	16(%rcx,%rdx), %rdx
	.p2align 4,,10
	.p2align 3
.L453:
	movdqa	%xmm0, %xmm1
	addq	$16, %rax
	paddd	%xmm2, %xmm0
	movups	%xmm1, -16(%rax)
	cmpq	%rax, %rdx
	jne	.L453
	movl	%r8d, %eax
	andl	$-4, %eax
	testb	$3, %r8b
	je	.L455
.L452:
	movslq	%eax, %rdx
	movl	%eax, (%rcx,%rdx,4)
	leaq	0(,%rdx,4), %rsi
	leal	1(%rax), %edx
	cmpl	%r8d, %edx
	jge	.L455
	addl	$2, %eax
	movl	%edx, 4(%rcx,%rsi)
	cmpl	%r8d, %eax
	jge	.L455
	movl	%eax, 8(%rcx,%rsi)
.L455:
	movq	stats(%rip), %r13
	movq	.LC21(%rip), %rax
	pxor	%xmm0, %xmm0
	movslq	m(%rip), %rdx
	movq	%rax, 0(%r13)
	movq	fixedpts(%rip), %rax
	movq	%rdx, %rcx
	salq	$3, %rdx
	movl	$0, 8(%r13)
	leaq	(%rax,%rdx), %rdi
	movl	$0, 16(%r13)
	movl	%r8d, 12(%r13)
	movups	%xmm0, 24(%r13)
	movups	%xmm0, 48(%r13)
	cmpq	%rdi, %rax
	jnb	.L451
	subq	%rdx, %rdi
	xorl	%esi, %esi
	movl	%ecx, 8(%rsp)
	call	memset
	movl	8(%rsp), %ecx
.L451:
	movl	$1, noncheaplevel(%rip)
	addl	%ecx, %ecx
	movl	$-1, eqlev_canon(%rip)
	cmpl	36(%rsp), %ecx
	jg	.L613
	movl	36(%rsp), %eax
	cltd
	idivl	%ecx
	movl	36(%rsp), %ecx
	subl	%edx, %ecx
.L459:
	movq	48(%rsp), %rsi
	movslq	%ecx, %rcx
	movl	$1, %edx
	movq	%rbp, %rdi
	movl	$0, 20(%r13)
	movl	$tcnode0, %r8d
	leaq	(%rsi,%rcx,8), %rax
	movl	%r12d, %ecx
	movq	%rsi, workspace(%rip)
	movq	%rsi, fmptr(%rip)
	movq	%rbx, %rsi
	movq	%rax, worktop(%rip)
	movl	$0, needshortprune(%rip)
	movl	$2000000002, invarsuclevel(%rip)
	movq	$0, invsuccesses(%rip)
	movq	$0, invapplics(%rip)
	call	firstpathnode0
	cmpl	$-11, %eax
	je	.L614
	movl	n(%rip), %r9d
	cmpl	$-12, %eax
	je	.L615
	movl	getcanon(%rip), %edx
	testl	%edx, %edx
	je	.L463
	movl	m(%rip), %r8d
	movl	samerows(%rip), %ecx
	movq	canonlab(%rip), %rdx
	movq	canong(%rip), %rsi
	movq	g(%rip), %rdi
	call	*dispatch+16(%rip)
	movl	n(%rip), %r9d
	testl	%r9d, %r9d
	jle	.L463
	movq	canonlab(%rip), %rdx
	movq	%rbp, %rax
	leaq	4(%rdx), %rcx
	subq	%rcx, %rax
	cmpq	$8, %rax
	jbe	.L464
	leal	-1(%r9), %eax
	cmpl	$2, %eax
	jbe	.L464
	movl	%r9d, %ecx
	xorl	%eax, %eax
	shrl	$2, %ecx
	salq	$4, %rcx
	.p2align 4,,10
	.p2align 3
.L465:
	movdqu	(%rdx,%rax), %xmm2
	movups	%xmm2, 0(%rbp,%rax)
	addq	$16, %rax
	cmpq	%rax, %rcx
	jne	.L465
	movl	%r9d, %eax
	andl	$-4, %eax
	testb	$3, %r9b
	je	.L463
	movl	%eax, %esi
	movl	(%rdx,%rsi,4), %edi
	leaq	0(,%rsi,4), %rcx
	movl	%edi, 0(%rbp,%rsi,4)
	leal	1(%rax), %esi
	cmpl	%r9d, %esi
	jge	.L463
	movl	4(%rdx,%rcx), %esi
	addl	$2, %eax
	movl	%esi, 4(%rbp,%rcx)
	cmpl	%r9d, %eax
	jge	.L463
	movl	8(%rdx,%rcx), %eax
	movl	%eax, 8(%rbp,%rcx)
.L463:
	movl	invarsuclevel(%rip), %eax
	xorl	%edx, %edx
	movq	invapplics(%rip), %xmm0
	pinsrq	$1, invsuccesses(%rip), %xmm0
	cmpl	$2000000002, %eax
	cmove	%edx, %eax
	movq	stats(%rip), %rdx
	movl	%eax, 80(%rdx)
	movups	%xmm0, 64(%rdx)
.L461:
	cmpl	$319, %r9d
	jg	.L616
.L470:
	movq	dispatch+80(%rip), %rax
	testq	%rax, %rax
	je	.L472
	movq	%rbx, %r9
	movq	%rbp, %r8
	movl	$canong, %ecx
	movl	$g, %esi
	movl	n(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 152
	movl	m(%rip), %edx
	pushq	%rdx
	.cfi_def_cfa_offset 160
	movq	%r15, %rdx
	pushq	stats(%rip)
	.cfi_def_cfa_offset 168
	pushq	%r14
	.cfi_def_cfa_offset 176
	movq	56(%rsp), %rdi
	call	*%rax
	addq	$32, %rsp
	.cfi_def_cfa_offset 144
.L472:
	movl	doschreier(%rip), %eax
	testl	%eax, %eax
	je	.L365
	movl	$gens, %esi
	movl	$gp, %edi
.ifdef .Lt3_sparse	# the sparse ELF (build.sh: as --defsym .Lt3_sparse=1)
	call	0x40d7f0	# track 4's sparse freeschreier (schreier.o; unreachable, track4/STATUS.md)
.else
	call	0x409980	# track 4's freeschreier (schreier.o; unreachable, track4/STATUS.md)
.endif
	cmpl	$319, n(%rip)
	jle	.L365
.ifdef .Lt3_sparse	# the sparse ELF (build.sh: as --defsym .Lt3_sparse=1)
	call	0x410880	# track 4's sparse schreier_freedyn (schreier.o; unreachable, track4/STATUS.md)
.else
	call	0x40ca10	# track 4's schreier_freedyn (schreier.o; unreachable, track4/STATUS.md)
.endif
	jmp	.L365
	.p2align 4,,10
	.p2align 3
.L594:
	movq	stderr(%rip), %rdi
	movl	%esi, %ecx
	movl	$31250001, %edx
	xorl	%eax, %eax
	movl	$2, 20(%r12)
	addq	$88, %rsp
	.cfi_remember_state
	.cfi_def_cfa_offset 56
	movl	$.LC19, %esi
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
	jmp	fprintf
	.p2align 4,,10
	.p2align 3
.L607:
	.cfi_restore_state
	movl	88(%r14), %edx
	jmp	.L407
	.p2align 4,,10
	.p2align 3
.L608:
	movl	(%r14), %r11d
	testl	%r11d, %r11d
	je	.L410
	negl	%eax
	movl	%eax, mininvarlevel(%rip)
	testl	%edx, %edx
	jns	.L411
	negl	%edx
	jmp	.L411
	.p2align 4,,10
	.p2align 3
.L606:
	movl	60(%rsp), %edx
	movl	56(%rsp), %esi
	movl	$29300, %ecx
	movl	$64, %edi
.ifdef .Lt3_sparse	# the sparse ELF (build.sh: as --defsym .Lt3_sparse=1)
	call	0x410820	# track 4's sparse schreier_check (schreier.o; unreachable, track4/STATUS.md)
.else
	call	0x40c9b0	# track 4's schreier_check (schreier.o; unreachable, track4/STATUS.md)
.endif
	movl	digraph(%rip), %eax
	movl	getcanon(%rip), %ecx
	jmp	.L406
	.p2align 4,,10
	.p2align 3
.L595:
	movq	24(%rsp), %rax
	movq	%rax, g(%rip)
.L376:
	movq	%r15, canong(%rip)
	jmp	.L380
	.p2align 4,,10
	.p2align 3
.L414:
	movl	$0, (%rsi)
	testl	%eax, %eax
	jle	.L475
	movl	%r8d, %edx
	movq	%rbx, %rax
	xorl	%r12d, %r12d
	leaq	(%rbx,%rdx,4), %rdx
	jmp	.L429
	.p2align 4,,10
	.p2align 3
.L617:
	movl	$2000000002, (%rax)
.L428:
	addq	$4, %rax
	cmpq	%rax, %rdx
	je	.L426
.L429:
	movl	(%rax), %r9d
	testl	%r9d, %r9d
	jne	.L617
	addl	$1, %r12d
	jmp	.L428
.L475:
	xorl	%r12d, %r12d
	.p2align 4,,10
	.p2align 3
.L426:
	movl	m(%rip), %r9d
	testq	%r13, %r13
	je	.L430
	testl	%r9d, %r9d
	jle	.L425
	movq	active(%rip), %rdx
	leaq	8(%r13), %rax
	cmpq	%rax, %rdx
	je	.L437
	leal	-1(%r9), %eax
	cmpl	$2, %eax
	jbe	.L437
	movl	%r9d, %ecx
	xorl	%eax, %eax
	shrl	%ecx
	salq	$4, %rcx
	.p2align 4,,10
	.p2align 3
.L438:
	movdqu	0(%r13,%rax), %xmm2
	movups	%xmm2, (%rdx,%rax)
	addq	$16, %rax
	cmpq	%rax, %rcx
	jne	.L438
	movl	%r9d, %eax
	andl	$-2, %eax
	testb	$1, %r9b
	je	.L425
	movq	0(%r13,%rax,8), %rcx
	movq	%rcx, (%rdx,%rax,8)
	jmp	.L425
	.p2align 4,,10
	.p2align 3
.L443:
	movq	stats(%rip), %rdx
	movl	%eax, 20(%rdx)
	jmp	.L365
	.p2align 4,,10
	.p2align 3
.L613:
	movq	defltwork(%rip), %rax
	movq	%rax, 48(%rsp)
	jmp	.L459
	.p2align 4,,10
	.p2align 3
.L442:
	movq	24(%rsp), %rax
	movq	%rax, g(%rip)
.L446:
	movq	%r15, canong(%rip)
	jmp	.L447
	.p2align 4,,10
	.p2align 3
.L410:
	movl	%eax, mininvarlevel(%rip)
	jmp	.L411
.L437:
	movl	%r9d, %esi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L440:
	movq	0(%r13,%rax,8), %rcx
	movq	%rcx, (%rdx,%rax,8)
	addq	$1, %rax
	cmpq	%rax, %rsi
	jne	.L440
	jmp	.L425
	.p2align 4,,10
	.p2align 3
.L609:
	movl	(%r14), %r10d
	testl	%r10d, %r10d
	je	.L411
	negl	%edx
	jmp	.L411
	.p2align 4,,10
	.p2align 3
.L614:
	movq	stats(%rip), %rax
	movl	n(%rip), %r9d
	movl	$4, 20(%rax)
	jmp	.L461
	.p2align 4,,10
	.p2align 3
.L612:
	movl	%r8d, %edx
	movl	$gens, %esi
	movl	$gp, %edi
.ifdef .Lt3_sparse	# the sparse ELF (build.sh: as --defsym .Lt3_sparse=1)
	call	0x40e640	# track 4's sparse newgroup (schreier.o; unreachable, track4/STATUS.md)
.else
	call	0x40a7d0	# track 4's newgroup (schreier.o; unreachable, track4/STATUS.md)
.endif
	movl	n(%rip), %r8d
	jmp	.L448
	.p2align 4,,10
	.p2align 3
.L616:
	call	nautil_freedyn
	movq	dispatch+56(%rip), %rax
	testq	%rax, %rax
	je	.L471
	call	*%rax
.L471:
	call	nauty_freedyn
	jmp	.L470
	.p2align 4,,10
	.p2align 3
.L597:
	movq	defltwork(%rip), %rdi
	movq	%rax, 8(%rsp)
	call	free
	movq	8(%rsp), %rax
	jmp	.L385
	.p2align 4,,10
	.p2align 3
.L598:
	movq	fixedpts(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L387
	.p2align 4,,10
	.p2align 3
.L602:
	movq	canonlab(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L396
	.p2align 4,,10
	.p2align 3
.L603:
	movq	firstcode(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L398
	.p2align 4,,10
	.p2align 3
.L604:
	movq	canoncode(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L400
	.p2align 4,,10
	.p2align 3
.L605:
	movq	firsttc(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L402
	.p2align 4,,10
	.p2align 3
.L599:
	movq	active(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L390
	.p2align 4,,10
	.p2align 3
.L600:
	movq	workperm(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L392
	.p2align 4,,10
	.p2align 3
.L601:
	movq	firstlab(%rip), %rdi
	movq	%rdx, 8(%rsp)
	call	free
	movq	8(%rsp), %rdx
	jmp	.L394
	.p2align 4,,10
	.p2align 3
.L430:
	movq	active(%rip), %r13
	movslq	%r9d, %rdx
	salq	$3, %rdx
	leaq	0(%r13,%rdx), %rdi
	cmpq	%rdi, %r13
	jnb	.L434
	subq	%rdx, %rdi
	xorl	%esi, %esi
	movl	%r9d, 40(%rsp)
	movl	%r8d, 16(%rsp)
	movl	%ecx, 8(%rsp)
	call	memset
	movl	8(%rsp), %ecx
	movl	16(%rsp), %r8d
	movl	40(%rsp), %r9d
.L434:
	movabsq	$-9223372036854775808, %rdx
	testl	%r8d, %r8d
	jle	.L425
	.p2align 4,,10
	.p2align 3
.L433:
	movl	%ecx, %eax
	sarl	$6, %eax
	cltq
	orq	%rdx, 0(%r13,%rax,8)
	movslq	%ecx, %rax
	movl	(%rbx,%rax,4), %edi
	testl	%edi, %edi
	je	.L435
	leal	1(%rcx), %eax
	cltq
	.p2align 4,,10
	.p2align 3
.L436:
	movl	%eax, %ecx
	addq	$1, %rax
	movl	-4(%rbx,%rax,4), %esi
	testl	%esi, %esi
	jne	.L436
.L435:
	addl	$1, %ecx
	cmpl	%r8d, %ecx
	jge	.L425
	movl	%ecx, %eax
	andl	$63, %eax
	movq	bit(,%rax,8), %rdx
	jmp	.L433
	.p2align 4,,10
	.p2align 3
.L615:
	movq	stats(%rip), %rax
	movl	$5, 20(%rax)
	jmp	.L461
.L418:
	movl	%r8d, %edx
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L423:
	movl	%eax, 0(%rbp,%rax,4)
	movl	$2000000002, (%rbx,%rax,4)
	addq	$1, %rax
	cmpq	%rax, %rdx
	jne	.L423
	jmp	.L421
.L477:
	xorl	%eax, %eax
	jmp	.L452
.L610:
	movl	$46, %edx
	movl	$1, %esi
	movl	$.LC24, %edi
	movl	$3, 20(%r12)
	movq	stderr(%rip), %rcx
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
	jmp	fwrite
.L464:
	.cfi_restore_state
	movl	%r9d, %esi
	xorl	%eax, %eax
	.p2align 4,,10
	.p2align 3
.L467:
	movl	(%rdx,%rax,4), %ecx
	movl	%ecx, 0(%rbp,%rax,4)
	addq	$1, %rax
	cmpq	%rax, %rsi
	jne	.L467
	jmp	.L463
.L388:
	movl	$.LC23, %edi
	call	alloc_error
.L593:
	movl	$31, %edx
	movl	$1, %esi
	movl	$.LC16, %edi
	movq	stderr(%rip), %rcx
	call	fwrite
	movl	$.LC17, %edi
	movl	$28, %edx
	movq	stderr(%rip), %rcx
	movl	$1, %esi
	call	fwrite
	movl	$1, %edi
	call	exit
.L596:
	movq	24(%rsp), %rsi
	movq	%rsi, g(%rip)
	jmp	.L379
.L611:
	movq	24(%rsp), %rsi
	movq	%rsi, g(%rip)
	jmp	.L445
	.cfi_endproc
.LFE22:
	.size	nauty, .-nauty
	.local	gens
	.comm	gens,8,8
	.local	gp
	.comm	gp,8,8
	.local	fmptr
	.comm	fmptr,8,8
	.local	worktop
	.comm	worktop,8,8
	.local	workspace
	.comm	workspace,8,8
	.local	alloc_m
	.comm	alloc_m,4,4
	.local	tcnode0
	.comm	tcnode0,16,16
	.local	active_sz
	.comm	active_sz,8,8
	.local	active
	.comm	active,8,8
	.local	firsttc_sz
	.comm	firsttc_sz,8,8
	.local	firsttc
	.comm	firsttc,8,8
	.local	canoncode_sz
	.comm	canoncode_sz,8,8
	.local	canoncode
	.comm	canoncode,8,8
	.local	firstcode_sz
	.comm	firstcode_sz,8,8
	.local	firstcode
	.comm	firstcode,8,8
	.local	canonlab_sz
	.comm	canonlab_sz,8,8
	.local	canonlab
	.comm	canonlab,8,8
	.local	firstlab_sz
	.comm	firstlab_sz,8,8
	.local	firstlab
	.comm	firstlab,8,8
	.local	fixedpts_sz
	.comm	fixedpts_sz,8,8
	.local	fixedpts
	.comm	fixedpts,8,8
	.local	workperm_sz
	.comm	workperm_sz,8,8
	.local	workperm
	.comm	workperm,8,8
	.local	defltwork_sz
	.comm	defltwork_sz,8,8
	.local	defltwork
	.comm	defltwork,8,8
	.local	needshortprune
	.comm	needshortprune,4,4
	.local	cosetindex
	.comm	cosetindex,4,4
	.local	stabvertex
	.comm	stabvertex,4,4
	.local	canonlevel
	.comm	canonlevel,4,4
	.local	samerows
	.comm	samerows,4,4
	.local	comp_canon
	.comm	comp_canon,4,4
	.local	eqlev_canon
	.comm	eqlev_canon,4,4
	.local	eqlev_first
	.comm	eqlev_first,4,4
	.local	allsamelevel
	.comm	allsamelevel,4,4
	.local	noncheaplevel
	.comm	noncheaplevel,4,4
	.local	gca_canon
	.comm	gca_canon,4,4
	.local	gca_first
	.comm	gca_first,4,4
	.local	invarsuclevel
	.comm	invarsuclevel,4,4
	.local	invsuccesses
	.comm	invsuccesses,8,8
	.local	invapplics
	.comm	invapplics,8,8
	.local	stats
	.comm	stats,8,8
	.local	orbits
	.comm	orbits,8,8
	.local	canong
	.comm	canong,8,8
	.local	g
	.comm	g,8,8
	.local	n
	.comm	n,4,4
	.local	m
	.comm	m,4,4
	.local	dispatch
	.comm	dispatch,88,32
	.local	outfile
	.comm	outfile,8,8
	.local	invarproc
	.comm	invarproc,8,8
	.local	usercanonproc
	.comm	usercanonproc,8,8
	.local	userlevelproc
	.comm	userlevelproc,8,8
	.local	userautomproc
	.comm	userautomproc,8,8
	.local	usernodeproc
	.comm	usernodeproc,8,8
	.local	invararg
	.comm	invararg,4,4
	.local	maxinvarlevel
	.comm	maxinvarlevel,4,4
	.local	mininvarlevel
	.comm	mininvarlevel,4,4
	.local	tc_level
	.comm	tc_level,4,4
	.local	linelength
	.comm	linelength,4,4
	.local	doschreier
	.comm	doschreier,4,4
	.local	cartesian
	.comm	cartesian,4,4
	.local	domarkers
	.comm	domarkers,4,4
	.local	writeautoms
	.comm	writeautoms,4,4
	.local	digraph
	.comm	digraph,4,4
	.local	getcanon
	.comm	getcanon,4,4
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
	.section	.rodata.cst8,"aM",@progbits,8
	.align 8
.LC11:
	.long	536870912
	.long	1107468383
	.section	.rodata.cst16,"aM",@progbits,16
	.align 16
.LC15:
	.long	0
	.long	1
	.long	2
	.long	3
	.section	.rodata.cst8
	.align 8
.LC21:
	.long	0
	.long	1072693248
	.section	.rodata.cst16
	.align 16
.LC22:
	.quad	1
	.quad	0
	.align 16
.LC25:
	.long	4
	.long	4
	.long	4
	.long	4
	.align 16
.LC26:
	.long	2000000002
	.long	2000000002
	.long	2000000002
	.long	2000000002
	.ident	"GCC: (GNU) 11.5.0 20240719 (Red Hat 11.5.0-5)"
	.section	.note.GNU-stack,"",@progbits
