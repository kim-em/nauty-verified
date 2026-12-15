.text
/* isautom_sg_core(a = rdi) -> eax, with
     struct nv_iasg { size_t *v; int *d,*e,*p; short *mark; size_t marksz; int digraph,n; int val; }
     offsets             0       8  16 24     32           40              48     52    56
   isautom_sg's loop (nausparse.c) with vmark1 = mark, vmark1_sz = marksz, vmark1_val = val:
   writes mark[] exactly as the C does and stores the final vmark1_val in a->val.
   Precondition: as the C (p[0..n) in [0,n), n <= marksz, edges e[v[i]..v[i]+d[i]) in [0,n)). */
	.globl	isautom_sg_core
	.type	isautom_sg_core, @function
isautom_sg_core:
	vmovq	%rbx, %xmm0
	vmovq	%rbp, %xmm1
	vmovq	%r12, %xmm2
	vmovq	%r13, %xmm3
	vmovq	%r14, %xmm4
	vmovq	%r15, %xmm5
	vmovq	%rdi, %xmm6		/* a */
	movq	(%rdi), %r8		/* v */
	movq	8(%rdi), %r9		/* d */
	movq	16(%rdi), %r10		/* e */
	movq	24(%rdi), %r11		/* p */
	movq	32(%rdi), %rbx		/* mark */
	movl	48(%rdi), %r12d		/* digraph */
	movl	52(%rdi), %ebp		/* n */
	movl	56(%rdi), %r13d		/* val (an int holding vmark1_val) */
	movl	$1, %eax		/* result if the loop completes */
	testl	%ebp, %ebp
	jle	.Lia_done
	xorl	%r15d, %r15d		/* i */
.Lia_outer:
	movslq	(%r11,%r15,4), %rax	/* pi */
	cmpq	%r15, %rax
	jne	.Lia_move
	testl	%r12d, %r12d
	je	.Lia_next
.Lia_move:
	movl	(%r9,%r15,4), %ecx	/* di */
	cmpl	(%r9,%rax,4), %ecx
	jne	.Lia_false
	cmpl	$32000, %r13d		/* RESETMARKS1 */
	jge	.Lia_reset
	incl	%r13d
.Lia_reset_done:
	testl	%ecx, %ecx
	jle	.Lia_next
	movq	(%r8,%r15,8), %rdx
	leaq	(%r10,%rdx,4), %rdx	/* e + v[i] */
	movq	(%r8,%rax,8), %rsi
	leaq	(%r10,%rsi,4), %rsi	/* e + v[pi] */
	movl	%ecx, %r14d
	testq	$1, %rcx
	je	.Lia_mark2
	movslq	(%rdx), %rdi		/* odd degree: one mark first */
	movslq	(%r11,%rdi,4), %rdi
	movw	%r13w, (%rbx,%rdi,2)
	addq	$4, %rdx
	decl	%ecx
	je	.Lia_marked
.Lia_mark2:				/* ecx even, > 0 */
	movslq	(%rdx), %rdi
	movslq	4(%rdx), %rax
	movslq	(%r11,%rdi,4), %rdi
	movslq	(%r11,%rax,4), %rax
	movw	%r13w, (%rbx,%rdi,2)
	movw	%r13w, (%rbx,%rax,2)
	addq	$8, %rdx
	subl	$2, %ecx
	jne	.Lia_mark2
.Lia_marked:
	testq	$1, %r14
	je	.Lia_test2
	movslq	(%rsi), %rdi
	cmpw	%r13w, (%rbx,%rdi,2)
	jne	.Lia_false
	addq	$4, %rsi
	decl	%r14d
	je	.Lia_next
.Lia_test2:
	movslq	(%rsi), %rdi
	movslq	4(%rsi), %rax
	cmpw	%r13w, (%rbx,%rdi,2)
	jne	.Lia_false
	cmpw	%r13w, (%rbx,%rax,2)
	jne	.Lia_false
	addq	$8, %rsi
	subl	$2, %r14d
	jne	.Lia_test2
.Lia_next:
	incq	%r15
	cmpq	%rbp, %r15
	jne	.Lia_outer
	movl	$1, %eax
	jmp	.Lia_done
.Lia_reset:				/* clear mark[0..marksz), val = 1 */
	vmovq	%xmm6, %rdx
	movq	40(%rdx), %rdx		/* marksz */
	xorl	%esi, %esi
	testq	%rdx, %rdx
	je	.Lia_reset_end
.Lia_clear:
	movw	%si, -2(%rbx,%rdx,2)
	decq	%rdx
	jne	.Lia_clear
.Lia_reset_end:
	movl	$1, %r13d
	jmp	.Lia_reset_done
.Lia_false:
	xorl	%eax, %eax
.Lia_done:
	vmovq	%xmm6, %rdi
	movl	%r13d, 56(%rdi)
	vmovq	%xmm0, %rbx
	vmovq	%xmm1, %rbp
	vmovq	%xmm2, %r12
	vmovq	%xmm3, %r13
	vmovq	%xmm4, %r14
	vmovq	%xmm5, %r15
	ret
	.size	isautom_sg_core, .-isautom_sg_core
