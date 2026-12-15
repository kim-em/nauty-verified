.text
/* cheapautom(ptn = rdi, level = esi, digraph = edx, n = ecx) -> eax.
   Precondition (n > 0): ptn[n-1] <= level. Reads ptn[0..n) only; writes nothing.
   Result: 0 if digraph != 0; else 0 iff some nontrivial cell, at its end, has
   excess > nnt+1 && excess > 4, where excess = vertices so far - cells so far
   and nnt = nontrivial cells so far; else 1 (same as nausparse.c's cheapautom_sg). */
	.globl	cheapautom
	.type	cheapautom, @function
cheapautom:
	testl	%edx, %edx
	jne	.Lca_false
	movl	$1, %eax
	testl	%ecx, %ecx
	jle	.Lca_ret
	movl	%ecx, %ecx		/* n, zero-extended */
	xorl	%eax, %eax		/* i */
	xorl	%r8d, %r8d		/* excess */
	xorl	%r9d, %r9d		/* nnt */
.Lca_sing:
	leaq	4(%rax), %rdx
	cmpq	%rcx, %rdx
	ja	.Lca_tail
	cmpl	%esi, (%rdi,%rax,4)
	jg	.Lca_nt
	cmpl	%esi, 4(%rdi,%rax,4)
	jg	.Lca_nt1
	cmpl	%esi, 8(%rdi,%rax,4)
	jg	.Lca_nt2
	cmpl	%esi, 12(%rdi,%rax,4)
	jg	.Lca_nt3
	movq	%rdx, %rax
	cmpq	%rcx, %rax
	jne	.Lca_sing
	movl	$1, %eax
	ret
.Lca_tail:				/* fewer than 4 left: i < n */
	cmpl	%esi, (%rdi,%rax,4)
	jg	.Lca_nt
	incq	%rax
	cmpq	%rcx, %rax
	jne	.Lca_tail
	movl	$1, %eax
	ret
.Lca_nt3:
	incq	%rax
.Lca_nt2:
	incq	%rax
.Lca_nt1:
	incq	%rax
.Lca_nt:				/* ptn[i] > level: a nontrivial cell starts at i */
	movq	%rax, %rdx		/* start */
.Lca_in:
	incq	%rax
	cmpl	%esi, (%rdi,%rax,4)
	jg	.Lca_in
	addl	%eax, %r8d		/* excess += end - start (= size - 1) */
	subl	%edx, %r8d
	incl	%r9d
	movl	%r8d, %edx
	subl	%r9d, %edx
	cmpl	$1, %edx		/* excess - nnt > 1 */
	jle	.Lca_ok
	cmpl	$4, %r8d
	jg	.Lca_false
.Lca_ok:
	incq	%rax
	cmpq	%rcx, %rax
	jne	.Lca_sing
	movl	$1, %eax
	ret
.Lca_false:
	xorl	%eax, %eax
.Lca_ret:
	ret
	.size	cheapautom, .-cheapautom
