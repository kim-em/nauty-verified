/* Track 3's own routines for the sparse ELF, in its free region: the code track 4's sparse
   schreier.o and naurng.o had at 0x40d730..0x410c85 (never reached: doschreier = 0, see
   track4/STATUS.md's sparse ledger). The region is filled up to 0x410c85 so that the code
   segment, and with it every file offset of the ELF, stays track 4's sparse layout.

   Sparse iteration 1: t3s_targetcell (0x40d730), the targetcell slot of dispatch_sparse.
   Design and reference C: track3/lead/sp-iter1-design.md.
   Sparse iteration 2: t3s_sortints, the callee of refine_sg's two `call sortints`.
   Design and reference C: track3/lead/sp-iter2-design.md.
   Sparse iteration 3: t3s_nv_read and t3s_nv_write, the callees of main's and emit_generator's
   `call nv_read`/`call nv_write`. Design and reference C: track3/lead/sp-iter3-design.md. */
	.text
	.p2align 4
/* t3s_targetcell(g, lab, ptn, level, tc_level, digraph, hint, m, n): nausparse.c's
   targetcell_sg with bestcell_sg rewritten (track 2's bestcell_sg_core: a stack of the hit
   cells instead of a second neighbour pass, the stop once maxcnt >= nnt, the skip of a cell
   whose first vertex has degree <= maxcnt, and the run count of consecutive hits of one cell).
   rdi g, rsi lab, rdx ptn, ecx level, r8d tc_level, r9d digraph (ignored), 8(%rsp) hint,
   16(%rsp) m (unused), 24(%rsp) n. Statics (absolute): work4_sz 0x4343c0, work4 0x4343c8,
   work3_sz 0x4343d0, work3 0x4343d8, work2_sz 0x4343e0, work2 0x4343e8, work1_sz 0x4343f0,
   work1 0x4343f8. Stack: six pushes (48 bytes below the return address). */
	.globl t3s_targetcell
	.type t3s_targetcell,@function
t3s_targetcell:
	/* G: the guard: (size_t)n <= work1_sz .. work4_sz, else the old targetcell_sg, which
	   allocates them (only rax and the flags are written before the jump). */
	movslq	24(%rsp), %rax		/* n */
	cmpq	0x4343f0, %rax		/* work1_sz */
	ja	.Lsc_old
	cmpq	0x4343e0, %rax		/* work2_sz */
	ja	.Lsc_old
	cmpq	0x4343d0, %rax		/* work3_sz */
	ja	.Lsc_old
	cmpq	0x4343c0, %rax		/* work4_sz */
	ja	.Lsc_old
	/* H: if (hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level))
	   return hint.  r9 hint (sign-extended). */
	movslq	8(%rsp), %r9
	testq	%r9, %r9
	js	.Lsc_H_no
	cmpl	%ecx, (%rdx,%r9,4)
	jle	.Lsc_H_no
	testq	%r9, %r9
	je	.Lsc_H_yes
	cmpl	%ecx, -4(%rdx,%r9,4)
	jg	.Lsc_H_no
.Lsc_H_yes:
	movq	%r9, %rax
	ret
.Lsc_H_no:
	cmpl	%r8d, %ecx		/* level <= tc_level: bestcell */
	jle	.Lsc_B
	/* F: for (i = 0; i < n && ptn[i] <= level; ++i) {} return i == n ? 0 : i; */
	xorl	%r9d, %r9d		/* i = 0 */
.Lsc_F:					/* loop head: r9 i <= n, ptn[0 .. i) <= level */
	cmpq	%rax, %r9
	jge	.Lsc_F_none		/* i == n */
	cmpl	%ecx, (%rdx,%r9,4)
	jg	.Lsc_F_found
	incq	%r9
	jmp	.Lsc_F
.Lsc_F_none:
	xorl	%eax, %eax
	ret
.Lsc_F_found:
	movq	%r9, %rax
	ret

.Lsc_B:
	/* B: bestcell_sg. Prologue: six pushes. */
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	movq	%rsi, %rbp		/* rbp lab */
	movq	%rdx, %r9		/* r9 ptn */
	movl	%ecx, %esi		/* esi level */
	movq	%rax, %rcx		/* rcx n (> 0) */
	movq	0x4343f8, %r10		/* r10 START = work1 */
	movq	0x4343e8, %r8		/* r8 NNTCELL = work2 */
	movq	0x4343c8, %r13		/* r13 FIRST = work4 */
	movq	%rcx, %r11
	shrq	$1, %r11
	leaq	(%r10,%r11,4), %r11	/* r11 SIZE = work1 + n/2 */
	/* S: the scan. i = nnt = 0; do { if (ptn[i] > level) { START[nnt] = i;
	   FIRST[nnt] = lab[i]; j = i; do NNTCELL[lab[j]] = nnt; while (ptn[j++] > level);
	   SIZE[nnt] = j - i; ++nnt; i = j; } else { NNTCELL[lab[i]] = n; ++i; } }
	   while (i < n); */
	xorl	%eax, %eax		/* rax i */
	xorl	%r12d, %r12d		/* r12 nnt */
.Lsc_S:					/* loop head: rax i < n, r12 nnt */
	cmpl	%esi, (%r9,%rax,4)
	jg	.Lsc_cell
	movslq	(%rbp,%rax,4), %rdx
	movl	%ecx, (%r8,%rdx,4)	/* NNTCELL[lab[i]] = n */
	incq	%rax
	cmpq	%rcx, %rax
	jl	.Lsc_S
	jmp	.Lsc_scanned
.Lsc_cell:
	movl	%eax, (%r10,%r12,4)	/* START[nnt] = i */
	movq	%rax, %rbx		/* rbx i */
	movl	(%rbp,%rax,4), %edx
	movl	%edx, (%r13,%r12,4)	/* FIRST[nnt] = lab[i] */
.Lsc_fill:				/* loop head: rax j, rbx i <= j, ptn[i .. j) > level */
	movslq	(%rbp,%rax,4), %rdx
	movl	%r12d, (%r8,%rdx,4)	/* NNTCELL[lab[j]] = nnt */
	incq	%rax
	cmpl	%esi, -4(%r9,%rax,4)
	jg	.Lsc_fill
	movl	%eax, %edx
	subl	%ebx, %edx
	movl	%edx, (%r11,%r12,4)	/* SIZE[nnt] = j - i */
	incq	%r12
	cmpq	%rcx, %rax
	jl	.Lsc_S
.Lsc_scanned:
	testq	%r12, %r12
	jne	.Lsc_cells
	movq	%rcx, %rax		/* no nonsingleton cell: return n */
	jmp	.Lsc_ret
.Lsc_cells:
	/* Z: HITS[i] = 0 for i < nnt. */
	movq	0x4343d8, %r9		/* r9 HITS = work3 */
	xorl	%eax, %eax
.Lsc_Z:					/* loop head: rax i < nnt */
	movl	$0, (%r9,%rax,4)
	incq	%rax
	cmpq	%r12, %rax
	jl	.Lsc_Z
	movq	%rcx, %r10
	shrq	$1, %r10
	leaq	(%r9,%r10,4), %r10	/* r10 STACK = work3 + n/2 */
	xorl	%r13d, %r13d		/* r13 i = 0 */
	movq	$-1, %r14		/* r14 maxcnt = -1 */
	xorl	%r15d, %r15d		/* r15 best = 0 */
	/* C: the cells. rdi g, rcx n, r8 NNTCELL, r9 HITS, r10 STACK, r12 nnt, r13 i,
	   r14 maxcnt, r15 best (64-bit; maxcnt sign-extended). */
.Lsc_C:					/* loop head: r13 i < nnt */
	cmpq	%r12, %r14
	jge	.Lsc_best		/* maxcnt >= nnt: no later count can be greater */
	movq	0x4343c8, %rax
	movslq	(%rax,%r13,4), %rax	/* k = FIRST[i] */
	movq	24(%rdi), %rdx
	movslq	(%rdx,%rax,4), %rdx	/* di = d[k] */
	cmpq	%r14, %rdx
	jle	.Lsc_Cnext		/* di <= maxcnt: count <= di cannot be greater */
	movq	8(%rdi), %rsi
	movq	(%rsi,%rax,8), %rsi	/* vi = v[k] */
	movq	32(%rdi), %rax
	leaq	(%rax,%rsi,4), %rsi	/* rsi ep = e + vi */
	xorl	%ebx, %ebx		/* rbx hc = 0 */
	testq	%rdx, %rdx
	jle	.Lsc_K0
	/* N0: until the first nonsingleton neighbour (HITS is 0 on the cells: it is pushed). */
.Lsc_N0:				/* loop head: rsi ep, rdx di > 0, hc = 0 */
	movslq	(%rsi), %rax
	addq	$4, %rsi
	movslq	(%r8,%rax,4), %rax	/* c = NNTCELL[*ep++] */
	cmpq	%rcx, %rax
	jne	.Lsc_first
	decq	%rdx
	jg	.Lsc_N0
	jmp	.Lsc_K0
.Lsc_first:
	movl	%eax, (%r10)		/* STACK[0] = c */
	movl	$1, %ebx		/* hc = 1 */
	movq	%rax, %rbp		/* cur = c */
	movl	$1, %r11d		/* run = 1 */
	decq	%rdx
	jle	.Lsc_flush
	/* N: rsi ep, rdx di > 0, rbx hc, rbp cur, r11d run: the C's HITS[x] is
	   HITS[x] + (x == cur ? run : 0). */
.Lsc_N:					/* loop head */
	movslq	(%rsi), %rax
	addq	$4, %rsi
	movslq	(%r8,%rax,4), %rax	/* c = NNTCELL[*ep++] */
	cmpq	%rcx, %rax
	je	.Lsc_Nnext		/* a singleton */
	cmpq	%rbp, %rax
	jne	.Lsc_new
	incl	%r11d			/* ++run */
.Lsc_Nnext:
	decq	%rdx
	jg	.Lsc_N
	jmp	.Lsc_flush
.Lsc_new:				/* a hit of a cell c != cur */
	addl	%r11d, (%r9,%rbp,4)	/* HITS[cur] += run */
	movq	%rax, %rbp		/* cur = c */
	movl	$1, %r11d		/* run = 1 */
	cmpl	$0, (%r9,%rax,4)
	jne	.Lsc_Nnext
	movl	%eax, (%r10,%rbx,4)	/* STACK[hc++] = c */
	incq	%rbx
	jmp	.Lsc_Nnext
.Lsc_flush:
	addl	%r11d, (%r9,%rbp,4)	/* HITS[cur] += run */
.Lsc_K0:
	/* K: cnt = #{h < hc : HITS[STACK[h]] < SIZE[STACK[h]]}, clearing HITS. */
	xorl	%ebp, %ebp		/* rbp cnt = 0 */
	testq	%rbx, %rbx
	jle	.Lsc_cmp
	movq	0x4343f8, %r11
	movq	%rcx, %rax
	shrq	$1, %rax
	leaq	(%r11,%rax,4), %r11	/* r11 SIZE */
	xorl	%esi, %esi		/* rsi h = 0 */
.Lsc_K:					/* loop head: rsi h < hc, rbp cnt */
	movslq	(%r10,%rsi,4), %rax	/* c = STACK[h] */
	movl	(%r9,%rax,4), %edx
	cmpl	(%r11,%rax,4), %edx
	jge	.Lsc_full		/* HITS[c] >= SIZE[c] */
	incq	%rbp
.Lsc_full:
	movl	$0, (%r9,%rax,4)	/* HITS[c] = 0 */
	incq	%rsi
	cmpq	%rbx, %rsi
	jl	.Lsc_K
.Lsc_cmp:
	cmpq	%r14, %rbp
	jle	.Lsc_Cnext
	movq	%r13, %r15		/* best = i */
	movq	%rbp, %r14		/* maxcnt = cnt */
.Lsc_Cnext:
	incq	%r13
	cmpq	%r12, %r13
	jl	.Lsc_C
.Lsc_best:
	movq	0x4343f8, %rax
	movslq	(%rax,%r15,4), %rax	/* return START[best] */
.Lsc_ret:
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
.Lsc_old:				/* blocks too small: the old targetcell_sg allocates them */
	jmp	0x409610
	.size t3s_targetcell, .-t3s_targetcell

	.p2align 4
	/* padding after t3s_targetcell up to a 64-byte boundary, its own symbol (and chunk) so that
	   t3s_targetcell's chunk stays exactly as in iteration 1. Written as .nops, not .p2align 6:
	   an alignment directive would raise t3s.o's section alignment to 64 and move F's start
	   (0x40d730 is only 16-aligned). */
	.globl t3s_pad0
	.type t3s_pad0,@function
t3s_pad0:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad0, .-t3s_pad0

/* t3s_sortints(x = rdi, k = esi): SortintsC (nausparse.c's sortints, called by refine_sg's two
   `call` sites, redirected here by ARCHITECTURE amendment 2a). Design and reference C:
   track3/lead/sp-iter2-design.md.
   k <= 1: return. k = 2: a compare-exchange. k >= 3: min/max scan; a bitmap of the window
   [base, base + 64*W), base = min & -64, W = (max - base)/64 + 1 <= 64 words, kept in the
   512 bytes below rsp (inside SortintsC's 720-byte reservation; no rsp change, no calls);
   one bit set per element; then the words from the top down, each word's bits from the top
   down (bsr), written to x[k-1], x[k-2], ..., x[0]. A window wider than 64 words or a repeated
   value tail-jumps to the old sortints (0x408000) before x is written, with rdi, rsi and the
   stack as at entry. All index and value arithmetic is 64-bit on zero-extended values. */
	.globl t3s_sortints
	.type t3s_sortints,@function
t3s_sortints:
	cmpl	$2, %esi
	ja	.Lsi_big
	jb	.Lsi_ret		/* k <= 1 */
	movl	(%rdi), %eax		/* k = 2: a = x[0] */
	movl	4(%rdi), %edx		/* b = x[1] */
	cmpq	%rdx, %rax
	jbe	.Lsi_ret
	movl	%edx, (%rdi)
	movl	%eax, 4(%rdi)
.Lsi_ret:
	ret
.Lsi_big:
	movl	%esi, %r8d		/* r8 = k */
	movl	(%rdi), %eax		/* rax = lo = x[0] */
	movq	%rax, %rdx		/* rdx = hi = x[0] */
	movl	$1, %ecx		/* rcx = i */
.Lsi_mm:
	movl	(%rdi,%rcx,4), %r9d
	cmpq	%r9, %rax
	cmova	%r9, %rax
	cmpq	%r9, %rdx
	cmovb	%r9, %rdx
	addq	$1, %rcx
	cmpq	%r8, %rcx
	jb	.Lsi_mm
	andq	$-64, %rax		/* rax = base */
	subq	%rax, %rdx
	shrq	$6, %rdx		/* rdx = W - 1 */
	cmpq	$63, %rdx
	ja	.Lsi_old
	leaq	1(%rdx), %r10		/* r10 = W */
	xorl	%ecx, %ecx
.Lsi_z:
	movq	$0, -512(%rsp,%rcx,8)
	addq	$1, %rcx
	cmpq	%r10, %rcx
	jb	.Lsi_z
	xorl	%r11d, %r11d		/* r11 = i */
.Lsi_s:
	movl	(%rdi,%r11,4), %ecx
	subq	%rax, %rcx		/* rcx = x[i] - base < 64 W */
	movq	%rcx, %rdx
	shrq	$6, %rdx		/* rdx = word */
	movl	$1, %r9d
	shlq	%cl, %r9		/* r9 = 1 << (x[i] mod 64) */
	leaq	-512(%rsp,%rdx,8), %rcx	/* rcx = &B[word] (rcx is dead after the shl) */
	testq	%r9, (%rcx)
	jne	.Lsi_old		/* a repeated value */
	orq	%r9, (%rcx)
	addq	$1, %r11
	cmpq	%r8, %r11
	jb	.Lsi_s
	movq	%r10, %r8		/* r8 = W */
	xorl	%r11d, %r11d		/* r11 = output index */
	xorl	%edx, %edx		/* rdx = w */
	leaq	-1(%rax), %rsi		/* rsi = base + 64 w - 1 */
.Lsi_w:					/* XA: words bottom up, bits bottom up (popcnt), x[0] first */
	movq	-512(%rsp,%rdx,8), %r9	/* word w */
	testq	%r9, %r9
	je	.Lsi_wn
.Lsi_b:
	leaq	-1(%r9), %rcx
	movq	%r9, %r10
	xorq	%rcx, %r10		/* the bits up to the lowest set one */
	popcntq	%r10, %r10		/* its index + 1 */
	addq	%rsi, %r10
	movl	%r10d, (%rdi,%r11,4)
	addq	$1, %r11
	andq	%rcx, %r9		/* clear the lowest bit */
	jne	.Lsi_b
.Lsi_wn:
	addq	$64, %rsi
	addq	$1, %rdx
	cmpq	%r8, %rdx
	jb	.Lsi_w
	ret
.Lsi_old:
	jmp	0x408000
	.size t3s_sortints, .-t3s_sortints

	.globl t3s_pad1
	.type t3s_pad1,@function
t3s_pad1:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad1, .-t3s_pad1

/* t3s_nv_read(): NvRead's contract (freestanding.c's nv_read, called by main's four
   `call nv_read`, redirected here by ARCHITECTURE amendment 2a). Iteration-3 candidate IO1
   (unrolled, branchy, no loop): the fast path is one whitespace byte at p = inpos (the previous
   number's terminator), then 1..6 digits at p+1.., then a non-digit at p+i, i in 2..7, all inside
   the window [p, p+8) with p + 8 <= inlen (so every byte read is inside inbuf: inlen <= 65536).
   On it, inpos = p + i (a constant offset per exit, so the inpos store -> next call's load
   chain is one add) and rax = the digits' value (V = 10 V + d, at most 6 digits, no wrap).
   Every other case (p + 8 > inlen, c0 not whitespace, c1 not a digit (more whitespace, a sign,
   a bad byte), 7 or more digits) tail-jumps to the old nv_read (0x4016c0) before anything is
   written, with rsp and memory as at entry. Statics (absolute): inlen 0x414150, inpos 0x414158,
   inbuf 0x414160. No stack, no calls. rcx p, rax c0 / V, rdx c_i - 48. */
	.globl t3s_nv_read
	.type t3s_nv_read,@function
t3s_nv_read:
	movq	0x414158, %rcx		/* p = inpos */
	leaq	8(%rcx), %rax
	cmpq	0x414150, %rax
	ja	.Lr_old			/* p + 8 > inlen -> old */
	movzbl	0x414160(%rcx), %eax	/* c0 = inbuf[p] */
	cmpq	$10, %rax
	jne	.Lr_ws			/* not '\n': the other whitespace, else old */
.Lr_go:
	movzbl	0x414161(%rcx), %eax
	subq	$48, %rax		/* V = c1 - 48 */
	cmpq	$9, %rax
	ja	.Lr_old			/* c1 not a digit -> old */
	movzbl	0x414162(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e2			/* c2 not a digit: the terminator at p + 2 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x414163(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e3			/* c3 not a digit: the terminator at p + 3 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x414164(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e4			/* c4 not a digit: the terminator at p + 4 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x414165(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e5			/* c5 not a digit: the terminator at p + 5 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x414166(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e6			/* c6 not a digit: the terminator at p + 6 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x414167(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e7			/* c7 not a digit: the terminator at p + 7 */
	jmp	.Lr_old			/* 7 digits: no terminator in the window -> old */
.Lr_e2:
	addq	$2, %rcx
	movq	%rcx, 0x414158
	ret
.Lr_e3:
	addq	$3, %rcx
	movq	%rcx, 0x414158
	ret
.Lr_e4:
	addq	$4, %rcx
	movq	%rcx, 0x414158
	ret
.Lr_e5:
	addq	$5, %rcx
	movq	%rcx, 0x414158
	ret
.Lr_e6:
	addq	$6, %rcx
	movq	%rcx, 0x414158
	ret
.Lr_e7:
	addq	$7, %rcx
	movq	%rcx, 0x414158
	ret
.Lr_ws:
	cmpq	$32, %rax
	je	.Lr_go
	subq	$9, %rax
	cmpq	$4, %rax
	jbe	.Lr_go
.Lr_old:
	jmp	0x4016c0
	.size t3s_nv_read, .-t3s_nv_read

	.globl t3s_pad2
	.type t3s_pad2,@function
t3s_pad2:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad2, .-t3s_pad2

/* t3s_nv_write(x = rdi): NvWrite's contract (freestanding.c's nv_write, called by main's and
   emit_generator's `call nv_write`, redirected here by ARCHITECTURE amendment 2a). Design and
   reference C: track3/lead/sp-iter3-design.md.
   The fast path for 0 <= x <= 99999999 and outlen <= OUTCAP - 24 (no flush): the 8 decimal
   digits of x (with leading zeros) are formed in one register by multiplications (x = hi 10^4 +
   lo, then each half = h 100 + r, then each of those = t 10 + u), most significant digit in
   the low byte; the leading zeros are counted from the lowest set bit (bsr of y & -y); the
   digits, shifted down, are stored as one 8-byte word at outbuf + outlen, then '\n' after the
   last digit, and outlen is advanced. Every other x, or a full buffer, tail-jumps to the old
   nv_write (0x401410) before anything is written. Statics (absolute): outlen 0x424160, outbuf
   0x424180. No stack, no calls. rdi x, r8 L, rsi digits, rax rdx rcx temporaries. */
	.globl t3s_nv_write
	.type t3s_nv_write,@function
t3s_nv_write:
	movq	0x424160, %r8		/* L = outlen */
	cmpq	$9999, %rdi
	ja	.Lw_old			/* x < 0 or x >= 10^4 -> old */
	cmpq	$65528, %r8
	ja	.Lw_old			/* L + 8 > OUTCAP (maybe a flush) -> old */
	xorl	%eax, %eax
	cmpq	$1000, %rdi
	adcq	$0, %rax
	cmpq	$100, %rdi
	adcq	$0, %rax
	cmpq	$10, %rdi
	adcq	$0, %rax		/* z = [x<1000]+[x<100]+[x<10], leading zero digits of 4 */
	movl	$5, %edx
	subq	%rax, %rdx		/* k = ndig + 1 */
	addq	%r8, %rdx
	movq	%rdx, 0x424160		/* outlen = L + ndig + 1, early */
	imulq	$5243, %rdi, %rcx
	movq	%rdi, %rsi
	shlq	$16, %rsi		/* x << 16 */
	shrq	$19, %rcx		/* hi = x / 100 */
	imulq	$-6553599, %rcx, %rcx	/* hi (1 - 100 * 2^16) */
	addq	%rcx, %rsi		/* m = hi | (x - 100 hi) << 16: two 16-bit lanes < 100 */
	imulq	$103, %rsi, %rcx
	shrq	$10, %rcx
	andq	$0x000f000f, %rcx	/* t = m / 10 in each lane */
	imulq	$-2559, %rcx, %rcx	/* t (1 - 10 * 2^8) */
	shlq	$8, %rsi
	movabsq	$0x0a30303030, %rdx
	addq	%rdx, %rsi
	addq	%rcx, %rsi		/* t | (m - 10 t) << 8, plus '0' per digit and '\n' in byte 4 */
	leaq	0(,%rax,8), %rcx
	shrq	%cl, %rsi		/* the ndig digits, '\n', zero bytes */
	movq	%rsi, 0x424180(%r8)	/* outbuf[L .. L+8) */
	ret
.Lw_old:
	jmp	0x401410
	.size t3s_nv_write, .-t3s_nv_write

	.p2align 4
	.globl t3s_pad3
	.type t3s_pad3,@function
t3s_pad3:
	.nops 0x40dd00 - (0x40d730 + (. - t3s_targetcell)), 11
	.size t3s_pad3, .-t3s_pad3

/* t3s_cheapautom(ptn = rdi, level = esi, digraph = edx, n = ecx): cheapautom_sg's contract
   (dispatch_sparse's cheapautom slot). k = #{i : ptn[i] > level}, j = k - nnt (elements of a
   nontrivial cell after its first); the result is j <= 1 || k <= 4. Both only grow, so once
   j >= 2 and k >= 5 the result is FALSE. digraph != 0 or n <= 0 -> old cheapautom_sg. */
	.globl t3s_cheapautom
	.type t3s_cheapautom,@function
t3s_cheapautom:
	testl	%edx, %edx
	jne	.Lc_old
	testl	%ecx, %ecx
	jle	.Lc_old
	movslq	%ecx, %rcx		/* n */
	xorl	%eax, %eax		/* i */
	xorl	%r8d, %r8d		/* k */
	xorl	%r9d, %r9d		/* j */
.Lc_sing:
	cmpl	(%rdi,%rax,4), %esi
	jl	.Lc_nt			/* level < ptn[i]: a nontrivial cell starts at i */
	addq	$1, %rax
	cmpq	%rcx, %rax
	jb	.Lc_sing
	jmp	.Lc_fin
.Lc_nt:
	addl	$1, %r8d		/* k += 1 (cell start) */
.Lc_in:
	addq	$1, %rax
	cmpl	(%rdi,%rax,4), %esi
	jge	.Lc_end			/* ptn[i] <= level: i ends the cell */
	addl	$1, %r8d
	addl	$1, %r9d
	cmpl	$2, %r9d
	jb	.Lc_in
	cmpl	$5, %r8d
	jb	.Lc_in
	xorl	%eax, %eax		/* j >= 2 and k >= 5: FALSE */
	ret
.Lc_end:
	addq	$1, %rax
	cmpq	%rcx, %rax
	jb	.Lc_sing
.Lc_fin:
	movl	$1, %eax
	cmpl	$1, %r9d
	jbe	.Lc_ret
	cmpl	$4, %r8d
	jbe	.Lc_ret
	xorl	%eax, %eax
.Lc_ret:
	ret
.Lc_old:
	jmp	0x409530
	.size t3s_cheapautom, .-t3s_cheapautom

	.globl t3s_pad4
	.type t3s_pad4,@function
t3s_pad4:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad4, .-t3s_pad4

/* NT stand-in (measurement only): the rest of refine_sg's nontrivial count scan (nausparse.c
   960-982), entered from the retargeted `jg .L919` (0x40b255) at the outer head OH(q) (slot 0x10
   = 4q, r8 = hitcells), leaving at 0x40b25b in OX. Live in/out: r15 lab, r12 ptn, r11d level,
   r14 CELLSTART, r13d n, r10 vmark1, r9w stamp, rbx HITS, slot 0x18 HITCELL, r8 hitcells;
   slots 0x50/0x58/0x68 g->v, g->d, g->e. Clobbers rax rcx rdx rsi rdi rbp and flags. */
	.globl t3s_ntcount
	.type t3s_ntcount,@function
t3s_ntcount:
	jmp	t3s_ntc4		/* XA: the unrolled count lives before t3s_free */
	.size t3s_ntcount, .-t3s_ntcount

/* TS stand-in TPMC (measurement only; = TPMB with the scan unrolled x2, new-cell path out of line; = TP but MARK2 only for neighbours in nontrivial cells, and no CELLSTART rewrite for a cell that does not split): refine_sg's whole trivial pass (nausparse.c 862-950: RESETMARKS,
   the neighbour scan, sortints, the cell split) in F, under amendment 2b. Entries (in-place rel32
   retargets of refine_sg's jccs): t3s_tp963 <- jle .L963 (0x40af8b), t3s_tp887 <- the nine
   jge .L887 (0x40afb5..0x40b0d9), t3s_tp950 <- jle .L950 (0x40b149). tp963/tp887 are verbatim
   copies of gcc's .L963/.L887 (SegPick's 749-769); tp950 is SegTrivial's entry (directive 770,
   PassIn: rbp = 4 split, eax = vmark1_val, 0x28 = longcode, 0x40 = ACTIVE, r15 lab, r12 ptn,
   r11d level). Exits: PassEnd 0x40b4fa (rax = 0x8 = longcode), BotIn 0x40b505 (no neighbours:
   0x8 = MASH(lc,0), 0x28 unchanged), and the two RESETMARKS overflows to gcc's memset blocks
   0x40bc72 / 0x40bc33 with gcc's register state there (they continue in gcc's own pass).
   Loop state in registers: scan rax/rsi edge ptrs, rcx hitcells, r9 HITCELL, rdi vmark1, bx stamp1,
   r14 vmark2, r13w stamp2, rbp CELLSTART, r8d n; split rbx/rsi HITCELL cursor/end, r9 HITS,
   r10 longcode, rdi v1, rcx v2, rax j/v3, r8 k. */
	.globl t3s_pad5
	.type t3s_pad5,@function
t3s_pad5:
	.nops 0x40de80 - 0x40d730 - (. - t3s_targetcell), 11
	.size t3s_pad5, .-t3s_pad5
	.globl t3s_tp963
	.type t3s_tp963,@function
t3s_tp963:
	movq	%rbx, %rcx		/* .L963: rcx = &ACTIVE[0] */
	.globl t3s_tp887
t3s_tp887:
	movq	64(%rsp), %rbx		/* .L887: ACTIVE[i] = ACTIVE[--nactive] */
	subl	$1, 36(%rsp)
	movslq	36(%rsp), %rsi
	movl	(%rbx,%rsi,4), %esi
	movq	192(%rsp), %rbx
	movl	%esi, (%rcx)
	movl	%edx, %ecx		/* DELELEMENT(active, isplit) */
	andl	$63, %edx
	movq	0x411aa0(,%rdx,8), %rdx
	sarl	$6, %ecx
	movslq	%ecx, %rcx
	notq	%rdx
	andq	%rdx, (%rbx,%rcx,8)
	movq	8(%rsp), %rdx		/* 0x28 = MASH(longcode, isplit) */
	xorq	$27421, %rdx
	addq	%rdx, %rax
	andl	$32767, %eax
	movq	%rax, 40(%rsp)
	movzwl	0x414082, %eax		/* vmark1_val */
	.globl t3s_tp950
t3s_tp950:
	leal	1(%rax), %ebx		/* RESETMARKS1 */
	movw	%bx, 0x414082
	cmpw	$31999, %ax
	jg	0x40bc72
	movzwl	0x414080, %eax		/* RESETMARKS2 */
	leal	1(%rax), %r13d
	movw	%r13w, 0x414080
	cmpw	$31999, %ax
	jg	0x40bc33
	movslq	(%r15,%rbp), %rax	/* splitv = lab[isplit] */
	movq	80(%rsp), %rsi
	movq	88(%rsp), %rdi
	movq	(%rsi,%rax,8), %rcx	/* vi = v[splitv] */
	movslq	(%rdi,%rax,4), %rdx	/* di = d[splitv] */
	movq	40(%rsp), %r10
	xorq	$27421, %r10		/* first half of MASH(longcode, hitcells) */
	testq	%rdx, %rdx
	je	.Ltp_d0
	movq	0x4343c8, %r9		/* HITCELL = work4 */
	movq	104(%rsp), %rsi		/* e */
	addq	%rcx, %rdx
	movq	0x434408, %r14		/* vmark2 */
	movq	0x4343f8, %rbp		/* CELLSTART = work1 */
	movq	0x434418, %rdi		/* vmark1 */
	leaq	(%rsi,%rcx,4), %rax
	leaq	(%rsi,%rdx,4), %rsi
	movl	216(%rsp), %r8d		/* n */
	xorl	%ecx, %ecx		/* hitcells = 0 */
	movq	%rsi, %rdx
	subq	%rax, %rdx
	andl	$60, %edx		/* 4 (di mod 16) */
	je	.Ltp_s0
.Ltp_dX:
	cmpl	$32, %edx
	jb	.Ltp_dXL
.Ltp_dXH:
	cmpl	$48, %edx
	jb	.Ltp_dXHL
.Ltp_dXHH:
	cmpl	$56, %edx
	jb	.Ltp_dXHHL
.Ltp_dXHHH:
	cmpl	$60, %edx
	jb	.Ltp_dXHHHL
.Ltp_dXHHHH:
	subq	$4, %rax
	jmp	.Ltp_q1
.Ltp_dXHHHL:
	subq	$8, %rax
	jmp	.Ltp_q2
.Ltp_dXHHL:
	cmpl	$52, %edx
	jb	.Ltp_dXHHLL
.Ltp_dXHHLH:
	subq	$12, %rax
	jmp	.Ltp_q3
.Ltp_dXHHLL:
	subq	$16, %rax
	jmp	.Ltp_q4
.Ltp_dXHL:
	cmpl	$40, %edx
	jb	.Ltp_dXHLL
.Ltp_dXHLH:
	cmpl	$44, %edx
	jb	.Ltp_dXHLHL
.Ltp_dXHLHH:
	subq	$20, %rax
	jmp	.Ltp_q5
.Ltp_dXHLHL:
	subq	$24, %rax
	jmp	.Ltp_q6
.Ltp_dXHLL:
	cmpl	$36, %edx
	jb	.Ltp_dXHLLL
.Ltp_dXHLLH:
	subq	$28, %rax
	jmp	.Ltp_q7
.Ltp_dXHLLL:
	subq	$32, %rax
	jmp	.Ltp_q8
.Ltp_dXL:
	cmpl	$16, %edx
	jb	.Ltp_dXLL
.Ltp_dXLH:
	cmpl	$24, %edx
	jb	.Ltp_dXLHL
.Ltp_dXLHH:
	cmpl	$28, %edx
	jb	.Ltp_dXLHHL
.Ltp_dXLHHH:
	subq	$36, %rax
	jmp	.Ltp_q9
.Ltp_dXLHHL:
	subq	$40, %rax
	jmp	.Ltp_q10
.Ltp_dXLHL:
	cmpl	$20, %edx
	jb	.Ltp_dXLHLL
.Ltp_dXLHLH:
	subq	$44, %rax
	jmp	.Ltp_q11
.Ltp_dXLHLL:
	subq	$48, %rax
	jmp	.Ltp_q12
.Ltp_dXLL:
	cmpl	$8, %edx
	jb	.Ltp_dXLLL
.Ltp_dXLLH:
	cmpl	$12, %edx
	jb	.Ltp_dXLLHL
.Ltp_dXLLHH:
	subq	$52, %rax
	jmp	.Ltp_q13
.Ltp_dXLLHL:
	subq	$56, %rax
	jmp	.Ltp_q14
.Ltp_dXLLL:
	subq	$60, %rax
	jmp	.Ltp_q15
.Ltp_s0:
	.nops (0x20 - ((0x40d730 + (. - t3s_targetcell)) & 0x1f)) & 0x1f, 11
.Ltp_s:
.Ltp_q0:
	movslq	0(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q1			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new0
.Ltp_q1:
	movslq	4(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q2			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new1
.Ltp_q2:
	movslq	8(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q3			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new2
.Ltp_q3:
	movslq	12(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q4			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new3
.Ltp_q4:
	movslq	16(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q5			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new4
.Ltp_q5:
	movslq	20(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q6			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new5
.Ltp_q6:
	movslq	24(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q7			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new6
.Ltp_q7:
	movslq	28(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q8			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new7
.Ltp_q8:
	movslq	32(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q9			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new8
.Ltp_q9:
	movslq	36(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q10			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new9
.Ltp_q10:
	movslq	40(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q11			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new10
.Ltp_q11:
	movslq	44(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q12			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new11
.Ltp_q12:
	movslq	48(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q13			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new12
.Ltp_q13:
	movslq	52(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q14			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new13
.Ltp_q14:
	movslq	56(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q15			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new14
.Ltp_q15:
	movslq	60(%rax), %rdx		/* j = e[vi+ii] */
	movslq	(%rbp,%rdx,4), %r10	/* k = CELLSTART[j] */
	cmpl	%r10d, %r8d
	je	.Ltp_q16			/* singleton: no MARK2 (never read) */
	movw	%r13w, (%r14,%rdx,2)	/* MARK2(j) */
	cmpw	%bx, (%rdi,%r10,2)
	jne	.Ltp_new15
.Ltp_q16:
	addq	$64, %rax
	cmpq	%rsi, %rax
	jne	.Ltp_s
	movq	40(%rsp), %r10
	xorq	$27421, %r10
	addq	%rcx, %r10
	andl	$32767, %r10d		/* longcode = MASH(longcode, hitcells) */
	cmpq	$1, %rcx
	jb	.Ltp_out		/* no hit cell */
	je	.Ltp_sp
	movq	%r10, 8(%rsp)
	movq	%rcx, 56(%rsp)
	movl	%r11d, 16(%rsp)
	movq	%r9, %rdi
	movl	%ecx, %esi
	call	t3s_sortints		/* sortints(HITCELL, hitcells) */
	movl	16(%rsp), %r11d
	movq	8(%rsp), %r10
	movq	56(%rsp), %rcx
	movq	0x4343c8, %r9
.Ltp_sp:
	movq	%r9, %rbx		/* rbx = &HITCELL[i] */
	leaq	(%r9,%rcx,4), %rsi	/* rsi = &HITCELL[hitcells] */
	movq	0x4343d8, %r9		/* HITS = work3 */
	.nops (0x10 - ((0x40d730 + (. - t3s_targetcell)) & 0xf)) & 0xf, 11
.Ltp_c:
	movslq	(%rbx), %rdi		/* v1 = HITCELL[i] */
	xorq	$27421, %r10
	addq	%rdi, %r10
	andl	$32767, %r10d		/* longcode = MASH(longcode, v1) */
	movq	%rdi, %rax		/* j = v1 */
	xorl	%r8d, %r8d		/* k = 0 */
.Ltp_pre:				/* unhit prefix (lab unchanged); the cell has a hit (a MARK2'd
					   neighbour whose CELLSTART is v1), so no end test */
	movslq	(%r15,%rax,4), %rdx
	addq	$1, %rax
	cmpw	%r13w, (%r14,%rdx,2)
	jne	.Ltp_pre
	leaq	-1(%rax), %rcx		/* v2 = the first hit's position */
.Ltp_hb:
	movl	%edx, (%r9,%r8,4)	/* HITS[k++] = lj */
	addq	$1, %r8
	cmpl	%r11d, -4(%r12,%rax,4)
	jle	.Ltp_pd
	movslq	(%r15,%rax,4), %rdx
	addq	$1, %rax
	cmpw	%r13w, (%r14,%rdx,2)
	je	.Ltp_hb
.Ltp_ub:
	movl	%edx, (%r15,%rcx,4)	/* lab[v2++] = lj */
	addq	$1, %rcx
	cmpl	%r11d, -4(%r12,%rax,4)
	jle	.Ltp_pd
	movslq	(%r15,%rax,4), %rdx
	addq	$1, %rax
	cmpw	%r13w, (%r14,%rdx,2)
	jne	.Ltp_ub
	jmp	.Ltp_hb
.Ltp_pd:
	xorq	$27421, %r10
	addq	%r8, %r10
	andl	$32767, %r10d		/* longcode = MASH(longcode, k) */
	testq	%r8, %r8
	je	.Ltp_n
	movq	%rcx, %rax		/* v3 = v2 */
	cmpq	%rdi, %rcx
	je	.Ltp_rr			/* v2 == v1: all hit, no split */
.Ltp_r:
	movslq	-4(%r9,%r8,4), %rdx	/* j = HITS[--k] */
	movl	%ecx, (%rbp,%rdx,4)	/* CELLSTART[j] = v2 */
	movl	%edx, (%r15,%rax,4)	/* lab[v3++] = j */
	addq	$1, %rax
	subq	$1, %r8
	jne	.Ltp_r
	movq	96(%rsp), %rdx
	addl	$1, (%rdx)		/* ++*numcells */
	leaq	1(%rdi), %rdx
	cmpq	%rdx, %rcx
	jne	.Ltp_1
	movslq	(%r15,%rdi,4), %rdx
	movl	216(%rsp), %r8d
	movl	%r8d, (%rbp,%rdx,4)	/* CELLSTART[lab[v1]] = n */
.Ltp_1:
	leaq	1(%rcx), %rdx
	cmpq	%rdx, %rax
	jne	.Ltp_2
	movslq	(%r15,%rcx,4), %rdx
	movl	216(%rsp), %r8d
	movl	%r8d, (%rbp,%rdx,4)	/* CELLSTART[lab[v2]] = n */
.Ltp_2:
	movl	%r11d, -4(%r12,%rcx,4)	/* ptn[v2-1] = level */
	xorq	$27421, %r10
	addq	%rcx, %r10
	andl	$32767, %r10d		/* longcode = MASH(longcode, v2) */
	movslq	36(%rsp), %rdx
	movq	64(%rsp), %r8
	leaq	(%r8,%rdx,4), %r8	/* &ACTIVE[nactive] */
	addl	$1, %edx
	movl	%edx, 36(%rsp)		/* nactive++ */
	subq	%rcx, %rax		/* v3 - v2 */
	movq	%rcx, %rdx
	subq	%rdi, %rdx		/* v2 - v1 */
	cmpq	%rax, %rdx
	jg	.Ltp_a2
	movl	%edi, %edx
	sarl	$6, %edx
	movslq	%edx, %rdx
	movq	192(%rsp), %rax
	leaq	(%rax,%rdx,8), %rax
	movl	%edi, %edx
	andl	$63, %edx
	movq	0x411aa0(,%rdx,8), %rdx
	testq	%rdx, (%rax)
	jne	.Ltp_a2
	orq	%rdx, (%rax)		/* ADDELEMENT(active, v1) */
	movl	%edi, (%r8)		/* ACTIVE[..] = v1 */
	jmp	.Ltp_n
.Ltp_a2:
	movl	%ecx, %edx
	sarl	$6, %edx
	movslq	%edx, %rdx
	movq	192(%rsp), %rax
	leaq	(%rax,%rdx,8), %rax
	movl	%ecx, %edx
	andl	$63, %edx
	movq	0x411aa0(,%rdx,8), %rdx
	orq	%rdx, (%rax)		/* ADDELEMENT(active, v2) */
	movl	%ecx, (%r8)		/* ACTIVE[..] = v2 */
.Ltp_n:
	addq	$4, %rbx
	cmpq	%rsi, %rbx
	jne	.Ltp_c
.Ltp_out:
	movq	%r10, 8(%rsp)
	movq	%r10, %rax
	jmp	0x40b4fa		/* PassEnd: rax = 0x8 = longcode */
.Ltp_d0:
	movq	%r10, 8(%rsp)		/* MASH(longcode, 0); 0x28 stays longcode xor 0x6b1d of it */
	jmp	0x40b505		/* BotIn */
.Ltp_rr:
	movslq	-4(%r9,%r8,4), %rdx	/* j = HITS[--k]; CELLSTART[j] is already v1 = v2 */
	movl	%edx, (%r15,%rax,4)	/* lab[v3++] = j */
	addq	$1, %rax
	subq	$1, %r8
	jne	.Ltp_rr
	jmp	.Ltp_n
.Ltp_new0:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q1
.Ltp_new1:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q2
.Ltp_new2:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q3
.Ltp_new3:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q4
.Ltp_new4:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q5
.Ltp_new5:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q6
.Ltp_new6:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q7
.Ltp_new7:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q8
.Ltp_new8:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q9
.Ltp_new9:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q10
.Ltp_new10:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q11
.Ltp_new11:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q12
.Ltp_new12:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q13
.Ltp_new13:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q14
.Ltp_new14:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q15
.Ltp_new15:
	movw	%bx, (%rdi,%r10,2)	/* MARK1(k) */
	movl	%r10d, (%r9,%rcx,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %rcx
	jmp	.Ltp_q16
	.size t3s_tp963, .-t3s_tp963
	.globl t3s_pad6
	.type t3s_pad6,@function
t3s_pad6:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad6, .-t3s_pad6
	.globl t3s_ntc4
	.type t3s_ntc4,@function
t3s_ntc4:
	movq	16(%rsp), %rdi		/* 4q */
.Ln_out:
	movslq	(%r15,%rdi), %rax	/* lab[q] */
	movq	80(%rsp), %rcx
	movq	(%rcx,%rax,8), %rdx	/* vi */
	movq	88(%rsp), %rcx
	movslq	(%rcx,%rax,4), %rbp	/* di */
	testq	%rbp, %rbp
	je	.Ln_next
	movq	104(%rsp), %rcx
	leal	0(,%rbp,4), %eax
	leaq	(%rdx,%rbp), %rbp
	leaq	(%rcx,%rdx,4), %rdx	/* &e[vi] */
	leaq	(%rcx,%rbp,4), %rbp	/* &e[vi+di] */
	andl	$60, %eax		/* 4 (di mod 16) */
	je	.Ln_s0
.Ln_dX:
	cmpl	$32, %eax
	jb	.Ln_dXL
.Ln_dXH:
	cmpl	$48, %eax
	jb	.Ln_dXHL
.Ln_dXHH:
	cmpl	$56, %eax
	jb	.Ln_dXHHL
.Ln_dXHHH:
	cmpl	$60, %eax
	jb	.Ln_dXHHHL
.Ln_dXHHHH:
	subq	$4, %rdx
	jmp	.Ln_s1
.Ln_dXHHHL:
	subq	$8, %rdx
	jmp	.Ln_s2
.Ln_dXHHL:
	cmpl	$52, %eax
	jb	.Ln_dXHHLL
.Ln_dXHHLH:
	subq	$12, %rdx
	jmp	.Ln_s3
.Ln_dXHHLL:
	subq	$16, %rdx
	jmp	.Ln_s4
.Ln_dXHL:
	cmpl	$40, %eax
	jb	.Ln_dXHLL
.Ln_dXHLH:
	cmpl	$44, %eax
	jb	.Ln_dXHLHL
.Ln_dXHLHH:
	subq	$20, %rdx
	jmp	.Ln_s5
.Ln_dXHLHL:
	subq	$24, %rdx
	jmp	.Ln_s6
.Ln_dXHLL:
	cmpl	$36, %eax
	jb	.Ln_dXHLLL
.Ln_dXHLLH:
	subq	$28, %rdx
	jmp	.Ln_s7
.Ln_dXHLLL:
	subq	$32, %rdx
	jmp	.Ln_s8
.Ln_dXL:
	cmpl	$16, %eax
	jb	.Ln_dXLL
.Ln_dXLH:
	cmpl	$24, %eax
	jb	.Ln_dXLHL
.Ln_dXLHH:
	cmpl	$28, %eax
	jb	.Ln_dXLHHL
.Ln_dXLHHH:
	subq	$36, %rdx
	jmp	.Ln_s9
.Ln_dXLHHL:
	subq	$40, %rdx
	jmp	.Ln_s10
.Ln_dXLHL:
	cmpl	$20, %eax
	jb	.Ln_dXLHLL
.Ln_dXLHLH:
	subq	$44, %rdx
	jmp	.Ln_s11
.Ln_dXLHLL:
	subq	$48, %rdx
	jmp	.Ln_s12
.Ln_dXLL:
	cmpl	$8, %eax
	jb	.Ln_dXLLL
.Ln_dXLLH:
	cmpl	$12, %eax
	jb	.Ln_dXLLHL
.Ln_dXLLHH:
	subq	$52, %rdx
	jmp	.Ln_s13
.Ln_dXLLHL:
	subq	$56, %rdx
	jmp	.Ln_s14
.Ln_dXLLL:
	subq	$60, %rdx
	jmp	.Ln_s15
	.p2align 4
.Ln_s0:
	movslq	0(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s1
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t0
.Ln_h0:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s1:
	movslq	4(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s2
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t1
.Ln_h1:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s2:
	movslq	8(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s3
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t2
.Ln_h2:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s3:
	movslq	12(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s4
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t3
.Ln_h3:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s4:
	movslq	16(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s5
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t4
.Ln_h4:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s5:
	movslq	20(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s6
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t5
.Ln_h5:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s6:
	movslq	24(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s7
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t6
.Ln_h6:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s7:
	movslq	28(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s8
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t7
.Ln_h7:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s8:
	movslq	32(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s9
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t8
.Ln_h8:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s9:
	movslq	36(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s10
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t9
.Ln_h9:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s10:
	movslq	40(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s11
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t10
.Ln_h10:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s11:
	movslq	44(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s12
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t11
.Ln_h11:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s12:
	movslq	48(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s13
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t12
.Ln_h12:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s13:
	movslq	52(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s14
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t13
.Ln_h13:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s14:
	movslq	56(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s15
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t14
.Ln_h14:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s15:
	movslq	60(%rdx), %rax		/* j */
	movslq	(%r14,%rax,4), %rcx	/* k = CELLSTART[j] */
	cmpl	%ecx, %r13d
	je	.Ln_s16
	cmpw	%r9w, (%r10,%rcx,2)
	jne	.Ln_t15
.Ln_h15:
	addl	$1, (%rbx,%rax,4)	/* ++HITS[j] */
.Ln_s16:
	addq	$64, %rdx
	cmpq	%rdx, %rbp
	jne	.Ln_s0
.Ln_next:
	addq	$4, %rdi
	cmpl	%r11d, -4(%r12,%rdi)
	jg	.Ln_out
	jmp	0x40b25b
.Ln_t0:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z0:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z0
	jmp	.Ln_h0
.Ln_t1:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z1:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z1
	jmp	.Ln_h1
.Ln_t2:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z2:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z2
	jmp	.Ln_h2
.Ln_t3:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z3:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z3
	jmp	.Ln_h3
.Ln_t4:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z4:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z4
	jmp	.Ln_h4
.Ln_t5:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z5:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z5
	jmp	.Ln_h5
.Ln_t6:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z6:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z6
	jmp	.Ln_h6
.Ln_t7:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z7:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z7
	jmp	.Ln_h7
.Ln_t8:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z8:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z8
	jmp	.Ln_h8
.Ln_t9:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z9:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z9
	jmp	.Ln_h9
.Ln_t10:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z10:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z10
	jmp	.Ln_h10
.Ln_t11:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z11:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z11
	jmp	.Ln_h11
.Ln_t12:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z12:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z12
	jmp	.Ln_h12
.Ln_t13:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z13:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z13
	jmp	.Ln_h13
.Ln_t14:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z14:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z14
	jmp	.Ln_h14
.Ln_t15:
	movw	%r9w, (%r10,%rcx,2)	/* MARK1(k) */
	movq	24(%rsp), %rsi
	movl	%ecx, (%rsi,%r8,4)	/* HITCELL[hitcells++] = k */
	addq	$1, %r8
.Ln_z15:
	movslq	(%r15,%rcx,4), %rsi
	addq	$1, %rcx
	movl	$0, (%rbx,%rsi,4)	/* HITS[lab[k]] = 0 */
	cmpl	%r11d, -4(%r12,%rcx,4)
	jg	.Ln_z15
	jmp	.Ln_h15
	.size t3s_ntc4, .-t3s_ntc4
	.globl t3s_pad7
	.type t3s_pad7,@function
t3s_pad7:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad7, .-t3s_pad7
/* t3s_nv_read_e(): the callee of main's edge loop .L13 (`call nv_read` at 0x40119d, redirected
   by amendment 2a). .L13 is: movq %rdx,16(%rsp); call nv_read; movq 16(%rsp),%rdx;
   movq 96(%rsp),%rcx; movl %eax,(%rcx,%rdx,4); addq $1,%rdx; cmpq %r14,%rdx; jne .L13.
   A loop fast-forward: with k = 16(caller rsp) = 24(%rsp), e = 96(caller rsp) = 104(%rsp) and
   r14 = the edge count (k < r14), it parses numbers with t3s_nv_read's fast path (same window
   guard p + 8 <= inlen, same whitespace / 1..6-digit test). Each value V_k whose successor
   V_{k+1} also parses, and with k + 1 < r14, is stored e[k] = V_k and k advanced, exactly as
   the caller's loop body would. It returns the last parsed value with 24(%rsp) = k, inpos past
   it: the state of the original at the return of the call of iteration k. If the first number
   does not parse, it tail-jumps to the old nv_read (0x4016c0) with nothing written.
   Clobbers rax rcx rdx rsi rdi r8 r9 r10 r11 (caller-saved; .L13 keeps nothing in them across
   the call). Bounds: k, r14 are in [0, 2^31) (r14 = sum of degrees, each an int), signed compares. */
	.globl t3s_nv_read_e
	.type t3s_nv_read_e,@function
.macro PARSE v, d, vq, dq, fail, ok
	movzbl	0x414160(%rcx), \v
	cmpl	$10, \v
	je	1f
	cmpl	$32, \v
	je	1f
	subl	$9, \v
	cmpl	$4, \v
	ja	\fail
1:	movzbl	0x414161(%rcx), \v
	subl	$48, \v
	cmpl	$9, \v
	ja	\fail
	.irp i,2,3,4,5,6,7
	movzbl	0x41416\i(%rcx), \d
	subl	$48, \d
	cmpl	$9, \d
	ja	.Lp\@_\i
	leal	(\vq,\vq,4), \v
	leal	(\dq,\vq,2), \v
	.endr
	jmp	\fail
	.irp i,2,3,4,5,6,7
.Lp\@_\i:	addq	$\i, %rcx
	jmp	\ok
	.endr
.endm
t3s_nv_read_e:
	movq	0x414158, %rcx		/* p = inpos */
	movq	0x414150, %r11		/* inlen */
	leaq	8(%rcx), %rax
	cmpq	%r11, %rax
	ja	.Lre_old
	PARSE	%eax, %edx, %rax, %rdx, .Lre_old, .Lre_1
.Lre_1:
	movq	24(%rsp), %r8		/* k */
	movq	104(%rsp), %r9		/* e */
	leaq	-1(%r14), %r10		/* last index */
.Lre_loop:				/* rax V_k, rcx p after V_k, r8 k < r14 */
	cmpq	%r10, %r8
	jge	.Lre_done
	leaq	8(%rcx), %rdx
	cmpq	%r11, %rdx
	ja	.Lre_done
	PARSE	%esi, %edx, %rsi, %rdx, .Lre_back, .Lre_2
.Lre_2:
	movl	%eax, (%r9,%r8,4)	/* e[k] = V_k */
	addq	$1, %r8
	movl	%esi, %eax
	jmp	.Lre_loop
.Lre_back:
.Lre_done:
	movq	%r8, 24(%rsp)
	movq	%rcx, 0x414158
	ret
.Lre_old:
	jmp	0x4016c0
	.size t3s_nv_read_e, .-t3s_nv_read_e
	.globl t3s_pad8
	.type t3s_pad8,@function
t3s_pad8:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad8, .-t3s_pad8
/* IA stand-in (measurement only): isautom_sg(g = rdi, p = rsi, digraph = edx, m = ecx, n = r8d),
   dispatch_sparse's isautom slot. Fast path only when no PREPAREMARKS1 reallocation and no
   RESETMARKS1 wrap can happen (n <= vmark1_sz and vmark1_val + n <= 0x7d00); otherwise the old
   isautom_sg from its entry. Same loops as gcc's, unrolled x4: the same MARK1 stores in the same
   order and the same first failing check, so vmark1[], vmark1_val and the result are gcc's.
   vmark1_val is stored at every exit (gcc stores it iff some vertex was processed; otherwise the
   value is unchanged, so the bytes agree). Clobbers rax rcx rdx rsi rdi r8-r11, flags. */
	.globl t3s_isautom
	.type t3s_isautom,@function
t3s_isautom:
	movslq	%r8d, %r8		/* n */
	cmpq	0x434410, %r8		/* vmark1_sz */
	ja	.Lia_old
	movzwl	0x414082, %eax		/* vmark1_val */
	leaq	(%rax,%r8), %r9
	cmpq	$0x7d00, %r9
	ja	.Lia_old
	testq	%r8, %r8
	jle	.Lia_true0
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r14
	pushq	%r15
	movq	%r8, %r14		/* n */
	movq	8(%rdi), %r9		/* v */
	movq	24(%rdi), %r10		/* d */
	movq	32(%rdi), %r11		/* e */
	movq	0x434418, %rdi		/* vmark1 */
	movl	%edx, %r15d		/* digraph */
	movl	%eax, %edx		/* stamp */
	xorl	%r12d, %r12d		/* i */
.Lia_i:
	movslq	(%rsi,%r12,4), %rax	/* pi */
	cmpl	%r12d, %eax
	jne	.Lia_do
	testl	%r15d, %r15d
	je	.Lia_next
.Lia_do:
	movslq	(%r10,%r12,4), %rbx	/* di */
	cmpl	%ebx, (%r10,%rax,4)
	jne	.Lia_false
	addl	$1, %edx		/* RESETMARKS1 (no wrap) */
	testq	%rbx, %rbx
	je	.Lia_next
	movq	(%r9,%r12,8), %rcx	/* vi */
	movq	(%r9,%rax,8), %rax	/* vpi */
	leaq	(%r11,%rcx,4), %rcx	/* &e[vi] */
	leaq	(%rcx,%rbx,4), %rbp	/* &e[vi+di] */
	movl	%ebx, %r8d
	andl	$3, %r8d
	je	.Liam_s0
	cmpl	$2, %r8d
	jb	.Liam_r1
	je	.Liam_r2
	subq	$4, %rcx		/* r = 3: slots 1..3 first */
	jmp	.Liam_s1
.Liam_r2:
	subq	$8, %rcx
	jmp	.Liam_s2
.Liam_r1:
	subq	$12, %rcx
	jmp	.Liam_s3
.Liam_s0:
	movslq	0(%rcx), %r8
	movslq	(%rsi,%r8,4), %r8
	movw	%dx, (%rdi,%r8,2)	/* MARK1(p[e[vi+j]]) */
.Liam_s1:
	movslq	4(%rcx), %r8
	movslq	(%rsi,%r8,4), %r8
	movw	%dx, (%rdi,%r8,2)	/* MARK1(p[e[vi+j]]) */
.Liam_s2:
	movslq	8(%rcx), %r8
	movslq	(%rsi,%r8,4), %r8
	movw	%dx, (%rdi,%r8,2)	/* MARK1(p[e[vi+j]]) */
.Liam_s3:
	movslq	12(%rcx), %r8
	movslq	(%rsi,%r8,4), %r8
	movw	%dx, (%rdi,%r8,2)	/* MARK1(p[e[vi+j]]) */
	addq	$16, %rcx
	cmpq	%rbp, %rcx
	jne	.Liam_s0
	leaq	(%r11,%rax,4), %rcx	/* &e[vpi] */
	leaq	(%rcx,%rbx,4), %rbp
	movl	%ebx, %r8d
	andl	$3, %r8d
	je	.Liac_s0
	cmpl	$2, %r8d
	jb	.Liac_r1
	je	.Liac_r2
	subq	$4, %rcx		/* r = 3: slots 1..3 first */
	jmp	.Liac_s1
.Liac_r2:
	subq	$8, %rcx
	jmp	.Liac_s2
.Liac_r1:
	subq	$12, %rcx
	jmp	.Liac_s3
.Liac_s0:
	movslq	0(%rcx), %r8
	cmpw	%dx, (%rdi,%r8,2)
	jne	.Lia_false
.Liac_s1:
	movslq	4(%rcx), %r8
	cmpw	%dx, (%rdi,%r8,2)
	jne	.Lia_false
.Liac_s2:
	movslq	8(%rcx), %r8
	cmpw	%dx, (%rdi,%r8,2)
	jne	.Lia_false
.Liac_s3:
	movslq	12(%rcx), %r8
	cmpw	%dx, (%rdi,%r8,2)
	jne	.Lia_false
	addq	$16, %rcx
	cmpq	%rbp, %rcx
	jne	.Liac_s0
.Lia_next:
	addq	$1, %r12
	cmpq	%r14, %r12
	jne	.Lia_i
	movl	$1, %eax
	jmp	.Lia_ret
.Lia_false:
	xorl	%eax, %eax
.Lia_ret:
	movw	%dx, 0x414082
	popq	%r15
	popq	%r14
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
.Lia_true0:
	movl	$1, %eax
	ret
.Lia_old:
	jmp	0x409a80
	.size t3s_isautom, .-t3s_isautom
	.globl t3s_pad9
	.type t3s_pad9,@function
t3s_pad9:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad9, .-t3s_pad9
/* CA stand-in (measurement only): t3s_cheapautom with the singleton scan done 8 ptn entries at a
   time (pminsd/pcmpeqd against level+1: a lane is all-ones iff ptn[i] > level). A block with a
   nontrivial entry, and the last < 8 entries, go through the old scalar loop, which returns to
   the block scan after each nontrivial cell. Same k, j and result; no memory writes.
   Assumes level < 2^31 - 1. Clobbers rax rcx rdx r8-r11, xmm0-xmm2, flags. */
	.globl t3s_cheapautom2
	.type t3s_cheapautom2,@function
t3s_cheapautom2:
	testl	%edx, %edx
	jne	.Lc2_old
	testl	%ecx, %ecx
	jle	.Lc2_old
	movslq	%ecx, %rcx		/* n */
	xorl	%eax, %eax		/* i */
	xorl	%r8d, %r8d		/* k */
	xorl	%r9d, %r9d		/* j */
	leal	1(%rsi), %edx
	movd	%edx, %xmm0
	pshufd	$0, %xmm0, %xmm0	/* level + 1, 4 lanes */
	leaq	-8(%rcx), %r10		/* last block start */
.Lc2_v:
	cmpq	%r10, %rax
	jg	.Lc2_sing
	movdqu	(%rdi,%rax,4), %xmm1
	movdqu	16(%rdi,%rax,4), %xmm2
	pminsd	%xmm0, %xmm1
	pminsd	%xmm0, %xmm2
	pcmpeqd	%xmm0, %xmm1
	pcmpeqd	%xmm0, %xmm2
	por	%xmm2, %xmm1
	movq	%xmm1, %rdx
	psrldq	$8, %xmm1
	movq	%xmm1, %r11
	orq	%r11, %rdx
	jne	.Lc2_sing		/* some ptn[i..i+8) > level */
	addq	$8, %rax
	cmpq	%rcx, %rax		/* a skip can land on i = n: stop before .Lc2_sing reads ptn[n] */
	jae	.Lc2_fin
	jmp	.Lc2_v
.Lc2_sing:
	cmpl	(%rdi,%rax,4), %esi
	jl	.Lc2_nt
	addq	$1, %rax
	cmpq	%rcx, %rax
	jb	.Lc2_sing
	jmp	.Lc2_fin
.Lc2_nt:
	addl	$1, %r8d
.Lc2_in:
	addq	$1, %rax
	cmpl	(%rdi,%rax,4), %esi
	jge	.Lc2_end
	addl	$1, %r8d
	addl	$1, %r9d
	cmpl	$2, %r9d
	jb	.Lc2_in
	cmpl	$5, %r8d
	jb	.Lc2_in
	xorl	%eax, %eax
	ret
.Lc2_end:
	addq	$1, %rax
	cmpq	%rcx, %rax
	jb	.Lc2_v
.Lc2_fin:
	movl	$1, %eax
	cmpl	$1, %r9d
	jbe	.Lc2_ret
	cmpl	$4, %r8d
	jbe	.Lc2_ret
	xorl	%eax, %eax
.Lc2_ret:
	ret
.Lc2_old:
	jmp	0x409530
	.size t3s_cheapautom2, .-t3s_cheapautom2
	.globl t3s_pad10
	.type t3s_pad10,@function
t3s_pad10:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad10, .-t3s_pad10
/* DV stand-in (measurement only): distvals with a branchless BFS edge step. For each edge k:
   QUEUE[tail] = k and dist[k] = (dist[k] == n ? dist[i] + 1 : dist[k]) are stored
   unconditionally and tail += (dist[k] == n). Stops when tail == n (nothing can change after).
   dist[] and QUEUE[0..tail) end as gcc's; QUEUE[tail] may hold a vertex (< n) gcc did not write.
   Fallback (n > work4_sz or n <= 0): tail jump to the old distvals before any write.
   Saves rbx rbp r12-r14; clobbers rax rcx rdx rsi rdi r8-r11, xmm0, flags (SysV). */
	.globl t3s_distvals
	.type t3s_distvals,@function
t3s_distvals:
	movslq	%ecx, %rax
	cmpq	0x4343c0, %rax		/* work4_sz */
	ja	.Ldv_old
	testl	%ecx, %ecx
	jle	.Ldv_old
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	pushq	%r14
	movq	%rdx, %rbx		/* dist */
	movl	%ecx, %ebp		/* n */
	movq	8(%rdi), %r13		/* v */
	movq	24(%rdi), %r14		/* d */
	movq	32(%rdi), %r12		/* e */
	movq	0x4343c8, %r9		/* QUEUE = work4 */
	movd	%ecx, %xmm0
	pshufd	$0, %xmm0, %xmm0
	xorl	%eax, %eax
	movl	%ebp, %ecx
	andl	$-4, %ecx
	je	.Ldv_ft
.Ldv_f4:
	movdqu	%xmm0, (%rbx,%rax,4)	/* dist[i..i+4) = n */
	addq	$4, %rax
	cmpq	%rcx, %rax
	jb	.Ldv_f4
.Ldv_ft:
	cmpl	%ebp, %eax
	jge	.Ldv_fd
	movl	%ebp, (%rbx,%rax,4)	/* dist[i] = n */
	addq	$1, %rax
	jmp	.Ldv_ft
.Ldv_fd:
	movslq	%esi, %rsi
	movl	%esi, (%r9)		/* QUEUE[0] = v0 */
	movl	$0, (%rbx,%rsi,4)	/* dist[v0] = 0 */
	xorl	%r10d, %r10d		/* head */
	movl	$1, %edi		/* tail */
.Ldv_o:
	cmpl	%ebp, %edi
	jge	.Ldv_ret
	cmpl	%edi, %r10d
	jge	.Ldv_ret
	movslq	(%r9,%r10,4), %rcx	/* i = QUEUE[head++] */
	addq	$1, %r10
	movl	(%rbx,%rcx,4), %r11d
	addl	$1, %r11d		/* dist[i] + 1 */
	movq	(%r13,%rcx,8), %rax	/* vi */
	movslq	(%r14,%rcx,4), %r8	/* di */
	addq	%rax, %r8
	leaq	(%r12,%r8,4), %r8	/* &e[vi+di] */
	leaq	(%r12,%rax,4), %rax	/* &e[vi] */
	cmpq	%rax, %r8
	je	.Ldv_o
	movl	%edi, %edx
	subl	%r10d, %edx
	cmpl	$8, %edx		/* DV3: backlog tail - head small -> branchy step */
	jl	.Ldv_j
.Ldv_i:
	movslq	(%rax), %rcx		/* k */
	addq	$4, %rax
	movl	(%rbx,%rcx,4), %edx
	movl	%ecx, (%r9,%rdi,4)	/* QUEUE[tail] = k */
	xorl	%esi, %esi
	cmpl	%ebp, %edx
	cmove	%r11d, %edx
	sete	%sil
	movl	%edx, (%rbx,%rcx,4)	/* dist[k] */
	addq	%rsi, %rdi		/* tail += found */
	cmpl	%ebp, %edi
	jge	.Ldv_ret
	cmpq	%rax, %r8
	jne	.Ldv_i
	jmp	.Ldv_o
.Ldv_j:
	movslq	(%rax), %rcx		/* k */
	addq	$4, %rax
	cmpl	%ebp, (%rbx,%rcx,4)
	jne	.Ldv_jn
	movl	%r11d, (%rbx,%rcx,4)	/* dist[k] = dist[i] + 1 */
	movl	%ecx, (%r9,%rdi,4)	/* QUEUE[tail++] = k */
	addq	$1, %rdi
	cmpl	%ebp, %edi
	jge	.Ldv_ret
.Ldv_jn:
	cmpq	%rax, %r8
	jne	.Ldv_j
	jmp	.Ldv_o
.Ldv_ret:
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
.Ldv_old:
	jmp	0x40a870		/* distvals */
	.size t3s_distvals, .-t3s_distvals
	.globl t3s_pad11
	.type t3s_pad11,@function
t3s_pad11:
	.nops (0x40 - ((0x40d730 + (. - t3s_targetcell)) & 0x3f)) & 0x3f, 11
	.size t3s_pad11, .-t3s_pad11
/* CS stand-in (measurement only): refine_sg's ACTIVE queue loop (.L843/.L844) and CELLSTART
   init (.L854/.L1072/.L853), entered by refine_sg's `call nextelement` at 0x40ac8f, retargeted
   (2a). Its first instruction drops the return address, so this is a jump into F that leaves a
   dead word at -8(%rsp) (gcc's calls left 0x40ac94 there; here nextelement's calls leave
   another F address). The ACTIVE loop and the code up to .L854 are gcc's, instruction for
   instruction. The CELLSTART loop makes the same stores in the same order and reads the same
   lab[]/ptn[] entries, except that the singleton scan is unrolled x4 when i+4 <= n and the
   nontrivial-cell scan x4 when p+4 < n (no read at an index >= n that gcc does not make).
   Exit: jmp 0x40ad0b (.L855) with gcc's registers: rdx = rdi = r10 = n (zero-extended),
   rsi = work1, rcx = n-1 if the last cell is a singleton, else n; rax and flags are dead
   (written at 0x40ad0b/0x40ad12). r8, r9 untouched. n <= 0: jmp 0x40ad0b as gcc's
   `jmp .L855`, rdx = 0, rcx unchanged. Bounds: n < 2^31 (as gcc, i and n are ints). */
	.globl t3s_cs
	.type t3s_cs,@function
t3s_cs:
	addq	$8, %rsp		/* drop the return address 0x40ac94 */
	jmp	.Lcs_a1
.Lcs_a0:
	movq	0x4343e8, %rax		/* ACTIVE = work2 */
	movl	%edx, (%rax,%r12,4)
	addq	$1, %r12
.Lcs_a1:
	movl	%ebx, %esi
	movq	%r13, %rdi
	movl	%r12d, %ebp
	call	0x405940		/* nextelement */
	movl	%eax, %edx
	testl	%eax, %eax
	jns	.Lcs_a0
	movl	%r12d, 36(%rsp)
	movq	24(%rsp), %r11
	movq	16(%rsp), %r12
	testl	%ebp, %ebp
	je	.Lcs_x845
	movq	0x4343f8, %rsi		/* CELLSTART = work1 */
	movl	216(%rsp), %r10d
	xorl	%edx, %edx
	movl	216(%rsp), %edi
	testl	%r10d, %r10d
	jle	.Lcs_x855
/* rdx = i, a cell start, 0 <= i < n */
.Lcs_top:
	leaq	4(%rdx), %rax
	cmpq	%rdi, %rax
	jg	.Lcs_s1
.Lcs_s4:				/* i + 4 <= n */
	movslq	(%r11,%rdx,4), %rax
	cmpl	%r15d, (%r14,%rdx,4)
	jg	.Lcs_nt
	movl	%edi, (%rsi,%rax,4)
	movslq	4(%r11,%rdx,4), %rax
	cmpl	%r15d, 4(%r14,%rdx,4)
	jg	.Lcs_n1
	movl	%edi, (%rsi,%rax,4)
	movslq	8(%r11,%rdx,4), %rax
	cmpl	%r15d, 8(%r14,%rdx,4)
	jg	.Lcs_n2
	movl	%edi, (%rsi,%rax,4)
	movslq	12(%r11,%rdx,4), %rax
	cmpl	%r15d, 12(%r14,%rdx,4)
	jg	.Lcs_n3
	movl	%edi, (%rsi,%rax,4)
	addq	$4, %rdx
	leaq	4(%rdx), %rax
	cmpq	%rdi, %rax
	jle	.Lcs_s4
	cmpq	%rdi, %rdx		/* stride bound: i < n before any read */
	jge	.Lcs_es
.Lcs_s1:				/* i < n */
	movslq	(%r11,%rdx,4), %rax
	cmpl	%r15d, (%r14,%rdx,4)
	jg	.Lcs_nt
	movl	%edi, (%rsi,%rax,4)
	addq	$1, %rdx
	cmpq	%rdi, %rdx
	jl	.Lcs_s1
.Lcs_es:				/* the last cell was a singleton at n-1 */
	leal	-1(%rdi), %ecx
	jmp	0x40ad0b		/* .L855 */
.Lcs_n3:
	addq	$1, %rdx
.Lcs_n2:
	addq	$1, %rdx
.Lcs_n1:
	addq	$1, %rdx
/* rdx = j, start of a nontrivial cell (ptn[j] > level), rax = lab[j] */
.Lcs_nt:
	movl	%edx, (%rsi,%rax,4)
	movq	%rdx, %rcx
/* rcx = p in the cell, CELLSTART[lab[p]] stored */
.Lcs_p:
	cmpl	%r15d, (%r14,%rcx,4)
	jle	.Lcs_pe
	leaq	4(%rcx), %rax		/* p+1 is in the cell (gcc's do-while) */
	cmpq	%rdi, %rax
	jge	.Lcs_p1
	movslq	4(%r11,%rcx,4), %rax	/* p + 4 < n: lab/ptn[p+1..p+4] are in range */
	movl	%edx, (%rsi,%rax,4)
	cmpl	%r15d, 4(%r14,%rcx,4)
	jle	.Lcs_q1
	movslq	8(%r11,%rcx,4), %rax
	movl	%edx, (%rsi,%rax,4)
	cmpl	%r15d, 8(%r14,%rcx,4)
	jle	.Lcs_q2
	movslq	12(%r11,%rcx,4), %rax
	movl	%edx, (%rsi,%rax,4)
	cmpl	%r15d, 12(%r14,%rcx,4)
	jle	.Lcs_q3
	movslq	16(%r11,%rcx,4), %rax
	movl	%edx, (%rsi,%rax,4)
	addq	$4, %rcx
	jmp	.Lcs_p
.Lcs_p1:				/* scalar: as gcc, p+1 in the cell */
	addq	$1, %rcx
	movslq	(%r11,%rcx,4), %rax
	movl	%edx, (%rsi,%rax,4)
	jmp	.Lcs_p
.Lcs_q3:
	addq	$1, %rcx
.Lcs_q2:
	addq	$1, %rcx
.Lcs_q1:
	addq	$1, %rcx
/* rcx = p, the cell's last position (ptn[p] <= level) */
.Lcs_pe:
	leaq	1(%rcx), %rdx
	cmpq	%rdi, %rdx
	jl	.Lcs_top
	movl	%edi, %ecx		/* gcc: rcx = n */
	jmp	0x40ad0b		/* .L855 */
/* jcc stay inside F (a jcc into refine_sg would merge decoder chunks) */
.Lcs_x845:
	jmp	0x40bcef		/* .L845 */
.Lcs_x855:
	jmp	0x40ad0b		/* .L855 */
	.size t3s_cs, .-t3s_cs
	.globl t3s_free
	.type t3s_free,@function
t3s_free:
	.nops 0x410c85 - 0x40d730 - (. - t3s_targetcell), 11
	.size t3s_free, .-t3s_free
	.section	.note.GNU-stack,"",@progbits
