/* Track 3's own routines, in the free region: the code track 4's schreier.o and naurng.o had
   at 0x4098c0..0x40ce15 (never reached). The region is filled up to 0x40ce15 so that the code
   segment, and with it every file offset of the ELF, stays track 4's.

   t3_refine(g, lab, ptn, level, numcells, count, active, code, m, n): naugraph.c's refine
   (general m, contract RefineC.RefineContract), as track 1's c/opt/naugraph.c lines 185-453:
   the cell list kept in count (count[c] = the next listed cell start after c, or n; the list
   holds 0 and every nonsingleton cell start), two-position splitters counted by two bit tests
   (clpair), other splitters by the popcount over the window [wlo, wlo + wn) of workset.
   refine_trivial is inlined (region T below); its packed return hint * 32768 + longcode is not
   formed (hint and longcode stay in their frame slots, which is what the unpacking gives back).

   Arguments: rdi g, rsi lab, rdx ptn, ecx level, r8 numcells, r9 count; at entry 8(%rsp)
   active, 16(%rsp) code, 24(%rsp) m (int), 32(%rsp) n (int).

   Entry guard: if naugraph.c's DYNALLSTAT blocks are too small (workperm_sz < n,
   workset_sz < m, bucket_sz < n + 2, unsigned 64-bit compares as gcc's refine makes them), the
   routine tail-jumps to the old refine at 0x407d10 (which allocates them), before it writes any
   memory or any callee-saved register. Only rax, r10, r11 are written on that path.
   naugraph.c's .bss (NaugraphAt, base 0x430390): bucket_sz 0x4303a0, bucket 0x4303a8,
   workperm_sz 0x4303b0, workperm 0x4303b8, workset_sz 0x4303c0, workset 0x4303c8. They are
   read by absolute (disp32, no base) addressing, so the code does not depend on its place.

   Stack: 6 pushes + a 136-byte frame = 184 bytes, plus 8 for the return address of the call
   to nextelement (a leaf that uses no stack): 192 bytes of the 280-byte budget. At each call
   rsp is 16-byte aligned (entry rsp = 8 mod 16, 184 = 8 mod 16).

   Frame (offsets from rsp after the prologue), every slot 8 bytes:
     S_PNC     numcells pointer           S_LC      longcode (0..32767 after the first MASH)
     S_HINT    hint                       S_MAXPOS  maxpos
     S_M       m (sign-extended)          S_STRIDE  8 * m (bytes per graph row)
     S_WS      workset                    S_BUCKET  bucket
     S_WP      workperm                   S_G       g
     S_PTN     ptn                        S_LEV     level (zero-extended)
     S_N       n (sign-extended)          S_CELL1   cell1 of the nontrivial pass's current cell
     S_NEXT    next of that cell          S_MAXCELL maxcell (signed, -1 at the group loop)
     S_MODE    1 if the splitter has two positions (split2 == split1 + 1), else 0
   Caller's stack arguments: A_ACT active, A_CODE code, A_M m, A_N n.

   Register maps.
   Map T (init, main loop head, trivial pass, finish):
     r12 lab, r13 ptn, r14 count, r15d level (r15 zero-extended), rbp n; rbx scratch.
   Map N (nontrivial pass, from .Lnt_go to .Ln_done):
     r12 lab, r14 count; ptn, level, n, g only in their frame slots;
     pair mode (S_MODE = 1): rbx = g + 8 * (v1 >> 6), r13 = bit(v1),
                             r15 = g + 8 * (v2 >> 6), rbp = bit(v2) if v2 != v1, else 0;
     window mode (S_MODE = 0): rbx = g + 8 * (wlo + wn), r13 = workset + 8 * (wlo + wn),
                               r15 = -wn.
     .Ln_done restores Map T's r13, r15, rbp from the frame.
   bit(v) = 0x8000000000000000 >> (v & 63) is nauty's bit[v & 63]; v is in word v >> 6. Every
   membership test is `test mask, word` (flags are never read from a shift by cl).
   Indices and pointers are 64-bit; every index is non-negative except c2 in the trivial pass
   (>= cell1 - 1 >= -1), compared signed. */

	.set	MIN, 0x8000000000000000
	.set	MASHX, 27421		/* 065435 */
	.set	S_PNC, 0
	.set	S_LC, 8
	.set	S_HINT, 16
	.set	S_MAXPOS, 24
	.set	S_M, 32
	.set	S_STRIDE, 40
	.set	S_WS, 48
	.set	S_BUCKET, 56
	.set	S_WP, 64
	.set	S_G, 72
	.set	S_PTN, 80
	.set	S_LEV, 88
	.set	S_N, 96
	.set	S_CELL1, 104
	.set	S_NEXT, 112
	.set	S_MAXCELL, 120
	.set	S_MODE, 128
	.set	FRAME, 136
	.set	A_ACT, FRAME + 48 + 8
	.set	A_CODE, FRAME + 48 + 16
	.set	A_M, FRAME + 48 + 24
	.set	A_N, FRAME + 48 + 32

	.text
	.p2align 6
	.globl t3_refine
	.type t3_refine,@function
t3_refine:
	/* Entry guard (DYNALLOC1 of workperm, workset, bucket in the C). */
	movslq	32(%rsp), %rax		/* n */
	cmpq	0x4303b0, %rax		/* workperm_sz */
	ja	.Lold
	movslq	24(%rsp), %r10		/* m */
	cmpq	0x4303c0, %r10		/* workset_sz */
	ja	.Lold
	leaq	2(%rax), %r11		/* n + 2 */
	cmpq	0x4303a0, %r11		/* bucket_sz */
	ja	.Lold
	/* Prologue. */
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	subq	$FRAME, %rsp
	movq	%r8, S_PNC(%rsp)
	movslq	A_M(%rsp), %rax
	movq	%rax, S_M(%rsp)
	shlq	$3, %rax
	movq	%rax, S_STRIDE(%rsp)
	movq	0x4303c8, %rax		/* workset */
	movq	%rax, S_WS(%rsp)
	movq	0x4303a8, %rax		/* bucket */
	movq	%rax, S_BUCKET(%rsp)
	movq	0x4303b8, %rax		/* workperm */
	movq	%rax, S_WP(%rsp)
	movq	%rdi, S_G(%rsp)
	movq	%rdx, S_PTN(%rsp)
	movl	%ecx, %r15d		/* level */
	movq	%r15, S_LEV(%rsp)
	movslq	A_N(%rsp), %rbp		/* n */
	movq	%rbp, S_N(%rsp)
	movq	%rsi, %r12
	movq	%rdx, %r13
	movq	%r9, %r14

	/* Region I (C 229-241): build the cell list.
	   count[0] = n; prev = 0;
	   for (cell1 = 0; cell1 < n; cell1 = cell2 + 1) { cell2 = end of the cell at cell1;
	     if (cell1 != cell2 && cell1 != 0) { count[cell1] = n; count[prev] = cell1;
	       prev = cell1; } }
	   rax cell1, rcx cell2, rdx prev. */
	movl	%ebp, (%r14)		/* count[0] = n */
	xorl	%edx, %edx		/* prev = 0 */
	xorl	%eax, %eax		/* cell1 = 0 */
.Linit:					/* loop head: cell1 */
	cmpq	%rbp, %rax
	jge	.Linit_done
	movq	%rax, %rcx		/* cell2 = cell1 */
.Linit_scan:				/* for (; ptn[cell2] > level; ++cell2) */
	cmpl	%r15d, (%r13,%rcx,4)
	jle	.Linit_cell
	incq	%rcx
	jmp	.Linit_scan
.Linit_cell:
	cmpq	%rax, %rcx
	je	.Linit_next
	testq	%rax, %rax
	je	.Linit_next
	movl	%ebp, (%r14,%rax,4)	/* count[cell1] = n */
	movl	%eax, (%r14,%rdx,4)	/* count[prev] = cell1 */
	movq	%rax, %rdx		/* prev = cell1 */
.Linit_next:
	leaq	1(%rcx), %rax		/* cell1 = cell2 + 1 */
	jmp	.Linit
.Linit_done:
	/* C 243-246: longcode = *numcells; split1 = -1 (dead); hint = 0; maxpos = 0. */
	movslq	(%r8), %rax
	movq	%rax, S_LC(%rsp)
	movq	$0, S_HINT(%rsp)
	movq	$0, S_MAXPOS(%rsp)

	/* Region M (C 247-254): the main loop head, Map T.
	   while (*numcells < n && ((split1 = hint, ISELEMENT(active, split1))
	          || (split1 = nextelement(active, M, split1)) >= 0
	          || (split1 = nextelement(active, M, -1)) >= 0)) {
	     DELELEMENT(active, split1); split2 = end of the cell at split1;
	     longcode = MASH(longcode, split1 + split2); ... }
	   rdx split1, rsi split2. */
.Lmain:					/* loop head */
	movq	S_PNC(%rsp), %rax
	cmpl	%ebp, (%rax)		/* *numcells >= n: done */
	jge	.Lfinish
	movq	A_ACT(%rsp), %rdi
	movq	S_HINT(%rsp), %rdx	/* split1 = hint */
	movq	%rdx, %rax
	shrq	$6, %rax
	movq	%rdx, %rcx
	movabsq	$MIN, %rsi
	shrq	%cl, %rsi
	testq	%rsi, (%rdi,%rax,8)	/* ISELEMENT(active, hint) */
	jne	.Lpicked
	movl	S_M(%rsp), %esi
	call	nextelement		/* nextelement(active, m, hint) */
	testl	%eax, %eax
	jns	.Lfound
	movq	A_ACT(%rsp), %rdi
	movl	S_M(%rsp), %esi
	movl	$-1, %edx
	call	nextelement		/* nextelement(active, m, -1) */
	testl	%eax, %eax
	js	.Lfinish
.Lfound:
	movslq	%eax, %rdx		/* split1 */
.Lpicked:
	movq	A_ACT(%rsp), %rdi
	movq	%rdx, %rax
	shrq	$6, %rax
	leaq	(%rdi,%rax,8), %rdi
	movq	%rdx, %rcx
	movabsq	$MIN, %rax
	shrq	%cl, %rax
	notq	%rax
	andq	%rax, (%rdi)		/* DELELEMENT(active, split1) */
	movq	%rdx, %rsi		/* split2 = split1 */
.Lsplit2:				/* for (; ptn[split2] > level; ++split2) */
	cmpl	%r15d, (%r13,%rsi,4)
	jle	.Lsplit2_done
	incq	%rsi
	jmp	.Lsplit2
.Lsplit2_done:
	leaq	(%rdx,%rsi), %rcx
	movq	S_LC(%rsp), %rax
	xorq	$MASHX, %rax
	addq	%rcx, %rax
	andl	$32767, %eax
	movq	%rax, S_LC(%rsp)	/* longcode = MASH(longcode, split1 + split2) */
	cmpq	%rdx, %rsi
	jne	.Lnt

	/* Region T (refine_trivial, C 405-452), Map T; split1 = rdx.
	   gptr = GRAPHROW(g, lab[split1], M); prev = 0;
	   for (cell1 = 0; cell1 < n; cell1 = next) { next = count[cell1];
	     cell2 = end of the cell at cell1;
	     if (cell1 == cell2) { if (cell1 != 0) count[prev] = next; continue; }
	     partition [cell1, cell2] by gptr (c1, c2); prev = cell1;
	     if (c2 >= cell1 && c1 <= cell2) { split the cell; link c1 } }
	   rdi gptr, r8 cell1, r9 cell2, r10 next, r11 prev, rsi c1, rdx c2. */
	movslq	(%r12,%rdx,4), %rdi
	imulq	S_STRIDE(%rsp), %rdi
	addq	S_G(%rsp), %rdi		/* gptr */
	xorl	%r11d, %r11d		/* prev = 0 */
	xorl	%r8d, %r8d		/* cell1 = 0 */
.Lt_cell:				/* loop head: cell1, prev */
	cmpq	%rbp, %r8
	jge	.Lmain
	movslq	(%r14,%r8,4), %r10	/* next = count[cell1] */
	movq	%r8, %r9		/* cell2 = cell1 */
.Lt_scan:
	cmpl	%r15d, (%r13,%r9,4)
	jle	.Lt_scanned
	incq	%r9
	jmp	.Lt_scan
.Lt_scanned:
	cmpq	%r8, %r9
	jne	.Lt_split
	testq	%r8, %r8
	je	.Lt_single
	movl	%r10d, (%r14,%r11,4)	/* count[prev] = next */
.Lt_single:
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Lt_cell
.Lt_split:
	movq	%r8, %rsi		/* c1 = cell1 */
	movq	%r9, %rdx		/* c2 = cell2 */
.Lt_part:				/* while (c1 <= c2): lab[cell1, c1) in gptr,
					   lab(c2, cell2] not in gptr */
	cmpq	%rdx, %rsi
	jg	.Lt_parted
	movslq	(%r12,%rsi,4), %rcx	/* labc1 = lab[c1] */
	movq	%rcx, %rax
	shrq	$6, %rax
	movabsq	$MIN, %rbx
	shrq	%cl, %rbx
	testq	%rbx, (%rdi,%rax,8)	/* ISELEMENT(gptr, labc1) */
	je	.Lt_out
	incq	%rsi			/* ++c1 */
	jmp	.Lt_part
.Lt_out:
	movl	(%r12,%rdx,4), %eax
	movl	%eax, (%r12,%rsi,4)	/* lab[c1] = lab[c2] */
	movl	%ecx, (%r12,%rdx,4)	/* lab[c2] = labc1 */
	decq	%rdx			/* --c2 */
	jmp	.Lt_part
.Lt_parted:				/* here c1 = c2 + 1 */
	movq	%r8, %r11		/* prev = cell1 */
	cmpq	%r8, %rdx
	jl	.Lt_next		/* c2 < cell1 */
	cmpq	%r9, %rsi
	jg	.Lt_next		/* c1 > cell2 */
	movl	%r15d, (%r13,%rdx,4)	/* ptn[c2] = level */
	movq	S_LC(%rsp), %rax
	xorq	$MASHX, %rax
	addq	%rdx, %rax
	andl	$32767, %eax
	movq	%rax, S_LC(%rsp)	/* longcode = MASH(longcode, c2) */
	movq	S_PNC(%rsp), %rax
	incl	(%rax)			/* ++*numcells */
	movq	A_ACT(%rsp), %rbx
	movq	%r8, %rax
	shrq	$6, %rax
	leaq	(%rbx,%rax,8), %rbx	/* &active[cell1 >> 6] */
	movq	%r8, %rcx
	movabsq	$MIN, %rax
	shrq	%cl, %rax		/* bit(cell1) */
	testq	%rax, (%rbx)		/* ISELEMENT(active, cell1) */
	jne	.Lt_addc1
	movq	%rdx, %rcx
	subq	%r8, %rcx		/* c2 - cell1 */
	movq	%r9, %rbx
	subq	%rsi, %rbx		/* cell2 - c1 */
	cmpq	%rbx, %rcx
	jge	.Lt_addc1
	movq	A_ACT(%rsp), %rbx
	movq	%r8, %rax
	shrq	$6, %rax
	leaq	(%rbx,%rax,8), %rbx
	movq	%r8, %rcx
	movabsq	$MIN, %rax
	shrq	%cl, %rax
	orq	%rax, (%rbx)		/* ADDELEMENT(active, cell1) */
	cmpq	%r8, %rdx
	jne	.Lt_link
	movq	%r8, S_HINT(%rsp)	/* if (c2 == cell1) hint = cell1 */
	jmp	.Lt_link
.Lt_addc1:
	movq	A_ACT(%rsp), %rbx
	movq	%rsi, %rax
	shrq	$6, %rax
	leaq	(%rbx,%rax,8), %rbx
	movq	%rsi, %rcx
	movabsq	$MIN, %rax
	shrq	%cl, %rax
	orq	%rax, (%rbx)		/* ADDELEMENT(active, c1) */
	cmpq	%r9, %rsi
	jne	.Lt_link
	movq	%rsi, S_HINT(%rsp)	/* if (c1 == cell2) hint = c1 */
.Lt_link:
	movl	%r10d, (%r14,%rsi,4)	/* count[c1] = next */
	movl	%esi, (%r14,%r8,4)	/* count[cell1] = c1 */
	movq	%rsi, %r11		/* prev = c1 */
.Lt_next:
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Lt_cell

	/* Region W (C 268-276): the workset of a nontrivial splitter, Map T on entry;
	   rdx split1, rsi split2, rdi workset, r8 wlo / i, r9 wn, r10 v1, r11 v2.
	   EMPTYSET(workset, m) (top word first, as nauty.h's EMPTYSET0);
	   for (i = split1; i <= split2; ++i) ADDELEMENT(workset, lab[i]);
	   for (wlo = 0; workset[wlo] == 0; ++wlo); for (wn = m; workset[wn-1] == 0; --wn);
	   wn -= wlo; v1 = lab[split1]; v2 = lab[split2];
	   longcode = MASH(longcode, split2 - split1 + 1). */
.Lnt:
	movq	S_WS(%rsp), %rdi
	movq	S_M(%rsp), %rax		/* k = m */
.Lnt_clear:				/* workset[k, m) = 0 */
	testq	%rax, %rax
	je	.Lnt_cleared
	decq	%rax
	movq	$0, (%rdi,%rax,8)
	jmp	.Lnt_clear
.Lnt_cleared:
	movq	%rdx, %r8		/* i = split1 */
.Lnt_add:
	cmpq	%rsi, %r8
	jg	.Lnt_added
	movslq	(%r12,%r8,4), %rcx
	movq	%rcx, %rax
	shrq	$6, %rax
	leaq	(%rdi,%rax,8), %r9
	movabsq	$MIN, %rax
	shrq	%cl, %rax
	orq	%rax, (%r9)		/* ADDELEMENT(workset, lab[i]) */
	incq	%r8
	jmp	.Lnt_add
.Lnt_added:
	xorl	%r8d, %r8d		/* wlo = 0 */
.Lnt_wlo:
	cmpq	$0, (%rdi,%r8,8)
	jne	.Lnt_wlo_done
	incq	%r8
	jmp	.Lnt_wlo
.Lnt_wlo_done:
	movq	S_M(%rsp), %r9		/* wn = m */
.Lnt_wn:
	cmpq	$0, -8(%rdi,%r9,8)
	jne	.Lnt_wn_done
	decq	%r9
	jmp	.Lnt_wn
.Lnt_wn_done:
	subq	%r8, %r9		/* wn -= wlo */
	movslq	(%r12,%rdx,4), %r10	/* v1 = lab[split1] */
	movslq	(%r12,%rsi,4), %r11	/* v2 = lab[split2] */
	leaq	1(%rsi), %rcx
	subq	%rdx, %rcx		/* split2 - split1 + 1 */
	movq	S_LC(%rsp), %rax
	xorq	$MASHX, %rax
	addq	%rcx, %rax
	andl	$32767, %eax
	movq	%rax, S_LC(%rsp)	/* longcode = MASH(longcode, split2 - split1 + 1) */
	/* The counting mode (the C's per-element test split2 == split1 + 1, hoisted). */
	leaq	1(%rdx), %rax
	cmpq	%rax, %rsi
	jne	.Lnt_window
	movq	$1, S_MODE(%rsp)
	movq	%r10, %rax
	shrq	$6, %rax
	movq	S_G(%rsp), %rbx
	leaq	(%rbx,%rax,8), %rbx	/* g + 8 * (v1 >> 6) */
	movq	%r10, %rcx
	movabsq	$MIN, %r13
	shrq	%cl, %r13		/* bit(v1) */
	movq	%r11, %rax
	shrq	$6, %rax
	movq	S_G(%rsp), %r15
	leaq	(%r15,%rax,8), %r15	/* g + 8 * (v2 >> 6) */
	movq	%r11, %rcx
	movabsq	$MIN, %rbp
	shrq	%cl, %rbp		/* bit(v2) */
	cmpq	%r10, %r11
	jne	.Lnt_go
	xorl	%ebp, %ebp		/* v2 == v1: no second test */
	jmp	.Lnt_go
.Lnt_window:
	movq	$0, S_MODE(%rsp)
	leaq	(%r8,%r9), %rax		/* wlo + wn */
	movq	S_G(%rsp), %rbx
	leaq	(%rbx,%rax,8), %rbx	/* g + 8 * (wlo + wn) */
	leaq	(%rdi,%rax,8), %r13	/* workset + 8 * (wlo + wn) */
	movq	%r9, %r15
	negq	%r15			/* -wn */
.Lnt_go:
	xorl	%r8d, %r8d		/* cell1 = 0 */
	xorl	%r11d, %r11d		/* prev = 0 */

	/* Region N (C 278-400): the nontrivial pass over the cell list, Map N.
	   At .Ln_cell: r8 cell1, r11 prev. In a nonsingleton cell: r9 cell2, rdi bucket. */
.Ln_cell:				/* loop head: cell1, prev */
	cmpq	S_N(%rsp), %r8
	jge	.Ln_done
	movslq	(%r14,%r8,4), %r10	/* next = count[cell1] */
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %edx
	movq	%r8, %r9		/* cell2 = cell1 */
.Ln_scan:
	cmpl	%edx, (%rsi,%r9,4)
	jle	.Ln_scanned
	incq	%r9
	jmp	.Ln_scan
.Ln_scanned:
	cmpq	%r8, %r9
	jne	.Ln_split
	testq	%r8, %r8
	je	.Ln_single
	movl	%r10d, (%r14,%r11,4)	/* count[prev] = next */
.Ln_single:
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Ln_cell
.Ln_split:
	movq	%r8, S_CELL1(%rsp)
	movq	%r10, S_NEXT(%rsp)
	movq	S_BUCKET(%rsp), %rdi
	/* Count loop (C 291-339): for i = cell1 .. cell2, cnt = |row(lab[i]) & workset|;
	   i = cell1: count[i] = bmin = bmax = cnt; bucket[cnt] = 1;
	   i > cell1: while (bmin > cnt) bucket[--bmin] = 0; while (bmax < cnt) bucket[++bmax] = 0;
	              ++bucket[cnt]; count[i] = cnt.
	   r8 i, rax cnt, rdx row offset, rcx k / bit, rsi word, r10 bmin, r11 bmax. */
.Ln_elem:				/* loop head: i in [cell1, cell2] */
	movslq	(%r12,%r8,4), %rdx
	imulq	S_STRIDE(%rsp), %rdx	/* 8 * m * lab[i] */
	xorl	%eax, %eax		/* cnt = 0 */
	cmpq	$0, S_MODE(%rsp)
	je	.Ln_window
	xorl	%ecx, %ecx
	testq	%r13, (%rbx,%rdx)	/* ISELEMENT(row, v1) */
	setne	%al
	testq	%rbp, (%r15,%rdx)	/* v2 != v1 && ISELEMENT(row, v2) */
	setne	%cl
	addq	%rcx, %rax
	jmp	.Ln_counted
.Ln_window:
	addq	%rbx, %rdx		/* row + 8 * (wlo + wn) */
	movq	%r15, %rcx		/* k = -wn */
.Ln_word:				/* cnt += POPCOUNT(workset[wlo+wn+k] & row[wlo+wn+k]) */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	popcntq	%rsi, %rsi
	addq	%rsi, %rax
	incq	%rcx
	jne	.Ln_word
.Ln_counted:
	cmpq	S_CELL1(%rsp), %r8
	jne	.Ln_bmin
	movl	%eax, (%r14,%r8,4)	/* count[i] = cnt */
	movq	%rax, %r10		/* bmin = cnt */
	movq	%rax, %r11		/* bmax = cnt */
	movl	$1, (%rdi,%rax,4)	/* bucket[cnt] = 1 */
	jmp	.Ln_enext
.Ln_bmin:				/* while (bmin > cnt) bucket[--bmin] = 0 */
	cmpq	%rax, %r10
	jle	.Ln_bmax
	decq	%r10
	movl	$0, (%rdi,%r10,4)
	jmp	.Ln_bmin
.Ln_bmax:				/* while (bmax < cnt) bucket[++bmax] = 0 */
	cmpq	%rax, %r11
	jge	.Ln_bump
	incq	%r11
	movl	$0, (%rdi,%r11,4)
	jmp	.Ln_bmax
.Ln_bump:
	incl	(%rdi,%rax,4)		/* ++bucket[cnt] */
	movl	%eax, (%r14,%r8,4)	/* count[i] = cnt */
.Ln_enext:
	incq	%r8
	cmpq	%r9, %r8
	jle	.Ln_elem
	movq	S_CELL1(%rsp), %r8
	cmpq	%r11, %r10
	jne	.Ln_groups
	leaq	(%r10,%r8), %rcx
	movq	S_LC(%rsp), %rax
	xorq	$MASHX, %rax
	addq	%rcx, %rax
	andl	$32767, %eax
	movq	%rax, S_LC(%rsp)	/* longcode = MASH(longcode, bmin + cell1) */
	jmp	.Ln_tail
	/* Group loop (C 345-365): for (i = bmin; i <= bmax; ++i) if (bucket[i]) { ... }.
	   r10 i, r11 bmax, r8 c1 (from cell1), rax bucket[i] = c2 - c1, rdx c2. */
.Ln_groups:
	movq	$-1, S_MAXCELL(%rsp)	/* maxcell = -1 */
.Ln_grp:				/* loop head: i, c1 */
	cmpq	%r11, %r10
	jg	.Ln_grouped
	movl	(%rdi,%r10,4), %eax	/* bucket[i] */
	testl	%eax, %eax
	je	.Ln_gnext
	movl	%r8d, (%rdi,%r10,4)	/* c2 = c1 + bucket[i]; bucket[i] = c1 */
	leaq	(%r10,%r8), %rcx
	movq	S_LC(%rsp), %rdx
	xorq	$MASHX, %rdx
	addq	%rcx, %rdx
	andl	$32767, %edx
	movq	%rdx, S_LC(%rsp)	/* longcode = MASH(longcode, i + c1) */
	cmpq	S_MAXCELL(%rsp), %rax
	jle	.Ln_g1
	movq	%rax, S_MAXCELL(%rsp)	/* maxcell = c2 - c1 */
	movq	%r8, S_MAXPOS(%rsp)	/* maxpos = c1 */
.Ln_g1:
	cmpq	S_CELL1(%rsp), %r8
	je	.Ln_g2
	movq	A_ACT(%rsp), %rsi
	movq	%r8, %rdx
	shrq	$6, %rdx
	leaq	(%rsi,%rdx,8), %rsi
	movq	%r8, %rcx
	movabsq	$MIN, %rdx
	shrq	%cl, %rdx
	orq	%rdx, (%rsi)		/* ADDELEMENT(active, c1) */
	cmpq	$1, %rax
	jne	.Ln_g3
	movq	%r8, S_HINT(%rsp)	/* if (c2 - c1 == 1) hint = c1 */
.Ln_g3:
	movq	S_PNC(%rsp), %rsi
	incl	(%rsi)			/* ++*numcells */
.Ln_g2:
	leaq	(%r8,%rax), %rdx	/* c2 */
	cmpq	%r9, %rdx
	jg	.Ln_g4
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %ecx
	movl	%ecx, -4(%rsi,%rdx,4)	/* if (c2 <= cell2) ptn[c2-1] = level */
.Ln_g4:
	movq	%rdx, %r8		/* c1 = c2 */
.Ln_gnext:
	incq	%r10
	jmp	.Ln_grp
.Ln_grouped:
	/* C 366-367: for (i = cell1; i <= cell2; ++i) workperm[bucket[count[i]]++] = lab[i];
	   (the bucket store first, then the workperm store). r10 i, rsi workperm. */
	movq	S_CELL1(%rsp), %r10
	movq	S_WP(%rsp), %rsi
.Ln_place:
	cmpq	%r9, %r10
	jg	.Ln_placed
	movslq	(%r14,%r10,4), %rax	/* count[i] */
	movslq	(%rdi,%rax,4), %rcx	/* bucket[count[i]] */
	leaq	1(%rcx), %rdx
	movl	%edx, (%rdi,%rax,4)	/* bucket[count[i]]++ */
	movl	(%r12,%r10,4), %edx
	movl	%edx, (%rsi,%rcx,4)	/* workperm[...] = lab[i] */
	incq	%r10
	jmp	.Ln_place
.Ln_placed:
	/* C 368: for (i = cell1; i <= cell2; ++i) lab[i] = workperm[i]. */
	movq	S_CELL1(%rsp), %r10
.Ln_copy:
	cmpq	%r9, %r10
	jg	.Ln_copied
	movl	(%rsi,%r10,4), %eax
	movl	%eax, (%r12,%r10,4)
	incq	%r10
	jmp	.Ln_copy
.Ln_copied:
	/* C 369-373: if (!ISELEMENT(active, cell1)) { ADDELEMENT(active, cell1);
	   DELELEMENT(active, maxpos); } */
	movq	S_CELL1(%rsp), %r8
	movq	A_ACT(%rsp), %rsi
	movq	%r8, %rax
	shrq	$6, %rax
	leaq	(%rsi,%rax,8), %rdx
	movq	%r8, %rcx
	movabsq	$MIN, %rax
	shrq	%cl, %rax
	testq	%rax, (%rdx)
	jne	.Ln_tail
	orq	%rax, (%rdx)		/* ADDELEMENT(active, cell1) */
	movq	S_MAXPOS(%rsp), %rcx
	movq	%rcx, %rax
	shrq	$6, %rax
	leaq	(%rsi,%rax,8), %rdx
	movabsq	$MIN, %rax
	shrq	%cl, %rax
	notq	%rax
	andq	%rax, (%rdx)		/* DELELEMENT(active, maxpos) */
	/* C 375-388: count[cell1] = next; prev = cell1;
	   for (c1 = cell1; c1 <= cell2; c1 = c2 + 1) { c2 = end of the cell at c1;
	     if (c1 != c2 && c1 != cell1) { count[c1] = next; count[prev] = c1; prev = c1; } }
	   r8 cell1, r9 cell2, r10 next, r11 prev, rax c1, rcx c2, rsi ptn, edx level. */
.Ln_tail:
	movq	S_NEXT(%rsp), %r10
	movl	%r10d, (%r14,%r8,4)	/* count[cell1] = next */
	movq	%r8, %r11		/* prev = cell1 */
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %edx
	movq	%r8, %rax		/* c1 = cell1 */
.Ln_sub:				/* loop head: c1, prev */
	cmpq	%r9, %rax
	jg	.Ln_subdone
	movq	%rax, %rcx		/* c2 = c1 */
.Ln_subscan:
	cmpl	%edx, (%rsi,%rcx,4)
	jle	.Ln_subcell
	incq	%rcx
	jmp	.Ln_subscan
.Ln_subcell:
	cmpq	%rax, %rcx
	je	.Ln_subnext
	cmpq	%r8, %rax
	je	.Ln_subnext
	movl	%r10d, (%r14,%rax,4)	/* count[c1] = next */
	movl	%eax, (%r14,%r11,4)	/* count[prev] = c1 */
	movq	%rax, %r11		/* prev = c1 */
.Ln_subnext:
	leaq	1(%rcx), %rax		/* c1 = c2 + 1 */
	jmp	.Ln_sub
.Ln_subdone:
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Ln_cell
.Ln_done:				/* back to Map T */
	movq	S_PTN(%rsp), %r13
	movq	S_LEV(%rsp), %r15
	movq	S_N(%rsp), %rbp
	jmp	.Lmain

	/* Region F (C 401-402): longcode = MASH(longcode, *numcells); *code = CLEANUP(longcode),
	   CLEANUP(l) = l % 32767 computed for 0 <= l <= 32767 as (l == 32767 ? 0 : l). */
.Lfinish:
	movq	S_PNC(%rsp), %rcx
	movslq	(%rcx), %rcx
	movq	S_LC(%rsp), %rax
	xorq	$MASHX, %rax
	addq	%rcx, %rax
	andl	$32767, %eax
	xorl	%ecx, %ecx
	cmpl	$32767, %eax
	cmove	%ecx, %eax
	movq	A_CODE(%rsp), %rcx
	movl	%eax, (%rcx)
	addq	$FRAME, %rsp
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
.Lold:					/* blocks too small: the old refine allocates them */
	jmp	0x407d10
	.size t3_refine, .-t3_refine

	/* 4 bytes of padding 0x409ffc..0x40a000, its own chunk, so that t3_refine's chunk (chunk054)
	   stays exactly t3_refine */
	.globl t3_pad0
	.type t3_pad0,@function
t3_pad0:
	.p2align 6
	.size t3_pad0, .-t3_pad0

/* t3_isautom(g, perm, digraph, m, n): naugraph.c's isautom for undirected graphs (contract
   Dispatch.IsautomC: rdi g, rsi perm, edx digraph = 0 (ignored), ecx m, r8d n; SysV.Call 96;
   no calls, no statics, no memory writes except the three pushes). The C
   (iter2-design.md §3, track 1's isautom with bsr for the bit search):

     for (i = 0; i < n; ++i) {                                          .Lia_row
         pg = g + m*i; pgp = g + m*perm[i];
         w = SETWD(i); x = pg[w] & (0x7fffffffffffffff >> SETBT(i));
         for (;;) {                                                     .Lia_bits
             while (x != 0) {
                 b = 63 - bsr(x); x ^= 1 << bsr(x);
                 pj = perm[64*w + b];
                 if (!ISELEMENT(pgp, pj)) return FALSE;                 .Lia_false
             }
             if (++w == m) break;                                       .Lia_word
             x = pg[w];
         }
     }                                                                  .Lia_next
     return TRUE;                                                       .Lia_true

   Stack: 3 pushes (rbx, rbp, r12) = 24 bytes below the return address, of the 96 allowed.
   Register maps (all 64-bit, every index non-negative and < 2^37):
     Map R (.Lia_row head): rdi g, rsi perm, r8 n, r9 m (zero-extended), r10 i,
                            r11 pg = g + 8*m*i.
     Map B (.Lia_bits head): Map R plus rbx pgp = g + 8*m*perm[i], rbp w, r12 x;
                            rax, rcx, rdx scratch.
   bsr(x) (x != 0) is 63 - clz(x), so b = clz(x) = 63 - bsr(x) and the index 64*w + b is
   computed as 64*w + 63 - bsr(x). ISELEMENT(pgp, pj) is `test mask, pgp[pj >> 6]` with
   mask = 0x8000000000000000 >> (pj & 63) (shrq %cl uses cl & 63). Flags are never read after
   a shift by cl. perm entries are read with movslq (they are < n < 2^31).
   Deviations from the C: none in the loop structure; inside .Lia_bits the bit is cleared
   (xor with 1 << bsr(x)) before perm is read, as in the C. */
	.p2align 6
	.globl t3_isautom
	.type t3_isautom,@function
t3_isautom:
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	movl	%ecx, %r9d		/* m */
	movl	%r8d, %r8d		/* n */
	xorl	%r10d, %r10d		/* i = 0 */
	movq	%rdi, %r11		/* pg = g */
.Lia_row:				/* head, Map R */
	cmpq	%r8, %r10
	jae	.Lia_true		/* i >= n */
	movslq	(%rsi,%r10,4), %rbx	/* perm[i] */
	imulq	%r9, %rbx		/* m * perm[i] */
	leaq	(%rdi,%rbx,8), %rbx	/* pgp */
	movq	%r10, %rbp
	shrq	$6, %rbp		/* w = SETWD(i) */
	movq	%r10, %rcx		/* cl & 63 = SETBT(i) */
	movabsq	$0x7fffffffffffffff, %r12
	shrq	%cl, %r12
	andq	(%r11,%rbp,8), %r12	/* x = pg[w] & bits after i */
.Lia_bits:				/* head, Map B */
	testq	%r12, %r12
	je	.Lia_word		/* x == 0 */
	bsrq	%r12, %rcx		/* rcx = bsr(x) = 63 - b */
	movl	$1, %eax
	shlq	%cl, %rax
	xorq	%rax, %r12		/* x ^= 1 << bsr(x) */
	movq	%rbp, %rax
	shlq	$6, %rax
	addq	$63, %rax
	subq	%rcx, %rax		/* 64*w + b */
	movslq	(%rsi,%rax,4), %rcx	/* pj = perm[64*w + b] */
	movq	%rcx, %rdx
	shrq	$6, %rdx		/* SETWD(pj) */
	movq	(%rbx,%rdx,8), %rdx	/* pgp[SETWD(pj)] */
	movabsq	$MIN, %rax
	shrq	%cl, %rax		/* bit(pj) */
	testq	%rax, %rdx
	je	.Lia_false		/* !ISELEMENT(pgp, pj) */
	jmp	.Lia_bits
.Lia_word:
	incq	%rbp			/* ++w */
	cmpq	%r9, %rbp
	je	.Lia_next		/* w == m */
	movq	(%r11,%rbp,8), %r12	/* x = pg[w] */
	jmp	.Lia_bits
.Lia_next:
	incq	%r10			/* ++i */
	leaq	(%r11,%r9,8), %r11	/* pg += m */
	jmp	.Lia_row
.Lia_true:
	movl	$1, %eax
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
.Lia_false:
	xorl	%eax, %eax
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
	.size t3_isautom, .-t3_isautom

	/* filler up to the end of track 4's code segment; its own symbol makes it its own chunk
	   in gen_dense.py, so that t3_refine's chunk holds only t3_refine */
	.globl t3_free
	.type t3_free,@function
t3_free:
	.nops 0x40ce15 - 0x4098c0 - (. - t3_refine), 11
	.section .note.GNU-stack,"",@progbits
