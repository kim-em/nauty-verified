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
	jmp	t3_ini			/* D15-IU: was cmpq %rbp,%rax; jge .Linit_done (5 bytes); .Linit_s is dead */
.Linit_s:				/* singletons (ptn[cell1] <= level): cell1 = cell1 + 1 */
	cmpl	%r15d, (%r13,%rax,4)
	jg	.Linit_ns
	incq	%rax
	cmpq	%rbp, %rax
	jl	.Linit_s
	jmp	.Linit_done
.Linit_ns:
	movq	%rax, %rcx		/* cell2 = cell1 */
.Linit_scan:				/* for (; ptn[cell2] > level; ++cell2) */
	incq	%rcx
	cmpl	%r15d, (%r13,%rcx,4)
	jg	.Linit_scan
	movl	%ecx, 4(%r14,%rax,4)	/* cellend: count[cell1+1] = cell2 */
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
	cmpl	%r15d, (%r13,%rdx,4)
	jle	.Lsplit2_done
	testl	%edx, %edx
	je	.Lsplit2_end		/* split1 = 0: a cell start */
	cmpl	%r15d, -4(%r13,%rdx,4)
	jle	.Lsplit2_end		/* ptn[split1-1] <= level: a cell start */
.Lsplit2:				/* not a start: for (; ptn[split2] > level; ++split2) */
	incq	%rsi
	cmpl	%r15d, (%r13,%rsi,4)
	jg	.Lsplit2
	jmp	.Lsplit2_done
.Lsplit2_end:
	movslq	4(%r14,%rdx,4), %rsi	/* cellend: split2 = count[split1+1] */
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
	cmpl	%r15d, (%r13,%r8,4)
	jle	.Lt_scanned
	movslq	4(%r14,%r8,4), %r9	/* cellend: cell2 = count[cell1+1] */
.Lt_split:
	movq	%r8, %rsi		/* c1 = cell1 */
	movq	%r9, %rdx		/* c2 = cell2 */
.Lt_part:				/* do { } while (c1 <= c2) (c1 < c2 at entry) */
	movslq	(%r12,%rsi,4), %rcx	/* labc1 = lab[c1] */
.Lt_test:				/* rcx = lab[c1] */
	movq	%rcx, %rax
	shrq	$6, %rax
	movq	(%rdi,%rax,8), %rbx
	shlq	%cl, %rbx		/* bit labc1 of the row to the sign */
	testq	%rbx, %rbx		/* (shl by 0 leaves the flags unchanged) */
	jns	.Lt_out			/* !ISELEMENT(gptr, labc1) */
	incq	%rsi			/* ++c1 */
	cmpq	%rdx, %rsi
	jle	.Lt_part
	jmp	.Lt_parted
	/* DM-T1: the run of out-steps at a fixed c1. Each step of the C swaps lab[c1] and lab[c2]
	   and tests the new lab[c1]; here lab[c1]'s store is deferred to the end of the run
	   (.Lt_oin / .Lt_oend): inside the run lab[c1] is held in rcx (labc1), lab[c2] is
	   never c1 (c1 < c2 there), so every other load and store is the C's.
	   At .Lt_out: rcx = labc1 = lab[c1] (just loaded at .Lt_part), not in gptr; c1 <= c2. */
.Lt_out:
	jmp	t3_rout			/* DM-T2: the out-step run, out of line */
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
	cmpq	%r8, %rdx
	je	.Lt_e1
	movl	%edx, 4(%r14,%r8,4)	/* cellend: count[cell1+1] = c2 */
.Lt_e1:
	cmpq	%r9, %rsi
	je	.Lt_e2
	movl	%r9d, 4(%r14,%rsi,4)	/* cellend: count[c1+1] = cell2 */
.Lt_e2:
	movl	%r10d, (%r14,%rsi,4)	/* count[c1] = next */
	movl	%esi, (%r14,%r8,4)	/* count[cell1] = c1 */
	movq	%rsi, %r11		/* prev = c1 */
.Lt_next:
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Lt_cell
.Lt_scanned:
	testq	%r8, %r8
	je	.Lt_single
	movl	%r10d, (%r14,%r11,4)	/* count[prev] = next */
.Lt_single:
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
	jmp	.Lrs_p		/* DM-S1: same word -> mode 2 (v2 == v1 is a same-word case) */
.Lnt_window:
	movq	$0, S_MODE(%rsp)
	leaq	(%r8,%r9), %rax		/* wlo + wn */
	movq	S_G(%rsp), %rbx
	leaq	(%rbx,%rax,8), %rbx	/* g + 8 * (wlo + wn) */
	leaq	(%rdi,%rax,8), %r13	/* workset + 8 * (wlo + wn) */
	movq	%r9, %r15
	negq	%r15			/* -wn */
	movq	S_STRIDE(%rsp), %rbp	/* window mode: rbp = stride */
	jmp	t3_we			/* D16-WE: was cmpq $1, %r9; jne .Lnt_go (6 bytes) */
	nop
	jmp	.Lrs_w			/* DM-S1: wn == 1 -> mode 2 */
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
	cmpl	%edx, (%rsi,%r8,4)
	jle	.Ln_scanned
	movslq	4(%r14,%r8,4), %r9	/* cellend: cell2 = count[cell1+1] */
.Ln_split:
	movq	%r8, S_CELL1(%rsp)
	movq	%r10, S_NEXT(%rsp)
	/* Count loop (track 2's refine_cells shape): for i = cell1 .. cell2,
	   count[i] = cnt = |row(lab[i]) & workset|; bmin = min cnt, bmax = max cnt (cmov).
	   The bucket is filled afterwards, only for a cell that splits. */
	movl	$0x7fffffff, %r10d	/* bmin */
	movq	$-1, %r11		/* bmax */
	cmpq	$1, S_MODE(%rsp)
	jb	.Ln_welem
	ja	.Ln_s2			/* DM-S1: mode 2, one word */
	movq	S_STRIDE(%rsp), %rdi	/* pair mode: rdi = stride */
	jmp	.Lrc_p			/* DN-EQ */
.Ln_pelem:				/* pair mode */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rdi, %rdx
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	testq	%r13, (%rbx,%rdx)
	setne	%al
	testq	%rbp, (%r15,%rdx)
	setne	%cl
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Ln_pelem
	jmp	.Ln_counted
.Ln_s2:
	jmp	.Lrs_loop		/* DM-S1 (a jmp: no jcc leaves t3_refine) */
.Ln_welem:				/* window mode; rbp = stride */
	jmp	.Lrc_w			/* DN-EQ */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	xorl	%eax, %eax
	addq	%rbx, %rdx
	movq	%r15, %rcx
	testb	$1, %cl
	je	.Ln_w2			/* wn even */
	movq	(%r13,%rcx,8), %rax
	andq	(%rdx,%rcx,8), %rax
	popcntq	%rax, %rax
	incq	%rcx
	je	.Ln_wdone
.Ln_w2:
	testb	$2, %cl
	je	.Ln_word		/* -rcx = 0 mod 4 */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$2, %rcx
	je	.Ln_wdone
.Ln_word:				/* four words per pass */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	movq	16(%r13,%rcx,8), %rsi
	andq	16(%rdx,%rcx,8), %rsi
	movq	24(%r13,%rcx,8), %rdi
	andq	24(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$4, %rcx
	jne	.Ln_word
.Ln_wdone:
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Ln_welem
.Ln_counted:
	movq	S_BUCKET(%rsp), %rdi
	movq	S_CELL1(%rsp), %r8
	cmpq	%r11, %r10
	jne	.Ln_fill
	leaq	1(%r9), %rax
	subq	%r8, %rax
	movl	%eax, (%rdi,%r10,4)	/* bucket[bmin] = cell2 + 1 - cell1 (the old member loop's bucket) */
	leaq	(%r10,%r8), %rcx
	movq	S_LC(%rsp), %rax
	xorq	$MASHX, %rax
	addq	%rcx, %rax
	andl	$32767, %eax
	movq	%rax, S_LC(%rsp)	/* longcode = MASH(longcode, bmin + cell1) */
	movq	S_NEXT(%rsp), %r10
	movl	%r10d, (%r14,%r8,4)	/* count[cell1] = next */
	movl	%r9d, 4(%r14,%r8,4)	/* cellend: count[cell1+1] = cell2 */
	movq	%r8, %r11		/* prev = cell1 */
	jmp	.Ln_subdone
.Ln_fill:
	jmp	t3_rb2			/* DN-B2 */
.Ln_fill1:
	movq	%r10, %rax
.Ln_zero:				/* bucket[bmin..bmax] = 0 */
	movl	$0, (%rdi,%rax,4)
	incq	%rax
	cmpq	%r11, %rax
	jle	.Ln_zero
	movq	%r8, %rax
.Ln_tally:				/* ++bucket[count[i]] */
	movslq	(%r14,%rax,4), %rdx
	incl	(%rdi,%rdx,4)
	incq	%rax
	cmpq	%r9, %rax
	jle	.Ln_tally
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
	cmpl	%edx, (%rsi,%rcx,4)
	jle	.Ln_subcell
.Ln_subscan:
	incq	%rcx
	cmpl	%edx, (%rsi,%rcx,4)
	jg	.Ln_subscan
.Ln_subcell:
	cmpq	%rax, %rcx
	je	.Ln_subnext
	movl	%ecx, 4(%r14,%rax,4)	/* cellend: count[c1+1] = c2 */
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
	jmp	.Lm_r			/* D16-M2 */
.Ln_scanned:
	testq	%r8, %r8
	je	.Ln_single
	movl	%r10d, (%r14,%r11,4)	/* count[prev] = next */
.Ln_single:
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

	/* 24 bytes of padding 0x40a068..0x40a080, its own symbol (and chunk) so that t3_refine's
	   chunk (chunk054) stays exactly t3_refine. */
	.globl t3_pad0
	.type t3_pad0,@function
t3_pad0:
	.nops 0x40a140 - (0x4098c0 + (. - t3_refine)), 11	/* DM-T2: t3_targetcell stays at 0x40a140 */
	.size t3_pad0, .-t3_pad0

/* t3_targetcell(g, lab, ptn, level, tc_level, digraph, hint, m, n): naugraph.c's targetcell
   (contract NautyState.targetcellContract), as the reference C of lead/iter2-design.md §2:
   two-position cells v2 by two bit tests per earlier cell v1, other cells by the window
   [wlo, whi] of workset.

   Arguments: rdi g, rsi lab, rdx ptn, ecx level, r8d tc_level, r9d digraph (never read);
   at entry 8(%rsp) hint, 16(%rsp) m, 24(%rsp) n (ints: the low 4 bytes, sign-extended).

   Entry guard G: if workperm_sz < n, workset_sz < m or bucket_sz < n + 2 (unsigned 64-bit,
   n and m sign-extended; the same compares in the same order as t3_refine's), tail-jump to the
   old targetcell 0x4091b0 (.Ltc_old) with the entry state: only rax, r10, r11 and the flags
   are written on that path, no memory.
   H (hint) and F (level > tc_level) run before the prologue and return directly; they write
   only caller-saved registers (rax, r9, r10, r11, flags) and no memory.

   Stack (from .Ltc_S on): 6 pushes + a 72-byte frame = 120 bytes below the entry rsp (the
   contract reserves 200). No calls.

   Frame (offsets from rsp after the prologue), every slot 8 bytes:
     T_G    g                         T_M    m (sign-extended)
     T_LEV  level (zero-extended)     T_LAB  lab
     T_PTN  ptn                       T_WP   workperm
     T_NNT  nnt                       T_WS   workset
     T_WPC  workperm + 4 * nnt (the cached first vertices lab[workperm[v]])
   Saved registers above the frame: r15 at 72, r14 80, r13 88, r12 96, rbp 104, rbx 112;
   return address at 120.

   Register maps (at each loop head):
     .Ltc_F    (F scan)   r9 i, rax n, rdx ptn, ecx level
     .Ltc_S    (S cells)  rax i, rbp nnt, r9 n, r13 ptn, ecx level, r14 workperm
     .Ltc_Sscan           same as .Ltc_S
     .Ltc_I    (I init)   rax i, rbp nnt, r12 lab, r14 workperm, r15 bucket, r11 wpc
     .Ltc_R    (R rows)   rbx v2, r15 bucket; everything else in the frame
     .Ltc_P    (P pairs)  rcx v1, rdx c2, rsi maskA, rdi ga = g + 8 (a >> 6), r8 maskB,
                          r9 gb = g + 8 (b >> 6), r11 wpc, rbp m, rbx v2, r15 bucket
     .Ltc_W1   (W1 range) rsi j, rdi wlo, r8 whi, r11d level, r12 lab, r13 ptn, rdx c2 = 0,
                          rbx v2, r15 bucket
     .Ltc_W2   (W2 clear) r9 w, rdi wlo, r8 whi, r10 workset, (W1's rax s, r11d, r12, r13, rdx)
     .Ltc_W3   (W3 add)   rsi j, r10 workset, r11d level, r12 lab, r13 ptn, rdi wlo, r8 whi,
                          rdx c2 = 0, rbx v2, r15 bucket
     .Ltc_W4   (W4 rows)  rcx v1, rdx c2, rdi wlo, r8 whi, r11 wpc, r12 workset, rbp m,
                          rbx v2, r15 bucket
     .Ltc_W5   (W5 words) W4's map + rax gp, rsi w, r9 s1, r10 s2 (r13, r14 scratch)
     .Ltc_A    (A best)   rcx i, rax v1, rdx best (sign-extended), rsi nnt, r15 bucket
   mask(v) = 0x8000000000000000 >> (v & 63) (shrq %cl, flags never read after it); v is in
   word v >> 6. Every index and pointer computation is 64-bit; indices are non-negative. */

	.set	T_G, 0
	.set	T_M, 8
	.set	T_LEV, 16
	.set	T_LAB, 24
	.set	T_PTN, 32
	.set	T_WP, 40
	.set	T_NNT, 48
	.set	T_WS, 56
	.set	T_WPC, 64
	.set	TFRAME, 72

	.p2align 6
	.globl t3_targetcell
	.type t3_targetcell,@function
t3_targetcell:
	/* G: the guard. */
	movslq	24(%rsp), %rax		/* n */
	cmpq	0x4303b0, %rax		/* workperm_sz */
	ja	.Ltc_old
	movslq	16(%rsp), %r10		/* m */
	cmpq	0x4303c0, %r10		/* workset_sz */
	ja	.Ltc_old
	leaq	2(%rax), %r11		/* n + 2 */
	cmpq	0x4303a0, %r11		/* bucket_sz */
	ja	.Ltc_old
	/* H: if (hint >= 0 && ptn[hint] > level && (hint == 0 || ptn[hint-1] <= level))
	   return hint.  r9 hint (sign-extended). */
	movslq	8(%rsp), %r9
	testq	%r9, %r9
	js	.Ltc_H_no
	cmpl	%ecx, (%rdx,%r9,4)
	jle	.Ltc_H_no
	testq	%r9, %r9
	je	.Ltc_H_yes
	cmpl	%ecx, -4(%rdx,%r9,4)
	jg	.Ltc_H_no
.Ltc_H_yes:
	movq	%r9, %rax
	ret
.Ltc_H_no:
	cmpl	%r8d, %ecx		/* level <= tc_level: the S path */
	jle	.Ltc_Sentry
	/* F: for (i = 0; i < n && ptn[i] <= level; ++i) {} return i == n ? 0 : i; */
	xorl	%r9d, %r9d		/* i = 0 */
.Ltc_F:					/* loop head */
	cmpq	%rax, %r9
	jge	.Ltc_F_none		/* i == n */
	cmpl	%ecx, (%rdx,%r9,4)
	jg	.Ltc_F_found
	incq	%r9
	jmp	.Ltc_F
.Ltc_F_none:
	xorl	%eax, %eax
	ret
.Ltc_F_found:
	movq	%r9, %rax
	ret

.Ltc_Sentry:
	/* Prologue. */
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	subq	$TFRAME, %rsp
	movq	%rdi, T_G(%rsp)
	movq	%r10, T_M(%rsp)
	movl	%ecx, %r11d
	movq	%r11, T_LEV(%rsp)
	movq	%rsi, T_LAB(%rsp)
	movq	%rdx, T_PTN(%rsp)
	movq	0x4303b8, %r14		/* workperm */
	movq	%r14, T_WP(%rsp)
	movq	0x4303c8, %r11		/* workset */
	movq	%r11, T_WS(%rsp)
	movq	0x4303a8, %r15		/* bucket */
	movq	%rsi, %r12		/* lab */
	movq	%rdx, %r13		/* ptn */
	movq	%rax, %r9		/* n */
	/* S: i = nnt = 0; while (i < n) { if (ptn[i] > level) { workperm[nnt++] = i;
	   while (ptn[i] > level) ++i; } ++i; } */
	xorl	%eax, %eax		/* i */
	xorl	%ebp, %ebp		/* nnt */
.Ltc_S:					/* loop head */
	jmp	t3_tcs			/* D15-TS: was cmpq %r9,%rax; jge .Ltc_S_done (5 bytes); the old S loop is dead */
	cmpl	%ecx, (%r13,%rax,4)
	jle	.Ltc_S_next
	movl	%eax, (%r14,%rbp,4)	/* workperm[nnt] = i */
	incq	%rbp
.Ltc_Sscan:				/* loop head: while (ptn[i] > level) ++i */
	cmpl	%ecx, (%r13,%rax,4)
	jle	.Ltc_S_next
	incq	%rax
	jmp	.Ltc_Sscan
.Ltc_S_next:
	incq	%rax
	jmp	.Ltc_S
.Ltc_S_done:
	testq	%rbp, %rbp
	jne	.Ltc_Iinit
	movq	%r9, %rax		/* nnt == 0: return n */
	jmp	.Ltc_ret
.Ltc_Iinit:
	/* I: for (i = 0; i < nnt; ++i) { bucket[i] = 0; workperm[nnt+i] = lab[workperm[i]]; } */
	movq	%rbp, T_NNT(%rsp)
	leaq	(%r14,%rbp,4), %r11	/* wpc = workperm + 4 nnt */
	movq	%r11, T_WPC(%rsp)
	xorl	%eax, %eax		/* i */
.Ltc_I:					/* loop head */
	cmpq	%rbp, %rax
	jge	.Ltc_I_done
	movl	$0, (%r15,%rax,4)	/* bucket[i] = 0 */
	movslq	(%r14,%rax,4), %rcx
	movl	(%r12,%rcx,4), %ecx
	movl	%ecx, (%r11,%rax,4)	/* workperm[nnt + i] = lab[workperm[i]] */
	incq	%rax
	jmp	.Ltc_I
.Ltc_I_done:
	movl	$1, %ebx		/* v2 = 1 */
.Ltc_R:					/* loop head: for (v2 = 1; v2 < nnt; ++v2) */
	cmpq	T_NNT(%rsp), %rbx
	jge	.Ltc_A0
	movq	T_WP(%rsp), %r14
	movslq	(%r14,%rbx,4), %rax	/* s = workperm[v2] */
	xorl	%edx, %edx		/* c2 = 0 */
	movq	T_LAB(%rsp), %r12
	movq	T_PTN(%rsp), %r13
	movq	T_LEV(%rsp), %r11
	/* DC: the P/W choice, P and W1 are in t3_tcR (out of line, before t3_free); the 15 bytes
	   cmpl/jg/movq/movslq that were here are a jmp + 10 bytes of nops, so that every later
	   address of t3_targetcell is unchanged. The old P loop and W1 below are unreachable. */
	jmp	t3_tcR
	.nops	10, 10
	movabsq	$MIN, %rsi
	shrq	%cl, %rsi		/* maskA */
	shrq	$6, %rcx
	leaq	(%r10,%rcx,8), %rdi	/* ga */
	movslq	4(%r12,%rax,4), %rcx	/* b */
	movabsq	$MIN, %r8
	shrq	%cl, %r8		/* maskB */
	shrq	$6, %rcx
	leaq	(%r10,%rcx,8), %r9	/* gb */
	movq	T_WPC(%rsp), %r11
	movq	T_M(%rsp), %rbp
	xorl	%ecx, %ecx		/* v1 = 0 (v2 >= 1: at least one pass) */
.Ltc_P:					/* loop head (bottom-tested) */
	movslq	(%r11,%rcx,4), %rax	/* workperm[nnt + v1] */
	imulq	%rbp, %rax		/* m * workperm[nnt + v1] */
	xorl	%r10d, %r10d
	testq	%rsi, (%rdi,%rax,8)
	setne	%r10b			/* ISELEMENT(gp, a) */
	testq	%r8, (%r9,%rax,8)
	setne	%al			/* ISELEMENT(gp, b) */
	movzbl	%al, %eax
	xorl	%r10d, %eax		/* d */
	addl	%eax, (%r15,%rcx,4)	/* bucket[v1] += d */
	addq	%rax, %rdx		/* c2 += d */
	incq	%rcx
	cmpq	%rbx, %rcx
	jl	.Ltc_P
	jmp	.Ltc_R_store

.Ltc_W:
	/* W1: wlo = whi = SETWD(lab[s]); j = s;
	   do { ++j; w = SETWD(lab[j]); wlo = min; whi = max; } while (ptn[j] > level); */
	movslq	(%r12,%rax,4), %rdi
	shrq	$6, %rdi		/* wlo */
	movq	%rdi, %r8		/* whi */
	movq	%rax, %rsi		/* j = s */
.Ltc_W1:				/* loop head (do-while) */
	incq	%rsi
	movslq	(%r12,%rsi,4), %r9
	shrq	$6, %r9			/* w */
	cmpq	%rdi, %r9
	cmovlq	%r9, %rdi		/* if (w < wlo) wlo = w */
	cmpq	%r8, %r9
	cmovgq	%r9, %r8		/* if (w > whi) whi = w */
	cmpl	%r11d, (%r13,%rsi,4)
	jg	.Ltc_W1
	/* W2: for (w = wlo; w <= whi; ++w) workset[w] = 0; */
.Ltc_W2init:				/* t3_tcR's re-entry (several words) */
	movq	T_WS(%rsp), %r10
	movq	%rdi, %r9		/* w = wlo */
.Ltc_W2:				/* loop head */
	cmpq	%r8, %r9
	jg	.Ltc_W2_done
	movq	$0, (%r10,%r9,8)
	incq	%r9
	jmp	.Ltc_W2
.Ltc_W2_done:
	/* W3: j = s; do { ADDELEMENT(workset, lab[j]); } while (ptn[j++] > level); */
	movq	%rax, %rsi		/* j = s */
.Ltc_W3:				/* loop head (do-while) */
	movslq	(%r12,%rsi,4), %rcx
	movabsq	$MIN, %r9
	shrq	%cl, %r9
	shrq	$6, %rcx
	orq	%r9, (%r10,%rcx,8)	/* ADDELEMENT(workset, lab[j]) */
	cmpl	%r11d, (%r13,%rsi,4)
	leaq	1(%rsi), %rsi		/* j++ (lea keeps the flags) */
	jg	.Ltc_W3
	/* W4: for (v1 = 0; v1 < v2; ++v1) { gp = g + m * workperm[nnt+v1]; s1 = s2 = 0;
	   W5: for (w = wlo; w <= whi; ++w) { s1 |= workset[w] & gp[w];
	   s2 |= workset[w] & ~gp[w]; }  d = s1 != 0 && s2 != 0; bucket[v1] += d; c2 += d; } */
	movq	%r10, %r12		/* workset */
	movq	T_WPC(%rsp), %r11
	movq	T_M(%rsp), %rbp
	xorl	%ecx, %ecx		/* v1 = 0 (v2 >= 1: at least one pass) */
.Ltc_W4:				/* loop head (bottom-tested) */
	movslq	(%r11,%rcx,4), %rax
	imulq	%rbp, %rax
	movq	T_G(%rsp), %rsi
	leaq	(%rsi,%rax,8), %rax	/* gp */
	movq	%rdi, %rsi		/* w = wlo */
	xorl	%r9d, %r9d		/* s1 */
	xorl	%r10d, %r10d		/* s2 */
.Ltc_W5:				/* loop head (bottom-tested: wlo <= whi) */
	movq	(%r12,%rsi,8), %r13	/* workset[w] */
	movq	(%rax,%rsi,8), %r14	/* gp[w] */
	andq	%r13, %r14		/* workset[w] & gp[w] */
	orq	%r14, %r9
	xorq	%r14, %r13		/* workset[w] & ~gp[w] */
	orq	%r13, %r10
	incq	%rsi
	cmpq	%r8, %rsi
	jle	.Ltc_W5
	xorl	%eax, %eax
	xorl	%r13d, %r13d
	testq	%r9, %r9
	setne	%al
	testq	%r10, %r10
	setne	%r13b
	andl	%r13d, %eax		/* d */
	addl	%eax, (%r15,%rcx,4)	/* bucket[v1] += d */
	addq	%rax, %rdx		/* c2 += d */
	incq	%rcx
	cmpq	%rbx, %rcx
	jl	.Ltc_W4
.Ltc_R_store:
	movl	%edx, (%r15,%rbx,4)	/* bucket[v2] = c2 */
	incq	%rbx
	jmp	.Ltc_R

.Ltc_A0:
	/* A: v1 = 0; best = bucket[0];
	   for (i = 1; i < nnt; ++i) if (bucket[i] > best) { v1 = i; best = bucket[i]; }
	   return workperm[v1]; */
	xorl	%eax, %eax		/* v1 */
	movslq	(%r15), %rdx		/* best */
	movl	$1, %ecx		/* i */
	movq	T_NNT(%rsp), %rsi
.Ltc_A:					/* loop head */
	cmpq	%rsi, %rcx
	jge	.Ltc_A_done
	movslq	(%r15,%rcx,4), %rdi
	cmpq	%rdx, %rdi
	cmovgq	%rcx, %rax		/* bucket[i] > best: v1 = i */
	cmovgq	%rdi, %rdx		/*                   best = bucket[i] */
	incq	%rcx
	jmp	.Ltc_A
.Ltc_A_done:
	movq	T_WP(%rsp), %rcx
	movl	(%rcx,%rax,4), %eax	/* workperm[v1] */
.Ltc_ret:
	addq	$TFRAME, %rsp
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
.Ltc_old:				/* blocks too small: the old targetcell allocates them */
	jmp	0x4091b0
	.size t3_targetcell, .-t3_targetcell

	/* padding after t3_targetcell, its own symbol (and chunk) so that t3_targetcell's chunk stays
	   exactly t3_targetcell */
	.globl t3_pad1
	.type t3_pad1,@function
t3_pad1:
	.p2align 6
	.size t3_pad1, .-t3_pad1

/* t3_isautom(g, perm, digraph, m, n): naugraph.c's isautom for undirected graphs (contract
   Dispatch.IsautomC: rdi g, rsi perm, edx digraph = 0 (ignored), ecx m, r8d n; SysV.Call 96;
   no calls, no statics, no memory writes except the three pushes). Dense iteration-8
   candidate IApc (t3/db): the result is

     TRUE iff for every i < n and every j in row i with j > i, perm[j] is in row perm[i],

   computed as below. Within a word the bits are taken lowest bit first (the largest element
   first; the C takes the least first). That is the same conjunction, and every read is
   inside g and perm whatever the order, so only the order of the reads and the exit point on
   FALSE differ from the C. No bsr: on the measured host (AMD Zen 4) bsr is slow and popcnt is
   not.

     for (i = 0; i < n; ++i) {                                          .Lia_row
         pgp = g + m*perm[i]; pgend = g + m*(i+1);
         k = SETWD(i) - m; pw = perm + 64*SETWD(i);
         x = pgend[k] & (0x7fffffffffffffff >> SETBT(i));
         for (;;) {
             while (x != 0) {                                           .Lia_bits
                 b = popcount(x ^ -x);      (63 - index of the lowest set bit)
                 x &= x - 1;
                 pj = pw[b];
                 if (!((pgp[pj >> 6] << (pj & 63)) & MIN)) return FALSE; .Lia_false
             }
             if (++k == 0) break;                                       .Lia_word
             pw += 64; x = pgend[k];
         }
     }                                                                  .Lia_next
     return TRUE;                                                       .Lia_true

   Stack: 3 pushes (rbx, rbp, r12) = 24 bytes below the return address, of the 96 allowed.
   Registers: rdi g, rsi perm, r8 n, r9 m (zero-extended), r12 i, rbp pgend, r10 pgp,
   rbx k = w - m (in [-m, 0)), r11 pw, rax x; rcx, rdx scratch. All indices non-negative and
   < 2^37. perm entries are read with movslq (they are < n < 2^31). Flags are never read
   after a shift by cl (shlq %cl is followed by testq). */
	.p2align 6
	.globl t3_isautom
	.type t3_isautom,@function
t3_isautom:
	jmp	t3_iaex			/* DQ-EW3 */
.Lia_orig:
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	movl	%ecx, %r9d		/* m */
	movl	%r8d, %r8d		/* n */
	xorl	%r12d, %r12d		/* i = 0 */
	leaq	(%rdi,%r9,8), %rbp	/* pgend = g + m (row i + 1) */
.Lia_row:				/* head: r12 i, rbp pgend = g + m (i + 1) */
	cmpq	%r8, %r12
	jae	.Lia_true		/* i >= n */
	movslq	(%rsi,%r12,4), %rax	/* perm[i] */
	imulq	%r9, %rax		/* m * perm[i] */
	leaq	(%rdi,%rax,8), %r10	/* pgp */
	movq	%r12, %rbx
	shrq	$6, %rbx		/* w = SETWD(i) */
	movq	%rbx, %r11
	shlq	$8, %r11
	addq	%rsi, %r11		/* pw = perm + 64 w */
	subq	%r9, %rbx		/* k = w - m < 0 */
	movl	%r12d, %ecx		/* cl & 63 = SETBT(i) */
	movabsq	$0x7fffffffffffffff, %rax
	shrq	%cl, %rax
	andq	(%rbp,%rbx,8), %rax	/* x = pg[w] & bits after i */
	testq	%rax, %rax
	je	.Lia_word
.Lia_bits:				/* x != 0; rbx k = w - m, r10 pgp, r11 pw */
	movq	%rax, %rdx
	negq	%rdx
	xorq	%rax, %rdx		/* x ^ -x: the bits above the lowest set bit of x */
	popcntq	%rdx, %rcx		/* b = 63 - (index of x's lowest set bit): the largest element */
	leaq	-1(%rax), %rdx
	andq	%rdx, %rax		/* x &= x - 1: that element removed */
	movslq	(%r11,%rcx,4), %rdx	/* pj = perm[64 w + b] */
	movl	%edx, %ecx
	shrq	$6, %rdx		/* SETWD(pj) */
	movq	(%r10,%rdx,8), %rdx	/* pgp[SETWD(pj)] */
	shlq	%cl, %rdx		/* bit SETBT(pj) to the sign */
	testq	%rdx, %rdx
	jns	.Lia_false		/* !ISELEMENT(pgp, pj) */
	testq	%rax, %rax
	jne	.Lia_bits
.Lia_word:
	incq	%rbx			/* ++w */
	je	.Lia_next		/* w == m */
	addq	$256, %r11		/* pw += 64 */
	movq	(%rbp,%rbx,8), %rax	/* x = pg[w] */
	testq	%rax, %rax
	je	.Lia_word
	jmp	.Lia_bits
.Lia_next:
	incq	%r12			/* ++i */
	leaq	(%rbp,%r9,8), %rbp	/* pgend += m */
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

	/* padding after t3_isautom, its own symbol (and chunk) so that t3_isautom's chunk stays
	   exactly t3_isautom */
	.globl t3_pad2
	.type t3_pad2,@function
t3_pad2:
	.p2align 6
	.size t3_pad2, .-t3_pad2

/* t3_refa(g, lab, ptn, level, numcells, count, active, code, m, n): refine's dispatch target
   (contract RefineC.RefineContract, d = 280), a wrapper of t3_refine. Arguments as t3_refine's:
   rdi g, rsi lab, rdx ptn, ecx level, r8 numcells, r9 count; at entry 8(%rsp) active,
   16(%rsp) code, 24(%rsp) m (int), 32(%rsp) n (int).

   Hot path: t3_refine's entry guard (workperm_sz >= n, workset_sz >= m, bucket_sz >= n + 2,
   unsigned 64-bit compares of the sign-extended n, m), then `jmp t3_refine`, with nothing
   written but rax, r10, r11 and the flags (as t3_refine's own guard).
   Otherwise (.Lra_grow) the three DYNALLOC1s of the old refine (0x407d10, naugraph.c's
   refine), in its order and with its calls:
     DYNALLOC1(int, workperm, workperm_sz, n, "refine");     .Lra_wp
     DYNALLOC1(set, workset, workset_sz, m, "refine");       .Lra_ws
     DYNALLOC1(int, bucket, bucket_sz, n + 2, "refine");     .Lra_bk
   each: if (sz < k) { if (sz != 0) free(p); sz = k; p = nauty_zalloc(4k or 8k);
                       if (p == NULL) alloc_error("refine"); }
   (alloc_error's argument is the old refine's .LC2, "refine" at 0x40d327). Then the argument
   registers are restored and it tail-jumps to t3_refine, whose guard now passes.
   naugraph.c's .bss by absolute disp32: bucket_sz 0x4303a0, bucket 0x4303a8,
   workperm_sz 0x4303b0, workperm 0x4303b8, workset_sz 0x4303c0, workset 0x4303c8.

   Register / stack map of .Lra_grow (r = rsp at entry): rdi, rsi, rdx, rcx, r8, r9 saved at
   r-8 .. r-48 (push order), 8 bytes of padding at r-56, rsp = r - 56 (16-byte aligned at each
   call, entry rsp = 8 mod 16); n at 88(%rsp) and m at 80(%rsp) (the caller's stack arguments),
   re-read after each call; rax the size k (64-bit), rdx the old size, rdi the callee argument.
   Stack: 56 bytes + the return address + nauty_zalloc's 24 = 88 bytes of the 280 (free uses
   none); t3_refine is entered at rsp = r (its own 192 bytes). */
	.p2align 6
	.globl t3_refa
	.type t3_refa,@function
t3_refa:
	movslq	32(%rsp), %rax		/* n */
	cmpq	0x4303b0, %rax		/* workperm_sz */
	ja	.Lra_grow
	movslq	24(%rsp), %r10		/* m */
	cmpq	0x4303c0, %r10		/* workset_sz */
	ja	.Lra_grow
	leaq	2(%rax), %r11		/* n + 2 */
	cmpq	0x4303a0, %r11		/* bucket_sz */
	ja	.Lra_grow
	jmp	t3_refine
.Lra_grow:
	pushq	%rdi
	pushq	%rsi
	pushq	%rdx
	pushq	%rcx
	pushq	%r8
	pushq	%r9
	subq	$8, %rsp
	/* workperm: k = n, 4k bytes */
	movslq	88(%rsp), %rax		/* n */
	movq	0x4303b0, %rdx		/* workperm_sz */
	cmpq	%rdx, %rax
	jbe	.Lra_ws
	testq	%rdx, %rdx
	je	.Lra_wp
	movq	0x4303b8, %rdi		/* workperm */
	call	free
.Lra_wp:
	movslq	88(%rsp), %rax		/* n */
	movq	%rax, 0x4303b0		/* workperm_sz = n */
	leaq	0(,%rax,4), %rdi
	call	nauty_zalloc
	movq	%rax, 0x4303b8		/* workperm */
	testq	%rax, %rax
	je	.Lra_err
.Lra_ws:				/* workset: k = m, 8k bytes */
	movslq	80(%rsp), %rax		/* m */
	movq	0x4303c0, %rdx		/* workset_sz */
	cmpq	%rdx, %rax
	jbe	.Lra_bk
	testq	%rdx, %rdx
	je	.Lra_ws1
	movq	0x4303c8, %rdi		/* workset */
	call	free
.Lra_ws1:
	movslq	80(%rsp), %rax		/* m */
	movq	%rax, 0x4303c0		/* workset_sz = m */
	leaq	0(,%rax,8), %rdi
	call	nauty_zalloc
	movq	%rax, 0x4303c8		/* workset */
	testq	%rax, %rax
	je	.Lra_err
.Lra_bk:				/* bucket: k = n + 2, 4k bytes */
	movslq	88(%rsp), %rax		/* n */
	leaq	2(%rax), %rax		/* n + 2 */
	movq	0x4303a0, %rdx		/* bucket_sz */
	cmpq	%rdx, %rax
	jbe	.Lra_done
	testq	%rdx, %rdx
	je	.Lra_bk1
	movq	0x4303a8, %rdi		/* bucket */
	call	free
.Lra_bk1:
	movslq	88(%rsp), %rax		/* n */
	leaq	2(%rax), %rax		/* n + 2 */
	movq	%rax, 0x4303a0		/* bucket_sz = n + 2 */
	leaq	0(,%rax,4), %rdi
	call	nauty_zalloc
	movq	%rax, 0x4303a8		/* bucket */
	testq	%rax, %rax
	je	.Lra_err
.Lra_done:
	addq	$8, %rsp
	popq	%r9
	popq	%r8
	popq	%rcx
	popq	%rdx
	popq	%rsi
	popq	%rdi
	jmp	t3_refine
.Lra_err:				/* the old refine's .L88 */
	movl	$0x40d327, %edi		/* "refine" */
	call	alloc_error
	.size t3_refa, .-t3_refa

	.globl t3_pad3
	.type t3_pad3,@function
t3_pad3:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad3, .-t3_pad3

/* t3_nv_read(): NvRead's contract (freestanding.c's nv_read, called by main's four
   `call nv_read`, redirected here by ARCHITECTURE amendment 2a). Iteration-3 candidate IO1
   (unrolled, branchy, no loop): the fast path is one whitespace byte at p = inpos (the previous
   number's terminator), then 1..6 digits at p+1.., then a non-digit at p+i, i in 2..7, all inside
   the window [p, p+8) with p + 8 <= inlen (so every byte read is inside inbuf: inlen <= 65536).
   On it, inpos = p + i (a constant offset per exit, so the inpos store -> next call's load
   chain is one add) and rax = the digits' value (V = 10 V + d, at most 6 digits, no wrap).
   Every other case (p + 8 > inlen, c0 not whitespace, c1 not a digit (more whitespace, a sign,
   a bad byte), 7 or more digits) tail-jumps to the old nv_read (0x401670) before anything is
   written, with rsp and memory as at entry. Statics (absolute): inlen 0x410130, inpos 0x410138,
   inbuf 0x410140. No stack, no calls. rcx p, rax c0 / V, rdx c_i - 48. */
	.globl t3_nv_read
	.type t3_nv_read,@function
t3_nv_read:
	movq	0x410138, %rcx		/* p = inpos */
	leaq	8(%rcx), %rax
	cmpq	0x410130, %rax
	ja	.Lr_old			/* p + 8 > inlen -> old */
	movzbl	0x410140(%rcx), %eax	/* c0 = inbuf[p] */
	cmpq	$10, %rax
	jne	.Lr_ws			/* not '\n': the other whitespace, else old */
.Lr_go:
	movzbl	0x410141(%rcx), %eax
	subq	$48, %rax		/* V = c1 - 48 */
	cmpq	$9, %rax
	ja	.Lr_old			/* c1 not a digit -> old */
	movzbl	0x410142(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e2			/* c2 not a digit: the terminator at p + 2 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x410143(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e3			/* c3 not a digit: the terminator at p + 3 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x410144(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e4			/* c4 not a digit: the terminator at p + 4 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x410145(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e5			/* c5 not a digit: the terminator at p + 5 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x410146(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e6			/* c6 not a digit: the terminator at p + 6 */
	leaq	(%rax,%rax,4), %rax
	leaq	(%rdx,%rax,2), %rax	/* V = 10 V + d */
	movzbl	0x410147(%rcx), %edx
	subq	$48, %rdx
	cmpq	$9, %rdx
	ja	.Lr_e7			/* c7 not a digit: the terminator at p + 7 */
	jmp	.Lr_old			/* 7 digits: no terminator in the window -> old */
.Lr_e2:
	addq	$2, %rcx
	movq	%rcx, 0x410138
	ret
.Lr_e3:
	addq	$3, %rcx
	movq	%rcx, 0x410138
	ret
.Lr_e4:
	addq	$4, %rcx
	movq	%rcx, 0x410138
	ret
.Lr_e5:
	addq	$5, %rcx
	movq	%rcx, 0x410138
	ret
.Lr_e6:
	addq	$6, %rcx
	movq	%rcx, 0x410138
	ret
.Lr_e7:
	addq	$7, %rcx
	movq	%rcx, 0x410138
	ret
.Lr_ws:
	cmpq	$32, %rax
	je	.Lr_go
	subq	$9, %rax
	cmpq	$4, %rax
	jbe	.Lr_go
.Lr_old:
	jmp	0x401670
	.size t3_nv_read, .-t3_nv_read

	.globl t3_pad4
	.type t3_pad4,@function
t3_pad4:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad4, .-t3_pad4

/* t3_nv_write(x = rdi): NvWrite's contract (freestanding.c's nv_write, called by main's and
   emit_generator's `call nv_write`, redirected here by ARCHITECTURE amendment 2a). Design and
   reference C: track3/lead/sp-iter3-design.md.
   The fast path for 0 <= x <= 99999999 and outlen <= OUTCAP - 24 (no flush): the 8 decimal
   digits of x (with leading zeros) are formed in one register by multiplications (x = hi 10^4 +
   lo, then each half = h 100 + r, then each of those = t 10 + u), most significant digit in
   the low byte; the leading zeros are counted from the lowest set bit (bsr of y & -y); the
   digits, shifted down, are stored as one 8-byte word at outbuf + outlen, then '\n' after the
   last digit, and outlen is advanced. Every other x, or a full buffer, tail-jumps to the old
   nv_write (0x4013c0) before anything is written. Statics (absolute): outlen 0x420140, outbuf
   0x420160. No stack, no calls. rdi x, r8 L, rsi digits, rax rdx rcx temporaries. */
	.globl t3_nv_write
	.type t3_nv_write,@function
t3_nv_write:
	movq	0x420140, %r8		/* L = outlen */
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
	movq	%rdx, 0x420140		/* outlen = L + ndig + 1, early */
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
	movq	%rsi, 0x420160(%r8)	/* outbuf[L .. L+8) */
	ret
.Lw_old:
	jmp	t3_nvw			/* D15-NW: was the old nv_write 0x4013c0 */
	.size t3_nv_write, .-t3_nv_write


	.globl t3_pad5
	.type t3_pad5,@function
t3_pad5:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad5, .-t3_pad5

/* t3_cheapautom(ptn = rdi, level = esi, digraph = edx, n = ecx): cheapautom's contract
   (dispatch_graph's cheapautom slot; a port of t3s_cheapautom). k = #{i : ptn[i] > level}, j = k - nnt (elements of a
   nontrivial cell after its first); the result is j <= 1 || k <= 4. Both only grow, so once
   j >= 2 and k >= 5 the result is FALSE. digraph != 0 or n <= 0 -> old cheapautom (0x4090d0). */
	.globl t3_cheapautom
	.type t3_cheapautom,@function
t3_cheapautom:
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
	jmp	0x4090d0
	.size t3_cheapautom, .-t3_cheapautom

	.globl t3_pad6
	.type t3_pad6,@function
t3_pad6:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad6, .-t3_pad6

/* t3_permset(set1 = rdi, set2 = rsi, m = edx, perm = rcx): nautil.c's permset (callees of
   testcanlab's and updatecan's `call permset`, amendment 2a). m <= 0 -> the old permset
   (0x4059a0). Otherwise, in the C's order: set2[0 .. m) = 0; then for each word w < m,
   x = set1[w], and for each set bit, lowest bit first (b = popcnt(x ^ -x), the largest element; the C takes the least first, the ORs commute),
   pos = perm[64 w + b], set2[pos >> 6] |= MIN >> (pos & 63). (The C's m == 1 case keeps set2[0]
   in a register; the stored result is the same.) No stack, no calls; clobbers rax rcx rdx rdi
   r8 r9 r10 r11 (caller-saved). r9 k = w - m < 0, rdi set1 + m, r11 pw = perm + 64 w. */
	.globl t3_permset
	.type t3_permset,@function
t3_permset:
	testl	%edx, %edx
	jle	.Lpm_old		/* m <= 0 -> old */
	movslq	%edx, %r9		/* m */
	leaq	(%rsi,%r9,8), %r8	/* set2 + m */
	movq	%rsi, %rdx
.Lpm_zero:
	movq	$0, (%rdx)
	addq	$8, %rdx
	cmpq	%r8, %rdx
	jb	.Lpm_zero		/* EMPTYSET(set2, m) */
	leaq	(%rdi,%r9,8), %rdi	/* set1 + m */
	negq	%r9			/* k = -m */
	movq	%rcx, %r11		/* pw = perm */
.Lpm_word:
	movq	(%rdi,%r9,8), %rax	/* x = set1[w] */
	testq	%rax, %rax
	je	.Lpm_next
.Lpm_bits:
	movq	%rax, %rdx
	negq	%rdx
	xorq	%rax, %rdx		/* x ^ -x: the bits above the lowest set bit of x */
	popcntq	%rdx, %rcx		/* b = 63 - (index of x's lowest set bit): the largest element */
	leaq	-1(%rax), %rdx
	andq	%rdx, %rax		/* x &= x - 1: that element removed */
	movslq	(%r11,%rcx,4), %rdx	/* pos = perm[64 w + b] */
	movl	%edx, %ecx
	shrq	$6, %rdx
	leaq	(%rsi,%rdx,8), %rdx	/* &set2[SETWD(pos)] */
	movabsq	$MIN, %r8
	shrq	%cl, %r8		/* bit(pos) */
	orq	%r8, (%rdx)
	testq	%rax, %rax
	jne	.Lpm_bits
.Lpm_next:
	addq	$256, %r11		/* pw += 64 */
	incq	%r9
	jne	.Lpm_word
	ret
.Lpm_old:
	jmp	0x4059a0
	.size t3_permset, .-t3_permset

	.globl t3_pad7
	.type t3_pad7,@function
t3_pad7:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad7, .-t3_pad7

/* t3_tcR: the body of t3_targetcell's row v2 (.Ltc_R) from the P/W choice on, out of line
   (dense candidate DC-TC). Entered by t3_targetcell's `jmp t3_tcR` with .Ltc_R's map after the
   reloads: rax s = workperm[v2], rdx c2 = 0, r12 lab, r13 ptn, r11 level (zero-extended),
   rbx v2, r15 bucket, the frame as in t3_targetcell (rsp unchanged). Leaves by
   `jmp .Ltc_R_store` (rdx c2, rbx, r15, frame as the old P / W4 left them) or, for a window
   spanning several words, `jmp .Ltc_W2init` with W1's map (rax s, rdi wlo, r8 whi, r11d, r12, r13,
   rdx = 0, rbx, r15): from there the old W2..W5 run unchanged.
   P is the old P (same setup) except when a and b are in the same word (ga == gb): then
   P1: t = gp[wa] & (maskA | maskB); d = (t - 1 <u mAB - 1), i.e. 0 < t < mAB, which is
   ISELEMENT(gp,a) != ISELEMENT(gp,b) (t is a submask of mAB; if a == b, mAB is one bit and
   d = 0 as in the C).
   W1 is the old W1; if wlo == whi (one word), W1w: ws = OR over the cell of bit(lab[j]) in a
   register (the C's workset[wlo] after W2/W3; workset is not written on this path: a work
   array), then for each v1: s1 = gp[wlo] & ws; d = (s1 - 1 <u ws - 1) i.e. s1 != 0 and
   s1 != ws (s2 = ws & ~gp[wlo] = ws ^ s1 != 0); ws != 0 (it holds lab[s]).
   sbb gives -d: bucket[v1] -= -d, c2 -= -d. Clobbers rax rcx rsi rdi r8 r9 r10 r11 r12 r13
   rbp (all reloaded from the frame at .Ltc_R or saved by the prologue). */
	.globl t3_tcR
	.type t3_tcR,@function
t3_tcR:
	cmpl	%r11d, 4(%r13,%rax,4)	/* ptn[s + 1] > level: the window */
	jg	.Ltr_W
	movq	T_G(%rsp), %r10
	movslq	(%r12,%rax,4), %rcx	/* a */
	movabsq	$MIN, %rsi
	shrq	%cl, %rsi		/* maskA */
	shrq	$6, %rcx
	leaq	(%r10,%rcx,8), %rdi	/* ga */
	movslq	4(%r12,%rax,4), %rcx	/* b */
	movabsq	$MIN, %r8
	shrq	%cl, %r8		/* maskB */
	shrq	$6, %rcx
	leaq	(%r10,%rcx,8), %r9	/* gb */
	movq	T_WPC(%rsp), %r11
	movq	T_M(%rsp), %rbp
	xorl	%ecx, %ecx		/* v1 = 0 */
	cmpq	%rdi, %r9
	je	.Ltr_P1s
.Ltr_P:					/* loop head (bottom-tested): the old P */
	movslq	(%r11,%rcx,4), %rax
	imulq	%rbp, %rax
	xorl	%r10d, %r10d
	testq	%rsi, (%rdi,%rax,8)
	setne	%r10b
	testq	%r8, (%r9,%rax,8)
	setne	%al
	movzbl	%al, %eax
	xorl	%r10d, %eax
	addl	%eax, (%r15,%rcx,4)
	addq	%rax, %rdx
	incq	%rcx
	cmpq	%rbx, %rcx
	jl	.Ltr_P
	jmp	.Ltc_R_store
.Ltr_P1s:
	jmp	t3_tp1			/* D16-TP: was orq %r8, %rsi; leaq -1(%rsi), %r8 (7 bytes) */
	xchg	%ax, %ax
.Ltr_P1:				/* loop head (bottom-tested) */
	movslq	(%r11,%rcx,4), %rax
	imulq	%rbp, %rax
	movq	(%rdi,%rax,8), %r10
	andq	%rsi, %r10		/* t */
	decq	%r10
	cmpq	%r8, %r10		/* CF = d */
	sbbq	%rax, %rax		/* -d */
	subl	%eax, (%r15,%rcx,4)	/* bucket[v1] += d */
	subq	%rax, %rdx		/* c2 += d */
	incq	%rcx
	cmpq	%rbx, %rcx
	jl	.Ltr_P1
	jmp	.Ltc_R_store
.Ltr_W:
	movslq	(%r12,%rax,4), %rdi
	shrq	$6, %rdi		/* wlo */
	movq	%rdi, %r8		/* whi */
	movq	%rax, %rsi		/* j = s */
.Ltr_W1:				/* loop head (do-while): the old W1 */
	incq	%rsi
	movslq	(%r12,%rsi,4), %r9
	shrq	$6, %r9
	cmpq	%rdi, %r9
	cmovlq	%r9, %rdi
	cmpq	%r8, %r9
	cmovgq	%r9, %r8
	cmpl	%r11d, (%r13,%rsi,4)
	jg	.Ltr_W1
	cmpq	%rdi, %r8
	je	.Ltr_W1w
	/* several words: k = e - s + 1 vertices (rsi = e), nw = whi - wlo + 1 words; if 2 k > nw
	   the old W2..W5 (word scan), else the vertex scan Wv. */
	movq	%rsi, %r9
	subq	%rax, %r9
	leaq	2(%r9,%r9), %r9		/* 2 k */
	movq	%r8, %r10
	subq	%rdi, %r10
	incq	%r10			/* nw */
	cmpq	%r10, %r9
	jg	.Ltr_W2j		/* (a jcc may not leave the chunk: via a jmp) */
	/* Wv: workset[2 i], workset[2 i + 1] = SETWD(lab[s + i]), bit(lab[s + i]) for i < k
	   (2 k <= nw <= M words: inside workset); then for each v1: d = 1 iff some vertex of
	   the cell has a different ISELEMENT(gp, .) than lab[s] (= s1 != 0 && s2 != 0). */
	movq	T_WS(%rsp), %r13	/* pairs */
	movq	%r13, %r14		/* write pointer, then end */
	movq	%rax, %r9		/* j = s */
.Ltr_Wvb:				/* loop head (do-while, j <= e) */
	movslq	(%r12,%r9,4), %rcx
	movabsq	$MIN, %rdi
	shrq	%cl, %rdi
	shrq	$6, %rcx
	movq	%rcx, (%r14)
	movq	%rdi, 8(%r14)
	addq	$16, %r14
	incq	%r9
	cmpq	%rsi, %r9
	jle	.Ltr_Wvb
	addq	$16, %r13		/* the pairs from i = 1 (k >= 2: at least one) */
	movq	T_G(%rsp), %r12
	movq	T_WPC(%rsp), %r11
	movq	T_M(%rsp), %rbp
	xorl	%ecx, %ecx		/* v1 = 0 */
.Ltr_Wv4:				/* loop head (bottom-tested) */
	movslq	(%r11,%rcx,4), %rax
	imulq	%rbp, %rax
	leaq	(%r12,%rax,8), %rax	/* gp */
	movq	%r13, %rsi
	movq	-16(%r13), %r10
	movq	-8(%r13), %r9
	testq	%r9, (%rax,%r10,8)	/* ISELEMENT(gp, lab[s]) */
	jne	.Ltr_Wvin
.Ltr_Wvout:				/* loop head: lab[s] not in gp; look for one in gp */
	movq	(%rsi), %r10
	movq	8(%rsi), %r9
	testq	%r9, (%rax,%r10,8)
	jne	.Ltr_Wvd
	addq	$16, %rsi
	cmpq	%r14, %rsi
	jb	.Ltr_Wvout
	jmp	.Ltr_Wvnext
.Ltr_Wvin:				/* loop head: lab[s] in gp; look for one not in gp */
	movq	(%rsi), %r10
	movq	8(%rsi), %r9
	testq	%r9, (%rax,%r10,8)
	je	.Ltr_Wvd
	addq	$16, %rsi
	cmpq	%r14, %rsi
	jb	.Ltr_Wvin
	jmp	.Ltr_Wvnext
.Ltr_Wvd:				/* d = 1 */
	addl	$1, (%r15,%rcx,4)
	incq	%rdx
.Ltr_Wvnext:
	incq	%rcx
	cmpq	%rbx, %rcx
	jl	.Ltr_Wv4
	jmp	.Ltc_R_store
.Ltr_W2j:
	jmp	.Ltc_W2init		/* the old W2..W5 */
.Ltr_W1w:				/* W1w: one word wlo */
	movq	%rax, %rsi		/* j = s */
	xorl	%r10d, %r10d		/* ws */
.Ltr_W3:				/* loop head (do-while) */
	movslq	(%r12,%rsi,4), %rcx
	movabsq	$MIN, %r9
	shrq	%cl, %r9
	orq	%r9, %r10		/* ws |= bit(lab[j]) */
	cmpl	%r11d, (%r13,%rsi,4)
	leaq	1(%rsi), %rsi
	jg	.Ltr_W3
	movq	T_G(%rsp), %rsi
	leaq	(%rsi,%rdi,8), %rsi	/* gw = g + 8 wlo */
	leaq	-1(%r10), %r13		/* ws - 1 */
	movq	T_WPC(%rsp), %r11
	movq	T_M(%rsp), %rbp
	xorl	%ecx, %ecx		/* v1 = 0 */
.Ltr_W4:				/* loop head (bottom-tested) */
	movslq	(%r11,%rcx,4), %rax
	imulq	%rbp, %rax
	movq	(%rsi,%rax,8), %r9
	andq	%r10, %r9		/* s1 */
	decq	%r9
	cmpq	%r13, %r9		/* CF = d */
	sbbq	%rax, %rax
	subl	%eax, (%r15,%rcx,4)
	subq	%rax, %rdx
	incq	%rcx
	cmpq	%rbx, %rcx
	jl	.Ltr_W4
	jmp	.Ltc_R_store
	.size t3_tcR, .-t3_tcR

	.globl t3_pad8
	.type t3_pad8,@function
t3_pad8:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad8, .-t3_pad8

/* t3_rsel (DM-S1): t3_refine's single-word count mode (S_MODE = 2), out of line.
   .Lrs_p: from the pair setup (rbx = g + 8 (v1 >> 6), r13 = bit(v1), r15 = g + 8 (v2 >> 6),
     rbp = bit(v2), S_MODE = 1): if both tests read the same word (rbx == r15; always so when
     v2 == v1), S_MODE = 2, r13 = bit(v1) | bit(v2), rbp = stride; else unchanged (then v2 != v1,
     rbp = bit(v2) as the old code left it). Back to .Lnt_go.
   .Lrs_w: from the window setup when wn == 1 (rbx = g + 8 (wlo + 1), r13 = workset + 8 (wlo + 1),
     rbp = stride): rbx = g + 8 wlo, r13 = workset[wlo], S_MODE = 2. Back to .Lnt_go.
   .Lrs_loop: from .Ln_split in mode 2 (r8 cell1, r9 cell2, r10 bmin, r11 bmax as there):
     count[i] = popcount(row(lab[i])[w] & r13) (= the two bit tests in pair mode, since bit(v1)
     and bit(v2) are distinct bits of one word or equal; = the one-word window count), bmin/bmax
     by cmov; back to .Ln_counted. Clobbers rax, rdx (the pair loop clobbers rax, rcx, rdx). */
	.globl t3_rsel
	.type t3_rsel,@function
t3_rsel:
.Lrs_p:
	cmpq	%rbx, %r15
	je	.Lrs_same
	jmp	t3_pw			/* D16-PW */			/* different words: mode 1 (then v2 != v1) */
.Lrs_same:
	orq	%rbp, %r13		/* bit(v1) | bit(v2) */
	movq	$2, S_MODE(%rsp)
	movq	S_STRIDE(%rsp), %rbp
	jmp	t3_m2			/* D16-M2 */
.Lrs_w:
	movq	-8(%r13), %r13		/* workset[wlo] */
	subq	$8, %rbx		/* g + 8 wlo */
	movq	$2, S_MODE(%rsp)
	jmp	t3_m2			/* D16-M2 */
.Lrs_loop:				/* DM-M1: the first element sets bmin = bmax = its count */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	(%rbx,%rdx), %rax
	andq	%r13, %rax
	popcntq	%rax, %rax
	movl	%eax, (%r14,%r8,4)
	movq	%rax, %r10		/* bmin */
	movq	%rax, %r11		/* bmax */
	incq	%r8
	cmpq	%r9, %r8
	jg	.Lrs_done
.Lrs_eq:				/* loop head: every count so far = bmin = bmax */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	(%rbx,%rdx), %rax
	andq	%r13, %rax
	popcntq	%rax, %rax
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	jne	.Lrs_mm1		/* a different count: min/max from here on */
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrs_eq
.Lrs_done:
	jmp	.Ln_counted
.Lrs_mm:				/* loop head: general bmin/bmax (cmov) */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	(%rbx,%rdx), %rax
	andq	%r13, %rax
	popcntq	%rax, %rax
	movl	%eax, (%r14,%r8,4)
.Lrs_mm1:
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrs_mm
	jmp	.Ln_counted
	.size t3_rsel, .-t3_rsel

	.globl t3_pad9
	.type t3_pad9,@function
t3_pad9:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad9, .-t3_pad9

/* t3_rout (DM-T2): t3_refine's trivial-pass run of out-steps at a fixed c1, out of line.
   Entered by .Lt_out's jmp with Map T and rsi c1, rdx c2 (c1 <= c2), r8 cell1, r9 cell2,
   r10 next, rdi gptr, rcx = labc1 = lab[c1] (just loaded), not in gptr.
   Each step of the C swaps lab[c1] and lab[c2] and tests the new lab[c1]; here lab[c1]'s store
   is deferred to the end of the run: inside the run lab[c1] is held in rcx, lab[c2] (c2 > c1)
   is loaded and stored as in the C. Two steps per pass while c2 >= c1 + 2.
   Exits (jmp only): .Lt_part / .Lt_parted as the C's loop would continue (rsi, rdx as there),
   or, when no vertex of the cell is in gptr (c1 == cell1 at the end), straight to .Lt_cell with
   prev = cell1, cell1 = next (what .Lt_parted/.Lt_next do for c2 = cell1 - 1 < cell1).
   Clobbers rax, rbx, r11 (prev: dead until .Lt_parted writes it; set on the shortcut). */
	.globl t3_rout
	.type t3_rout,@function
t3_rout:
	cmpq	%rdx, %rsi
	je	.Lro_end		/* c1 == c2: the C's last swap is lab[c1] with itself */
	leaq	1(%rsi), %r11		/* c1 + 1 */
	cmpq	%r11, %rdx
	je	.Lro_1
.Lro_2:					/* loop head: c2 >= c1 + 2, rcx = labc1 (not in gptr) */
	movslq	(%r12,%rdx,4), %rax	/* lab[c2] */
	movl	%ecx, (%r12,%rdx,4)	/* lab[c2] = labc1 */
	movq	%rax, %rcx		/* labc1 = old lab[c2] */
	shrq	$6, %rax
	movq	(%rdi,%rax,8), %rbx
	shlq	%cl, %rbx
	testq	%rbx, %rbx
	js	.Lro_inA
	movslq	-4(%r12,%rdx,4), %rax	/* lab[c2 - 1] */
	movl	%ecx, -4(%r12,%rdx,4)	/* lab[c2 - 1] = labc1 */
	movq	%rax, %rcx
	shrq	$6, %rax
	movq	(%rdi,%rax,8), %rbx
	shlq	%cl, %rbx
	subq	$2, %rdx		/* c2 -= 2 */
	testq	%rbx, %rbx
	js	.Lro_in
	cmpq	%r11, %rdx
	jg	.Lro_2			/* c2 >= c1 + 2 */
	jne	.Lro_end		/* c2 == c1 */
.Lro_1:					/* c2 == c1 + 1: one step */
	movslq	(%r12,%rdx,4), %rax
	movl	%ecx, (%r12,%rdx,4)
	movq	%rax, %rcx
	shrq	$6, %rax
	movq	(%rdi,%rax,8), %rbx
	shlq	%cl, %rbx
	decq	%rdx			/* c2 = c1 */
	testq	%rbx, %rbx
	js	.Lro_in
.Lro_end:				/* c1 == c2, labc1 not in gptr */
	movl	%ecx, (%r12,%rsi,4)	/* lab[c1] = labc1 */
	cmpq	%r8, %rsi
	jne	.Lro_end2
	movq	%r8, %r11		/* no split: prev = cell1 */
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Lt_cell
.Lro_end2:
	decq	%rdx			/* c2 = c1 - 1 */
	jmp	.Lt_parted
.Lro_inA:
	decq	%rdx			/* --c2 */
.Lro_in:				/* c1 <= c2, labc1 in gptr */
	movl	%ecx, (%r12,%rsi,4)	/* lab[c1] = labc1 */
	incq	%rsi			/* ++c1 */
	cmpq	%rdx, %rsi
	jg	.Lro_parted
	jmp	.Lt_part
.Lro_parted:
	jmp	.Lt_parted
	.size t3_rout, .-t3_rout

	.globl t3_pad11
	.type t3_pad11,@function
t3_pad11:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad11, .-t3_pad11

/* t3_rcnt (DN-EQ): the pair (S_MODE 1) and window (S_MODE 0) count loops of .Ln_split, out of
   line, equality-first: the first count sets bmin = bmax; later counts are compared with it and
   switch to the cmov loop at the first difference. Same count[], bmin, bmax as the old loops. */
	.globl t3_rcnt
	.type t3_rcnt,@function
t3_rcnt:
.Lrc_p:				/* first element: bmin = bmax = its count */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rdi, %rdx
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	testq	%r13, (%rbx,%rdx)
	setne	%al
	testq	%rbp, (%r15,%rdx)
	setne	%cl
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
	movq	%rax, %r10
	movq	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jg	.Lrc_pd
.Lrc_peq:				/* every count so far = bmin = bmax */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rdi, %rdx
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	testq	%r13, (%rbx,%rdx)
	setne	%al
	testq	%rbp, (%r15,%rdx)
	setne	%cl
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	jne	.Lrc_pmm1
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_peq
.Lrc_pd:
	jmp	.Ln_counted
.Lrc_pmm:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rdi, %rdx
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	testq	%r13, (%rbx,%rdx)
	setne	%al
	testq	%rbp, (%r15,%rdx)
	setne	%cl
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
.Lrc_pmm1:
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_pmm
	jmp	.Ln_counted
	/* DN-WS: wn = 2, 3, 4 (r15 = -wn): straight-line bodies, rows at rbx + rdx - 8 wn .. */
.Lrc_w:
	cmpq	$-4, %r15
	jl	.Lrc_wg
	cmpq	$-3, %r15
	jl	.Lrc_k4
	je	.Lrc_k3
	jmp	.Lrc_k2
.Lrc_k2:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-16(%rbx,%rdx), %rax
	andq	-16(%r13), %rax
	popcntq	%rax, %rax
	movq	-8(%rbx,%rdx), %rcx
	andq	-8(%r13), %rcx
	popcntq	%rcx, %rcx
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
	movq	%rax, %r10
	movq	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jg	.Lrc_k2d
.Lrc_k2eq:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-16(%rbx,%rdx), %rax
	andq	-16(%r13), %rax
	popcntq	%rax, %rax
	movq	-8(%rbx,%rdx), %rcx
	andq	-8(%r13), %rcx
	popcntq	%rcx, %rcx
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	jne	.Lrc_k2mm1
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_k2eq
.Lrc_k2d:
	jmp	.Ln_counted
.Lrc_k2mm:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-16(%rbx,%rdx), %rax
	andq	-16(%r13), %rax
	popcntq	%rax, %rax
	movq	-8(%rbx,%rdx), %rcx
	andq	-8(%r13), %rcx
	popcntq	%rcx, %rcx
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
.Lrc_k2mm1:
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_k2mm
	jmp	.Ln_counted
.Lrc_k3:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-24(%rbx,%rdx), %rax
	andq	-24(%r13), %rax
	popcntq	%rax, %rax
	movq	-16(%rbx,%rdx), %rcx
	andq	-16(%r13), %rcx
	popcntq	%rcx, %rcx
	movq	-8(%rbx,%rdx), %rsi
	andq	-8(%r13), %rsi
	popcntq	%rsi, %rsi
	addq	%rcx, %rax
	addq	%rsi, %rax
	movl	%eax, (%r14,%r8,4)
	movq	%rax, %r10
	movq	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jg	.Lrc_k3d
.Lrc_k3eq:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-24(%rbx,%rdx), %rax
	andq	-24(%r13), %rax
	popcntq	%rax, %rax
	movq	-16(%rbx,%rdx), %rcx
	andq	-16(%r13), %rcx
	popcntq	%rcx, %rcx
	movq	-8(%rbx,%rdx), %rsi
	andq	-8(%r13), %rsi
	popcntq	%rsi, %rsi
	addq	%rcx, %rax
	addq	%rsi, %rax
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	jne	.Lrc_k3mm1
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_k3eq
.Lrc_k3d:
	jmp	.Ln_counted
.Lrc_k3mm:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-24(%rbx,%rdx), %rax
	andq	-24(%r13), %rax
	popcntq	%rax, %rax
	movq	-16(%rbx,%rdx), %rcx
	andq	-16(%r13), %rcx
	popcntq	%rcx, %rcx
	movq	-8(%rbx,%rdx), %rsi
	andq	-8(%r13), %rsi
	popcntq	%rsi, %rsi
	addq	%rcx, %rax
	addq	%rsi, %rax
	movl	%eax, (%r14,%r8,4)
.Lrc_k3mm1:
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_k3mm
	jmp	.Ln_counted
.Lrc_k4:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-32(%rbx,%rdx), %rax
	andq	-32(%r13), %rax
	popcntq	%rax, %rax
	movq	-24(%rbx,%rdx), %rcx
	andq	-24(%r13), %rcx
	popcntq	%rcx, %rcx
	movq	-16(%rbx,%rdx), %rsi
	andq	-16(%r13), %rsi
	popcntq	%rsi, %rsi
	movq	-8(%rbx,%rdx), %rdi
	andq	-8(%r13), %rdi
	popcntq	%rdi, %rdi
	addq	%rcx, %rax
	addq	%rsi, %rax
	addq	%rdi, %rax
	movl	%eax, (%r14,%r8,4)
	movq	%rax, %r10
	movq	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jg	.Lrc_k4d
.Lrc_k4eq:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-32(%rbx,%rdx), %rax
	andq	-32(%r13), %rax
	popcntq	%rax, %rax
	movq	-24(%rbx,%rdx), %rcx
	andq	-24(%r13), %rcx
	popcntq	%rcx, %rcx
	movq	-16(%rbx,%rdx), %rsi
	andq	-16(%r13), %rsi
	popcntq	%rsi, %rsi
	movq	-8(%rbx,%rdx), %rdi
	andq	-8(%r13), %rdi
	popcntq	%rdi, %rdi
	addq	%rcx, %rax
	addq	%rsi, %rax
	addq	%rdi, %rax
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	jne	.Lrc_k4mm1
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_k4eq
.Lrc_k4d:
	jmp	.Ln_counted
.Lrc_k4mm:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	-32(%rbx,%rdx), %rax
	andq	-32(%r13), %rax
	popcntq	%rax, %rax
	movq	-24(%rbx,%rdx), %rcx
	andq	-24(%r13), %rcx
	popcntq	%rcx, %rcx
	movq	-16(%rbx,%rdx), %rsi
	andq	-16(%r13), %rsi
	popcntq	%rsi, %rsi
	movq	-8(%rbx,%rdx), %rdi
	andq	-8(%r13), %rdi
	popcntq	%rdi, %rdi
	addq	%rcx, %rax
	addq	%rsi, %rax
	addq	%rdi, %rax
	movl	%eax, (%r14,%r8,4)
.Lrc_k4mm1:
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_k4mm
	jmp	.Ln_counted
.Lrc_wg:				/* first element: bmin = bmax = its count */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	xorl	%eax, %eax
	addq	%rbx, %rdx
	movq	%r15, %rcx
	testb	$1, %cl
	je	.Lrc_w2a			/* wn even */
	movq	(%r13,%rcx,8), %rax
	andq	(%rdx,%rcx,8), %rax
	popcntq	%rax, %rax
	incq	%rcx
	je	.Lrc_wdonea
.Lrc_w2a:
	testb	$2, %cl
	je	.Lrc_worda		/* -rcx = 0 mod 4 */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$2, %rcx
	je	.Lrc_wdonea
.Lrc_worda:				/* four words per pass */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	movq	16(%r13,%rcx,8), %rsi
	andq	16(%rdx,%rcx,8), %rsi
	movq	24(%r13,%rcx,8), %rdi
	andq	24(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$4, %rcx
	jne	.Lrc_worda
.Lrc_wdonea:
	movl	%eax, (%r14,%r8,4)
	movq	%rax, %r10
	movq	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jg	.Lrc_wd
.Lrc_weq:				/* every count so far = bmin = bmax */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	xorl	%eax, %eax
	addq	%rbx, %rdx
	movq	%r15, %rcx
	testb	$1, %cl
	je	.Lrc_w2b			/* wn even */
	movq	(%r13,%rcx,8), %rax
	andq	(%rdx,%rcx,8), %rax
	popcntq	%rax, %rax
	incq	%rcx
	je	.Lrc_wdoneb
.Lrc_w2b:
	testb	$2, %cl
	je	.Lrc_wordb		/* -rcx = 0 mod 4 */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$2, %rcx
	je	.Lrc_wdoneb
.Lrc_wordb:				/* four words per pass */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	movq	16(%r13,%rcx,8), %rsi
	andq	16(%rdx,%rcx,8), %rsi
	movq	24(%r13,%rcx,8), %rdi
	andq	24(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$4, %rcx
	jne	.Lrc_wordb
.Lrc_wdoneb:
	movl	%eax, (%r14,%r8,4)
	cmpq	%rax, %r10
	jne	.Lrc_wmm1
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_weq
.Lrc_wd:
	jmp	.Ln_counted
.Lrc_wmm:
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	xorl	%eax, %eax
	addq	%rbx, %rdx
	movq	%r15, %rcx
	testb	$1, %cl
	je	.Lrc_w2c			/* wn even */
	movq	(%r13,%rcx,8), %rax
	andq	(%rdx,%rcx,8), %rax
	popcntq	%rax, %rax
	incq	%rcx
	je	.Lrc_wdonec
.Lrc_w2c:
	testb	$2, %cl
	je	.Lrc_wordc		/* -rcx = 0 mod 4 */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$2, %rcx
	je	.Lrc_wdonec
.Lrc_wordc:				/* four words per pass */
	movq	(%r13,%rcx,8), %rsi
	andq	(%rdx,%rcx,8), %rsi
	movq	8(%r13,%rcx,8), %rdi
	andq	8(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	movq	16(%r13,%rcx,8), %rsi
	andq	16(%rdx,%rcx,8), %rsi
	movq	24(%r13,%rcx,8), %rdi
	andq	24(%rdx,%rcx,8), %rdi
	popcntq	%rsi, %rsi
	popcntq	%rdi, %rdi
	addq	%rsi, %rax
	addq	%rdi, %rax
	addq	$4, %rcx
	jne	.Lrc_wordc
.Lrc_wdonec:
	movl	%eax, (%r14,%r8,4)
.Lrc_wmm1:
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jle	.Lrc_wmm
	jmp	.Ln_counted
	.size t3_rcnt, .-t3_rcnt

	.globl t3_pad12
	.type t3_pad12,@function
t3_pad12:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad12, .-t3_pad12

/* t3_rb2 (DN-B2): from .Ln_fill (r8 cell1, r9 cell2, r10 bmin < r11 bmax, rdi bucket, count[cell1..cell2]
   in [bmin, bmax]). If bmax != bmin + 1: back to the old zero/tally loops. Else every count is bmin
   or bmax: bucket[bmax] = nb = sum(count) - bmin * size, bucket[bmin] = size - nb (what the zero
   and tally loops leave); then a copy of the group loop; then the place loop with the two
   positions pa = bucket[bmin], pb = bucket[bmax] in registers (the C's workperm stores in the same
   order of values, and bucket[bmin] = pa, bucket[bmax] = pb at the end); then .Ln_placed with rsi = workperm. */
	.globl t3_rb2
	.type t3_rb2,@function
t3_rb2:
	leaq	1(%r10), %rax
	cmpq	%rax, %r11
	je	.Lb2_go
	jmp	t3_rb4			/* DQ-B4: was movq %r10,%rax; jmp .Ln_zero (8 bytes) */
	.nops	3, 3			/* D15: keep t3_rb2's length, so that t3_iaex stays at 0x40b4c0 */
.Lb2_go:
	xorl	%eax, %eax		/* sum */
	movq	%r8, %rcx
.Lb2_sum:
	movslq	(%r14,%rcx,4), %rdx
	addq	%rdx, %rax
	incq	%rcx
	cmpq	%r9, %rcx
	jle	.Lb2_sum
	movq	%r9, %rcx
	subq	%r8, %rcx
	incq	%rcx			/* size */
	movq	%rcx, %rdx
	imulq	%r10, %rdx
	subq	%rdx, %rax		/* nb */
	movl	%eax, (%rdi,%r11,4)	/* bucket[bmax] = nb */
	subq	%rax, %rcx
	movl	%ecx, (%rdi,%r10,4)	/* bucket[bmin] = size - nb */
.Lb2_groups:
	movq	$-1, S_MAXCELL(%rsp)	/* maxcell = -1 */
.Lb2_grp:				/* loop head: i, c1 */
	cmpq	%r11, %r10
	jg	.Lb2_grouped
	movl	(%rdi,%r10,4), %eax	/* bucket[i] */
	testl	%eax, %eax
	je	.Lb2_gnext
	movl	%r8d, (%rdi,%r10,4)	/* c2 = c1 + bucket[i]; bucket[i] = c1 */
	leaq	(%r10,%r8), %rcx
	movq	S_LC(%rsp), %rdx
	xorq	$MASHX, %rdx
	addq	%rcx, %rdx
	andl	$32767, %edx
	movq	%rdx, S_LC(%rsp)	/* longcode = MASH(longcode, i + c1) */
	cmpq	S_MAXCELL(%rsp), %rax
	jle	.Lb2_g1
	movq	%rax, S_MAXCELL(%rsp)	/* maxcell = c2 - c1 */
	movq	%r8, S_MAXPOS(%rsp)	/* maxpos = c1 */
.Lb2_g1:
	cmpq	S_CELL1(%rsp), %r8
	je	.Lb2_g2
	movq	A_ACT(%rsp), %rsi
	movq	%r8, %rdx
	shrq	$6, %rdx
	leaq	(%rsi,%rdx,8), %rsi
	movq	%r8, %rcx
	movabsq	$MIN, %rdx
	shrq	%cl, %rdx
	orq	%rdx, (%rsi)		/* ADDELEMENT(active, c1) */
	cmpq	$1, %rax
	jne	.Lb2_g3
	movq	%r8, S_HINT(%rsp)	/* if (c2 - c1 == 1) hint = c1 */
.Lb2_g3:
	movq	S_PNC(%rsp), %rsi
	incl	(%rsi)			/* ++*numcells */
.Lb2_g2:
	leaq	(%r8,%rax), %rdx	/* c2 */
	cmpq	%r9, %rdx
	jg	.Lb2_g4
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %ecx
	movl	%ecx, -4(%rsi,%rdx,4)	/* if (c2 <= cell2) ptn[c2-1] = level */
.Lb2_g4:
	movq	%rdx, %r8		/* c1 = c2 */
.Lb2_gnext:
	incq	%r10
	jmp	.Lb2_grp
.Lb2_grouped:			/* r11 bmax, bmin = bmax - 1, rdi bucket */
	movq	S_CELL1(%rsp), %r10	/* i */
	movq	S_WP(%rsp), %rsi
	leaq	-1(%r11), %r8		/* bmin */
	movslq	4(%rdi,%r8,4), %r11	/* pb = bucket[bmax] */
	movslq	(%rdi,%r8,4), %rdi	/* pa = bucket[bmin] */
.Lb2_place:
	movslq	(%r14,%r10,4), %rax
	subq	%r8, %rax		/* 0: bmin, 1: bmax */
	movq	%rdi, %rcx
	cmovne	%r11, %rcx
	movl	(%r12,%r10,4), %edx
	movl	%edx, (%rsi,%rcx,4)	/* workperm[bucket[count[i]]++] = lab[i] */
	addq	%rax, %r11
	incq	%rdi
	subq	%rax, %rdi
	incq	%r10
	cmpq	%r9, %r10
	jle	.Lb2_place
	movq	S_BUCKET(%rsp), %rax
	movl	%edi, (%rax,%r8,4)	/* bucket[bmin] = pa */
	movl	%r11d, 4(%rax,%r8,4)	/* bucket[bmax] = pb */
	jmp	.Ln_placed
	.size t3_rb2, .-t3_rb2

	.globl t3_pad14
	.type t3_pad14,@function
t3_pad14:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad14, .-t3_pad14

/* t3_iaex (DQ-EW3): t3_isautom's entry (rdi g, rsi perm, ecx m, r8d n; edx ignored).
   k = |{i < n : perm[i] != i}|. If 4 k > n: the old routine (.Lia_orig, registers as at entry).
   Else (6 pushes and one slot = 56 bytes of the 96):
   phase 1: for each i with perm[i] != i, the old row loop (j > i in row i: perm j in row perm i);
   phase 2: for each word w, M = its moved points; each row i: the bits j > i of g[i][w] & M
   need perm[j] in row perm[i].
   TRUE iff both pass; that is the old result (see ex.py). Clobbers rax rcx rdx r9 r10 r11. */
	.globl t3_iaex
	.type t3_iaex,@function
t3_iaex:
	movl	%r8d, %r9d		/* n */
	xorl	%r10d, %r10d		/* i */
	movq	%r9, %r11
	shrq	$2, %r11		/* budget floor(n / 4) - k */
.Lex_cnt:
	cmpq	%r9, %r10
	jae	.Lex_cntd
	movslq	(%rsi,%r10,4), %rax
	xorl	%edx, %edx
	cmpq	%r10, %rax
	setne	%dl
	subq	%rdx, %r11
	js	.Lex_old		/* k > n / 4 */
	incq	%r10
	jmp	.Lex_cnt
.Lex_old:
	jmp	.Lia_orig
.Lex_cntd:				/* 4 k <= n */
	pushq	%rbx
	pushq	%rbp
	pushq	%r12
	pushq	%r13
	pushq	%r14
	pushq	%r15
	subq	$8, %rsp		/* (rsp): phase 2's row-pointer limit */
	movl	%ecx, %r9d		/* m */
	movl	%r8d, %r8d		/* n */
	xorl	%r12d, %r12d		/* i = 0 */
	leaq	(%rdi,%r9,8), %rbp	/* pgend = g + m (row i + 1) */
.Lex_row:				/* phase 1 (the old loop, fixed rows skipped) */
	cmpq	%r8, %r12
	jae	.Lex_p2
	movslq	(%rsi,%r12,4), %rax	/* perm[i] */
	cmpq	%r12, %rax
	je	.Lex_next		/* fixed row */
	imulq	%r9, %rax
	leaq	(%rdi,%rax,8), %r10	/* pgp */
	movq	%r12, %rbx
	shrq	$6, %rbx
	movq	%rbx, %r11
	shlq	$8, %r11
	addq	%rsi, %r11		/* pw = perm + 64 w */
	subq	%r9, %rbx		/* k = w - m < 0 */
	movl	%r12d, %ecx
	movabsq	$0x7fffffffffffffff, %rax
	shrq	%cl, %rax
	andq	(%rbp,%rbx,8), %rax	/* x = pg[w] & bits after i */
	testq	%rax, %rax
	je	.Lex_word
.Lex_bits:
	movq	%rax, %rdx
	negq	%rdx
	xorq	%rax, %rdx
	popcntq	%rdx, %rcx
	leaq	-1(%rax), %rdx
	andq	%rdx, %rax
	movslq	(%r11,%rcx,4), %rdx
	movl	%edx, %ecx
	shrq	$6, %rdx
	movq	(%r10,%rdx,8), %rdx
	shlq	%cl, %rdx
	testq	%rdx, %rdx
	jns	.Lex_false
	testq	%rax, %rax
	jne	.Lex_bits
.Lex_word:
	incq	%rbx
	je	.Lex_next
	addq	$256, %r11
	movq	(%rbp,%rbx,8), %rax
	testq	%rax, %rax
	je	.Lex_word
	jmp	.Lex_bits
.Lex_next:
	incq	%r12
	leaq	(%rbp,%r9,8), %rbp
	jmp	.Lex_row
	/* phase 2: for each word w with M = moved bits of word w (j < n, perm[j] != j) nonzero,
	   for each row i < min(n, 64 w + 64): x = g[i][w] & M (& bits after i when SETWD(i) = w),
	   each bit j of x: perm[j] in row perm[i]. r12 w, r13 M, r14 pw = perm + 256 w, rbp &g[i][w],
	   rbx i, r15 limit, r11 8 m. */
.Lex_p2:
	leaq	(,%r9,8), %r11
	xorl	%r12d, %r12d		/* w */
	movq	%rsi, %r14		/* pw */
.Lex_w:
	cmpq	%r9, %r12
	jae	.Lex_true
	movq	%r12, %rbx
	shlq	$6, %rbx		/* jj = 64 w */
	leaq	64(%rbx), %r15
	cmpq	%r8, %r15
	cmovgq	%r8, %r15		/* min(n, 64 w + 64) */
	xorl	%r13d, %r13d		/* M */
.Lex_m:
	cmpq	%r15, %rbx
	jae	.Lex_md
	movslq	(%rsi,%rbx,4), %rax
	movl	%ebx, %ecx
	movabsq	$MIN, %r10
	shrq	%cl, %r10		/* bit(jj) */
	xorl	%edx, %edx
	cmpq	%rbx, %rax
	cmovneq	%r10, %rdx
	orq	%rdx, %r13
	incq	%rbx
	jmp	.Lex_m
.Lex_md:
	testq	%r13, %r13
	je	.Lex_wnext
	leaq	(%rdi,%r12,8), %rbp	/* &g[0][w] */
	xorl	%ebx, %ebx		/* i */
	movq	%r12, %rax
	shlq	$6, %rax		/* 64 w (<= n - 1 here: M != 0) */
	movq	%rax, (%rsp)		/* 64 w: iA compares the index i, not the pointer (no-wrap not in IsautomC) */
.Lex_iA:				/* i < 64 w: every j of word w is > i */
	cmpq	(%rsp), %rbx
	jae	.Lex_iBs
	movq	(%rbp), %rax
	andq	%r13, %rax
	jne	.Lex_hA
.Lex_nA:
	addq	%r11, %rbp
	incq	%rbx
	jmp	.Lex_iA
.Lex_iBs:
.Lex_iB:				/* 64 w <= i < min(n, 64 w + 64) */
	cmpq	%r15, %rbx
	jae	.Lex_wnext
	movl	%ebx, %ecx
	movabsq	$0x7fffffffffffffff, %rax
	shrq	%cl, %rax		/* bits after i */
	movq	(%rbp), %rdx
	andq	%rdx, %rax
	andq	%r13, %rax
	jne	.Lex_hB
.Lex_nB:
	addq	%r11, %rbp
	incq	%rbx
	jmp	.Lex_iB
.Lex_wnext:
	incq	%r12
	addq	$256, %r14
	jmp	.Lex_w
.Lex_hA:				/* x = rax != 0: bits j of word w in row i, moved, j > i */
	movslq	(%rsi,%rbx,4), %rdx	/* perm[i] */
	imulq	%r9, %rdx
	leaq	(%rdi,%rdx,8), %r10	/* pgp = row perm[i] */
.Lex_bA:
	movq	%rax, %rdx
	negq	%rdx
	xorq	%rax, %rdx
	popcntq	%rdx, %rcx
	leaq	-1(%rax), %rdx
	andq	%rdx, %rax
	movslq	(%r14,%rcx,4), %rdx	/* pj = perm[64 w + b] */
	movl	%edx, %ecx
	shrq	$6, %rdx
	movq	(%r10,%rdx,8), %rdx
	shlq	%cl, %rdx
	testq	%rdx, %rdx
	jns	.Lex_false
	testq	%rax, %rax
	jne	.Lex_bA
	jmp	.Lex_nA
.Lex_hB:				/* x = rax != 0: bits j of word w in row i, moved, j > i */
	movslq	(%rsi,%rbx,4), %rdx	/* perm[i] */
	imulq	%r9, %rdx
	leaq	(%rdi,%rdx,8), %r10	/* pgp = row perm[i] */
.Lex_bB:
	movq	%rax, %rdx
	negq	%rdx
	xorq	%rax, %rdx
	popcntq	%rdx, %rcx
	leaq	-1(%rax), %rdx
	andq	%rdx, %rax
	movslq	(%r14,%rcx,4), %rdx	/* pj = perm[64 w + b] */
	movl	%edx, %ecx
	shrq	$6, %rdx
	movq	(%r10,%rdx,8), %rdx
	shlq	%cl, %rdx
	testq	%rdx, %rdx
	jns	.Lex_false
	testq	%rax, %rax
	jne	.Lex_bB
	jmp	.Lex_nB
.Lex_false:
	xorl	%eax, %eax
	jmp	.Lex_ret
.Lex_true:
	movl	$1, %eax
.Lex_ret:
	addq	$8, %rsp
	popq	%r15
	popq	%r14
	popq	%r13
	popq	%r12
	popq	%rbp
	popq	%rbx
	ret
	.size t3_iaex, .-t3_iaex

	.globl t3_pad15
	.type t3_pad15,@function
t3_pad15:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad15, .-t3_pad15

/* t3_nvw (D15-NW): NvWrite's contract for every x (t3_nv_write's fallback; it is entered by
   t3_nv_write's `jmp` with rdi = x). If outlen > 65504 (maybe a flush): the old nv_write
   0x4013c0 before anything is written. Else p = outbuf + outlen; if x < 0, '-' at p, ++p,
   u = -x (u = 2^63 for x = -2^63), else u = x. u = q2 10^16 + r2 10^8 + r1 with q1 = u / 10^8,
   q2 = q1 / 10^8 (mulq by 0xabcc77118461cefd, shr 90: exact for every u < 2^64), r1, r2 < 10^8.
   The leading chunk (the first nonzero of q2, r2, r1; u != 0 here) is converted to 8 digit
   bytes y (SWAR, as t3_nv_write's 4 digits), its z leading zero bytes counted from the
   lowest set bit of y (bsr(y & -y) & 56 = 8 z), y + '0'*8 shifted down by 8 z stored as one
   qword at p, p += 8 - z; each later chunk as 8 digits at p, p += 8; '\n' at p;
   outlen = p + 1 - outbuf. At most 26 bytes from outbuf + outlen, inside the 65536-byte buffer;
   bytes after the new outlen are scratch, as in t3_nv_write. No stack, no calls; clobbers
   rax rcx rdx rsi rdi r8 r9 r10 r11 (caller-saved). */
	.globl t3_nvw
	.type t3_nvw,@function
t3_nvw:
	movq	0x420140, %r8		/* L = outlen */
	cmpq	$65504, %r8
	ja	.Lnw_old
	leaq	0x420160(%r8), %r9	/* p */
	movq	%rdi, %r10		/* u */
	testq	%rdi, %rdi
	jns	.Lnw_pos
	movb	$45, (%r9)		/* '-' */
	incq	%r9
	negq	%r10
.Lnw_pos:
	movabsq	$0xabcc77118461cefd, %r11
	movq	%r10, %rax
	mulq	%r11
	shrq	$26, %rdx		/* q1 = u / 10^8 */
	imulq	$100000000, %rdx, %rcx
	subq	%rcx, %r10		/* r1 = u - 10^8 q1 */
	testq	%rdx, %rdx
	je	.Lnw_1			/* u < 10^8: r1 leads */
	movq	%rdx, %rsi
	movq	%rdx, %rax
	mulq	%r11
	shrq	$26, %rdx		/* q2 = q1 / 10^8 */
	imulq	$100000000, %rdx, %rcx
	subq	%rcx, %rsi		/* r2 = q1 - 10^8 q2 */
	testq	%rdx, %rdx
	je	.Lnw_2			/* q2 = 0: r2 leads */
	movq	%rdx, %rdi		/* lead = q2; then r2 (rsi), r1 (r10) */
	movl	$2, %r8d		/* chunks after the lead */
	jmp	.Lnw_lead
.Lnw_2:
	movq	%rsi, %rdi		/* lead = r2; then r1 (r10) */
	movl	$1, %r8d
	jmp	.Lnw_lead
.Lnw_1:
	movq	%r10, %rdi		/* lead = r1 */
	xorl	%r8d, %r8d
.Lnw_lead:
	imulq	$109951163, %rdi, %rax
	shrq	$40, %rax		/* hi = x / 10^4 (x < 10^8) */
	imulq	$10000, %rax, %rdx
	subq	%rdx, %rdi		/* lo = x - 10^4 hi */
	shlq	$32, %rdi
	orq	%rax, %rdi		/* v = hi | lo << 32: two 32-bit lanes < 10^4 */
	imulq	$10486, %rdi, %rax
	shrq	$20, %rax
	movabsq	$0x0000007f0000007f, %rdx
	andq	%rdx, %rax		/* h = v / 100 per lane */
	shlq	$16, %rdi
	imulq	$-6553599, %rax, %rax	/* h (1 - 100 * 2^16) */
	addq	%rax, %rdi		/* four 16-bit lanes < 100 */
	imulq	$103, %rdi, %rax
	shrq	$10, %rax
	movabsq	$0x000f000f000f000f, %rdx
	andq	%rdx, %rax		/* t = lane / 10 */
	shlq	$8, %rdi
	imulq	$-2559, %rax, %rax	/* t (1 - 10 * 2^8) */
	addq	%rax, %rdi		/* eight digit bytes, the most significant in the low byte */
	movq	%rdi, %rax
	negq	%rax
	andq	%rdi, %rax		/* lowest set bit of y (y != 0) */
	bsrq	%rax, %rcx
	andl	$56, %ecx		/* 8 z */
	movabsq	$0x3030303030303030, %r11
	addq	%r11, %rdi
	shrq	%cl, %rdi
	movq	%rdi, (%r9)
	shrl	$3, %ecx
	subq	%rcx, %r9
	addq	$8, %r9			/* p += 8 - z */
	testq	%r8, %r8
	je	.Lnw_nl
	cmpq	$1, %r8
	je	.Lnw_c1
	imulq	$109951163, %rsi, %rax
	shrq	$40, %rax		/* hi = x / 10^4 (x < 10^8) */
	imulq	$10000, %rax, %rdx
	subq	%rdx, %rsi		/* lo = x - 10^4 hi */
	shlq	$32, %rsi
	orq	%rax, %rsi		/* v = hi | lo << 32: two 32-bit lanes < 10^4 */
	imulq	$10486, %rsi, %rax
	shrq	$20, %rax
	movabsq	$0x0000007f0000007f, %rdx
	andq	%rdx, %rax		/* h = v / 100 per lane */
	shlq	$16, %rsi
	imulq	$-6553599, %rax, %rax	/* h (1 - 100 * 2^16) */
	addq	%rax, %rsi		/* four 16-bit lanes < 100 */
	imulq	$103, %rsi, %rax
	shrq	$10, %rax
	movabsq	$0x000f000f000f000f, %rdx
	andq	%rdx, %rax		/* t = lane / 10 */
	shlq	$8, %rsi
	imulq	$-2559, %rax, %rax	/* t (1 - 10 * 2^8) */
	addq	%rax, %rsi		/* eight digit bytes, the most significant in the low byte */
	addq	%r11, %rsi
	movq	%rsi, (%r9)		/* r2 */
	addq	$8, %r9
.Lnw_c1:
	movq	%r10, %rsi		/* r1 (forms as for r2) */
	imulq	$109951163, %rsi, %rax
	shrq	$40, %rax		/* hi = x / 10^4 (x < 10^8) */
	imulq	$10000, %rax, %rdx
	subq	%rdx, %rsi		/* lo = x - 10^4 hi */
	shlq	$32, %rsi
	orq	%rax, %rsi		/* v = hi | lo << 32: two 32-bit lanes < 10^4 */
	imulq	$10486, %rsi, %rax
	shrq	$20, %rax
	movabsq	$0x0000007f0000007f, %rdx
	andq	%rdx, %rax		/* h = v / 100 per lane */
	shlq	$16, %rsi
	imulq	$-6553599, %rax, %rax	/* h (1 - 100 * 2^16) */
	addq	%rax, %rsi		/* four 16-bit lanes < 100 */
	imulq	$103, %rsi, %rax
	shrq	$10, %rax
	movabsq	$0x000f000f000f000f, %rdx
	andq	%rdx, %rax		/* t = lane / 10 */
	shlq	$8, %rsi
	imulq	$-2559, %rax, %rax	/* t (1 - 10 * 2^8) */
	addq	%rax, %rsi		/* eight digit bytes, the most significant in the low byte */
	addq	%r11, %rsi
	movq	%rsi, (%r9)		/* r1 */
	addq	$8, %r9
.Lnw_nl:
	movb	$10, (%r9)		/* '\n' */
	leaq	-0x42015f(%r9), %rax	/* p + 1 - outbuf */
	movq	%rax, 0x420140
	ret
.Lnw_old:
	jmp	0x4013c0
	.size t3_nvw, .-t3_nvw

	.globl t3_pad16
	.type t3_pad16,@function
t3_pad16:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad16, .-t3_pad16

/* t3_ini (D15-IU): t3_refine's .Linit head and singleton scan (.Linit_s), out of line, four
   ptn entries per pass. Entered by .Linit's `jmp` with rax = cell1, rbp = n, r13 = ptn,
   r15d = level. While cell1 + 4 <= n and ptn[cell1 .. cell1+4) are all <= level, cell1 += 4;
   then one at a time while cell1 < n. Leaves by `jmp .Linit_ns` with rax = the first cell1
   with ptn[cell1] > level, or by `jmp .Linit_done` with rax >= n (rax = n exactly unless it
   was > n on entry, as the old loop). Same rax and the same ptn reads (a prefix in order) as
   .Linit/.Linit_s (the tests are made in index order and the first ptn[i] > level leaves).
   Clobbers rcx (written by .Linit_ns before it is read; dead at
   .Linit_done) and the flags. Indices < n < 2^31, signed compares as the old loop. */
	.globl t3_ini
	.type t3_ini,@function
t3_ini:
.Li_4:					/* loop head: cell1 */
	leaq	4(%rax), %rcx
	cmpq	%rbp, %rcx
	jg	.Li_1			/* fewer than four entries left */
	cmpl	%r15d, (%r13,%rax,4)
	jg	.Li_ns0
	cmpl	%r15d, 4(%r13,%rax,4)
	jg	.Li_ns1
	cmpl	%r15d, 8(%r13,%rax,4)
	jg	.Li_ns2
	cmpl	%r15d, 12(%r13,%rax,4)
	jg	.Li_ns3
	movq	%rcx, %rax		/* cell1 += 4; the bound is re-checked at .Li_4 */
	jmp	.Li_4
.Li_ns3:
	incq	%rax
.Li_ns2:
	incq	%rax
.Li_ns1:
	incq	%rax
.Li_ns0:
	jmp	.Linit_ns
.Li_1:					/* loop head: cell1 */
	cmpq	%rbp, %rax
	jge	.Li_done
	cmpl	%r15d, (%r13,%rax,4)
	jg	.Li_ns0
	incq	%rax
	jmp	.Li_1
.Li_done:
	jmp	.Linit_done
	.size t3_ini, .-t3_ini

	.globl t3_pad13
	.type t3_pad13,@function
t3_pad13:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad13, .-t3_pad13

/* t3_rb4 (DQ-B4): from t3_rb2 when bmax != bmin + 1 (r8 cell1, r9 cell2, r10 bmin < r11 bmax, rdi
   bucket, count[cell1..cell2] in [bmin, bmax]). If bmax - bmin <= 3 and n <= 65535: every bucket
   value (a count, or a position <= n) fits 16 bits. Tally: rsi = sum of 1 << 16 (count[i] - bmin);
   bucket[bmin + k] = lane k (what the zero and tally loops leave). A copy of the group loop (bmin
   kept in r11's high half; the head compares the low halves). Place: rsi = lanes bucket[bmin..bmax];
   for each i: workperm[lane c] = lab[i], lane c += 1 (c = count[i] - bmin), in the C's order; then
   bucket[bmin + k] = lane k. Then .Ln_placed with rsi = workperm. Else back to .Ln_zero.
   Clobbers rax rcx rdx rdi r8 r10 r11 rsi (as t3_rb2). */
	.globl t3_rb4
	.type t3_rb4,@function
t3_rb4:
	movq	%r11, %rax
	subq	%r10, %rax
	cmpq	$3, %rax
	jg	.Lb4_old
	cmpq	$65535, S_N(%rsp)
	jg	.Lb4_old
	xorl	%esi, %esi
	movq	%r8, %rdx
.Lb4_tally:
	movslq	(%r14,%rdx,4), %rcx
	subq	%r10, %rcx
	shlq	$4, %rcx		/* 16 (count[i] - bmin) */
	movl	$1, %eax
	shlq	%cl, %rax
	addq	%rax, %rsi
	incq	%rdx
	cmpq	%r9, %rdx
	jle	.Lb4_tally
	movq	%r10, %rax
.Lb4_bk:				/* bucket[bmin + k] = lane k of rsi, k = 0 .. bmax - bmin */
	movl	%esi, %ecx
	andl	$0xffff, %ecx
	movl	%ecx, (%rdi,%rax,4)
	shrq	$16, %rsi
	incq	%rax
	cmpq	%r11, %rax
	jle	.Lb4_bk
	movq	%r10, %rax
	shlq	$32, %rax
	orq	%rax, %r11		/* r11 = bmax | bmin << 32 */
.Lb4_groups:
	movq	$-1, S_MAXCELL(%rsp)	/* maxcell = -1 */
.Lb4_grp:				/* loop head: i, c1 */
	cmpl	%r11d, %r10d		/* i > bmax (low half of r11) */
	jg	.Lb4_grouped
	movl	(%rdi,%r10,4), %eax	/* bucket[i] */
	testl	%eax, %eax
	je	.Lb4_gnext
	movl	%r8d, (%rdi,%r10,4)	/* c2 = c1 + bucket[i]; bucket[i] = c1 */
	leaq	(%r10,%r8), %rcx
	movq	S_LC(%rsp), %rdx
	xorq	$MASHX, %rdx
	addq	%rcx, %rdx
	andl	$32767, %edx
	movq	%rdx, S_LC(%rsp)	/* longcode = MASH(longcode, i + c1) */
	cmpq	S_MAXCELL(%rsp), %rax
	jle	.Lb4_g1
	movq	%rax, S_MAXCELL(%rsp)	/* maxcell = c2 - c1 */
	movq	%r8, S_MAXPOS(%rsp)	/* maxpos = c1 */
.Lb4_g1:
	cmpq	S_CELL1(%rsp), %r8
	je	.Lb4_g2
	movq	A_ACT(%rsp), %rsi
	movq	%r8, %rdx
	shrq	$6, %rdx
	leaq	(%rsi,%rdx,8), %rsi
	movq	%r8, %rcx
	movabsq	$MIN, %rdx
	shrq	%cl, %rdx
	orq	%rdx, (%rsi)		/* ADDELEMENT(active, c1) */
	cmpq	$1, %rax
	jne	.Lb4_g3
	movq	%r8, S_HINT(%rsp)	/* if (c2 - c1 == 1) hint = c1 */
.Lb4_g3:
	movq	S_PNC(%rsp), %rsi
	incl	(%rsi)			/* ++*numcells */
.Lb4_g2:
	leaq	(%r8,%rax), %rdx	/* c2 */
	cmpq	%r9, %rdx
	jg	.Lb4_g4
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %ecx
	movl	%ecx, -4(%rsi,%rdx,4)	/* if (c2 <= cell2) ptn[c2-1] = level */
.Lb4_g4:
	movq	%rdx, %r8		/* c1 = c2 */
.Lb4_gnext:
	incq	%r10
	jmp	.Lb4_grp
.Lb4_grouped:
	movq	%r11, %r10
	shrq	$32, %r10		/* bmin */
	movl	%r11d, %r11d		/* bmax */
	xorl	%esi, %esi
	movq	%r11, %rax
.Lb4_pk:				/* rsi = lanes bucket[bmin..bmax] */
	shlq	$16, %rsi
	movl	(%rdi,%rax,4), %ecx
	orq	%rcx, %rsi
	decq	%rax
	cmpq	%r10, %rax
	jge	.Lb4_pk
	movq	S_CELL1(%rsp), %rdx	/* i */
	movq	S_WP(%rsp), %r8
.Lb4_place:
	movslq	(%r14,%rdx,4), %rcx
	subq	%r10, %rcx
	shlq	$4, %rcx
	movq	%rsi, %rax
	shrq	%cl, %rax
	andl	$0xffff, %eax		/* bucket[count[i]] */
	movl	$1, %edi
	shlq	%cl, %rdi
	addq	%rdi, %rsi		/* bucket[count[i]]++ */
	movl	(%r12,%rdx,4), %edi
	movl	%edi, (%r8,%rax,4)	/* workperm[...] = lab[i] */
	incq	%rdx
	cmpq	%r9, %rdx
	jle	.Lb4_place
	movq	S_BUCKET(%rsp), %rdi
	movq	%r10, %rax
.Lb4_wb:				/* bucket[bmin + k] = lane k of rsi, k = 0 .. bmax - bmin */
	movl	%esi, %ecx
	andl	$0xffff, %ecx
	movl	%ecx, (%rdi,%rax,4)
	shrq	$16, %rsi
	incq	%rax
	cmpq	%r11, %rax
	jle	.Lb4_wb
	movq	%r8, %rsi		/* workperm */
	jmp	.Ln_placed
.Lb4_old:
	movq	%r10, %rax
	jmp	.Ln_zero
	.size t3_rb4, .-t3_rb4


	.globl t3_pad17
	.type t3_pad17,@function
t3_pad17:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad17, .-t3_pad17

/* t3_tcs (D15-TS): t3_targetcell's S loop, out of line, singletons four ptn entries per pass.
   Entered by .Ltc_S's `jmp` with rax = i = 0, rbp = nnt = 0, r9 = n, r13 = ptn, ecx = level,
   r14 = workperm. S: while (i < n) { if (ptn[i] > level) { workperm[nnt++] = i;
   while (ptn[i] > level) ++i; } ++i; }. Here: while i + 4 <= n and ptn[i .. i+4) <= level,
   i += 4; else one test at a time while i < n. At a cell start i: workperm[nnt++] = i, then
   ++i while ptn[i] > level (the old .Ltc_Sscan without its first, repeated test: the same i at
   its end, a ptn entry <= level, which the old loop also relies on), then ++i. Leaves by
   `jmp .Ltc_S_done` with i >= n and the same nnt and workperm[0 .. nnt) as the old loop.
   Clobbers rdx (dead: .Ltc_S_done .. .Ltc_R write it before reading). Indices < n < 2^31,
   signed compares as the old loop. */
	.globl t3_tcs
	.type t3_tcs,@function
t3_tcs:
.Ls_4:					/* loop head: i */
	leaq	4(%rax), %rdx
	cmpq	%r9, %rdx
	jg	.Ls_1			/* fewer than four entries left */
	cmpl	%ecx, (%r13,%rax,4)
	jg	.Ls_n0
	cmpl	%ecx, 4(%r13,%rax,4)
	jg	.Ls_n1
	cmpl	%ecx, 8(%r13,%rax,4)
	jg	.Ls_n2
	cmpl	%ecx, 12(%r13,%rax,4)
	jg	.Ls_n3
	movq	%rdx, %rax		/* i += 4; the bound is re-checked at .Ls_4 */
	jmp	.Ls_4
.Ls_n3:
	incq	%rax
.Ls_n2:
	incq	%rax
.Ls_n1:
	incq	%rax
.Ls_n0:					/* ptn[i] > level: a cell starts at i */
	movl	%eax, (%r14,%rbp,4)	/* workperm[nnt] = i */
	incq	%rbp
.Ls_scan:				/* loop head: while (ptn[i] > level) ++i */
	incq	%rax
	cmpl	%ecx, (%r13,%rax,4)
	jg	.Ls_scan
	incq	%rax			/* ++i */
	jmp	.Ls_4
.Ls_1:					/* loop head: i */
	cmpq	%r9, %rax
	jge	.Ls_done
	cmpl	%ecx, (%r13,%rax,4)
	jg	.Ls_n0
	incq	%rax
	jmp	.Ls_1
.Ls_done:
	jmp	.Ltc_S_done
	.size t3_tcs, .-t3_tcs

	.globl t3_pad18
	.type t3_pad18,@function
t3_pad18:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad18, .-t3_pad18

/* t3_m2 (D16-M2): region N's cell walk for S_MODE = 2 (one-word count), registers only.
   Entered by t3_rsel's .Lrs_same / .Lrs_w `jmp` (they jumped to .Lnt_go: r8 = r11 = 0 here),
   and at .Lm_re by .Ln_subdone's `jmp .Lm_r` (S_MODE = 2; r8 cell1 = next, r11 prev).
   Map N's rbx (g + 8 w), r13 (mask), rbp (stride), r12 lab, r14 count are only read.
   Here rcx = longcode (S_LC), r15d = level, r10 next, r9 cell2, rdi b = the first count, rsi i.
   Per cell exactly .Ln_cell, .Ln_split, .Lrs_loop/.Lrs_eq and .Ln_counted's bmin == bmax
   branch (bucket[b] = cell2 + 1 - cell1, longcode = MASH(longcode, b + cell1),
   count[cell1] = next, count[cell1 + 1] = cell2, prev = cell1), or .Ln_scanned/.Ln_single.
   At the first count != b: S_LC, S_CELL1, S_NEXT written, r8 = i, r9 cell2, r10 = r11 = b,
   rax = the count, rsi = ptn, edx = level as .Ln_cell left them; `jmp .Lrs_mm1` (the old loop).
   At cell1 >= n: S_LC written, `jmp .Ln_done`. Clobbers rax rcx rdx rsi rdi r15 (r15 is not
   read in mode 2 before .Ln_done reloads it; rcx/rdi are written before read on both exits). */
	.globl t3_m2
	.type t3_m2,@function
t3_m2:
	xorl	%r8d, %r8d		/* cell1 = 0 */
	xorl	%r11d, %r11d		/* prev = 0 */
.Lm_re:
	movq	S_LC(%rsp), %rcx
	movl	S_LEV(%rsp), %r15d
.Lm_cell:				/* loop head: r8 cell1, r11 prev, rcx longcode */
	cmpq	S_N(%rsp), %r8
	jge	.Lm_done
	movslq	(%r14,%r8,4), %r10	/* next = count[cell1] */
	movq	S_PTN(%rsp), %rax
	cmpl	%r15d, (%rax,%r8,4)
	jle	.Lm_scanned
	movslq	4(%r14,%r8,4), %r9	/* cell2 = count[cell1+1] */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	movq	(%rbx,%rdx), %rax
	andq	%r13, %rax
	popcntq	%rax, %rax
	movl	%eax, (%r14,%r8,4)
	movq	%rax, %rdi		/* b = bmin = bmax */
	leaq	1(%r8), %rsi		/* i = cell1 + 1 */
	cmpq	%r9, %rsi
	jg	.Lm_same
.Lm_eq:					/* loop head: every count so far = b */
	movslq	(%r12,%rsi,4), %rdx
	imulq	%rbp, %rdx
	movq	(%rbx,%rdx), %rax
	andq	%r13, %rax
	popcntq	%rax, %rax
	movl	%eax, (%r14,%rsi,4)
	cmpq	%rax, %rdi
	jne	.Lm_diff
	incq	%rsi
	cmpq	%r9, %rsi
	jle	.Lm_eq
.Lm_same:				/* no split */
	movq	S_BUCKET(%rsp), %rax
	leaq	1(%r9), %rdx
	subq	%r8, %rdx
	movl	%edx, (%rax,%rdi,4)	/* bucket[b] = cell2 + 1 - cell1 */
	leaq	(%rdi,%r8), %rdx
	xorq	$MASHX, %rcx
	addq	%rdx, %rcx
	andl	$32767, %ecx		/* longcode = MASH(longcode, b + cell1) */
	movl	%r10d, (%r14,%r8,4)	/* count[cell1] = next */
	movl	%r9d, 4(%r14,%r8,4)	/* count[cell1+1] = cell2 */
	movq	%r8, %r11		/* prev = cell1 */
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Lm_cell
.Lm_scanned:
	testq	%r8, %r8
	je	.Lm_single
	movl	%r10d, (%r14,%r11,4)	/* count[prev] = next */
.Lm_single:
	movq	%r10, %r8
	jmp	.Lm_cell
.Lm_diff:				/* rsi i, rax = count[i] != b */
	movq	%rcx, S_LC(%rsp)
	movq	%r8, S_CELL1(%rsp)
	movq	%r10, S_NEXT(%rsp)
	movq	%rsi, %r8
	movq	%rdi, %r10
	movq	%rdi, %r11
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %edx
	jmp	.Lrs_mm1
.Lm_done:
	movq	%rcx, S_LC(%rsp)
	jmp	.Ln_done
	/* .Lm_r: .Ln_subdone's continuation (r8 = next, r11 = prev): mode 2 -> .Lm_re, else .Ln_cell */
.Lm_r:
	cmpq	$2, S_MODE(%rsp)
	je	.Lm_re
	cmpq	$3, S_MODE(%rsp)
	je	.Lm_we
	cmpq	$1, S_MODE(%rsp)
	je	.Lm_pw
	jmp	.Ln_cell
.Lm_pw:
	jmp	.Lpw_re
.Lm_we:
	jmp	.Lwe_re
	.size t3_m2, .-t3_m2

	.globl t3_pad19
	.type t3_pad19,@function
t3_pad19:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad19, .-t3_pad19

/* t3_we (D16-WE): window mode with zero interior words (track 2's Fast mode). Entered by
   .Lnt_window's `jmp` (it replaced `cmpq $1, %r9; jne .Lnt_go`) with the window registers set
   (rbx = g + 8 (wlo + wn), r13 = workset + 8 (wlo + wn), r15 = -wn, rbp = stride, r9 = wn).
   wn == 1: `jmp .Lrs_w` as before. wn == 2, or some workset[wlo + k] != 0 with 0 < k < wn - 1:
   `jmp .Lnt_go` as before (S_MODE = 0). Else (wn >= 3, interior zero) S_MODE = 3 and the cell
   walk below: per cell as .Ln_cell/.Ln_split/.Lrc_w kernels, .Ln_counted (no split), with
   count = popcount(row[wlo] & ws[wlo]) + popcount(row[wlo+wn-1] & ws[wlo+wn-1]), which is the
   window popcount because the interior words are zero. At the first count != b: S_CELL1,
   S_NEXT written, r8 = i, r9 cell2, r10 = r11 = b, rax = the count; `jmp .Lrc_wmm1` (the old
   cmov loop with the same two-word count, then `jmp .Ln_counted` as .Lrc_wmm does). At cell1 >= n `jmp .Ln_done`. .Lwe_re: re-entry from
   t3_m2r (S_MODE = 3, r8 = next, r11 = prev). Clobbers rax rcx rdx rsi rdi (as the old window
   kernels do: rsi/rdi/rcx are written before read on every exit path). */
	.globl t3_we
	.type t3_we,@function
t3_we:
	cmpq	$1, %r9
	je	.Lwe_one
	cmpq	$2, %r9
	je	.Lwe_old
	leaq	1(%r15), %rcx		/* k = -wn + 1: the first interior word */
.Lwe_ck:				/* loop head: rcx in [-wn+1, -1] */
	cmpq	$-1, %rcx
	je	.Lwe_go
	movq	(%r13,%rcx,8), %rax
	testq	%rax, %rax
	jne	.Lwe_old
	incq	%rcx
	jmp	.Lwe_ck
.Lwe_one:
	jmp	.Lrs_w
.Lwe_old:
	jmp	.Lnt_go
.Lwe_go:
	movq	$3, S_MODE(%rsp)
	xorl	%r8d, %r8d		/* cell1 = 0 */
	xorl	%r11d, %r11d		/* prev = 0 */
.Lwe_re:
	movq	S_LC(%rsp), %rdi		/* longcode in rdi (WE2) */
.Lwe_cell:				/* loop head: r8 cell1, r11 prev */
	cmpq	S_N(%rsp), %r8
	jge	.Lwe_done
	movslq	(%r14,%r8,4), %r10	/* next = count[cell1] */
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %edx
	cmpl	%edx, (%rsi,%r8,4)
	jle	.Lwe_scanned
	movslq	4(%r14,%r8,4), %r9	/* cell2 = count[cell1+1] */
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	addq	%rbx, %rdx
	movq	(%rdx,%r15,8), %rax
	andq	(%r13,%r15,8), %rax
	popcntq	%rax, %rax
	movq	-8(%rdx), %rcx
	andq	-8(%r13), %rcx
	popcntq	%rcx, %rcx
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)	/* b = count[cell1] */
	leaq	1(%r8), %rsi		/* i */
	cmpq	%r9, %rsi
	jg	.Lwe_same
.Lwe_eq:				/* loop head: every count so far = b */
	movslq	(%r12,%rsi,4), %rdx
	imulq	%rbp, %rdx
	addq	%rbx, %rdx
	movq	(%rdx,%r15,8), %rax
	andq	(%r13,%r15,8), %rax
	popcntq	%rax, %rax
	movq	-8(%rdx), %rcx
	andq	-8(%r13), %rcx
	popcntq	%rcx, %rcx
	addq	%rcx, %rax
	movl	%eax, (%r14,%rsi,4)
	cmpl	%eax, (%r14,%r8,4)
	jne	.Lwe_diff
	incq	%rsi
	cmpq	%r9, %rsi
	jle	.Lwe_eq
.Lwe_same:				/* no split: .Ln_counted's bmin == bmax branch */
	movslq	(%r14,%r8,4), %rcx	/* b */
	movq	S_BUCKET(%rsp), %rax
	leaq	1(%r9), %rdx
	subq	%r8, %rdx
	movl	%edx, (%rax,%rcx,4)	/* bucket[b] = cell2 + 1 - cell1 */
	addq	%r8, %rcx
	xorq	$MASHX, %rdi
	addq	%rcx, %rdi
	andl	$32767, %edi		/* longcode = MASH(longcode, b + cell1) */
	movl	%r10d, (%r14,%r8,4)	/* count[cell1] = next */
	movl	%r9d, 4(%r14,%r8,4)	/* count[cell1+1] = cell2 */
	movq	%r8, %r11		/* prev = cell1 */
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Lwe_cell
.Lwe_scanned:
	testq	%r8, %r8
	je	.Lwe_single
	movl	%r10d, (%r14,%r11,4)	/* count[prev] = next */
.Lwe_single:
	movq	%r10, %r8
	jmp	.Lwe_cell
.Lwe_diff:				/* rsi i, rax = count[i] != b */
	movq	%rdi, S_LC(%rsp)
	movslq	(%r14,%r8,4), %rdi	/* b */
	movq	%r8, S_CELL1(%rsp)
	movq	%r10, S_NEXT(%rsp)
	movq	%rsi, %r8
	movq	%rdi, %r10
	movq	%rdi, %r11
.Lwe_mm1:				/* rax = count[r8]: bmin/bmax by cmov (.Lrc_wmm1 with the two-word count) */
	cmpq	%rax, %r10
	cmovg	%rax, %r10
	cmpq	%rax, %r11
	cmovl	%rax, %r11
	incq	%r8
	cmpq	%r9, %r8
	jg	.Lwe_mmd
	movslq	(%r12,%r8,4), %rdx
	imulq	%rbp, %rdx
	addq	%rbx, %rdx
	movq	(%rdx,%r15,8), %rax
	andq	(%r13,%r15,8), %rax
	popcntq	%rax, %rax
	movq	-8(%rdx), %rcx
	andq	-8(%r13), %rcx
	popcntq	%rcx, %rcx
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)
	jmp	.Lwe_mm1
.Lwe_mmd:
	jmp	.Ln_counted
.Lwe_done:
	movq	%rdi, S_LC(%rsp)
	jmp	.Ln_done
	.size t3_we, .-t3_we

	.globl t3_pad20
	.type t3_pad20,@function
t3_pad20:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad20, .-t3_pad20

/* t3_pw (D16-PW): region N's cell walk for S_MODE = 1 (pair mode, two bit tests). Entered by
   .Lrs_p's `jmp` (different words; it jumped to .Lnt_go) and at .Lpw_re from t3_m2r (S_MODE = 1;
   r8 = next, r11 = prev). Map N pair registers rbx, r13, r15, rbp, r12, r14 only read; rdi =
   longcode (S_LC; the stride is read from S_STRIDE; PW2). Per cell as .Ln_cell, .Ln_split, .Lrc_p/.Lrc_peq and
   .Ln_counted's bmin == bmax branch; b = count[cell1] is read back from memory. At the first
   count != b: S_CELL1, S_NEXT written, r8 = i, r9 cell2, r10 = r11 = b, rax = the count,
   rdi = stride; `jmp .Lrc_pmm1`. At cell1 >= n `jmp .Ln_done`. Clobbers rax rcx rdx rsi rdi
   (the old pair loop clobbers rax rcx rdx; rsi is written before read on both exits). */
	.globl t3_pw
	.type t3_pw,@function
t3_pw:
	xorl	%r8d, %r8d		/* cell1 = 0 */
	xorl	%r11d, %r11d		/* prev = 0 */
.Lpw_re:
	movq	S_LC(%rsp), %rdi		/* longcode in rdi (PW2) */
.Lpw_cell:				/* loop head: r8 cell1, r11 prev */
	cmpq	S_N(%rsp), %r8
	jge	.Lpw_done
	movslq	(%r14,%r8,4), %r10	/* next = count[cell1] */
	movq	S_PTN(%rsp), %rsi
	movl	S_LEV(%rsp), %edx
	cmpl	%edx, (%rsi,%r8,4)
	jle	.Lpw_scanned
	movslq	4(%r14,%r8,4), %r9	/* cell2 = count[cell1+1] */
	movslq	(%r12,%r8,4), %rdx
	imulq	S_STRIDE(%rsp), %rdx
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	testq	%r13, (%rbx,%rdx)
	setne	%al
	testq	%rbp, (%r15,%rdx)
	setne	%cl
	addq	%rcx, %rax
	movl	%eax, (%r14,%r8,4)	/* count[cell1] = b */
	leaq	1(%r8), %rsi		/* i */
	cmpq	%r9, %rsi
	jg	.Lpw_same
.Lpw_eq:				/* loop head: every count so far = b = count[cell1] */
	movslq	(%r12,%rsi,4), %rdx
	imulq	S_STRIDE(%rsp), %rdx
	xorl	%eax, %eax
	xorl	%ecx, %ecx
	testq	%r13, (%rbx,%rdx)
	setne	%al
	testq	%rbp, (%r15,%rdx)
	setne	%cl
	addq	%rcx, %rax
	movl	%eax, (%r14,%rsi,4)
	cmpl	%eax, (%r14,%r8,4)
	jne	.Lpw_diff
	incq	%rsi
	cmpq	%r9, %rsi
	jle	.Lpw_eq
.Lpw_same:				/* no split */
	movslq	(%r14,%r8,4), %rcx	/* b */
	movq	S_BUCKET(%rsp), %rax
	leaq	1(%r9), %rdx
	subq	%r8, %rdx
	movl	%edx, (%rax,%rcx,4)	/* bucket[b] = cell2 + 1 - cell1 */
	addq	%r8, %rcx
	xorq	$MASHX, %rdi
	addq	%rcx, %rdi
	andl	$32767, %edi		/* longcode = MASH(longcode, b + cell1) */
	movl	%r10d, (%r14,%r8,4)	/* count[cell1] = next */
	movl	%r9d, 4(%r14,%r8,4)	/* count[cell1+1] = cell2 */
	movq	%r8, %r11		/* prev = cell1 */
	movq	%r10, %r8		/* cell1 = next */
	jmp	.Lpw_cell
.Lpw_scanned:
	testq	%r8, %r8
	je	.Lpw_single
	movl	%r10d, (%r14,%r11,4)	/* count[prev] = next */
.Lpw_single:
	movq	%r10, %r8
	jmp	.Lpw_cell
.Lpw_diff:				/* rsi i, rax = count[i] != b */
	movslq	(%r14,%r8,4), %rcx	/* b */
	movq	%rdi, S_LC(%rsp)
	movq	S_STRIDE(%rsp), %rdi	/* .Lrc_pmm's stride */
	movq	%r8, S_CELL1(%rsp)
	movq	%r10, S_NEXT(%rsp)
	movq	%rsi, %r8
	movq	%rcx, %r10
	movq	%rcx, %r11
	jmp	.Lrc_pmm1
.Lpw_done:
	movq	%rdi, S_LC(%rsp)
	jmp	.Ln_done
	.size t3_pw, .-t3_pw

	.globl t3_pad21
	.type t3_pad21,@function
t3_pad21:
	.nops (0x40 - ((0x4098c0 + (. - t3_refine)) & 0x3f)) & 0x3f, 11
	.size t3_pad21, .-t3_pad21

/* t3_tp1 (D16-TP): t3_tcR's P1 loop (a and b in one word), branchy. Entered by .Ltr_P1s's `jmp`
   (it replaced `orq %r8, %rsi; leaq -1(%rsi), %r8`) with .Ltr_P1s's map: rsi maskA, r8 maskB,
   rdi ga, r11 cached rows (T_WPC), rbp m, rcx v1 = 0, rbx v2 (>= 1), rdx c2, r15 bucket.
   Same loop as .Ltr_P1 (bottom-tested, v1 < v2): t = gp[wa] & mAB; d = (t - 1 <u mAB - 1);
   if d: ++bucket[v1], ++c2 (the old sbb/sub adds d = 0 or 1 to both). Leaves by
   `jmp .Ltc_R_store` with the same rdx, bucket, rbx, r15 and rcx = v2 as the old loop; rax and
   r10 differ (the old loop left rax = -d, r10 = t - 1): both are dead at .Ltc_R_store
   (it writes them before reading; checked in the listing). Ordered compares: t - 1 vs
   mAB - 1 (bit masks, unsigned), v1 vs v2 (indices, signed as the old). */
	.globl t3_tp1
	.type t3_tp1,@function
t3_tp1:
	orq	%r8, %rsi		/* mAB */
	leaq	-1(%rsi), %r8		/* mAB - 1 */
.Ltp_l:					/* loop head (bottom-tested) */
	movslq	(%r11,%rcx,4), %rax
	imulq	%rbp, %rax
	movq	(%rdi,%rax,8), %r10
	andq	%rsi, %r10		/* t */
	decq	%r10
	cmpq	%r8, %r10
	jb	.Ltp_hit		/* d = 1 */
.Ltp_n:
	incq	%rcx
	cmpq	%rbx, %rcx
	jl	.Ltp_l
	jmp	.Ltc_R_store
.Ltp_hit:
	addl	$1, (%r15,%rcx,4)	/* bucket[v1] += 1 */
	incq	%rdx			/* c2 += 1 */
	jmp	.Ltp_n
	.size t3_tp1, .-t3_tp1

	/* filler up to the end of track 4's code segment; its own symbol makes it its own chunk
	   in gen_dense.py, so that t3_refine's chunk holds only t3_refine */
	.globl t3_free
	.type t3_free,@function
t3_free:
	.nops 0x40ce15 - 0x4098c0 - (. - t3_refine), 11
	.section .note.GNU-stack,"",@progbits
