/* refine_sg_pure (experiments/hybrid/bench/sg_pure.py: nausparse.c's refine_sg after its
   prologue and distance split) for SysV AMD64, replacing the CompCert-compiled C.
   The argument is the struct nv_sg pointer. The routine uses no stack memory: the
   callee-saved registers live in xmm0-xmm5 (CompCert treats every xmm register as
   clobbered by a call), and the rest of the state in registers, other xmm registers and
   the struct's written fields (numcells, mv1, mv2 and the sort stack stk), which are the
   routine's working copies. Returns longcode (before CLEANUP) in rax.

   struct nv_sg: lab 0, ptn 8, active 16, v 24, d 32, e 40, cst 48, act 56, hits 64,
   hcl 72, vm1 80, vm2 88, vm1sz 96, vm2sz 104, elen 112, longcode 120, level 128, n 132,
   m 136, nactive 140, init 144, numcells 148, mv1 152, mv2 156, stk 160 (40 pairs).

   Main-loop registers: rdi a, r8 lab, r9 ptn, r10 cst, r11 hits, r12 hcl, r15 level,
   rbx longcode, rbp nactive. Only the low 15 bits of longcode survive MASH, so it is
   kept in 32 bits. xmm8 longcode and xmm9 nactive while a splitter is processed. */

#define MSB $-9223372036854775808

/* \a = SORT_MEDIAN_OF_3(\a, \b, \c) */
.macro MED3 a, b, c
    cmpl \b, \a
    jg 1f
    cmpl \c, \b
    jle 2f
    cmpl \a, \c
    jle 3f
    movl \c, \a
    jmp 3f
2:  movl \b, \a
    jmp 3f
1:  cmpl \c, \a
    jle 3f
    cmpl \b, \c
    jle 2b
    movl \c, \a
3:
.endm

/* longcode = MASH(longcode, \x) */
.macro MASH x
    xorl $27421, %ebx
    addl \x, %ebx
    andl $32767, %ebx
.endm

/* Layout: 15 cold instructions carry {disp32}, which selects the long encoding of the same
   instruction (the decoded program is unchanged; only addresses move). This keeps the sort,
   .Ltdl, .Ltdr, .Lndrun and .Lndl loops each within one 64-byte line given the routine's
   64-byte start (link.py); measured 1.011x / 1.005x cycles (agent T1). */
.text
.globl refine_sg_pure
.type refine_sg_pure,@function
refine_sg_pure:
    vmovq %rbx, %xmm0
    vmovq %rbp, %xmm1
    vmovq %r12, %xmm2
    vmovq %r13, %xmm3
    vmovq %r14, %xmm4
    vmovq %r15, %xmm5
    movq 0(%rdi), %r8
    movq 8(%rdi), %r9
    movq 48(%rdi), %r10
    movq 64(%rdi), %r11
    movq 72(%rdi), %r12
    movl 120(%rdi), %ebx
    movl 140(%rdi), %ebp
    movl 128(%rdi), %r15d
    cmpl $0, 144(%rdi)
    je .Lmain

    /* CELLSTART */
    movl 132(%rdi), %ecx                /* n */
    xorl %eax, %eax                     /* i */
    jmp .Lcst
.Lcsrun:
    movl %eax, %esi                     /* the cell start */
.Lcsl:
    movslq (%r8,%rax,4), %rdx
    movl %esi, (%r10,%rdx,4)
    incl %eax
    cmpl %r15d, -4(%r9,%rax,4)
    jg .Lcsl
    jmp .Lcst
.Lcs:
    movslq (%r8,%rax,4), %rdx
    cmpl %r15d, (%r9,%rax,4)
    jg .Lcsrun
    movl %ecx, (%r10,%rdx,4)            /* singleton: cst[lab[i]] = n */
    incl %eax
.Lcst:
    cmpl %ecx, %eax
    jl .Lcs

    /* while (nactive > 0 && numcells < n) */
.Lmain:
    testl %ebp, %ebp
    jle .Lend
    movl 148(%rdi), %eax
    cmpl 132(%rdi), %eax
    jge .Lend
    movq 56(%rdi), %rsi                 /* act */
    xorl %ecx, %ecx
.Lsel:
    cmpl %ebp, %ecx
    jge .Lnosel
    cmpl $10, %ecx
    jge .Lnosel
    movslq (%rsi,%rcx,4), %r13
    cmpl %r15d, (%r9,%r13,4)
    jle .Ltrivsel
    incl %ecx
    jmp .Lsel
.Ltrivsel:
    decl %ebp
    movl (%rsi,%rbp,4), %eax
    movl %eax, (%rsi,%rcx,4)            /* act[i] = act[--nactive] */
    movl $1, %r14d                      /* trivsplit */
    jmp .Lgot
.Lnosel:
    decl %ebp
    movslq (%rsi,%rbp,4), %r13          /* isplit = act[--nactive] */
    xorl %r14d, %r14d
    cmpl %r15d, (%r9,%r13,4)
    setle %r14b
.Lgot:
    movq 16(%rdi), %rsi                 /* DELELEMENT(active, isplit) */
    movl %r13d, %ecx
    movabsq MSB, %rax
    shrq %cl, %rax
    notq %rax
    shrl $6, %ecx
    andq %rax, (%rsi,%rcx,8)
    MASH %r13d
    /* RESETMARKS1 */
    movl 152(%rdi), %eax
    leal 1(%rax), %edx
    movl %edx, 152(%rdi)
    cmpl $32000, %eax
    jl .Lm1ok
    movq 80(%rdi), %rsi
    movq 96(%rdi), %rcx
    xorl %eax, %eax
    jmp .Lclr1t
.Lclr1:
    movw $0, (%rsi,%rax,2)
    incq %rax
.Lclr1t:
    cmpq %rcx, %rax
    jb .Lclr1
    movl $1, 152(%rdi)
.Lm1ok:
    vmovq %rbx, %xmm8
    vmovq %rbp, %xmm9
    testl %r14d, %r14d
    je .Lnthits

    /* RESETMARKS2 */
    movl 156(%rdi), %eax
    leal 1(%rax), %edx
    movl %edx, 156(%rdi)
    cmpl $32000, %eax
    jl .Lm2ok
    movq 88(%rdi), %rsi
    movq 104(%rdi), %rcx
    xorl %eax, %eax
    jmp .Lclr2t
.Lclr2:
    movw $0, (%rsi,%rax,2)
    incq %rax
.Lclr2t:
    cmpq %rcx, %rax
    jb .Lclr2
    movl $1, 156(%rdi)
.Lm2ok:
    /* trivial hits: rsi ep, ecx di, r8 vm1, r9 vm2, r11d mv1, ebx mv2, r14d n,
       ebp hitcells, rax j, rdx k */
    movslq (%r8,%r13,4), %rax           /* lab[isplit] */
    movq 24(%rdi), %rsi
    movq (%rsi,%rax,8), %rsi
    movq 40(%rdi), %rdx
    leaq (%rdx,%rsi,4), %rsi
    movq 32(%rdi), %rdx
    movl (%rdx,%rax,4), %ecx
    movq 80(%rdi), %r8
    movq 88(%rdi), %r9
    movl 152(%rdi), %r11d
    movl 156(%rdi), %ebx
    movl 132(%rdi), %r14d
    xorl %ebp, %ebp
    testl %ecx, %ecx
    jle .Lthdone
    testq $1, %rcx
    je .Lth
    subq $4, %rsi
    incl %ecx
    jmp .Lth1
.Lth:
    movslq 0(%rsi), %rax
    movw %bx, (%r9,%rax,2)              /* vm2[j] = mv2 */
    movslq (%r10,%rax,4), %rdx
    cmpl %r14d, %edx
    je .Lth1
    cmpw %r11w, (%r8,%rdx,2)
    je .Lth1
    movw %r11w, (%r8,%rdx,2)
    movl %edx, (%r12,%rbp,4)
    incl %ebp
.Lth1:
    movslq 4(%rsi), %rax
    movw %bx, (%r9,%rax,2)              /* vm2[j] = mv2 */
    movslq (%r10,%rax,4), %rdx
    cmpl %r14d, %edx
    je .Lthn
    cmpw %r11w, (%r8,%rdx,2)
    je .Lthn
    movw %r11w, (%r8,%rdx,2)
    movl %edx, (%r12,%rbp,4)
    incl %ebp
.Lthn:
    addq $8, %rsi
    subl $2, %ecx
    ja .Lth                            /* unsigned: the count k <= 2^31 is even, so k - 2 > 0 */
.Lthdone:
    movq 0(%rdi), %r8
    movq 8(%rdi), %r9
    movq 64(%rdi), %r11
    movl $1, %r14d
    jmp .Lsort

    /* nontrivial hits: r13 isplit, r14d n, rbx vm1, edi mv1, ebp hitcells, rsi ep,
       ecx di, rax j, rdx k; a in xmm6 */
.Lnthits:
    movl 132(%rdi), %r14d
    movq 80(%rdi), %rbx
    xorl %ebp, %ebp
    vmovq %rdi, %xmm6
    movl 152(%rdi), %edi
.Lnto:
    vmovq %xmm6, %rcx
    movslq (%r8,%r13,4), %rax
    movq 24(%rcx), %rsi
    movq (%rsi,%rax,8), %rsi
    movq 40(%rcx), %rdx
    leaq (%rdx,%rsi,4), %rsi
    movq 32(%rcx), %rdx
    movl (%rdx,%rax,4), %ecx
    testl %ecx, %ecx
    jle .Lntnext
    testq $1, %rcx
    je .Lnti
    subq $4, %rsi
    incl %ecx
    jmp .Lnti1
.Lnti:
    movslq (%rsi), %rax
    movslq (%r10,%rax,4), %rdx
    cmpl %r14d, %edx
    je .Lnti1
    cmpw %di, (%rbx,%rdx,2)
    jne .Lntnew0
.Lntinc0:
    incl (%r11,%rax,4)
.Lnti1:
    movslq 4(%rsi), %rax
    movslq (%r10,%rax,4), %rdx
    cmpl %r14d, %edx
    je .Lntn
    cmpw %di, (%rbx,%rdx,2)
    jne .Lntnew1
.Lntinc1:
    incl (%r11,%rax,4)
.Lntn:
    addq $8, %rsi
    subl $2, %ecx
    ja .Lnti                            /* unsigned: the count k <= 2^31 is even, so k - 2 > 0 */
.Lntnext:
    cmpl %r15d, (%r9,%r13,4)
    leaq 1(%r13), %r13
    jg .Lnto
    vmovq %xmm6, %rdi
    xorl %r14d, %r14d
    jmp .Lsort
.Lntnew0:
    movw %di, (%rbx,%rdx,2)
    movl %edx, (%r12,%rbp,4)
    incl %ebp
    vmovq %rcx, %xmm7
.Lntz0:
    movslq (%r8,%rdx,4), %rcx
    movl $0, (%r11,%rcx,4)
    incl %edx
    cmpl %r15d, -4(%r9,%rdx,4)
    jg .Lntz0
    vmovq %xmm7, %rcx
    jmp .Lntinc0
.Lntnew1:
    movw %di, (%rbx,%rdx,2)
    movl %edx, (%r12,%rbp,4)
    incl %ebp
    vmovq %rcx, %xmm7
.Lntz1:
    movslq (%r8,%rdx,4), %rcx
    movl $0, (%r11,%rcx,4)
    incl %edx
    cmpl %r15d, -4(%r9,%rdx,4)
    jg .Lntz1
    vmovq %xmm7, %rcx
    jmp .Lntinc1

    /* Sort the hit cells hcl[0..ebp-1]: the bitmap sort .Lbm for 8 or more of them, else
       Knuth's shellsort: eax h, ecx i, edx j, esi v */
.Lsort:
    cmpl $1, %ebp
    {disp32} jle .Lsorted
    cmpl $8, %ebp
    jge .Lbm
.Lshell:
    movl $1, %eax
.Lhup:
    leaq 3(%rax,%rax,2), %rcx           /* h < hitcells/3  iff  3h + 3 <= hitcells (64-bit: no wrap) */
    cmpq %rbp, %rcx
    {disp32} jg .Lhpass
    leal 1(%rax,%rax,2), %eax
    jmp .Lhup
.Lhpass:
    movl %eax, %ecx
    cmpl %ebp, %ecx
    {disp32} jge .Lhdown
.Lsi:
    movl (%r12,%rcx,4), %esi
    movl %ecx, %edx
    movl %ecx, %ebx
    subl %eax, %ebx                     /* j - h >= 0: i >= h */
.Lsj:
    movl (%r12,%rbx,4), %r13d
    cmpl %esi, %r13d
    jle .Lsjend
    movl %r13d, (%r12,%rdx,4)
    movl %ebx, %edx
    subl %eax, %ebx
    jge .Lsj                            /* j >= h */
.Lsjend:
    movl %esi, (%r12,%rdx,4)
    incl %ecx
    cmpl %ebp, %ecx
    jl .Lsi
.Lhdown:
    cmpl $1, %eax
    {disp32} je .Lsorted
    decl %eax                           /* h = 3x + 1: h / 3 = (h - 1) / 3 */
    movl $0xAAAAAAAB, %ecx
    imulq %rcx, %rax
    shrq $33, %rax
    {disp32} jmp .Lhpass
.Lsorted:
    vmovq %xmm8, %rbx
    MASH %ebp
    testl %r14d, %r14d
    je .Lntdiv

    /* trivial division: r12 the next hit cell, xmm10 the end of hcl, r13 vm2, r14d mv2,
       ebp v1, ecx j, edx v2, esi k, eax lj */
    {disp32} leaq (%r12,%rbp,4), %rax
    vmovq %rax, %xmm10
    {disp32} movq 88(%rdi), %r13
    movl 156(%rdi), %r14d
.Ltd:
    vmovq %xmm10, %rax
    cmpq %rax, %r12
    je .Ltddone
    {disp32} movslq (%r12), %rbp
    addq $4, %r12
    movl %ebp, %ecx
    movl %ebp, %edx
    MASH %ebp
    xorl %esi, %esi
.Ltdl:
    movslq (%r8,%rcx,4), %rax
    cmpw %r14w, (%r13,%rax,2)
    je .Ltdhit
    movl %eax, (%r8,%rdx,4)             /* lab[v2++] = lj */
    incl %edx
    incl %ecx
    cmpl %r15d, -4(%r9,%rcx,4)
    jg .Ltdl
    jmp .Ltdend
.Ltdhit:
    movl %eax, (%r11,%rsi,4)            /* hits[k++] = lj */
    incl %esi
    incl %ecx
    cmpl %r15d, -4(%r9,%rcx,4)
    jg .Ltdl
.Ltdend:
    MASH %esi
    movl %edx, %ecx                     /* v3 = v2 */
    {disp32} jmp .Ltdrt
.Ltdr:
    movslq (%r11,%rsi,4), %rax
    movl %edx, (%r10,%rax,4)            /* cst[j] = v2 */
    movl %eax, (%r8,%rcx,4)             /* lab[v3++] = j */
    incl %ecx
.Ltdrt:
    decl %esi
    jns .Ltdr
    cmpl %edx, %ecx
    je .Ltd
    cmpl %edx, %ebp
    je .Ltd
    incl 148(%rdi)
    leal 1(%rbp), %eax
    cmpl %eax, %edx
    jne 1f
    movslq (%r8,%rbp,4), %rax
    movl 132(%rdi), %esi
    movl %esi, (%r10,%rax,4)
1:  leal 1(%rdx), %eax
    cmpl %eax, %ecx
    jne 2f
    movslq (%r8,%rdx,4), %rax
    movl 132(%rdi), %esi
    movl %esi, (%r10,%rax,4)
2:  movl %r15d, -4(%r9,%rdx,4)          /* ptn[v2-1] = level */
    MASH %edx
    movl %edx, %eax
    subl %ebp, %eax                     /* v2 - v1 */
    movl %ecx, %esi
    subl %edx, %esi                     /* v3 - v2 */
    cmpl %esi, %eax
    jg .Ltdadd2
    movq 16(%rdi), %rsi
    movl %ebp, %ecx
    movabsq MSB, %rax
    shrq %cl, %rax
    shrl $6, %ecx
    testq %rax, (%rsi,%rcx,8)
    jne .Ltdadd2
    orq %rax, (%rsi,%rcx,8)
    movl %ebp, %eax
    jmp .Ltdpush
.Ltdadd2:
    movq 16(%rdi), %rsi
    movl %edx, %ecx
    movabsq MSB, %rax
    shrq %cl, %rax
    shrl $6, %ecx
    orq %rax, (%rsi,%rcx,8)
    movl %edx, %eax
.Ltdpush:
    vmovq %xmm9, %rcx
    movq 56(%rdi), %rsi
    movl %eax, (%rsi,%rcx,4)
    incl %ecx
    vmovq %rcx, %xmm9
    jmp .Ltd
.Ltddone:
    vmovq %xmm9, %rbp
    {disp32} movq 72(%rdi), %r12
    jmp .Lmain

    /* nontrivial division: r12 the next hit cell, xmm10 the end, ebp v1, edx v2, esi v3,
       ecx j, r13d w1, r14d w2; in the partition ebx w3, eax lj, edi a temporary (a in
       xmm6, longcode in xmm8) */
.Lntdiv:
    {disp32} leaq (%r12,%rbp,4), %rax
    vmovq %rax, %xmm10
.Lnd:
    vmovq %xmm10, %rax
    cmpq %rax, %r12
    je .Lnddone
    movslq (%r12), %rbp
    addq $4, %r12
    movslq (%r8,%rbp,4), %rax
    movl (%r11,%rax,4), %r13d           /* w1 */
    MASH %ebp
    leal 1(%rbp), %edx
    cmpl %r15d, (%r9,%rbp,4)
    jle .Lnd
.Lndrun:
    movslq (%r8,%rdx,4), %rax
    cmpl %r13d, (%r11,%rax,4)
    jne .Lndpart
    incl %edx
    cmpl %r15d, -4(%r9,%rdx,4)
    jg .Lndrun
    jmp .Lnd
.Lndpart:
    vmovq %rbx, %xmm8
    vmovq %rdi, %xmm6
    movl $2000000002, %r14d             /* NAUTY_INFINITY */
    movl %edx, %esi
    movl %edx, %ecx
.Lndl:
    movslq (%r8,%rcx,4), %rax
    movl (%r11,%rax,4), %ebx
    cmpl %r13d, %ebx
    je .Lndeq1
    cmpl %r14d, %ebx
    je .Lndeq2
    cmpl %r13d, %ebx
    jl .Lndlt1                          /* w3 < w1 (before w3 < w2, as the C) */
    cmpl %r14d, %ebx
    jl .Lndlt
.Lndc:
    incl %ecx
    cmpl %r15d, -4(%r9,%rcx,4)
    jg .Lndl
    jmp .Lndend
.Lndlt:
    /* w3 < w2: lab[j] = lab[v2]; lab[v2] = lj; v3 = v2+1; w2 = w3 */
    movl (%r8,%rdx,4), %edi
    movl %edi, (%r8,%rcx,4)
    movl %eax, (%r8,%rdx,4)
    leal 1(%rdx), %esi
    movl %ebx, %r14d
    jmp .Lndc
.Lndeq1:
    /* lab[j] = lab[v3]; lab[v3] = lab[v2]; lab[v2] = lj; ++v2; ++v3 */
    movl (%r8,%rsi,4), %edi
    movl %edi, (%r8,%rcx,4)
    movl (%r8,%rdx,4), %edi
    movl %edi, (%r8,%rsi,4)
    movl %eax, (%r8,%rdx,4)
    incl %edx
    incl %esi
    jmp .Lndc
.Lndeq2:
    /* lab[j] = lab[v3]; lab[v3] = lj; ++v3 */
    movl (%r8,%rsi,4), %edi
    movl %edi, (%r8,%rcx,4)
    movl %eax, (%r8,%rsi,4)
    incl %esi
    jmp .Lndc
.Lndlt1:
    /* lab[j] = lab[v2]; lab[v2] = lab[v1]; lab[v1] = lj; v3 = v2+1; v2 = v1+1;
       w2 = w1; w1 = w3 */
    movl (%r8,%rdx,4), %edi
    movl %edi, (%r8,%rcx,4)
    movl (%r8,%rbp,4), %edi
    movl %edi, (%r8,%rdx,4)
    movl %eax, (%r8,%rbp,4)
    leal 1(%rdx), %esi
    leal 1(%rbp), %edx
    movl %r13d, %r14d
    movl %ebx, %r13d
    jmp .Lndc
.Lndend:
    vmovq %xmm8, %rbx
    vmovq %xmm6, %rdi
    MASH %r13d
    MASH %edx
    cmpl %edx, %ecx
    je .Lnd                             /* j == v2: one fragment */
    leal 1(%rbp), %eax
    cmpl %eax, %edx
    jne 1f
    movslq (%r8,%rbp,4), %rax
    movl 132(%rdi), %r14d
    movl %r14d, (%r10,%rax,4)
1:  leal 1(%rdx), %eax
    cmpl %eax, %esi
    jne 2f
    movslq (%r8,%rdx,4), %rax
    movl 132(%rdi), %r14d
    movl %r14d, (%r10,%rax,4)
    jmp 3f
2:  movl %edx, %eax
4:  cmpl %esi, %eax
    jge 3f
    movslq (%r8,%rax,4), %r14
    movl %edx, (%r10,%r14,4)
    incl %eax
    jmp 4b
3:  incl 148(%rdi)
    movl %r15d, -4(%r9,%rdx,4)          /* ptn[v2-1] = level */
    cmpl %esi, %ecx
    jne .Lndextra
    /* two fragments */
    movl %edx, %eax
    subl %ebp, %eax
    movl %esi, %r14d
    subl %edx, %r14d
    cmpl %r14d, %eax
    jg .Lnd2
    movl %ebp, %ecx
    movabsq MSB, %rax
    shrq %cl, %rax
    shrl $6, %ecx
    movq 16(%rdi), %r14
    testq %rax, (%r14,%rcx,8)
    jne .Lnd2
    orq %rax, (%r14,%rcx,8)
    movl %ebp, %eax
    jmp .Lndpush
.Lnd2:
    movl %edx, %ecx
    movabsq MSB, %rax
    shrq %cl, %rax
    shrl $6, %ecx
    movq 16(%rdi), %r14
    orq %rax, (%r14,%rcx,8)
    movl %edx, %eax
.Lndpush:
    vmovq %xmm9, %rcx
    movq 56(%rdi), %r14
    movl %eax, (%r14,%rcx,4)
    incl %ecx
    vmovq %rcx, %xmm9
    jmp .Lnd
.Lnddone:
    vmovq %xmm9, %rbp
    movq 72(%rdi), %r12
    jmp .Lmain

    /* extra fragments v3..j-1 */
.Lndextra:
    MASH %esi
    vmovq %rbp, %xmm11
    vmovq %rdx, %xmm12
    vmovq %rsi, %xmm13
    vmovq %rcx, %xmm14
    vmovq %rbx, %xmm8
    vmovq %r12, %xmm15
    /* sortindirect(lab+v3, hits, j-v3): r13d top, r14d x0, r12d nn, r9 lab+x0 */
    movl %ecx, %eax
    subl %esi, %eax
    xorl %r13d, %r13d
    cmpl $1, %eax
    jle .Lqdone
    movl %esi, 160(%rdi)
    movl %eax, 164(%rdi)
    movl $1, %r13d
.Lqpop:
    testl %r13d, %r13d
    je .Lqdone
    decl %r13d
    movl 160(%rdi,%r13,8), %r14d
    movl 164(%rdi,%r13,8), %r12d
    leaq (%r8,%r14,4), %r9
    cmpl $11, %r12d
    jge .Lqpart
    /* insertion: ecx i, edx j, rax t1, ebx t2 */
    movl $1, %ecx
.Lqi:
    cmpl %r12d, %ecx
    jge .Lqpop
    movslq (%r9,%rcx,4), %rax
    movl (%r11,%rax,4), %ebx
    movl %ecx, %edx
.Lqj:
    movslq -4(%r9,%rdx,4), %rsi
    cmpl %ebx, (%r11,%rsi,4)
    jle .Lqjend
    movl %esi, (%r9,%rdx,4)
    decl %edx
    jne .Lqj
.Lqjend:
    movl %eax, (%r9,%rdx,4)
    incl %ecx
    jmp .Lqi
.Lqpart:
    cmpl $320, %r12d
    jge .Lq9
    movslq (%r9), %rax
    movl (%r11,%rax,4), %eax
    movl %r12d, %ecx
    shrl $1, %ecx
    movslq (%r9,%rcx,4), %rbx
    movl (%r11,%rbx,4), %ebx
    movslq -4(%r9,%r12,4), %rcx
    movl (%r11,%rcx,4), %ecx
    MED3 %eax, %ebx, %ecx
    movl %eax, %esi
    jmp .Lqgo
.Lq9:
    movslq (%r9), %rax
    movl (%r11,%rax,4), %eax
    movslq 4(%r9), %rbx
    movl (%r11,%rbx,4), %ebx
    movslq 8(%r9), %rcx
    movl (%r11,%rcx,4), %ecx
    MED3 %eax, %ebx, %ecx
    movl %eax, %esi
    movl %r12d, %edx
    shrl $1, %edx
    movslq -4(%r9,%rdx,4), %rax
    movl (%r11,%rax,4), %eax
    movslq (%r9,%rdx,4), %rbx
    movl (%r11,%rbx,4), %ebx
    movslq 4(%r9,%rdx,4), %rcx
    movl (%r11,%rcx,4), %ecx
    MED3 %eax, %ebx, %ecx
    movl %eax, %ebp
    movslq -12(%r9,%r12,4), %rax
    movl (%r11,%rax,4), %eax
    movslq -8(%r9,%r12,4), %rbx
    movl (%r11,%rbx,4), %ebx
    movslq -4(%r9,%r12,4), %rcx
    movl (%r11,%rcx,4), %ecx
    MED3 %eax, %ebx, %ecx
    MED3 %esi, %ebp, %eax
.Lqgo:
    /* partition around esi: eax xa, ebx xb, ecx xc, edx xd (offsets from r9),
       r10, r15d, ebp temporaries */
    xorl %eax, %eax
    xorl %ebx, %ebx
    leal -1(%r12), %ecx
    movl %ecx, %edx
.Lqouter:
.Lqb:
    cmpl %ecx, %ebx
    jg .Lqbend
    movslq (%r9,%rbx,4), %r10
    movl (%r11,%r10,4), %r15d
    cmpl %esi, %r15d
    jg .Lqbend
    jne .Lqbinc
    movl (%r9,%rax,4), %ebp
    movl %ebp, (%r9,%rbx,4)
    movl %r10d, (%r9,%rax,4)
    incl %eax
.Lqbinc:
    incl %ebx
    jmp .Lqb
.Lqbend:
.Lqc:
    cmpl %ebx, %ecx
    jl .Lqcend
    movslq (%r9,%rcx,4), %r10
    movl (%r11,%r10,4), %r15d
    cmpl %esi, %r15d
    jl .Lqcend
    jne .Lqcdec
    movl (%r9,%rdx,4), %ebp
    movl %ebp, (%r9,%rcx,4)
    movl %r10d, (%r9,%rdx,4)
    decl %edx
.Lqcdec:
    decl %ecx
    jmp .Lqc
.Lqcend:
    cmpl %ecx, %ebx
    jg .Lqbrk
    movl (%r9,%rbx,4), %r10d
    movl (%r9,%rcx,4), %ebp
    movl %ebp, (%r9,%rbx,4)
    movl %r10d, (%r9,%rcx,4)
    incl %ebx
    decl %ecx
    jmp .Lqouter
.Lqbrk:
    movl %ebx, %ebp
    subl %eax, %ebp                     /* ba = xb - xa */
    movl %ebp, %esi
    cmpl %eax, %ebp
    cmovgl %eax, %esi                   /* s1 = ba > a ? a : ba */
    movl %edx, %r10d
    subl %ecx, %r10d                    /* dc = xd - xc */
    movl %r12d, %eax
    decl %eax
    subl %edx, %eax                     /* nn - 1 - d */
    movl %r10d, %edx
    cmpl %eax, %r10d
    cmovgl %eax, %edx                   /* s2 */
    movl %r10d, %ecx                    /* dc */
    vmovq %r12, %xmm7
    vmovq %r14, %xmm6
    movl %ebx, %eax
    subl %esi, %eax
    leaq (%r9,%rax,4), %r10
    xorl %eax, %eax
1:  cmpl %esi, %eax
    jge 2f
    movl (%r9,%rax,4), %r12d
    movl (%r10,%rax,4), %r14d
    movl %r14d, (%r9,%rax,4)
    movl %r12d, (%r10,%rax,4)
    incl %eax
    jmp 1b
2:  leaq (%r9,%rbx,4), %rsi
    vmovq %xmm7, %rax
    subl %edx, %eax
    leaq (%r9,%rax,4), %r10
    xorl %eax, %eax
3:  cmpl %edx, %eax
    jge 4f
    movl (%rsi,%rax,4), %r12d
    movl (%r10,%rax,4), %r14d
    movl %r14d, (%rsi,%rax,4)
    movl %r12d, (%r10,%rax,4)
    incl %eax
    jmp 3b
4:  vmovq %xmm7, %r12
    vmovq %xmm6, %r14
    /* push: ebp ba, ecx dc */
    cmpl %ecx, %ebp
    jle .Lqelse
    cmpl $1, %ebp
    jle 5f
    movl %r14d, 160(%rdi,%r13,8)
    movl %ebp, 164(%rdi,%r13,8)
    incl %r13d
5:  cmpl $1, %ecx
    jle .Lqpop
    movl %r12d, %eax
    subl %ecx, %eax
    addl %r14d, %eax
    movl %eax, 160(%rdi,%r13,8)
    movl %ecx, 164(%rdi,%r13,8)
    incl %r13d
    jmp .Lqpop
.Lqelse:
    cmpl $1, %ecx
    jle 6f
    movl %r12d, %eax
    subl %ecx, %eax
    addl %r14d, %eax
    movl %eax, 160(%rdi,%r13,8)
    movl %ecx, 164(%rdi,%r13,8)
    incl %r13d
6:  cmpl $1, %ebp
    jle .Lqpop
    movl %r14d, 160(%rdi,%r13,8)
    movl %ebp, 164(%rdi,%r13,8)
    incl %r13d
    jmp .Lqpop
.Lqdone:
    movq 8(%rdi), %r9
    movq 48(%rdi), %r10
    movl 128(%rdi), %r15d
    vmovq %xmm11, %rbp
    vmovq %xmm12, %rdx
    vmovq %xmm13, %rsi
    vmovq %xmm14, %rcx
    vmovq %xmm8, %rbx
    /* the fragments: r12d j-1, r13d nactive, r14d bigpos, ebp bigsize, eax k, esi l,
       edx w3 */
    leal -1(%rcx), %r12d
    vmovq %xmm9, %r13
    movq 56(%rdi), %rax
    movl %edx, (%rax,%r13,4)            /* act[nactive++] = v2 */
    incl %r13d
    movl %edx, %ecx                     /* ADDELEMENT(active, v2) */
    movabsq MSB, %rax
    shrq %cl, %rax
    shrl $6, %ecx
    movq 16(%rdi), %r14
    orq %rax, (%r14,%rcx,8)
    movl %edx, %eax
    subl %ebp, %eax                     /* v2 - v1 */
    movl %esi, %r14d
    subl %edx, %r14d                    /* v3 - v2 */
    cmpl %r14d, %eax
    jl 1f
    movl %eax, %ebp
    movl $-1, %r14d
    jmp 2f
1:  movl %r14d, %ebp
    leal -1(%r13), %r14d
    MASH %ebp
2:  leal -1(%rsi), %eax                 /* k = v3 - 1 */
.Lfr:
    cmpl %r12d, %eax
    jge .Lfrend
    movl %r15d, (%r9,%rax,4)            /* ptn[k] = level */
    incl 148(%rdi)
    leal 1(%rax), %esi                  /* l */
    movl %esi, %ecx
    movabsq MSB, %rdx
    shrq %cl, %rdx
    shrl $6, %ecx
    shlq $3, %rcx
    addq 16(%rdi), %rcx
    orq %rdx, (%rcx)                    /* ADDELEMENT(active, l) */
    movq 56(%rdi), %rdx
    movl %esi, (%rdx,%r13,4)
    incl %r13d
    movslq (%r8,%rsi,4), %rdx
    movl (%r11,%rdx,4), %edx            /* w3 */
    MASH %edx
    movl %esi, %eax
3:  cmpl %r12d, %eax
    jge 4f
    movslq 4(%r8,%rax,4), %rcx
    cmpl %edx, (%r11,%rcx,4)
    jne 4f
    movl %esi, (%r10,%rcx,4)
    incl %eax
    jmp 3b
4:  movl %eax, %ecx
    subl %esi, %ecx
    incl %ecx                           /* size */
    movslq (%r8,%rsi,4), %rdx
    cmpl $1, %ecx
    jne 5f
    movl 132(%rdi), %ecx
    movl %ecx, (%r10,%rdx,4)
    jmp .Lfr
5:  movl %esi, (%r10,%rdx,4)
    cmpl %ebp, %ecx
    jle .Lfr
    movl %ecx, %ebp
    leal -1(%r13), %r14d
    jmp .Lfr
.Lfrend:
    vmovq %xmm11, %rbp                  /* v1 */
    testl %r14d, %r14d
    js 6f
    movl %ebp, %ecx
    movabsq MSB, %rax
    shrq %cl, %rax
    shrl $6, %ecx
    movq 16(%rdi), %rdx
    testq %rax, (%rdx,%rcx,8)
    jne 6f
    movq 56(%rdi), %rsi
    movl (%rsi,%r14,4), %eax            /* DELELEMENT(active, act[bigpos]) */
    movl %eax, %ecx
    movabsq MSB, %rdx
    shrq %cl, %rdx
    notq %rdx
    shrl $6, %eax
    movq 16(%rdi), %rcx
    andq %rdx, (%rcx,%rax,8)
    movl %ebp, %ecx                     /* ADDELEMENT(active, v1) */
    movabsq MSB, %rax
    shrq %cl, %rax
    shrl $6, %ecx
    movq 16(%rdi), %rdx
    orq %rax, (%rdx,%rcx,8)
    movl %ebp, (%rsi,%r14,4)            /* act[bigpos] = v1 */
6:  vmovq %r13, %xmm9
    vmovq %xmm15, %r12
    jmp .Lnd

.Lend:
    movl 148(%rdi), %eax
    MASH %eax
    movl %ebx, %eax
    vmovq %xmm0, %rbx
    vmovq %xmm1, %rbp
    vmovq %xmm2, %r12
    vmovq %xmm3, %r13
    vmovq %xmm4, %r14
    vmovq %xmm5, %r15
    ret

    /* Bitmap sort of hcl[0..ebp-1], 8 <= ebp, distinct values (cell starts) in [0, n).
       lo = min >> 6, hi = max >> 6; if hi - lo > 63, the shellsort. Otherwise value x is
       bit (x - 64 lo) & 63 of word a->bm[(x - 64 lo) >> 6] (struct offset 480, words
       0..hi-lo), and the words are read in order, each zeroed as it is read.
       min and max: eax min, ecx max, edx i, esi hcl[i] */
.Lbm:
    {disp32} movl (%r12), %eax
    movl %eax, %ecx
    movl $1, %edx
.Lbmm:
    {disp32} movl (%r12,%rdx,4), %esi
    cmpl %esi, %eax
    cmovg %esi, %eax
    cmpl %esi, %ecx
    cmovl %esi, %ecx
    incl %edx
    cmpl %ebp, %edx
    jl .Lbmm
    shrl $6, %eax                       /* lo */
    shrl $6, %ecx
    subl %eax, %ecx                     /* hi - lo */
    cmpl $63, %ecx
    ja .Lshell
    shll $6, %eax                       /* base = 64 lo */
    /* set: edx i, esi x - base, ebx its word, r13 its bit */
    xorl %edx, %edx
.Lbset:
    movl (%r12,%rdx,4), %esi
    subl %eax, %esi
    movl %esi, %ebx
    shrl $6, %ebx
    movl $1, %r13d
    shlxq %rsi, %r13, %r13
    orq %r13, 480(%rdi,%rbx,8)
    incl %edx
    cmpl %ebp, %edx
    jl .Lbset
    /* extract: edx word k, rax base + 64 k, esi output index, r13 the word, ebx a value */
    xorl %edx, %edx
    xorl %esi, %esi
.Lbw:
    movq 480(%rdi,%rdx,8), %r13
    testq %r13, %r13
    je .Lbwn
    movq $0, 480(%rdi,%rdx,8)
.Lbb:
    tzcntq %r13, %rbx
    addl %eax, %ebx
    movl %ebx, (%r12,%rsi,4)
    incl %esi
    leaq -1(%r13), %rbx
    andq %rbx, %r13
    jne .Lbb
.Lbwn:
    addq $64, %rax
    incl %edx
    cmpl %ecx, %edx
    jle .Lbw
    jmp .Lsorted

.size refine_sg_pure, .-refine_sg_pure
.section .note.GNU-stack,"",@progbits
