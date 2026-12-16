/* isautom_core (c/opt/naugraph.c's isautom body) for SysV AMD64, replacing the CompCert-compiled
   C. A leaf with isautom's own arguments in registers, no struct and no global read:

     long isautom_core(graph *g, int *perm, int digraph, int m, int n);
       rdi g, rsi perm, edx digraph, ecx m, r8d n; returns 1 (TRUE) or 0 (FALSE) in rax.

   It reads g[0 .. m*n) and perm[0 .. n) and writes no memory. No stack memory: the
   callee-saved registers it uses (rbx, rbp, r12, r13, r14) live in xmm0-xmm4; r14 is the bit
   loop's scratch (x - 1).

   The loops are the C's. Rows i in [0, n): pgp = g + m * perm[i]; the row's words from
   w0 = SETWD(i) (digraph: 0) to m - 1, the first masked by BITMASK(SETBT(i)) = 0x7fff.. >> (i & 63)
   (digraph: unmasked). The word loop counts k = w - m from w0 - m up to 0 against
   pgend = g + m * (i + 1), so the word is pgend[k]; pw = perm + 64 w advances by 64 ints per
   word. In a word x the elements are visited greatest first (the C visits them least first):
   63 - b = tzcnt(x) (x != 0, so b < 64; requires BMI1), b = tzcnt(x) ^ 63, x &= x - 1. Every
   element is tested either way and the routine writes no memory, so the result is the C's
   (IaBits.bitsG_eq_bits); only which failing element triggers the early exit can differ. ISELEMENT(pgp, p) for p = perm[64 w + b]: the sign bit of pgp[p >> 6] << (p & 63) (the shift
   by %cl, then a separate test). */
.text
.globl isautom_core
.type isautom_core,@function
isautom_core:
    vmovq %rbx, %xmm0
    vmovq %rbp, %xmm1
    vmovq %r12, %xmm2
    vmovq %r13, %xmm3
    vmovq %r14, %xmm4
    movslq %ecx, %r9                    /* m */
    movslq %r8d, %r8                    /* n */
    movl %edx, %r13d                    /* digraph */
    xorl %r12d, %r12d                   /* i = 0 */
    leaq (%rdi,%r9,8), %rbp             /* pgend = g + m (row 0) */
    cmpq %r8, %r12
    jge .Ltrue
    /* rdi g, rsi perm, r8 n, r9 m, r12 i < n, rbp pgend = g + m (i + 1), r13d digraph */
.Lrow:
    movslq (%rsi,%r12,4), %rax          /* perm[i] */
    imulq %r9, %rax
    leaq (%rdi,%rax,8), %r10            /* pgp = g + m * perm[i] */
    testl %r13d, %r13d
    jne .Ldig
    movq %r12, %rbx
    shrq $6, %rbx                       /* w = SETWD(i) */
    movq %rbx, %r11
    shlq $8, %r11
    addq %rsi, %r11                     /* pw = perm + 64 w */
    subq %r9, %rbx                      /* k = w - m < 0 */
    movl %r12d, %ecx
    movabsq $9223372036854775807, %rax
    shrq %cl, %rax                      /* BITMASK(SETBT(i)) */
    andq (%rbp,%rbx,8), %rax            /* x = pg[w] & BITMASK(SETBT(i)) */
    jmp .Lword
.Ldig:                                  /* pos = -1: w = 0, x = pg[0] */
    movq %r9, %rbx
    negq %rbx                           /* k = -m */
    movq %rsi, %r11                     /* pw = perm */
    movq (%rbp,%rbx,8), %rax
    /* rax x, rbx k = w - m < 0, r10 pgp, r11 pw = perm + 64 w */
.Lword:
    testq %rax, %rax
    je .Lnextw
.Lbits:                                 /* x != 0 */
    tzcntq %rax, %rcx                   /* 63 - b, b the greatest element left */
    leaq -1(%rax), %r14                 /* x - 1 */
    xorq $63, %rcx                      /* b */
    movslq (%r11,%rcx,4), %rdx          /* posp = perm[64 w + b] */
    movl %edx, %ecx
    shrq $6, %rdx                       /* SETWD(posp) */
    movq (%r10,%rdx,8), %rdx
    shlq %cl, %rdx                      /* bit SETBT(posp) of pgp[SETWD(posp)] to the sign */
    testq %rdx, %rdx
    jns .Lfalse                         /* !ISELEMENT(pgp, posp) */
    andq %r14, %rax                     /* x ^= bit(b) */
    jne .Lbits
.Lnextw:
    incq %rbx                           /* ++w */
    je .Lnextrow                        /* w == m */
    addq $256, %r11                     /* pw += 64 */
    movq (%rbp,%rbx,8), %rax            /* x = pg[w] */
    testq %rax, %rax
    je .Lnextw
    jmp .Lbits
.Lnextrow:
    incq %r12
    leaq (%rbp,%r9,8), %rbp             /* pgend += m */
    cmpq %r8, %r12
    jl .Lrow
.Ltrue:
    movl $1, %eax
    jmp .Lret
.Lfalse:
    xorl %eax, %eax
.Lret:
    vmovq %xmm0, %rbx
    vmovq %xmm1, %rbp
    vmovq %xmm2, %r12
    vmovq %xmm3, %r13
    vmovq %xmm4, %r14
    ret
.size isautom_core, .-isautom_core
.section .note.GNU-stack,"",@progbits
