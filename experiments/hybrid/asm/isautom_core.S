/* isautom_core, DP5 prototype ia2: track 2's isautom_core with track 3's t3_iaex split (moved-point
   support). Same arguments, result and footprint as check41's isautom_core (rdi g, rsi perm,
   edx digraph, ecx m, r8d n; reads g[0 .. m*n) and perm[0 .. n), writes no memory, no stack
   memory; rbx, rbp, r12-r15 live in xmm0-xmm5).
   k = |{i < n : perm[i] != i}|. If digraph or 4 k > n: the check41 loops (r15 = n, never equal to
   perm[i] - i). Else (r15 = 0):
   phase 1: the check41 row loop over the rows i with perm[i] != i (j > i in row i);
   phase 2: for each word w with 64 w < n, M = the moved points of word w; for each row
   i < min(n, 64 w + 64): each bit j of g[i][w] & M (& bits after i when SETWD(i) = w) needs
   perm[j] in row perm[i]. The pairs i < j with both fixed need nothing. */
.text
.globl isautom_core
.type isautom_core,@function
isautom_core:
    vmovq %rbx, %xmm0
    vmovq %rbp, %xmm1
    vmovq %r12, %xmm2
    vmovq %r13, %xmm3
    vmovq %r14, %xmm4
    vmovq %r15, %xmm5
    movslq %ecx, %r9                    /* m */
    movslq %r8d, %r8                    /* n */
    movl %edx, %r13d                    /* digraph */
    movq %r8, %r15                      /* skip offset n: no row skipped */
    testl %r13d, %r13d
    jne .Lstart
    movq %r8, %rdx
    shrq $2, %rdx                       /* budget = floor(n / 4) */
    xorl %r12d, %r12d                   /* i = 0 */
.Lcnt:
    cmpq %r8, %r12
    jge .Lsparse
    movslq (%rsi,%r12,4), %rax
    cmpq %r12, %rax
    je .Lcnt1
    decq %rdx
    js .Lstart                          /* 4 k > n: no row skipped */
.Lcnt1:
    incq %r12
    jmp .Lcnt
.Lsparse:
    xorl %r15d, %r15d                   /* skip offset 0: fixed rows skipped */
.Lstart:
    xorl %r12d, %r12d                   /* i = 0 */
    leaq (%rdi,%r9,8), %rbp             /* pgend = g + m (row 0) */
    cmpq %r8, %r12
    jge .Ltrue
.Lrow:
    movslq (%rsi,%r12,4), %rax          /* perm[i] */
    movq %rax, %rdx
    subq %r12, %rdx
    cmpq %r15, %rdx
    je .Lnextrow                        /* perm[i] - i = skip offset */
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
    shrq %cl, %rax
    andq (%rbp,%rbx,8), %rax
    jmp .Lword
.Ldig:
    movq %r9, %rbx
    negq %rbx
    movq %rsi, %r11
    movq (%rbp,%rbx,8), %rax
.Lword:
    testq %rax, %rax
    je .Lnextw
.Lbits:
    tzcntq %rax, %rcx
    leaq -1(%rax), %r14
    xorq $63, %rcx
    movslq (%r11,%rcx,4), %rdx
    movl %edx, %ecx
    shrq $6, %rdx
    movq (%r10,%rdx,8), %rdx
    shlq %cl, %rdx
    testq %rdx, %rdx
    jns .Lfalse
    andq %r14, %rax
    jne .Lbits
.Lnextw:
    incq %rbx
    je .Lnextrow
    addq $256, %r11
    movq (%rbp,%rbx,8), %rax
    testq %rax, %rax
    je .Lnextw
    jmp .Lbits
.Lnextrow:
    incq %r12
    leaq (%rbp,%r9,8), %rbp
    cmpq %r8, %r12
    jl .Lrow
    testq %r15, %r15
    jne .Ltrue                          /* no skipping: done */
    /* phase 2: r12 = 64 w, r13 M, r14 pw = perm + 64 w, r15 limit, rbp &g[i][w], rbx i,
       r11 8 m; rax, rcx, rdx, r10 scratch */
    movq %r9, %r11
    shlq $3, %r11                       /* 8 m */
    xorl %r12d, %r12d
    movq %rsi, %r14
.Lw:
    cmpq %r8, %r12
    jge .Ltrue                          /* 64 w >= n */
    movq %r12, %r15
    addq $64, %r15
    cmpq %r8, %r15
    jle .Llim
    movq %r8, %r15                      /* limit = min(n, 64 w + 64) */
.Llim:
    xorl %r13d, %r13d                   /* M = 0 */
    movq %r12, %rbx                     /* jj = 64 w */
.Lm:
    cmpq %r15, %rbx
    jge .Lmd
    movslq (%rsi,%rbx,4), %rax
    cmpq %rbx, %rax
    je .Lm1
    movl %ebx, %ecx
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    orq %rax, %r13                      /* M |= bit(jj) */
.Lm1:
    incq %rbx
    jmp .Lm
.Lmd:
    testq %r13, %r13
    je .Lwnext
    movq %r12, %rax
    shrq $3, %rax                       /* 8 w */
    leaq (%rdi,%rax), %rbp              /* &g[0][w] */
    xorl %ebx, %ebx                     /* i = 0 */
.LiA:                                   /* i < 64 w: every j of word w is > i */
    cmpq %r12, %rbx
    jge .LiB
    movq (%rbp), %rax
    andq %r13, %rax
    jne .LhA
.LnA:
    addq %r11, %rbp
    incq %rbx
    jmp .LiA
.LiB:                                   /* 64 w <= i < limit */
    cmpq %r15, %rbx
    jge .Lwnext
    movl %ebx, %ecx
    movabsq $9223372036854775807, %rax
    shrq %cl, %rax                      /* bits after i */
    andq (%rbp), %rax
    andq %r13, %rax
    jne .LhB
.LnB:
    addq %r11, %rbp
    incq %rbx
    jmp .LiB
.Lwnext:
    addq $64, %r12
    addq $256, %r14
    jmp .Lw
.LhA:
    movslq (%rsi,%rbx,4), %rdx          /* perm[i] */
    imulq %r9, %rdx
    leaq (%rdi,%rdx,8), %r10            /* pgp */
.LbA:
    tzcntq %rax, %rcx
    xorq $63, %rcx
    movslq (%r14,%rcx,4), %rdx          /* pj = perm[64 w + b] */
    movl %edx, %ecx
    shrq $6, %rdx
    movq (%r10,%rdx,8), %rdx
    shlq %cl, %rdx
    testq %rdx, %rdx
    jns .Lfalse
    leaq -1(%rax), %rdx
    andq %rdx, %rax
    jne .LbA
    jmp .LnA
.LhB:
    movslq (%rsi,%rbx,4), %rdx
    imulq %r9, %rdx
    leaq (%rdi,%rdx,8), %r10
.LbB:
    tzcntq %rax, %rcx
    xorq $63, %rcx
    movslq (%r14,%rcx,4), %rdx
    movl %edx, %ecx
    shrq $6, %rdx
    movq (%r10,%rdx,8), %rdx
    shlq %cl, %rdx
    testq %rdx, %rdx
    jns .Lfalse
    leaq -1(%rax), %rdx
    andq %rdx, %rax
    jne .LbB
    jmp .LnB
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
    vmovq %xmm5, %r15
    ret
.size isautom_core, .-isautom_core
.section .note.GNU-stack,"",@progbits
