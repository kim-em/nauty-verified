/* bestcell_core (c/opt/naugraph.c, the dense bestcell body behind struct nv_bc) for SysV AMD64,
   replacing the CompCert-compiled C. The argument is the struct nv_bc pointer. The routine uses
   no stack memory: the callee-saved registers it uses live in xmm0-xmm5, the struct pointer is
   kept in xmm6 and, in the window path, nnt in xmm7. It returns n if there is no nonsingleton
   cell, else workperm[v1] for the first v1 with the greatest bucket[v1].

   struct nv_bc: g 0, lab 8, ptn 16, workperm 24, workset 32, bucket 40, level 48, m 52, n 56;
   size 64.

   The phases are the C's loops: the starts scan (workperm[0 .. nnt); rotated: the ptn test
   comes first, the skip loop is entered with ptn[i] > level known), bucket[0 .. nnt) = 0 (in
   increasing order), the cached first labels workperm[nnt + i] = lab[workperm[i]], the v2 loop,
   the argmax (strict >, by cmovg). In the v2 loop r10 = workperm + nnt + v2 and
   r14 = bucket + v2 advance by one int per row, and every v1 loop counts k = v1 - v2 from -v2
   up to 0, so the row of v1 is workperm[nnt + v1] = (r10)[k] and bucket[v1] = (r14)[k]. Each
   row's count c2 is kept in r15 and added to bucket[v2] after the row (bucket[v2] is 0 there:
   earlier rows only touch indices below v2' < v2 and v2').

   Pair path (ptn[s + 1] <= level, a = lab[s], b = lab[s + 1]): the C's bit
   (gp[SETWD(a)] >> (63 - SETBT(a))) & 1 is popcount(gp[SETWD(a)] & NV_BIT(a)) (0 or 1), the
   masks NV_BIT(a), NV_BIT(b) made once per row by shr %cl; d is the xor of the two popcounts
   (.Lpair2). If SETWD(a) = SETWD(b) the word is loaded once and d is the low bit of
   popcount(w & (NV_BIT(a) ^ NV_BIT(b))) (.Lpair1; the mask is 0 if a = b, as the C's d).

   Window path: EMPTYSET(workset, m), ADDELEMENT of the cell's elements (NV_BIT by shr %cl), and
   wlo, wn by scanning workset as in the C. The window test is by popcounts: with
   size = sum of popcount(workset[w]) and cnt = sum of popcount(workset[w] & row[w]) over
   w in [wlo, wn), s1 != 0 iff cnt != 0 and s2 != 0 iff cnt != size. A one-word window
   (.Lw1v1) keeps w = workset[wlo] in rsi and tests s1 = w & row != 0 and s1 != w. */
.text
.globl bestcell_core
.type bestcell_core,@function
bestcell_core:
    vmovq %rbx, %xmm0
    vmovq %rbp, %xmm1
    vmovq %r12, %xmm2
    vmovq %r13, %xmm3
    vmovq %r14, %xmm4
    vmovq %r15, %xmm5
    vmovq %rdi, %xmm6
    movq 16(%rdi), %rsi                 /* ptn */
    movq 24(%rdi), %r11                 /* workperm */
    movl 48(%rdi), %edx                 /* level */
    movslq 56(%rdi), %rcx               /* n */
    xorl %eax, %eax                     /* i = 0 */
    xorl %r9d, %r9d                     /* nnt = 0 */
    cmpq %rcx, %rax
    jge .Lscanned
    /* rax i < n, r9 nnt, rsi ptn, r11 workperm, edx level, rcx n */
.Lscan:
    cmpl %edx, (%rsi,%rax,4)
    jg .Lstart
.Lsnext:
    incq %rax
    cmpq %rcx, %rax
    jl .Lscan
    jmp .Lscanned
.Lstart:
    movl %eax, (%r11,%r9,4)             /* workperm[nnt++] = i */
    incq %r9
.Lskip:                                 /* while (ptn[i] > level) ++i, ptn[i] > level known */
    incq %rax
    cmpl %edx, (%rsi,%rax,4)
    jg .Lskip
    jmp .Lsnext
.Lscanned:
    testq %r9, %r9
    jne .Lcells
    movq %rcx, %rax                     /* return n */
    jmp .Lret
.Lcells:
    movq 40(%rdi), %r14                 /* bucket */
    xorl %eax, %eax
.Lzero:                                 /* bucket[i] = 0, i < nnt */
    movl $0, (%r14,%rax,4)
    incq %rax
    cmpq %r9, %rax
    jl .Lzero
    movq 8(%rdi), %r15                  /* lab */
    leaq (%r11,%r9,4), %r10             /* wpc = workperm + nnt */
    xorl %eax, %eax
.Lcache:                                /* workperm[nnt + i] = lab[workperm[i]], i < nnt */
    movslq (%r11,%rax,4), %rcx
    movl (%r15,%rcx,4), %ecx
    movl %ecx, (%r10,%rax,4)
    incq %rax
    cmpq %r9, %rax
    jl .Lcache
    movslq 52(%rdi), %r12               /* m */
    movq (%rdi), %r13                   /* g */
    movl $1, %r8d                       /* v2 = 1 */
    addq $4, %r10                       /* wpc + v2 */
    addq $4, %r14                       /* bucket + v2 */
    /* rdi struct, r8 v2, r9 nnt, r10 wpc + v2, r12 m, r13 g, r14 bucket + v2 */
.Lv2:
    cmpq %r9, %r8
    jge .Lbest
    movq 24(%rdi), %rax
    movslq (%rax,%r8,4), %rax           /* s = workperm[v2] */
    movq 16(%rdi), %rdx                 /* ptn */
    movl 48(%rdi), %ecx                 /* level */
    cmpl %ecx, 4(%rdx,%rax,4)
    jg .Lwin                            /* ptn[s+1] > level */
    movq 8(%rdi), %rdx                  /* lab */
    movslq (%rdx,%rax,4), %rbx          /* a = lab[s] */
    movslq 4(%rdx,%rax,4), %rbp         /* b = lab[s+1] */
    movq %rbx, %rax
    shrq $6, %rax                       /* SETWD(a) */
    movq %rbp, %rdx
    shrq $6, %rdx                       /* SETWD(b) */
    leaq (%r13,%rax,8), %rsi            /* pa = g + SETWD(a) */
    leaq (%r13,%rdx,8), %r11            /* pb = g + SETWD(b) */
    movl %ebx, %ecx
    movabsq $-9223372036854775808, %rbx
    shrq %cl, %rbx                      /* ma = NV_BIT(a) */
    movl %ebp, %ecx
    movabsq $-9223372036854775808, %rbp
    shrq %cl, %rbp                      /* mb = NV_BIT(b) */
    xorl %r15d, %r15d                   /* c2 = 0 */
    movq %r8, %rcx
    negq %rcx                           /* k = v1 - v2 = -v2 */
    cmpq %rax, %rdx
    je .Lpair1m
    /* rcx k = v1 - v2 < 0, r10 wpc + v2, r12 m, r14 bucket + v2, r15 c2, rsi pa, r11 pb,
       rbx ma, rbp mb */
.Lpair2:
    movslq (%r10,%rcx,4), %rax
    imulq %r12, %rax                    /* row offset m * workperm[nnt + v1] */
    movq (%rsi,%rax,8), %rdx
    andq %rbx, %rdx
    popcntq %rdx, %rdx                  /* ISELEMENT(row, a), 0 or 1 */
    movq (%r11,%rax,8), %rax
    andq %rbp, %rax
    popcntq %rax, %rax                  /* ISELEMENT(row, b), 0 or 1 */
    xorl %eax, %edx                     /* d */
    addl %edx, (%r14,%rcx,4)            /* bucket[v1] += d */
    addl %edx, %r15d                    /* c2 += d */
    incq %rcx
    jne .Lpair2
    jmp .Lpdone
.Lpair1m:
    xorq %rbp, %rbx                     /* M = ma ^ mb (0 if a = b) */
    /* SETWD(a) = SETWD(b): rcx k, r10, r12, r14, r15 as .Lpair2, rsi pa, rbx M */
.Lpair1:
    movslq (%r10,%rcx,4), %rax
    imulq %r12, %rax
    movq (%rsi,%rax,8), %rdx            /* the row word of a and b */
    andq %rbx, %rdx
    popcntq %rdx, %rdx
    andl $1, %edx                       /* d = parity of row & M */
    addl %edx, (%r14,%rcx,4)            /* bucket[v1] += d */
    addl %edx, %r15d                    /* c2 += d */
    incq %rcx
    jne .Lpair1
.Lpdone:
    addl %r15d, (%r14)                  /* bucket[v2] += c2 */
.Lnext:
    incq %r8
    addq $4, %r10
    addq $4, %r14
    jmp .Lv2
.Lwin:                                  /* rax s, rdx ptn, ecx level */
    vmovq %r9, %xmm7                    /* nnt */
    movl %ecx, %r9d                     /* level */
    movq 32(%rdi), %rsi                 /* workset */
    xorl %r11d, %r11d
.Lclr:                                  /* EMPTYSET(workset, m) */
    movq $0, (%rsi,%r11,8)
    incq %r11
    cmpq %r12, %r11
    jl .Lclr
    movq 8(%rdi), %r15                  /* lab */
    movabsq $-9223372036854775808, %r11 /* bit 0 */
    /* rax j, rdx ptn, r9d level, rsi workset, r15 lab, r11 bit 0 */
.Lfill:                                 /* do ADDELEMENT(workset, lab[j]) while (ptn[j++] > level) */
    movslq (%r15,%rax,4), %rbx
    movl %ebx, %ecx
    movq %r11, %rbp
    shrq %cl, %rbp                      /* NV_BIT(lab[j]) */
    shrq $6, %rbx
    orq %rbp, (%rsi,%rbx,8)
    incq %rax
    cmpl %r9d, -4(%rdx,%rax,4)
    jg .Lfill
    xorl %ebx, %ebx                     /* wlo = 0 */
.Llo:
    movq (%rsi,%rbx,8), %rax
    testq %rax, %rax
    jne .Lhi0
    incq %rbx
    jmp .Llo
.Lhi0:
    movq %r12, %rbp                     /* wn = m */
.Lhi:
    movq -8(%rsi,%rbp,8), %rax
    testq %rax, %rax
    jne .Lwindow
    decq %rbp
    jmp .Lhi
.Lwindow:
    leaq (%rsi,%rbp,8), %rsi            /* workset + wn */
    leaq (%r13,%rbp,8), %r11            /* g + wn */
    subq %rbp, %rbx                     /* wlo - wn < 0 */
    xorl %r15d, %r15d                   /* c2 = 0 */
    movq %r8, %rcx
    negq %rcx                           /* k = v1 - v2 = -v2 */
    xorl %r13d, %r13d                   /* 0 */
    cmpq $-1, %rbx
    je .Lw1
    movq %rbx, %r9
    xorl %ebp, %ebp
.Lsize:                                 /* size = popcount of workset[wlo .. wn) */
    movq (%rsi,%r9,8), %rax
    popcntq %rax, %rax
    addq %rax, %rbp
    incq %r9
    jne .Lsize
    /* rcx k = v1 - v2 < 0, r10 wpc + v2, r12 m, r14 bucket + v2, r15 c2, rsi workset + wn,
       r11 g + wn, rbx wlo - wn, rbp size, r13 0 */
.Lwv1:
    movslq (%r10,%rcx,4), %rax
    imulq %r12, %rax
    leaq (%r11,%rax,8), %rax            /* row + wn */
    movq %rbx, %r9                      /* j = wlo - wn */
    xorl %edx, %edx                     /* cnt = 0 */
    /* r9 j < 0, rax row + wn, rdx cnt */
.Lword:
    movq (%rsi,%r9,8), %rdi
    andq (%rax,%r9,8), %rdi
    popcntq %rdi, %rdi
    addq %rdi, %rdx                     /* cnt += popcount(workset[w] & row[w]) */
    incq %r9
    jne .Lword
    xorl %eax, %eax
    testq %rdx, %rdx
    setne %al                           /* s1 != 0 */
    cmpq %rbp, %rdx
    cmoveq %r13, %rax                   /* d = s1 != 0 && s2 != 0, s2 = 0 iff cnt = size */
    addl %eax, (%r14,%rcx,4)            /* bucket[v1] += d */
    addl %eax, %r15d                    /* c2 += d */
    incq %rcx
    jne .Lwv1
    jmp .Lwdone
.Lw1:                                   /* wn = wlo + 1 */
    movq -8(%rsi), %rsi                 /* w = workset[wlo] */
    leaq -8(%r11), %r11                 /* g + wlo */
    /* rcx k = v1 - v2 < 0, r10 wpc + v2, r12 m, r14 bucket + v2, r15 c2, rsi w, r11 g + wlo,
       r13 0 */
.Lw1v1:
    movslq (%r10,%rcx,4), %rax
    imulq %r12, %rax
    movq (%r11,%rax,8), %rax
    andq %rsi, %rax                     /* s1 = w & row[wlo] */
    xorl %edx, %edx
    testq %rax, %rax
    setne %dl                           /* s1 != 0 */
    cmpq %rsi, %rax
    cmoveq %r13, %rdx                   /* d = s1 != 0 && s2 != 0, s2 = 0 iff s1 = w */
    addl %edx, (%r14,%rcx,4)            /* bucket[v1] += d */
    addl %edx, %r15d                    /* c2 += d */
    incq %rcx
    jne .Lw1v1
.Lwdone:
    addl %r15d, (%r14)                  /* bucket[v2] += c2 */
    vmovq %xmm6, %rdi
    vmovq %xmm7, %r9
    movq (%rdi), %r13                   /* g */
    jmp .Lnext
.Lbest:                                 /* first greatest bucket value */
    movq 40(%rdi), %r14                 /* bucket */
    xorl %ecx, %ecx                     /* v1 = 0 */
    movl (%r14), %edx                   /* best = bucket[0] */
    movl $1, %eax                       /* i = 1 */
    /* rax i, rcx v1, edx best, r9 nnt, r14 bucket */
.Lmax:
    cmpq %r9, %rax
    jge .Lfound
    movl (%r14,%rax,4), %esi
    cmpl %edx, %esi
    cmovgq %rax, %rcx
    cmovgl %esi, %edx
    incq %rax
    jmp .Lmax
.Lfound:
    movq 24(%rdi), %rax
    movslq (%rax,%rcx,4), %rax          /* return workperm[v1] */
.Lret:
    vmovq %xmm0, %rbx
    vmovq %xmm1, %rbp
    vmovq %xmm2, %r12
    vmovq %xmm3, %r13
    vmovq %xmm4, %r14
    vmovq %xmm5, %r15
    ret
.size bestcell_core, .-bestcell_core
.section .note.GNU-stack,"",@progbits
