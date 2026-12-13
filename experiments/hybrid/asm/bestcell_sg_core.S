/* bestcell_sg_core (experiments/hybrid/bench/bcsg_split.py: nausparse.c's bestcell_sg after its
   DYNALLOC1s, with bestcell_sg_count inline) for SysV AMD64, replacing the CompCert-compiled C.
   The argument is the struct nv_bcsg pointer. The routine uses no stack memory: the
   callee-saved registers it uses live in xmm0-xmm5, the struct pointer in xmm6 while a cell's
   neighbours are counted (rdi is the run count there). Returns n if there is no nonsingleton
   cell, else START[j] for the first j with the greatest count.

   struct nv_bcsg: v 0, d 8, e 16, lab 24, ptn 32, w1 40, w2 48, w3 56, w4 64, elen 72,
   level 80, n 84; size 88. START = w1, SIZE = w1 + n/2, NNTCELL = w2, HITS = w3,
   stack = w3 + n/2, COUNT = w4.

   Phases (the C's loops): the scan (START, SIZE, NNTCELL; the singleton loop and the cell's
   fill loop, a do-while entered with ptn[i] > level known, are unrolled by 2), HITS[i] =
   COUNT[i] = 0 for i < nnt, the cell loop (i < nnt, until maxcnt >= nnt) with
   bestcell_sg_count inline, the first greatest count (strict >).

   Neighbour loop (the C's do-while, entered iff di > 0): HITS[0 .. nnt) is 0 when it starts,
   so the first neighbour k != n is a push (.Lnb0, .Lfirst). After that the hits of the current
   cell cur are counted in a register: the C's hts[c] is HITS[c] + (c == cur ? run : 0). A hit
   of cur only increments run; a hit of another cell k (.LnewA/.LnewB) adds run to HITS[cur],
   then cur = k, run = 1, and pushes k iff HITS[k] == 0 (the C's test, as k != cur). The final
   run is added at .Lflush. This removes the store-to-load chain of ++hts[k] over consecutive
   hits of one cell (most hits in the corpus). The loop is unrolled by 2, k == cur falling
   through. The stack loop (do-while, entered iff hitcells > 0) is the C's.

   Cell-loop registers: rdi struct, rcx n, r8 NNTCELL, r9 HITS, r10 stack, r11 SIZE, r12 nnt,
   r13 i, r14 maxcnt, r15 j (all 64-bit, maxcnt sign-extended, starting at -1). Neighbour
   loop: rsi ep, rdx di, rax k, rbx hitcells, rbp cur, edi run. Stack loop: rsi h, rbp cnt. */
.text
.globl bestcell_sg_core
.type bestcell_sg_core,@function
bestcell_sg_core:
    vmovq %rbx, %xmm0
    vmovq %rbp, %xmm1
    vmovq %r12, %xmm2
    vmovq %r13, %xmm3
    vmovq %r14, %xmm4
    vmovq %r15, %xmm5
    vmovq %rdi, %xmm6
    movq 32(%rdi), %r9                  /* ptn */
    movq 24(%rdi), %rbp                 /* lab */
    movq 40(%rdi), %r10                 /* START */
    movq 48(%rdi), %r8                  /* NNTCELL */
    movl 80(%rdi), %esi                 /* level */
    movslq 84(%rdi), %rcx               /* n */
    movl %ecx, %r11d
    shrl $1, %r11d                      /* n/2 (n > 0 when used) */
    leaq (%r10,%r11,4), %r11            /* SIZE */
    xorl %eax, %eax                     /* i = 0 */
    xorl %r12d, %r12d                   /* nnt = 0 */
    cmpq %rcx, %rax
    jge .Lscanned
    /* rax i < n, r12 nnt, r9 ptn, rbp lab, r10 START, r11 SIZE, r8 NNTCELL, esi level, rcx n */
.Lscan:                                 /* unrolled by 2 */
    cmpl %esi, (%r9,%rax,4)
    jg .Lcell
    movslq (%rbp,%rax,4), %rdx
    movl %ecx, (%r8,%rdx,4)             /* NNTCELL[lab[i]] = n */
    incq %rax
    cmpq %rcx, %rax
    jge .Lscanned
    cmpl %esi, (%r9,%rax,4)
    jg .Lcell
    movslq (%rbp,%rax,4), %rdx
    movl %ecx, (%r8,%rdx,4)
    incq %rax
    cmpq %rcx, %rax
    jl .Lscan
    jmp .Lscanned
.Lcell:
    movl %eax, (%r10,%r12,4)            /* START[nnt] = i */
    movq %rax, %rbx                     /* i */
.Lfill:                                 /* do NNTCELL[lab[j]] = nnt while (ptn[j++] > level); by 2 */
    movslq (%rbp,%rax,4), %rdx
    movl %r12d, (%r8,%rdx,4)
    incq %rax
    cmpl %esi, -4(%r9,%rax,4)
    jle .Lfilled
    movslq (%rbp,%rax,4), %rdx
    movl %r12d, (%r8,%rdx,4)
    incq %rax
    cmpl %esi, -4(%r9,%rax,4)
    jg .Lfill
.Lfilled:
    movl %eax, %edx
    subl %ebx, %edx
    movl %edx, (%r11,%r12,4)            /* SIZE[nnt] = j - i */
    incq %r12
    cmpq %rcx, %rax
    jl .Lscan
.Lscanned:
    testq %r12, %r12
    jne .Lcells
    movq %rcx, %rax                     /* return n */
    jmp .Lret
.Lcells:
    movq 56(%rdi), %r9                  /* HITS */
    movq 64(%rdi), %rdx                 /* COUNT */
    xorl %eax, %eax
.Lzero:                                 /* HITS[i] = COUNT[i] = 0, i < nnt */
    movl $0, (%rdx,%rax,4)
    movl $0, (%r9,%rax,4)
    incq %rax
    cmpq %r12, %rax
    jl .Lzero
    movl %ecx, %r10d
    shrl $1, %r10d
    leaq (%r9,%r10,4), %r10             /* stack = HITS + n/2 */
    xorl %r13d, %r13d                   /* i = 0 */
    movq $-1, %r14                      /* maxcnt = -1 */
    xorl %r15d, %r15d                   /* j = 0 */
.Lcl:
    cmpq %r12, %r13
    jge .Lbest
    cmpq %r12, %r14
    jge .Lbest                          /* maxcnt >= nnt */
    movq 40(%rdi), %rax
    movslq (%rax,%r13,4), %rax          /* START[i] */
    movq 24(%rdi), %rdx
    movslq (%rdx,%rax,4), %rax          /* k = lab[START[i]] */
    movq 8(%rdi), %rdx
    movslq (%rdx,%rax,4), %rdx          /* di = d[k] */
    cmpq %r14, %rdx
    jle .Lclnext                        /* di <= maxcnt */
    movq 0(%rdi), %rsi
    movq (%rsi,%rax,8), %rsi            /* vi = v[k] */
    movq 16(%rdi), %rax
    leaq (%rax,%rsi,4), %rsi            /* ep = e + vi */
    xorl %ebx, %ebx                     /* hitcells = 0 */
    testq %rdx, %rdx
    jle .Lstk0
    /* rsi ep, rdx di > 0, rbx hitcells. Until the first hit: HITS is 0 there, so the first
       hit pushes. */
.Lnb0:
    movslq (%rsi), %rax
    addq $4, %rsi
    movslq (%r8,%rax,4), %rax           /* k = NNTCELL[*ep++] */
    cmpq %rcx, %rax
    jne .Lfirst
    decq %rdx
    jg .Lnb0
    jmp .Lstk0
.Lfirst:
    movl %eax, (%r10)                   /* stack[0] = k */
    movl $1, %ebx                       /* hitcells = 1 */
    movq %rax, %rbp                     /* cur = k */
    movl $1, %edi                       /* run = 1: HITS[cur] + run is cur's count */
    decq %rdx
    jle .Lflush
    /* rsi ep, rdx di > 0, rbx hitcells, rbp cur, edi run (struct in xmm6); unrolled by 2 */
.Lnb:
    movslq 0(%rsi), %rax
    movslq (%r8,%rax,4), %rax           /* k = NNTCELL[*ep] */
    cmpq %rcx, %rax
    je .LnbA                           /* k == n */
    cmpq %rbp, %rax
    jne .LnewA                         /* a hit of a cell other than cur */
    incl %edi                           /* ++run */
.LnbA:
    decq %rdx
    jle .Lflush
    movslq 4(%rsi), %rax
    movslq (%r8,%rax,4), %rax           /* k = NNTCELL[*ep] */
    cmpq %rcx, %rax
    je .LnbB                           /* k == n */
    cmpq %rbp, %rax
    jne .LnewB                         /* a hit of a cell other than cur */
    incl %edi                           /* ++run */
.LnbB:
    addq $8, %rsi
    decq %rdx
    jg .Lnb
    jmp .Lflush
.LnewA:
    addl %edi, (%r9,%rbp,4)             /* HITS[cur] += run */
    movq %rax, %rbp                     /* cur = k */
    movl $1, %edi                       /* run = 1 */
    cmpl $0, (%r9,%rax,4)
    jne .LnbA
    movl %eax, (%r10,%rbx,4)            /* stack[hitcells++] = k */
    incq %rbx
    jmp .LnbA
.LnewB:
    addl %edi, (%r9,%rbp,4)
    movq %rax, %rbp
    movl $1, %edi
    cmpl $0, (%r9,%rax,4)
    jne .LnbB
    movl %eax, (%r10,%rbx,4)
    incq %rbx
    jmp .LnbB
.Lflush:
    addl %edi, (%r9,%rbp,4)             /* HITS[cur] += run */
    vmovq %xmm6, %rdi
.Lstk0:
    xorl %ebp, %ebp                     /* cnt = 0 */
    testq %rbx, %rbx
    jle .Lcmp
    xorl %esi, %esi                     /* h = 0 */
    /* rsi h < hitcells, rbx hitcells, rbp cnt */
.Lstk:
    movslq (%r10,%rsi,4), %rax          /* k = stack[h] */
    movl (%r9,%rax,4), %edx
    cmpl (%r11,%rax,4), %edx
    jge .Lfull                          /* HITS[k] >= SIZE[k] */
    incq %rbp
.Lfull:
    movl $0, (%r9,%rax,4)               /* HITS[k] = 0 */
    incq %rsi
    cmpq %rbx, %rsi
    jl .Lstk
.Lcmp:
    cmpq %r14, %rbp
    jle .Lclnext
    movq %r13, %r15                     /* j = i */
    movq %rbp, %r14                     /* maxcnt = cnt */
.Lclnext:
    incq %r13
    jmp .Lcl
.Lbest:
    movq 40(%rdi), %rax
    movslq (%rax,%r15,4), %rax          /* return START[j] */
.Lret:
    vmovq %xmm0, %rbx
    vmovq %xmm1, %rbp
    vmovq %xmm2, %r12
    vmovq %xmm3, %r13
    vmovq %xmm4, %r14
    vmovq %xmm5, %r15
    ret
.size bestcell_sg_core, .-bestcell_sg_core
.section .note.GNU-stack,"",@progbits
