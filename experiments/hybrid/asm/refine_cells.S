/* refine_cells (c/opt/naugraph.c, the list-walking form on clist) for SysV AMD64, replacing the CompCert-compiled C.
   The argument is the struct nv_cells pointer. The routine uses no stack memory: the
   callee-saved registers it uses and the struct pointer live in xmm0-xmm7 (CompCert treats
   every xmm register as clobbered by a call), and in the rare cells that split, four of the
   loop registers move to xmm8-xmm11. longcode is kept in xmm12 and returned in rax; hint and
   maxpos are kept in the struct.

   struct nv_cells: g 0, lab 8, ptn 16, numcells 24, count 32, active 40, workset 48,
   bucket 56, workperm 64, level 72, m 76, n 80, wlo 84, wn 88, hint 92, maxpos 96,
   longcode 104.

   Registers across cells: r10 lab, rbx count, r15 bucket, r12 m, r13 workset + wlo + wn,
   r11 g + wlo + wn (in words), r14 -wn, r8 cell1; xmm13 prev, xmm14 next. count[c] links
   the cell list: for c = 0 and each nonsingleton cell start, the next one after c, or n.

   Each cell's end is read from posp = bucket + (n + 2) (rsi in the cell walk, recomputed
   where no register is free): posp[c] is the last position of the cell starting at c. The
   group scan writes posp[c1] = c2 - 1 for each fragment (.Lpast), and the relinking scan
   (.Lsub) reads the fragment ends back. ptn is only written.

   The ends flag in xmm15 is decided once at entry (.Lscan): 1 if wn >= 2 and the interior
   words workset[wlo+1 .. wlo+wn-2] are zero, else 0. With the flag set, each count is the
   sum over the two end words of the window (.Lfast, the member loop of every 2-member
   splitter). The entry and the cell setup jump out to .Lscan and .Lpick, placed after the
   return, so that the instructions before them keep their positions. */
.text
.globl refine_cells
.type refine_cells,@function
refine_cells:
    vmovq %rbx, %xmm0
    vmovq %rbp, %xmm1
    vmovq %r12, %xmm2
    vmovq %r13, %xmm3
    vmovq %r14, %xmm4
    vmovq %r15, %xmm5
    vmovq %rdi, %xmm6
    movq 8(%rdi), %r10
    movq 32(%rdi), %rbx
    movq 104(%rdi), %r15                /* longcode */
    movslq 76(%rdi), %r12
    movslq 84(%rdi), %rax
    movslq 88(%rdi), %r14
    addq %r14, %rax
    movq (%rdi), %r11
    leaq (%r11,%rax,8), %r11
    movq 48(%rdi), %r13
    leaq (%r13,%rax,8), %r13
    negq %r14
    xorl %r8d, %r8d                     /* cell1 = 0 */
    jmp .Lscan                          /* prev = 0, decide the ends flag */
.Lreload:
    movl 80(%rdi), %ecx                 /* n */
    movq 56(%rdi), %rsi
    leaq 8(%rsi,%rcx,4), %rsi           /* posp = bucket + (n+2) */
    jmp .Louter
.Louter:
    cmpl %ecx, %r8d
    jge .Ldone
    movslq (%rbx,%r8,4), %rax           /* next = count[cell1] */
    movslq (%rsi,%r8,4), %r9            /* cell2 = posp[cell1] */
    cmpq %r8, %r9
    jne .Lcell
    testl %r8d, %r8d                    /* a singleton cell: unlink it */
    je .Lhead
    vmovq %xmm13, %r9
    movl %eax, (%rbx,%r9,4)             /* count[prev] = next */
.Lhead:
    movq %rax, %r8                      /* cell1 = next */
    jmp .Louter
.Lcell:
    vmovq %xmm15, %rdx
    cmpl $3, %edx
    jne .Lcell2
    movq %rax, %r14                     /* One1 mode: next in r14, cell1 in rdi */
    movq %r8, %rdi
    jmp .LpickOne1
.Lcell2:
    cmpl $2, %edx
    jne .Lcell3
    movq %rax, %r14                     /* Pair mode: next in r14, cell1 in r12 */
    movq %r8, %r12
    jmp .LpickPair
.Lcell3:
    vmovq %r8, %xmm7                    /* cell1 */
    cmpl $1, %edx
    jne .Lcell4
    movq %rax, %rdi                     /* Fast mode: next in rdi */
    jmp .LpickFast
.Lcell4:
    movq %rax, %rsi                     /* Mem mode: next in rsi (posp is recomputed at the cell's end) */
    jmp .LpickMem
.LpickOne1:
.LOne1:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    movq -8(%r11,%rdx,8), %rax
    andq %r13, %rax
    popcntq %rax, %rax
    movl %eax, (%rbx,%r8,4)             /* count[cell1] = cnt */
    movl %eax, %ebp                     /* bmin = bmax = cnt */
    incq %r8
.LOne1e:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    movq -8(%r11,%rdx,8), %rax
    andq %r13, %rax
    popcntq %rax, %rax
    movl %eax, (%rbx,%r8,4)
    cmpl %ebp, %eax
    jne .LOne1d
    incq %r8
    cmpq %r9, %r8
    jle .LOne1e
    movq %r14, %r8                      /* cell1 = next */
    movl %r8d, (%rbx,%rdi,4)            /* count[cell1] = next */
    vmovq %rdi, %xmm13                  /* prev = cell1 */
    movl %edi, %edx
    addl %ebp, %edx                     /* longcode = MASH(longcode, bmin + cell1) */
    movslq %edx, %rdx
    xorq $27421, %r15
    addq %rdx, %r15
    andl $32767, %r15d
    jmp .Louter
.LOne1d:
    vmovq %rdi, %xmm7
    vmovq %r14, %xmm14
    movl %ebp, %esi
    jmp .LOne1m
.LOne1c:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    movq -8(%r11,%rdx,8), %rax
    andq %r13, %rax
    popcntq %rax, %rax
    movl %eax, (%rbx,%r8,4)             /* count[i] = cnt */
.LOne1m:
    cmpl %ebp, %eax
    cmovl %eax, %ebp
    cmpl %esi, %eax
    cmovg %eax, %esi
    incq %r8
    cmpq %r9, %r8
    jle .LOne1c
    jmp .Lsplit0
.LpickPair:
.LPair:
    movl (%r10,%r8,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    movq (%r11,%rdx,8), %rax
    movq (%r13,%rdx,8), %rdx
    shlq %cl, %rax
    shlq %cl, %rdx
    shrq $63, %rax
    shrq $63, %rdx
    addl %edx, %eax
    movl %eax, (%rbx,%r8,4)             /* count[cell1] = cnt */
    movl %eax, %ebp                     /* bmin = bmax = cnt */
    incq %r8
.LPaire:
    movl (%r10,%r8,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    movq (%r11,%rdx,8), %rax
    movq (%r13,%rdx,8), %rdx
    shlq %cl, %rax
    shlq %cl, %rdx
    shrq $63, %rax
    shrq $63, %rdx
    addl %edx, %eax
    movl %eax, (%rbx,%r8,4)
    cmpl %ebp, %eax
    jne .LPaird
    incq %r8
    cmpq %r9, %r8
    jle .LPaire
    movl 80(%rdi), %ecx                 /* n */
    movq %r14, %r8                      /* cell1 = next */
    movl %r8d, (%rbx,%r12,4)            /* count[cell1] = next */
    vmovq %r12, %xmm13                  /* prev = cell1 */
    movl %r12d, %edx
    addl %ebp, %edx                     /* longcode = MASH(longcode, bmin + cell1) */
    movslq %edx, %rdx
    xorq $27421, %r15
    addq %rdx, %r15
    andl $32767, %r15d
    jmp .Louter
.LPaird:
    vmovq %r12, %xmm7
    vmovq %r14, %xmm14
    movl %ebp, %esi
    jmp .LPairm
.LPairc:
    movl (%r10,%r8,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    movq (%r11,%rdx,8), %rax
    movq (%r13,%rdx,8), %rdx
    shlq %cl, %rax
    shlq %cl, %rdx
    shrq $63, %rax
    shrq $63, %rdx
    addl %edx, %eax
    movl %eax, (%rbx,%r8,4)             /* count[i] = cnt */
.LPairm:
    cmpl %ebp, %eax
    cmovl %eax, %ebp
    cmpl %esi, %eax
    cmovg %eax, %esi
    incq %r8
    cmpq %r9, %r8
    jle .LPairc
    jmp .Lsplit0
.LpickFast:
.LFast:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    leaq (%r11,%rdx,8), %rdx
    movq (%r13,%r14,8), %rax
    andq (%rdx,%r14,8), %rax
    popcntq %rax, %rax
    movq -8(%r13), %rcx
    andq -8(%rdx), %rcx
    popcntq %rcx, %rcx
    addl %ecx, %eax
    movl %eax, (%rbx,%r8,4)             /* count[cell1] = cnt */
    movl %eax, %ebp                     /* bmin = bmax = cnt */
    incq %r8
.LFaste:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    leaq (%r11,%rdx,8), %rdx
    movq (%r13,%r14,8), %rax
    andq (%rdx,%r14,8), %rax
    popcntq %rax, %rax
    movq -8(%r13), %rcx
    andq -8(%rdx), %rcx
    popcntq %rcx, %rcx
    addl %ecx, %eax
    movl %eax, (%rbx,%r8,4)
    cmpl %ebp, %eax
    jne .LFastd
    incq %r8
    cmpq %r9, %r8
    jle .LFaste
    vmovq %xmm6, %rcx
    movl 80(%rcx), %ecx                 /* n */
    vmovq %xmm7, %rdx                   /* cell1 */
    movq %rdi, %r8                      /* cell1 = next */
    movl %r8d, (%rbx,%rdx,4)            /* count[cell1] = next */
    vmovq %rdx, %xmm13                  /* prev = cell1 */
    addl %ebp, %edx                     /* longcode = MASH(longcode, bmin + cell1) */
    movslq %edx, %rdx
    xorq $27421, %r15
    addq %rdx, %r15
    andl $32767, %r15d
    jmp .Louter
.LFastd:
    vmovq %rdi, %xmm14
    movl %ebp, %esi
    jmp .LFastm
.LFastc:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    leaq (%r11,%rdx,8), %rdx
    movq (%r13,%r14,8), %rax
    andq (%rdx,%r14,8), %rax
    popcntq %rax, %rax
    movq -8(%r13), %rcx
    andq -8(%rdx), %rcx
    popcntq %rcx, %rcx
    addl %ecx, %eax
    movl %eax, (%rbx,%r8,4)             /* count[i] = cnt */
.LFastm:
    cmpl %ebp, %eax
    cmovl %eax, %ebp
    cmpl %esi, %eax
    cmovg %eax, %esi
    incq %r8
    cmpq %r9, %r8
    jle .LFastc
    jmp .Lsplit0
.LpickMem:
.LMem:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    leaq (%r11,%rdx,8), %rdx
    movq %r14, %rcx
    xorl %eax, %eax
    testq $1, %rcx
    je .LwordFMem
    movq (%r13,%rcx,8), %rdi
    andq (%rdx,%rcx,8), %rdi
    popcntq %rdi, %rax
    incq %rcx
    je .LwdoneFMem
.LwordFMem:
    movq (%r13,%rcx,8), %rdi
    andq (%rdx,%rcx,8), %rdi
    popcntq %rdi, %rdi
    addl %edi, %eax
    movq 8(%r13,%rcx,8), %rdi
    andq 8(%rdx,%rcx,8), %rdi
    popcntq %rdi, %rdi
    addl %edi, %eax
    addq $2, %rcx
    jne .LwordFMem
.LwdoneFMem:
    movl %eax, (%rbx,%r8,4)             /* count[cell1] = cnt */
    movl %eax, %ebp                     /* bmin = bmax = cnt */
    incq %r8
.LMeme:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    leaq (%r11,%rdx,8), %rdx
    movq %r14, %rcx
    xorl %eax, %eax
    testq $1, %rcx
    je .LwordEMem
    movq (%r13,%rcx,8), %rdi
    andq (%rdx,%rcx,8), %rdi
    popcntq %rdi, %rax
    incq %rcx
    je .LwdoneEMem
.LwordEMem:
    movq (%r13,%rcx,8), %rdi
    andq (%rdx,%rcx,8), %rdi
    popcntq %rdi, %rdi
    addl %edi, %eax
    movq 8(%r13,%rcx,8), %rdi
    andq 8(%rdx,%rcx,8), %rdi
    popcntq %rdi, %rdi
    addl %edi, %eax
    addq $2, %rcx
    jne .LwordEMem
.LwdoneEMem:
    movl %eax, (%rbx,%r8,4)
    cmpl %ebp, %eax
    jne .LMemd
    incq %r8
    cmpq %r9, %r8
    jle .LMeme
    vmovq %xmm6, %rdi
    movl 80(%rdi), %ecx                 /* n */
    vmovq %xmm7, %rdx                   /* cell1 */
    movq %rsi, %r8                      /* cell1 = next */
    movq 56(%rdi), %rsi
    leaq 8(%rsi,%rcx,4), %rsi           /* posp */
    movl %r8d, (%rbx,%rdx,4)            /* count[cell1] = next */
    vmovq %rdx, %xmm13                  /* prev = cell1 */
    addl %ebp, %edx                     /* longcode = MASH(longcode, bmin + cell1) */
    movslq %edx, %rdx
    xorq $27421, %r15
    addq %rdx, %r15
    andl $32767, %r15d
    jmp .Louter
.LMemd:
    vmovq %rsi, %xmm14
    movl %ebp, %esi
    jmp .LMemm
.LMemc:
    movslq (%r10,%r8,4), %rdx
    imulq %r12, %rdx
    leaq (%r11,%rdx,8), %rdx
    movq %r14, %rcx
    xorl %eax, %eax
    testq $1, %rcx
    je .LwordCMem
    movq (%r13,%rcx,8), %rdi
    andq (%rdx,%rcx,8), %rdi
    popcntq %rdi, %rax
    incq %rcx
    je .LwdoneCMem
.LwordCMem:
    movq (%r13,%rcx,8), %rdi
    andq (%rdx,%rcx,8), %rdi
    popcntq %rdi, %rdi
    addl %edi, %eax
    movq 8(%r13,%rcx,8), %rdi
    andq 8(%rdx,%rcx,8), %rdi
    popcntq %rdi, %rdi
    addl %edi, %eax
    addq $2, %rcx
    jne .LwordCMem
.LwdoneCMem:
    movl %eax, (%rbx,%r8,4)             /* count[i] = cnt */
.LMemm:
    cmpl %ebp, %eax
    cmovl %eax, %ebp
    cmpl %esi, %eax
    cmovg %eax, %esi
    incq %r8
    cmpq %r9, %r8
    jle .LMemc
    jmp .Lsplit0
.Lsplit0:
    vmovq %xmm6, %rdi
    vmovq %xmm7, %rcx                   /* cell1 */
.Lsplit:
    vmovq %r11, %xmm8
    vmovq %r12, %xmm9
    vmovq %r13, %xmm10
    vmovq %r14, %xmm11
    movq %r15, %r13                     /* longcode */
    movq 56(%rdi), %r15                 /* bucket */
    movq %rcx, %r14                     /* cell1 */
    vmovq %rbp, %xmm12                  /* bmin */
    leal 1(%rbp), %eax
    cmpl %esi, %eax
    je .Ltwo
    movl %ebp, %eax
.Lzero:
    movl $0, (%r15,%rax,4)
    incl %eax
    cmpl %esi, %eax
    jle .Lzero
    movq %r14, %rax
.Lfill:
    movslq (%rbx,%rax,4), %rdx
    incl (%r15,%rdx,4)
    incq %rax
    cmpq %r9, %rax
    jle .Lfill
.Lgpre:
    movl %r14d, %r8d                    /* c1 = cell1 */
    movl $-1, %r12d                     /* maxcell = -1 */
.Lgroup:                                /* i = rbp */
    movl (%r15,%rbp,4), %eax
    testl %eax, %eax
    je .Lgnext
    leal (%r8,%rax), %edx               /* c2 = c1 + bucket[i] */
    movl %r8d, (%r15,%rbp,4)            /* bucket[i] = c1 */
    leal (%rbp,%r8), %ecx
    movslq %ecx, %rcx
    xorq $27421, %r13
    addq %rcx, %r13
    andl $32767, %r13d
    cmpl %r12d, %eax
    jle .Lsmall
    movl %eax, %r12d                    /* maxcell = c2 - c1 */
    movl %r8d, 96(%rdi)                 /* maxpos = c1 */
.Lsmall:
    cmpl %r14d, %r8d
    je .Lfirst
    cmpl $1, %eax
    jne .Lwide
    movl %r8d, 92(%rdi)                 /* hint = c1 */
.Lwide:
    movq 24(%rdi), %rax
    incl (%rax)                         /* ++*numcells */
    movq 40(%rdi), %r11
    movl %r8d, %ecx
    sarl $6, %ecx
    movslq %ecx, %rcx
    leaq (%r11,%rcx,8), %r11
    movl %r8d, %ecx
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    orq %rax, (%r11)                    /* ADDELEMENT(active, c1) */
.Lfirst:
    cmpl %r9d, %edx
    jg .Lpast
    movq 16(%rdi), %r11
    movl 72(%rdi), %eax
    movslq %edx, %rcx
    movl %eax, -4(%r11,%rcx,4)          /* ptn[c2 - 1] = level */
.Lpast:
    movslq 80(%rdi), %rax
    leaq 8(%r15,%rax,4), %r11           /* posp */
    leal -1(%rdx), %eax
    movl %eax, (%r11,%r8,4)             /* posp[c1] = c2 - 1 */
    movl %edx, %r8d                     /* c1 = c2 */
.Lgnext:
    incl %ebp
    cmpl %esi, %ebp
    jle .Lgroup
    movq 64(%rdi), %r11                 /* workperm */
    movq %r14, %rax
    vmovq %xmm12, %rcx
    leal 1(%rcx), %edx
    cmpl %esi, %edx
    je .Ltplace
.Lplace:
    movslq (%rbx,%rax,4), %rdx
    movslq (%r15,%rdx,4), %rcx
    leal 1(%rcx), %r8d
    movl %r8d, (%r15,%rdx,4)
    movl (%r10,%rax,4), %r8d
    movl %r8d, (%r11,%rcx,4)            /* workperm[bucket[count[i]]++] = lab[i] */
    incq %rax
    cmpq %r9, %rax
    jle .Lplace
.Lpcopy:
    movq %r14, %rax
.Lcopy:
    movl (%r11,%rax,4), %ecx
    movl %ecx, (%r10,%rax,4)
    incq %rax
    cmpq %r9, %rax
    jle .Lcopy
    movq 40(%rdi), %r11                 /* active */
    movl %r14d, %ecx
    sarl $6, %ecx
    movslq %ecx, %rcx
    leaq (%r11,%rcx,8), %rdx
    movl %r14d, %ecx
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    testq %rax, (%rdx)
    jne .Lfixed
    orq %rax, (%rdx)                    /* ADDELEMENT(active, cell1) */
    movl 96(%rdi), %ecx
    movl %ecx, %eax
    sarl $6, %eax
    movslq %eax, %rax
    leaq (%r11,%rax,8), %rdx
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    notq %rax
    andq %rax, (%rdx)                   /* DELELEMENT(active, maxpos) */
.Lfixed:
    movslq 80(%rdi), %rsi
    leaq 8(%r15,%rsi,4), %rsi           /* posp */
    vmovq %xmm14, %rax                  /* next */
    movl %eax, (%rbx,%r14,4)            /* count[cell1] = next */
    movq %r14, %r12                     /* prev = cell1 */
    movq %r14, %r8                      /* c1 = cell1 */
.Lsub:
    movslq (%rsi,%r8,4), %rcx           /* c2 = posp[c1] */
    cmpq %rcx, %r8
    je .Lsubnext
    cmpq %r14, %r8
    je .Lsubnext
    movl %eax, (%rbx,%r8,4)             /* count[c1] = next */
    movl %r8d, (%rbx,%r12,4)            /* count[prev] = c1 */
    movq %r8, %r12                      /* prev = c1 */
.Lsubnext:
    leaq 1(%rcx), %r8
    cmpq %r9, %r8
    jle .Lsub
    vmovq %r12, %xmm13
    vmovq %xmm8, %r11
    vmovq %xmm9, %r12
    movq %r13, %r15                     /* longcode */
    vmovq %xmm10, %r13
    vmovq %xmm11, %r14
    movq %rax, %r8                      /* cell1 = next */
    jmp .Lreload
.Ldone:
    movq %r15, %rax                     /* return longcode */
    vmovq %xmm0, %rbx
    vmovq %xmm1, %rbp
    vmovq %xmm2, %r12
    vmovq %xmm3, %r13
    vmovq %xmm4, %r14
    vmovq %xmm5, %r15
    ret
    /* The ends flag (xmm15): 1 if wn >= 2 and the interior words workset[wlo+1 .. wlo+wn-2]
       are all zero, else 0. Each count is then the sum over the two end words. */
.Lscan:
    vmovq %r8, %xmm13                   /* prev = 0 */
    xorl %eax, %eax                     /* flag = 0 */
    cmpq $-2, %r14
    jg .Lone                            /* wn < 2 */
    leaq 1(%r14), %rcx                  /* k = 1 - wn: word wlo + 1 */
.Linner:
    cmpq $-1, %rcx
    jge .Lset
    movq (%r13,%rcx,8), %rdx
    testq %rdx, %rdx
    jne .Lflag
    incq %rcx
    jmp .Linner
.Lset:
    movl $1, %eax
    movq (%r13,%r14,8), %rcx            /* lo = workset[wlo] */
    popcntq %rcx, %rdx
    cmpl $1, %edx
    jne .Lflag
    movq -8(%r13), %rsi                 /* hi = workset[wlo+wn-1] */
    popcntq %rsi, %rdx
    cmpl $1, %edx
    jne .Lflag
    jmp .Lpairv
.Lone:
    movq -8(%r13), %r13                 /* wn = 1: the window word */
    movl $3, %eax
    jmp .Lflag
.Lpairv:                                /* the two members: v1 first bit of lo, v2 last bit of hi */
    lzcntq %rcx, %rcx
    tzcntq %rsi, %rsi
    xorl $63, %esi
    movslq 84(%rdi), %rdx               /* wlo */
    shlq $6, %rdx
    addq %rdx, %rcx                     /* v1 */
    movq %r14, %r9
    notq %r9                            /* wn - 1 */
    shlq $6, %r9
    addq %rdx, %r9
    addq %rsi, %r9                      /* v2 */
    movslq 80(%rdi), %rdx
    cmpq %rdx, %r9
    jae .Lflag                          /* v2 >= n */
    imulq %r12, %rcx
    imulq %r12, %r9
    movq (%rdi), %rdx
    leaq (%rdx,%rcx,8), %r11            /* row v1 */
    leaq (%rdx,%r9,8), %r13             /* row v2 */
    movl $2, %eax
.Lflag:
    vmovq %rax, %xmm15
    jmp .Lreload
.Ltwo:                                  /* bmax = bmin + 1: bucket[bmax] = #(count = bmax) */
    movq %r14, %rax
    xorl %edx, %edx
.Ltsum:
    movl (%rbx,%rax,4), %ecx
    subl %ebp, %ecx
    addl %ecx, %edx
    incq %rax
    cmpq %r9, %rax
    jle .Ltsum
    movl %r9d, %eax
    subl %r14d, %eax
    incl %eax
    subl %edx, %eax
    movl %eax, (%r15,%rbp,4)
    movl %edx, 4(%r15,%rbp,4)
    jmp .Lgpre
.Ltplace:                               /* two groups: positions p0 = bucket[bmin], p1 = bucket[bmax] */
    movslq (%r15,%rcx,4), %r8
    movslq 4(%r15,%rcx,4), %r12
.Ltp:
    movl (%rbx,%rax,4), %edx
    movl %r8d, %ebp
    cmpl %ecx, %edx
    cmovg %r12d, %ebp
    subl %ecx, %edx
    movl (%r10,%rax,4), %esi
    movl %esi, (%r11,%rbp,4)
    addq %rdx, %r12
    incq %r8
    subq %rdx, %r8
    incq %rax
    cmpq %r9, %rax
    jle .Ltp
    movl %r8d, (%r15,%rcx,4)
    movl %r12d, 4(%r15,%rcx,4)
    jmp .Lpcopy
.size refine_cells, .-refine_cells
.section .note.GNU-stack,"",@progbits
