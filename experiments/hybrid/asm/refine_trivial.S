/* refine_trivial (c/opt/naugraph.c, the singleton-splitter pass of refine) for SysV AMD64,
   replacing the CompCert-compiled C. The argument is the struct nv_triv pointer. The routine
   uses no stack memory: the callee-saved registers it uses live in xmm0-xmm5, and longcode is
   kept in xmm12 and returned in rax. hint is written in place in the struct.

   struct nv_triv: g 0, lab 8, ptn 16, numcells 24, count 32, active 40, bucket 48, level 56,
   m 60, n 64, split1 68, hint 72, (pad 76), longcode 80; size 88. The cell ends live in
   posp = bucket + (n+2): for each cell start c, posp[c] is the cell's last index.

   Registers across cells: rdi struct, rbx count, r10 lab, r11 posp, edx level, r12 gptr
   (g + lab[split1]*m in words), r13 the constant 1 << 63 (bit 0 of a set word), r8 cell1,
   rsi prev; n is compared from the struct. Within a cell: r14 cell2 = posp[cell1], rbp c1,
   r9 c2; rax, rcx, r15 scratch. count[c] links the cell list: for c = 0 and each nonsingleton
   cell start, the next one after c, or n. A cell is a singleton iff posp[cell1] = cell1.

   The partition loop keeps labc1 in ecx: after a swap, the new lab[c1] is the value just
   moved, so it is not reloaded (.Lhave). The "not adjacent" case falls through. ptn is only
   written, on a split (ptn[c2] = level, its address reloaded from 16(%rdi)), together with
   posp[cell1] = c2 and posp[c1] = cell2. */
.text
.globl refine_trivial
.type refine_trivial,@function
refine_trivial:
    vmovq %rbx, %xmm0
    vmovq %rbp, %xmm1
    vmovq %r12, %xmm2
    vmovq %r13, %xmm3
    vmovq %r14, %xmm4
    vmovq %r15, %xmm5
    movq 80(%rdi), %rax
    vmovq %rax, %xmm12                  /* longcode */
    movq 8(%rdi), %r10                  /* lab */
    movq 48(%rdi), %r11                 /* bucket */
    movslq 64(%rdi), %rax               /* n */
    leaq 8(%r11,%rax,4), %r11           /* posp = bucket + (n+2) */
    movq 32(%rdi), %rbx                 /* count */
    movslq 68(%rdi), %rax               /* split1 */
    movslq (%r10,%rax,4), %r12          /* lab[split1] */
    movslq 60(%rdi), %rax               /* m */
    imulq %rax, %r12
    movq (%rdi), %rax
    leaq (%rax,%r12,8), %r12            /* gptr = GRAPHROW(g, lab[split1], m) */
    xorl %r8d, %r8d                     /* cell1 = 0 */
    xorl %esi, %esi                     /* prev = 0 */
.Louter:
    cmpl 64(%rdi), %r8d                 /* cell1 < n */
    jge .Ldone
    movslq (%r11,%r8,4), %r14           /* cell2 = posp[cell1] */
    cmpq %r8, %r14
    je .Lsingle
.Lcell:
    movq %r14, %rax
    subq %r8, %rax
    cmpq $1, %rax
    jne .Lgen                           /* cell2 - cell1 != 1 */
    movl (%r10,%r8,4), %ecx             /* a pair: a0 = lab[cell1] */
    movl (%r10,%r14,4), %edx            /* a1 = lab[cell2] */
    movl %ecx, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %r15
    shlxq %rcx, %r15, %r15     /* sign: a0 in the row */
    movl %edx, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %rax
    shlxq %rdx, %rax, %rax     /* sign: a1 in the row */
    xorq %r15, %rax                     /* sign: exactly one in */
    testq %r15, %r15
    js .Lpkeep
    movl %edx, (%r10,%r8,4)             /* a0 out: lab[cell1] = a1, lab[cell2] = a0 */
    movl %ecx, (%r10,%r14,4)
.Lpkeep:
    testq %rax, %rax
    jns .Lnosplit                       /* both in or both out */
    movq %r14, %rbp                     /* c1 = cell2 */
    movq %r8, %r9                       /* c2 = cell1 */
    jmp .Lsplit
.Lgen:
    /* cell1 = r8 < cell2 = r14 */
    leaq -1(%r8), %rbp                  /* c1 = cell1 - 1, incremented at .Lin */
    movq %r14, %r9                      /* c2 = cell2 */
.Lin:
    incq %rbp                           /* ++c1 */
    cmpq %r9, %rbp
    jg .Lparted
    movl (%r10,%rbp,4), %ecx            /* labc1 = lab[c1] */
.Lhave:                                 /* ecx = lab[c1], c1 <= c2 */
    movl %ecx, %eax
    shrl $6, %eax                       /* SETWD(labc1) */
    movq (%r12,%rax,8), %r15
    shlxq %rcx, %r15, %r15     /* bit labc1 of the row to the sign */
    testq %r15, %r15
    js .Lin
    movq %r9, %rax
    subq %rbp, %rax                     /* r = c2 - c1 */
    cmpq $3, %rax
    jb .Ltail                           /* r < 3 */
    movl (%r10,%r9,4), %edx             /* y1 = lab[c2] */
    movl -4(%r10,%r9,4), %esi           /* y2 = lab[c2-1] */
    movl -8(%r10,%r9,4), %r13d          /* y3 = lab[c2-2] */
    movl %edx, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %r15
    shlxq %rdx, %r15, %r15
    movl %esi, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %rax
    shlxq %rsi, %rax, %rax
    orq %rax, %r15
    movl %r13d, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %rax
    shlxq %r13, %rax, %rax
    orq %rax, %r15
    js .Lone1                           /* y1, y2 or y3 in the row: one step, y1 in edx */
    movl %ecx, (%r10,%r9,4)             /* four steps: lab[c2] = labc1 */
    movl %edx, -4(%r10,%r9,4)           /* lab[c2-1] = y1 */
    movl %esi, -8(%r10,%r9,4)           /* lab[c2-2] = y2 */
    leaq 3(%rbp), %rax
    cmpq %rax, %r9
    je .Lt3                             /* r = 3 */
    movl -12(%r10,%r9,4), %ecx          /* y4 = lab[c2-3] */
    movl %r13d, -12(%r10,%r9,4)         /* lab[c2-3] = y3 */
    movl %ecx, (%r10,%rbp,4)            /* lab[c1] = y4 */
    subq $4, %r9                        /* c2 -= 4 */
    jmp .Lhave
.Lt3:                                   /* c2 - 3 = c1: lab[c1] = y3 and the cell is parted */
    movl %r13d, (%r10,%rbp,4)
    subq $4, %r9
    jmp .Lparted
.Ltail:                                 /* r = c2 - c1 < 3 */
    testq %rax, %rax
    je .Lt0
    movl (%r10,%r9,4), %edx             /* y1 = lab[c2] */
    cmpq $1, %rax
    je .Lt1
    movl -4(%r10,%r9,4), %esi           /* r = 2: y2 = lab[c2-1] */
    movl %edx, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %r15
    shlxq %rdx, %r15, %r15
    movl %esi, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %rax
    shlxq %rsi, %rax, %rax
    orq %rax, %r15
    js .Lone1
    movl %ecx, (%r10,%r9,4)             /* three steps: lab[c2] = labc1 */
    movl %edx, -4(%r10,%r9,4)           /* lab[c2-1] = y1 */
    movl %esi, (%r10,%rbp,4)            /* lab[c1] = y2 */
    subq $3, %r9
    jmp .Lparted
.Lt1:                                   /* r = 1 */
    movl %edx, %eax
    shrl $6, %eax
    movq (%r12,%rax,8), %r15
    shlxq %rdx, %r15, %r15
    testq %r15, %r15
    js .Lone1
    movl %ecx, (%r10,%r9,4)             /* two steps: lab[c2] = labc1 */
    movl %edx, (%r10,%rbp,4)            /* lab[c1] = y1 */
    subq $2, %r9
    jmp .Lparted
.Lt0:                                   /* c1 = c2: one step, lab unchanged */
    decq %r9
    jmp .Lparted
.Lone1:                                 /* edx = lab[c2] */
    movl %edx, (%r10,%rbp,4)            /* lab[c1] = lab[c2] */
    movl %ecx, (%r10,%r9,4)             /* lab[c2] = labc1 */
    decq %r9                            /* --c2 */
    movl %edx, %ecx                     /* labc1 = lab[c1], as just stored */
    cmpq %r9, %rbp
    jle .Lhave
.Lparted:
    cmpq %r8, %r9
    jl .Lnosplit                        /* c2 < cell1 */
    cmpq %r14, %rbp
    jg .Lnosplit                        /* c1 > cell2 */
.Lsplit:
    movq 16(%rdi), %rax
    movl 56(%rdi), %edx                 /* level */
    movl %edx, (%rax,%r9,4)             /* ptn[c2] = level */
    movl %r9d, (%r11,%r8,4)             /* posp[cell1] = c2 */
    movl %r14d, (%r11,%rbp,4)           /* posp[c1] = cell2 */
    vmovq %xmm12, %rax                  /* longcode = MASH(longcode, c2) */
    xorq $27421, %rax
    addq %r9, %rax
    andl $32767, %eax
    vmovq %rax, %xmm12
    movq 24(%rdi), %rax
    incl (%rax)                         /* ++*numcells */
    leaq (%r9,%rbp), %rax               /* c2 - cell1 >= cell2 - c1, as c2 + c1 >= cell2 + cell1 */
    leaq (%r8,%r14), %rcx
    cmpq %rcx, %rax
    jge .Laddc1
    movq 40(%rdi), %r15                 /* active */
    movl %r8d, %ecx
    sarl $6, %ecx
    movslq %ecx, %rcx
    leaq (%r15,%rcx,8), %r15
    movl %r8d, %ecx
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    testq %rax, (%r15)
    jne .Laddc1                         /* ISELEMENT(active, cell1) */
    orq %rax, (%r15)                    /* ADDELEMENT(active, cell1) */
    cmpq %r8, %r9
    jne .Llink
    movl %r8d, 72(%rdi)                 /* hint = cell1 */
    jmp .Llink
.Laddc1:
    movq 40(%rdi), %r15                 /* active */
    movl %ebp, %ecx
    sarl $6, %ecx
    movslq %ecx, %rcx
    leaq (%r15,%rcx,8), %r15
    movl %ebp, %ecx
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    orq %rax, (%r15)                    /* ADDELEMENT(active, c1) */
    cmpq %r14, %rbp
    jne .Llink
    movl %ebp, 72(%rdi)                 /* hint = c1 */
.Llink:
    movslq (%rbx,%r8,4), %rax           /* next = count[cell1] */
    movl %eax, (%rbx,%rbp,4)            /* count[c1] = next */
    movl %ebp, (%rbx,%r8,4)             /* count[cell1] = c1 */
    movq %rbp, %rsi                     /* prev = c1 */
    movq %rax, %r8                      /* cell1 = next */
    jmp .Louter
.Lnosplit:
    movq %r8, %rsi                      /* prev = cell1 */
    movslq (%rbx,%r8,4), %r8            /* cell1 = next = count[cell1] */
    jmp .Louter
.Lsingle:
    movslq (%rbx,%r8,4), %rax           /* a singleton cell: next = count[cell1] */
    testl %r8d, %r8d
    je .Lhead
    movl %eax, (%rbx,%rsi,4)            /* count[prev] = next */
.Lhead:
    movq %rax, %r8                      /* cell1 = next */
    jmp .Louter
.Ldone:
    vmovq %xmm12, %rax                  /* return longcode */
    vmovq %xmm0, %rbx
    vmovq %xmm1, %rbp
    vmovq %xmm2, %r12
    vmovq %xmm3, %r13
    vmovq %xmm4, %r14
    vmovq %xmm5, %r15
    ret
.size refine_trivial, .-refine_trivial
.section .note.GNU-stack,"",@progbits
