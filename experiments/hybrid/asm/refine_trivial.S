/* refine_trivial (c/opt/naugraph.c, the singleton-splitter pass of refine) for SysV AMD64,
   replacing the CompCert-compiled C. The argument is the struct nv_triv pointer. The routine
   uses no stack memory: the callee-saved registers it uses live in xmm0-xmm5, and longcode is
   kept in xmm12 and returned in rax. hint is written in place in the struct.

   struct nv_triv: g 0, lab 8, ptn 16, numcells 24, count 32, active 40, bucket 48, level 56,
   m 60, n 64, split1 68, hint 72, (pad 76), longcode 80; size 88. bucket is unused here; it is
   for the cellend variant (posp = bucket + (n+2)).

   Registers across cells: rdi struct, rbx count, r10 lab, r11 ptn, edx level, r12 gptr
   (g + lab[split1]*m in words), r13 the constant 1 << 63 (bit 0 of a set word), r8 cell1,
   rsi prev; n is compared from the struct. Within a cell: r14 cell2, rbp c1, r9 c2; rax, rcx,
   r15 scratch. count[c] links the cell list: for c = 0 and each nonsingleton cell start, the
   next one after c, or n.

   The partition loop keeps labc1 in ecx: after a swap, the new lab[c1] is the value just
   moved, so it is not reloaded (.Lhave). The "not adjacent" case falls through, and the cell
   end scan looks at two ptn entries per step; both layouts measured faster.

   Cellend variant (posp = bucket + (n+2)): load posp into r11 at entry, replace the .Lend scan
   by movslq (%r11,%r8,4), %r14 (the singleton test at .Louter becomes cmpq %r8, %r14), load
   ptn from 16(%rdi) for the ptn[c2] store, and on a split store posp[cell1] = c2 and
   posp[c1] = cell2. */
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
    movq 16(%rdi), %r11                 /* ptn */
    movq 32(%rdi), %rbx                 /* count */
    movl 56(%rdi), %edx                 /* level */
    movabsq $-9223372036854775808, %r13 /* bit 0 */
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
    cmpl %edx, (%r11,%r8,4)
    jg .Lcell
    movslq (%rbx,%r8,4), %rax           /* a singleton cell: next = count[cell1] */
    testl %r8d, %r8d
    je .Lhead
    movl %eax, (%rbx,%rsi,4)            /* count[prev] = next */
.Lhead:
    movq %rax, %r8                      /* cell1 = next */
    jmp .Louter
.Lcell:
    movq %r8, %r14
.Lend:
    cmpl %edx, 4(%r11,%r14,4)
    jle .Lend1
    addq $2, %r14
    cmpl %edx, (%r11,%r14,4)
    jg .Lend
    jmp .Lend0
.Lend1:
    incq %r14
.Lend0:
    /* cell1 = r8 < cell2 = r14 */
    movq %r8, %rbp                      /* c1 = cell1 */
    movq %r14, %r9                      /* c2 = cell2 */
.Ltest:                                 /* c1 <= c2 */
    movl (%r10,%rbp,4), %ecx            /* labc1 = lab[c1] */
.Lhave:                                 /* ecx = lab[c1], c1 <= c2 */
    movl %ecx, %eax
    shrl $6, %eax                       /* SETWD(labc1), as 0 <= labc1 */
    movq %r13, %r15
    shrq %cl, %r15
    testq %r15, (%r12,%rax,8)
    jne .Lin
    movl (%r10,%r9,4), %eax
    movl %eax, (%r10,%rbp,4)            /* lab[c1] = lab[c2] */
    movl %ecx, (%r10,%r9,4)             /* lab[c2] = labc1 */
    decq %r9                            /* --c2 */
    movl %eax, %ecx                     /* labc1 = lab[c1], as just stored */
    cmpq %r9, %rbp
    jle .Lhave
    jmp .Lparted
.Lin:
    incq %rbp                           /* ++c1 */
    cmpq %r9, %rbp
    jle .Ltest
.Lparted:
    cmpq %r8, %r9
    jl .Lnosplit                        /* c2 < cell1 */
    cmpq %r14, %rbp
    jg .Lnosplit                        /* c1 > cell2 */
    movl %edx, (%r11,%r9,4)             /* ptn[c2] = level */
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
