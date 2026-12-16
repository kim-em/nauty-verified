/* refine_core (c/opt/naugraph.c, the whole body of dense refine after its allocations) for
   SysV AMD64, replacing the CompCert-compiled C. The argument is the struct nv_ref pointer; the
   result, CLEANUP(longcode) as an int, is returned in rax (the wrapper stores it to *code).

   struct nv_ref (size 416): g 0, lab 8, ptn 16, numcells 24, count 32, active 40, workset 48,
   bucket 56, workperm 64 (pointers, read only), level 72, m 76, n 80 (int, read only), pad 84;
   the scratch region [88, 416): save[16] 88, struct nv_cells 216, struct nv_triv 328. The
   scratch region is all zero when the routine returns.

   No stack memory except the routine's own return slot [RSP]. The entry return address and
   the caller's callee-saved registers go to the save area: save[0] = ra (88), rbx 96, rbp 104,
   r12 112, r13 120, r14 128, r15 136. Inner calls: rdi is set to the inner struct, then
   addq $8, %rsp; call refine_trivial (or refine_cells); subq $8, %rsp. The call pushes the
   continuation into the routine's own return slot (the callee runs at the entry RSP with
   [RSP] = continuation), writes no memory below it, and keeps call/ret paired for the return
   predictor. The callee's ret returns with RSP + 8, which subq $8 undoes. Before the final
   ret, [RSP] = save[0] again. Both callees keep rbx, rbp, r12-r15 (they live
   in their xmm0-xmm5) and clobber every xmm register, so no state lives in an xmm register.

   Registers in the main loop (callee-saved, live across the inner calls): rbx struct nv_ref,
   rbp longcode, r12 hint, r13 maxpos, r14 active, r15 n (all 64-bit; the ints sign-extended).
   Everything else is reloaded from the struct.

   The C's phases:
   - init: count, workperm zeroed by 64-bit stores (n >> 1 words, then the last int if n is
     odd), bucket[0 .. 2n+2) zeroed as n + 1 64-bit words; count[0] = n;
   - cell scan: for each cell start cell1 < n, cell2 = first index >= cell1 with
     ptn[cell2] <= level, posp[cell1] = cell2 (posp = bucket + n + 2), and the nonsingleton
     cells after cell 0 linked through count;
   - main loop: the splitter search (hint if in active, else nextelement(active, m, hint),
     else nextelement(active, m, -1)) inlined as word scans; the second scan restarts from
     word 0. FIRSTBITNZ(x) = bsr(x) ^ 63 (nauty's bit order: bit(v) = 1 << 63 >> (v & 63));
     BITMASK(b) = (1 << 63 >> b) - 1.
   MASH(l, i) = ((l ^ 27421) + i) & 32767 is computed in 64 bits; its result depends only on
   the low 15 bits of l and i, so the 64-bit sum split1 + split2 gives the C's value even if
   the int sum wrapped. CLEANUP(l) = l % 32767 for 0 <= l <= 32767: l, or 0 if l = 32767.

   The inner structs' constant fields (cells: g .. n = nv_ref[0 .. 84); triv: g .. active,
   bucket, level, m, n) are written once, before the main loop; each call writes only the
   varying fields (triv split1, hint, longcode; cells wlo, wn, hint, maxpos, longcode). The
   callees write only their hint (and cells maxpos) fields. */
.text
.globl refine_core
.type refine_core,@function
refine_core:
    movq (%rsp), %rax
    movq %rax, 88(%rdi)                 /* save[0] = ra */
    movq %rbx, 96(%rdi)
    movq %rbp, 104(%rdi)
    movq %r12, 112(%rdi)
    movq %r13, 120(%rdi)
    movq %r14, 128(%rdi)
    movq %r15, 136(%rdi)
    movq %rdi, %rbx                     /* struct nv_ref */
    movslq 80(%rbx), %r15               /* n */
    movq 32(%rbx), %rdi                 /* count */
    movq 64(%rbx), %rsi                 /* workperm */
    movq 56(%rbx), %rdx                 /* bucket */
    xorl %eax, %eax                     /* 0 */
    /* count[0 .. n), workperm[0 .. n) = 0: words k < n >> 1, then the last int if n is odd */
    vmovq %rax, %xmm0                   /* xmm0 = 0 (VEX: the whole register) */
    movq %r15, %r8
    andq $-8, %r8
    shlq $2, %r8                        /* bytes of the 8-int (32-byte) blocks */
    xorl %ecx, %ecx
    jmp .Ly1t
.Ly1:
    vmovdqu %ymm0, (%rdi,%rcx)
    vmovdqu %ymm0, (%rsi,%rcx)
    addq $32, %rcx
.Ly1t:
    cmpq %r8, %rcx
    jl .Ly1
    shrq $3, %rcx                       /* word index */
    movq %r15, %r8
    sarq $1, %r8
    jmp .Lz1t
.Lz1:
    movq %rax, (%rdi,%rcx,8)
    movq %rax, (%rsi,%rcx,8)
    incq %rcx
.Lz1t:
    cmpq %r8, %rcx
    jl .Lz1
    testq $1, %r15
    je .Lz2s
    movl %eax, -4(%rdi,%r15,4)          /* count[n-1] = 0 */
    movl %eax, -4(%rsi,%r15,4)          /* workperm[n-1] = 0 */
.Lz2s:
    /* bucket[0 .. 2n+2) = 0: n + 1 words */
    leaq 1(%r15), %r8
    andq $-4, %r8
    shlq $3, %r8                        /* bytes of the 4-word (32-byte) blocks */
    xorl %ecx, %ecx
    jmp .Ly2t
.Ly2:
    vmovdqu %ymm0, (%rdx,%rcx)
    addq $32, %rcx
.Ly2t:
    cmpq %r8, %rcx
    jl .Ly2
    shrq $3, %rcx
    leaq 1(%r15), %r8
    jmp .Lz2t
.Lz2:
    movq %rax, (%rdx,%rcx,8)
    incq %rcx
.Lz2t:
    cmpq %r8, %rcx
    jl .Lz2
    movl %r15d, (%rdi)                  /* count[0] = n */
    /* cell scan: rdi count, rsi posp, r8 ptn, r9d level, r10 prev, rcx cell1, rax cell2 */
    leaq 8(%rdx,%r15,4), %rsi           /* posp = bucket + (n+2) */
    movq 16(%rbx), %r8                  /* ptn */
    movl 72(%rbx), %r9d                 /* level */
    xorl %r10d, %r10d                   /* prev = 0 */
    xorl %ecx, %ecx                     /* cell1 = 0 */
    leaq -3(%r15), %r11                 /* n - 3 */
    jmp .Lct
.Lc4:                                   /* rcx = cell1 < n - 3: four singletons at a time */
    cmpl %r9d, (%r8,%rcx,4)
    jg .Lcnon                           /* ptn[cell1] > level: cell2 > cell1 */
    movl %ecx, (%rsi,%rcx,4)            /* a singleton: posp[cell1] = cell1 */
    leal 1(%rcx), %eax
    cmpl %r9d, 4(%r8,%rcx,4)
    jg .Lcnon1
    movl %eax, 4(%rsi,%rcx,4)
    leal 2(%rcx), %eax
    cmpl %r9d, 8(%r8,%rcx,4)
    jg .Lcnon2
    movl %eax, 8(%rsi,%rcx,4)
    leal 3(%rcx), %eax
    cmpl %r9d, 12(%r8,%rcx,4)
    jg .Lcnon3
    movl %eax, 12(%rsi,%rcx,4)
    addq $4, %rcx
.Lct:
    cmpq %r11, %rcx
    jl .Lc4
    cmpq %r15, %rcx
    jge .Lcdone
.Lc:                                    /* rcx = cell1 < n, near the end */
    cmpl %r9d, (%r8,%rcx,4)
    jg .Lcnon
    movl %ecx, (%rsi,%rcx,4)
    incq %rcx
    cmpq %r15, %rcx
    jl .Lc
    jmp .Lcdone
.Lcnon3:
    incq %rcx
.Lcnon2:
    incq %rcx
.Lcnon1:
    incq %rcx
.Lcnon:
    movq %rcx, %rax                     /* cell2 = cell1 */
.Lc2:
    incq %rax
    cmpl %r9d, (%r8,%rax,4)
    jg .Lc2                             /* ptn[cell2] > level */
    movl %eax, (%rsi,%rcx,4)            /* posp[cell1] = cell2 */
    testq %rcx, %rcx
    je .Lcn
    movl %r15d, (%rdi,%rcx,4)           /* count[cell1] = n */
    movl %ecx, (%rdi,%r10,4)            /* count[prev] = cell1 */
    movq %rcx, %r10                     /* prev = cell1 */
.Lcn:
    leaq 1(%rax), %rcx                  /* cell1 = cell2 + 1 */
    jmp .Lct
.Lcdone:
    /* the inner structs' constant fields */
    movq (%rbx), %rax
    movq %rax, 216(%rbx)                /* cells.g */
    movq %rax, 328(%rbx)                /* triv.g */
    movq 8(%rbx), %rax
    movq %rax, 224(%rbx)                /* lab */
    movq %rax, 336(%rbx)
    movq 16(%rbx), %rax
    movq %rax, 232(%rbx)                /* ptn */
    movq %rax, 344(%rbx)
    movq 24(%rbx), %rax
    movq %rax, 240(%rbx)                /* numcells */
    movq %rax, 352(%rbx)
    movq 32(%rbx), %rax
    movq %rax, 248(%rbx)                /* count */
    movq %rax, 360(%rbx)
    movq 40(%rbx), %rax
    movq %rax, 256(%rbx)                /* active */
    movq %rax, 368(%rbx)
    movq 48(%rbx), %rax
    movq %rax, 264(%rbx)                /* cells.workset */
    movq 56(%rbx), %rax
    movq %rax, 272(%rbx)                /* cells.bucket */
    movq %rax, 376(%rbx)                /* triv.bucket */
    movq 64(%rbx), %rax
    movq %rax, 280(%rbx)                /* cells.workperm */
    movl 72(%rbx), %eax
    movl %eax, 288(%rbx)                /* level */
    movl %eax, 384(%rbx)
    movl 76(%rbx), %eax
    movl %eax, 292(%rbx)                /* m */
    movl %eax, 388(%rbx)
    movl %r15d, 296(%rbx)               /* n */
    movl %r15d, 392(%rbx)
    /* main loop */
    movq 24(%rbx), %rax
    movslq (%rax), %rbp                 /* longcode = *numcells */
    xorl %r12d, %r12d                   /* hint = 0 */
    xorl %r13d, %r13d                   /* maxpos = 0 */
    movq 40(%rbx), %r14                 /* active */
.Lloop:
    movq 24(%rbx), %rax
    cmpl %r15d, (%rax)
    jge .Lend                           /* *numcells >= n */
    movq %r12, %rcx                     /* split1 = hint */
    movq %r12, %rdx
    sarq $6, %rdx                       /* w = SETWD(hint) */
    movq (%r14,%rdx,8), %rsi
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax                      /* bit(hint) */
    testq %rax, %rsi
    jne .Lfound                         /* ISELEMENT(active, hint) */
    decq %rax                           /* BITMASK(SETBT(hint)) */
    andq %rax, %rsi
    movslq 76(%rbx), %r8                /* m */
.Ls1:                                   /* nextelement(active, m, hint): rdx w, rsi word */
    testq %rsi, %rsi
    jne .Lbit
    incq %rdx
    cmpq %r8, %rdx
    jge .Lwrap
    movq (%r14,%rdx,8), %rsi
    jmp .Ls1
.Lwrap:                                 /* nextelement(active, m, -1) */
    xorl %edx, %edx
    movq (%r14), %rsi
.Ls2:
    testq %rsi, %rsi
    jne .Lbit
    incq %rdx
    cmpq %r8, %rdx
    jge .Lend                           /* active is empty */
    movq (%r14,%rdx,8), %rsi
    jmp .Ls2
.Lbit:
    bsrq %rsi, %rcx
    xorq $63, %rcx                      /* FIRSTBITNZ */
    shlq $6, %rdx
    addq %rdx, %rcx                     /* split1 = 64 w + FIRSTBITNZ */
.Lfound:                                /* rcx = split1 */
    movq %rcx, %rdx
    sarq $6, %rdx
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    notq %rax
    andq %rax, (%r14,%rdx,8)            /* DELELEMENT(active, split1) */
    movq 16(%rbx), %rsi                 /* ptn */
    movl 72(%rbx), %edi                 /* level */
    movq %rcx, %rdx                     /* split2 = split1 */
.Lsp:
    cmpl %edi, (%rsi,%rdx,4)
    jle .Lspd                           /* ptn[split2] <= level */
    incq %rdx
    jmp .Lsp
.Lspd:
    leaq (%rcx,%rdx), %rax
    xorq $27421, %rbp
    addq %rax, %rbp
    andl $32767, %ebp                   /* longcode = MASH(longcode, split1 + split2) */
    cmpq %rcx, %rdx
    jne .Lnontriv
    /* trivial splitting cell */
    movl %ecx, 396(%rbx)                /* triv.split1 */
    movl %r12d, 400(%rbx)               /* triv.hint */
    movq %rbp, 408(%rbx)                /* triv.longcode */
    leaq 328(%rbx), %rdi
    addq $8, %rsp
    call refine_trivial
.Lrt:
    subq $8, %rsp
    movq %rax, %rbp                     /* longcode */
    movslq 400(%rbx), %r12              /* hint */
    jmp .Lloop
.Lnontriv:                              /* rcx split1 < rdx split2 */
    movq %rcx, %r10                     /* split1 */
    movq %rdx, %r11                     /* split2 */
    movq 48(%rbx), %rsi                 /* workset */
    movslq 76(%rbx), %r8                /* m */
    xorl %eax, %eax
    xorl %r9d, %r9d
    jmp .Lezt
.Lez:
    movq %rax, (%rsi,%r9,8)             /* EMPTYSET(workset, m) */
    incq %r9
.Lezt:
    cmpq %r8, %r9
    jl .Lez
    movq 8(%rbx), %rdi                  /* lab */
    movabsq $-9223372036854775808, %r8
    movq %r10, %r9                      /* i = split1 */
.Ladd:
    movslq (%rdi,%r9,4), %rcx           /* lab[i] */
    movq %rcx, %rax
    sarq $6, %rax
    movq %r8, %rdx
    shrq %cl, %rdx
    orq %rdx, (%rsi,%rax,8)             /* ADDELEMENT(workset, lab[i]) */
    incq %r9
    cmpq %r11, %r9
    jle .Ladd
    xorl %eax, %eax                     /* wlo = 0 */
.Lwlo:
    cmpq $0, (%rsi,%rax,8)
    jne .Lwlod
    incq %rax
    jmp .Lwlo
.Lwlod:
    movslq 76(%rbx), %rdx               /* wn = m */
.Lwn:
    cmpq $0, -8(%rsi,%rdx,8)
    jne .Lwnd
    decq %rdx
    jmp .Lwn
.Lwnd:
    subq %rax, %rdx                     /* wn -= wlo */
    movq %r11, %rcx
    subq %r10, %rcx
    incq %rcx
    xorq $27421, %rbp
    addq %rcx, %rbp
    andl $32767, %ebp                   /* longcode = MASH(longcode, split2 - split1 + 1) */
    movl %eax, 300(%rbx)                /* cells.wlo */
    movl %edx, 304(%rbx)                /* cells.wn */
    movl %r12d, 308(%rbx)               /* cells.hint */
    movl %r13d, 312(%rbx)               /* cells.maxpos */
    movq %rbp, 320(%rbx)                /* cells.longcode */
    leaq 216(%rbx), %rdi
    addq $8, %rsp
    call refine_cells
.Lrc:
    subq $8, %rsp
    movq %rax, %rbp                     /* longcode */
    movslq 308(%rbx), %r12              /* hint */
    movslq 312(%rbx), %r13              /* maxpos */
    jmp .Lloop
.Lend:
    movq 24(%rbx), %rax
    movslq (%rax), %rax
    xorq $27421, %rbp
    addq %rax, %rbp
    andl $32767, %ebp                   /* longcode = MASH(longcode, *numcells) */
    movq %rbp, %rax
    cmpq $32767, %rax
    jne .Lcode
    xorl %eax, %eax                     /* CLEANUP(longcode) */
.Lcode:
    movq %rbx, %rdi
    movq 88(%rdi), %rcx
    movq %rcx, (%rsp)                   /* [RSP] = ra */
    movq 96(%rdi), %rbx
    movq 104(%rdi), %rbp
    movq 112(%rdi), %r12
    movq 120(%rdi), %r13
    movq 128(%rdi), %r14
    movq 136(%rdi), %r15
    xorl %ecx, %ecx                     /* scratch [88, 416) = 0 */
    movq %rcx, 88(%rdi)
    movq %rcx, 96(%rdi)
    movq %rcx, 104(%rdi)
    movq %rcx, 112(%rdi)
    movq %rcx, 120(%rdi)
    movq %rcx, 128(%rdi)
    movq %rcx, 136(%rdi)
    movq %rcx, 144(%rdi)
    movq %rcx, 152(%rdi)
    movq %rcx, 160(%rdi)
    movq %rcx, 168(%rdi)
    movq %rcx, 176(%rdi)
    movq %rcx, 184(%rdi)
    movq %rcx, 192(%rdi)
    movq %rcx, 200(%rdi)
    movq %rcx, 208(%rdi)
    movq %rcx, 216(%rdi)
    movq %rcx, 224(%rdi)
    movq %rcx, 232(%rdi)
    movq %rcx, 240(%rdi)
    movq %rcx, 248(%rdi)
    movq %rcx, 256(%rdi)
    movq %rcx, 264(%rdi)
    movq %rcx, 272(%rdi)
    movq %rcx, 280(%rdi)
    movq %rcx, 288(%rdi)
    movq %rcx, 296(%rdi)
    movq %rcx, 304(%rdi)
    movq %rcx, 312(%rdi)
    movq %rcx, 320(%rdi)
    movq %rcx, 328(%rdi)
    movq %rcx, 336(%rdi)
    movq %rcx, 344(%rdi)
    movq %rcx, 352(%rdi)
    movq %rcx, 360(%rdi)
    movq %rcx, 368(%rdi)
    movq %rcx, 376(%rdi)
    movq %rcx, 384(%rdi)
    movq %rcx, 392(%rdi)
    movq %rcx, 400(%rdi)
    movq %rcx, 408(%rdi)
    ret
.size refine_core, .-refine_core
.section .note.GNU-stack,"",@progbits
