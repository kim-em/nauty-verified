/* permset_core (c/opt/naugraph.c) for SysV AMD64, replacing the CompCert-compiled C.
   Arguments: rdi set1, rsi set2, edx m, ecx n (unused: it only sizes perm's footprint region),
   r8 perm; returns 0 in rax. EMPTYSET(set2, m) by 64-bit stores, then for each word w < m of
   set1 and each element b of it, least element first (nauty's bit order: bit(b) = 1 << 63 >> b,
   so b = lzcnt(x) of the nonzero remaining word x; requires LZCNT/ABM), x ^= bit(b) and
   ADDELEMENT(set2, perm[64 w + b]) by `orq` to memory. It reads set1[0 .. m) and perm and
   writes only set2[0 .. m). Leaf: no stack memory, no callee-saved register used. */
.text
.globl permset_core
.type permset_core,@function
permset_core:
    movslq %edx, %rdx                   /* m */
    movq %r8, %r11                      /* pw = perm (r8 is reused as w) */
    xorl %eax, %eax
    xorl %r8d, %r8d
    jmp .Lzt
.Lz:
    movq %rax, (%rsi,%r8,8)
    incq %r8
.Lzt:
    cmpq %rdx, %r8
    jl .Lz
    xorl %r8d, %r8d                     /* w = 0 */
    jmp .Lwt
.Lw:
    movq (%rdi,%r8,8), %r10             /* setw = set1[w] */
    testq %r10, %r10
    je .Lnext
.Lb:
    lzcntq %r10, %rcx                   /* b */
    movabsq $-9223372036854775808, %rax
    shrq %cl, %rax
    xorq %rax, %r10                     /* setw ^= bit[b] */
    movslq (%r11,%rcx,4), %rax          /* pos = perm[64 w + b] */
    movl %eax, %ecx
    sarq $6, %rax
    movabsq $-9223372036854775808, %r9
    shrq %cl, %r9
    orq %r9, (%rsi,%rax,8)              /* ADDELEMENT(set2, pos) */
    testq %r10, %r10
    jne .Lb
.Lnext:
    incq %r8
    addq $256, %r11
.Lwt:
    cmpq %rdx, %r8
    jl .Lw
    xorl %eax, %eax                     /* return 0 */
    ret
.size permset_core, .-permset_core
.section .note.GNU-stack,"",@progbits
