/* permset_core (c/opt/naugraph.c) for SysV AMD64, replacing the CompCert-compiled C.
   Arguments: rdi set1, rsi set2, edx m, ecx n (unused: it only sizes perm's footprint region),
   r8 perm; returns 0 in rax. EMPTYSET(set2, m) by 64-bit stores, then for each word w < m of
   set1 and each element b of it, greatest element first (nauty's bit order: bit(b) = 1 << 63 >> b,
   so 63 - b = tzcnt(x) of the nonzero remaining word x; requires BMI1), x &= x - 1 and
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
    tzcntq %r10, %rcx                   /* 63 - b, b the greatest element left */
    leaq -1(%r10), %rax
    andq %rax, %r10                     /* setw ^= bit[b] */
    xorq $63, %rcx                      /* b */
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
