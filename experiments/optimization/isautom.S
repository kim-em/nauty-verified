/* SysV AMD64, 64-bit MSB-first dense graph rows. Zero row padding and a
   permutation of [0,n) are the nauty input contract. Leaf, no external calls.
   Walk only set bits, keeping the rest of the current word in a register. */
.text
.p2align 4
.globl isautom
.type isautom,@function
isautom:
    pushq %rbx
    pushq %r12
    pushq %r13
    pushq %r14
    movl %ecx, %r12d                /* words per row */
    movl %edx, %r13d                /* directed flag */
    movl %r8d, %r14d                /* vertex count */
    movq %rdi, %r9                  /* source row */
    xorl %ebx, %ebx
.Lrow:
    cmpl %r14d, %ebx
    jge .Lyes
    movslq (%rsi,%rbx,4), %r10
    imulq %r12, %r10
    leaq (%rdi,%r10,8), %r10        /* row for the image vertex */
    xorl %r11d, %r11d
    testl %r13d, %r13d
    jne .Lword
    movl %ebx, %r11d
    shrl $6, %r11d
    movabsq $0x7fffffffffffffff, %rax
    movl %ebx, %ecx
    shrq %cl, %rax                  /* check only neighbours after i */
    andq (%r9,%r11,8), %rax
    jmp .Lchunk
.Lword:
    movq (%r9,%r11,8), %rax
.Lchunk:
    movq %r11, %r8
    shlq $8, %r8
    addq %rsi, %r8                  /* perm + 64 * word index */
.Lbits:
    testq %rax, %rax
    jz .Lnext
#ifdef KRAKEN_OPS
    movq %rax, %rdx
    negq %rdx
    andq %rax, %rdx                 /* isolate lowest set bit for BSR */
    bsrq %rdx, %rdx
#else
    bsfq %rax, %rdx
#endif
    xorl $63, %edx
    movl (%r8,%rdx,4), %ecx
    movl %ecx, %edx
    shrl $6, %edx
    xorl $63, %ecx
    movq (%r10,%rdx,8), %rdx
#ifdef KRAKEN_OPS
    shrq %cl, %rdx
    testb $1, %dl
    jz .Lno
#else
    btq %rcx, %rdx
    jnc .Lno
#endif
    leaq -1(%rax), %rdx
    andq %rdx, %rax
    jmp .Lbits
.Lnext:
    incq %r11
    cmpq %r12, %r11
    jb .Lword
    leaq (%r9,%r12,8), %r9
    incl %ebx
    jmp .Lrow
.Lyes:
    movl $1, %eax
    jmp .Lreturn
.Lno:
    xorl %eax, %eax
.Lreturn:
    popq %r14
    popq %r13
    popq %r12
    popq %rbx
    ret
.size isautom, .-isautom
.section .note.GNU-stack,"",@progbits
