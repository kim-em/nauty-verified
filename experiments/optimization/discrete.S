/* Standalone dense search for a discrete starting partition. The unmodified
   harness prepares the partition and graph and serializes our outputs. Every
   vertex already has a unique colour, so the search visits only its root. */
#include "stats-offsets.h"
.text
.globl densenauty
.type densenauty,@function
densenauty:
    movslq 16(%rsp), %r10           /* n */
    xorl %eax, %eax
.Lpartition:
    cmpl %r10d, %eax
    je .Lroot
    cmpl $0, (%rdx,%rax,4)
    jne .Lunsupported
    movl %eax, (%rcx,%rax,4)        /* singleton orbit */
    incq %rax
    jmp .Lpartition
.Lunsupported:
    movl $77, %edi
    jmp exit@PLT
.Lroot:
    movl %r10d, NUMORBITS(%r9)
    movl $0, NUMGENERATORS(%r9)
    movl $0, ERRSTATUS(%r9)
    movq $1, NUMNODES(%r9)
    movq $0, NUMBADLEAVES(%r9)
    movl $1, MAXLEVEL(%r9)
    movq $0, TCTOTAL(%r9)
    movq $1, CANUPDATES(%r9)
    movslq 8(%rsp), %r11            /* m */
    pushq %r12
    movq %rdi, %r12                 /* input graph */
    movq 32(%rsp), %rdi             /* output pointer for stosq */
    pushq %rbx
    xorl %r9d, %r9d
.Lrow:
    cmpl %r10d, %r9d
    je .Ldone
    movslq (%rsi,%r9,4), %rax
    imulq %r11, %rax
    leaq (%r12,%rax,8), %rbx        /* row g[lab[i]] */
    xorl %edx, %edx                 /* canonical column */
.Lword:
    xorl %eax, %eax
.Lbit:
    movl (%rsi,%rdx,4), %ecx
    movl %ecx, %r8d                 /* word containing lab[j] */
    shrl $6, %r8d
    xorl $63, %ecx
    movq (%rbx,%r8,8), %r8
#ifdef KRAKEN_OPS
    /* BTC supplies the same carry. Its scratch destination is overwritten at
       the next iteration before any subsequent use of the register. */
    btcq %rcx, %r8
#else
    btq %rcx, %r8
#endif
    adcq %rax, %rax                 /* append one adjacency bit */
    incl %edx
    testl $63, %edx
    je .Lstore
    cmpl %r10d, %edx
    jb .Lbit
    movl %edx, %ecx
    negl %ecx
    shlq %cl, %rax                  /* zero padding on the final partial word */
.Lstore:
    stosq                           /* append to canonical graph */
    cmpl %r10d, %edx
    jb .Lword
    incl %r9d
    jmp .Lrow
.Ldone:
    popq %rbx
    popq %r12
    ret
.size densenauty, .-densenauty
.section .note.GNU-stack,"",@progbits
