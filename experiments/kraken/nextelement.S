/* SysV AMD64. Vertex zero is the most significant bit of the first word. */
.text
.globl nextelement
.type nextelement,@function
nextelement:
    xorl %r8d, %r8d
    testl %edx, %edx
    js .Lload
    movl %edx, %r8d
    shrl $6, %r8d
    movl %edx, %ecx
    movabsq $0x7fffffffffffffff, %rax
    shrq %cl, %rax
    andq (%rdi,%r8,8), %rax
    jmp .Ltest
.Lload:
    movq (%rdi,%r8,8), %rax
.Ltest:
    testq %rax, %rax
    jnz .Lfound
    incl %r8d
    cmpl %esi, %r8d
    jb .Lload
    movl $-1, %eax
    ret
.Lfound:
    bsrq %rax, %rax
    xorl $63, %eax
    shll $6, %r8d
    addl %r8d, %eax
    ret
.size nextelement, .-nextelement
.section .note.GNU-stack,"",@progbits
