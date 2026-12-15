# movslq mem[base + r8-r15*4],r8-r15 (it13 0x40b441: movslq 0x4(%rdi,%r8,4),%r11)
movq $0x80000001FFFFFFFE, %rax
movq %rax, -16(%rsp)
movq $0x000000077FFFFFFF, %rax
movq %rax, -8(%rsp)
leaq -20(%rsp), %rdi
movq $1, %r8
movslq 0x4(%rdi,%r8,4), %r11   # dword at -12(%rsp) = 0x80000001 -> r11 = 0xFFFFFFFF80000001
movq $0, %r8
movslq 0x4(%rdi,%r8,4), %r12   # dword at -16(%rsp) = 0xFFFFFFFE -> -2
movq $2, %r9
movslq 0x4(%rdi,%r9,4), %r13   # dword at -8(%rsp) = 0x7FFFFFFF
movq $3, %r10
movslq 0x4(%rdi,%r10,4), %r14  # dword at -4(%rsp) = 7
movslq 0x4(%rdi,%r10,4), %rcx  # legacy dest, same value
