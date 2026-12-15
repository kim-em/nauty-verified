# Undefined flags: af
# andq mem[r8-r15 base],r64 (it13 0x40ae07: and -0x10(%r13),%rax)
movq $0xF0F0F0F0F0F0F0F0, %rax
movq $0x123456789ABCDEF0, %rbx
movq %rbx, -8(%rsp)
movq $0x8000000000000001, %rcx
movq %rcx, -16(%rsp)
leaq 0(%rsp), %r13
andq -8(%r13), %rax          # rax = 0x1030507090B0D0F0, SF=0, ZF=0
movq $0xFFFFFFFFFFFFFFFF, %rdx
andq -16(%r13), %rdx         # rdx = 0x8000000000000001, SF=1
movq $0x0F0F, %rsi
andq -8(%r13), %rsi          # rsi = 0x0E00
movq $0x2, %rdi
andq -16(%r13), %rdi         # rdi = 0, ZF=1
