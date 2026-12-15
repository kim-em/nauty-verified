# movq xmm,r64x (sparse it9 0x40efdb movq %xmm1,%r11, after 0x40efd1 movq %xmm1,%rdx; psrldq $8,%xmm1)
# xmm1 upper qword set and different from the lower one; r11 preset so all 64 bits are overwritten
movabsq $0xfedcba9876543210, %rax
pushq %rax
movabsq $0x89abcdef01234567, %rax
pushq %rax
movdqu (%rsp), %xmm1
leaq 16(%rsp), %rsp
movq $-1, %r11
movq %xmm1, %r11                 # r11 = 0x89abcdef01234567 (low qword only)
movq %r11, %r9
movq %xmm1, %rdx
psrldq $8, %xmm1
movq $0, %r11
movq %xmm1, %r11                 # r11 = 0xfedcba9876543210
pxor %xmm7, %xmm7
movq $0x1234, %r12
movq %xmm7, %r12                 # r12 = 0
