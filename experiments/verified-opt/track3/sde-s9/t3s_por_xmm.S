# por xmm,xmm (sparse it9 0x40efcd por %xmm2,%xmm1, t3s_cheapautom2); ymm1 bits 128-255 set beforehand
movabsq $0x5555555566666666, %rax
pushq %rax
pushq %rax
pushq %rax
pushq %rax
vmovdqu (%rsp), %ymm1
leaq 32(%rsp), %rsp
movabsq $0xffffffff00000000, %rax
pushq %rax
movabsq $0x00000000ffffffff, %rax
pushq %rax
movdqu (%rsp), %xmm1             # pcmpeqd-style mask
leaq 16(%rsp), %rsp
movabsq $0x0f0f0f0f00000000, %rax
pushq %rax
movabsq $0x80000000f0f0f0f0, %rax
pushq %rax
movdqu (%rsp), %xmm2
leaq 16(%rsp), %rsp
por %xmm2, %xmm1                 # xmm1 = 0xffffffff00000000_80000000ffffffff
pxor %xmm3, %xmm3
movdqu %xmm3, %xmm5
por %xmm3, %xmm5                 # zero | zero
