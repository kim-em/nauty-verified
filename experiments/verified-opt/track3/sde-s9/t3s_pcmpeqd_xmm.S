# pcmpeqd xmm,xmm (sparse it9 0x40efc5 pcmpeqd %xmm0,%xmm1; 0x40efc9 pcmpeqd %xmm0,%xmm2, t3s_cheapautom2)
# equal and unequal lanes in one op, all lanes equal (all-ones), no lane equal (all-zero),
# sign-bit and 0xffffffff lanes; ymm1 bits 128-255 set beforehand (legacy SSE keeps them)
movabsq $0x0000000180000000, %rax
pushq %rax
movabsq $0xffffffff00000005, %rax
pushq %rax
movdqu (%rsp), %xmm0             # xmm0 lanes (lo..hi) = 5, 0xffffffff, 0x80000000, 1
leaq 16(%rsp), %rsp
movabsq $0x0000000080000000, %rax
pushq %rax
movabsq $0x7fffffff00000005, %rax
pushq %rax
movabsq $0x5555555566666666, %rax
pushq %rax
pushq %rax
pushq %rax
pushq %rax
vmovdqu (%rsp), %ymm1            # ymm1 upper half = 0x55555555666666 pattern
movdqu 32(%rsp), %xmm1           # xmm1 lanes = 5, 0x7fffffff, 0x80000000, 0
leaq 48(%rsp), %rsp
pcmpeqd %xmm0, %xmm1             # xmm1 lanes = -1, 0, -1, 0; ymm1 upper unchanged
movdqu %xmm0, %xmm2
pcmpeqd %xmm0, %xmm2             # all lanes equal: xmm2 = all-ones
movabsq $0x0000000080000001, %rax
pushq %rax
movabsq $0x7fffffff00000004, %rax
pushq %rax
movdqu (%rsp), %xmm3
leaq 16(%rsp), %rsp
movdqu %xmm3, %xmm2
pcmpeqd %xmm0, %xmm2             # no lane equal: xmm2 = 0
movdqu %xmm1, %xmm4
movdqu %xmm0, %xmm1
pcmpeqd %xmm0, %xmm1             # xmm1 = all-ones, ymm1 upper unchanged
