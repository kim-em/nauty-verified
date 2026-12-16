# movdqu mem[r64+r64*4],xmm load (sparse it9 0x40efb0 movdqu (%rdi,%rax,4),%xmm1; 0x40efb5 0x10(%rdi,%rax,4),%xmm2)
# unaligned base and scaled index; ymm1 bits 128-255 set beforehand (legacy load keeps them)
movabsq $0x5555555566666666, %rax
pushq %rax
pushq %rax
pushq %rax
pushq %rax
vmovdqu (%rsp), %ymm1
leaq 32(%rsp), %rsp
movabsq $0x0706050403020100, %rcx
movq %rcx, -128(%rsp)
movabsq $0x0f0e0d0c0b0a0908, %rcx
movq %rcx, -120(%rsp)
movabsq $0x1716151413121110, %rcx
movq %rcx, -112(%rsp)
movabsq $0x1f1e1d1c1b1a1918, %rcx
movq %rcx, -104(%rsp)
movabsq $0x2726252423222120, %rcx
movq %rcx, -96(%rsp)
movabsq $0x2f2e2d2c2b2a2928, %rcx
movq %rcx, -88(%rsp)
leaq -127(%rsp), %rdi            # odd base
movq $1, %rax
movdqu (%rdi,%rax,4), %xmm1      # bytes from -123(%rsp): 05..14
movdqu 0x10(%rdi,%rax,4), %xmm2  # bytes from -107(%rsp): 15..24
movq $3, %rax
movdqu %xmm1, %xmm3
movdqu (%rdi,%rax,4), %xmm1      # bytes from -115(%rsp): 0d..1c
leaq -103(%rsp), %rdi
movq $-5, %rax
movdqu (%rdi,%rax,4), %xmm4      # negative index: bytes from -123(%rsp)
