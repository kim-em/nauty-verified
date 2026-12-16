# Undefined flags: af
# The exact sparse it9 t3s_cheapautom2 block 0x40efb0..0x40efe0 (8-lane "any element <= v" test):
#   movdqu (%rdi,%rax,4),%xmm1; movdqu 0x10(%rdi,%rax,4),%xmm2; pminsd %xmm0,%xmm1; pminsd %xmm0,%xmm2;
#   pcmpeqd %xmm0,%xmm1; pcmpeqd %xmm0,%xmm2; por %xmm2,%xmm1; movq %xmm1,%rdx; psrldq $8,%xmm1;
#   movq %xmm1,%r11; or %r11,%rdx
# run twice: once with a hit only in the upper qword of the second load, once with no hit (rdx = 0, ZF=1)
movq $9, %rcx
movd %ecx, %xmm0
pshufd $0, %xmm0, %xmm0          # xmm0 = 9 x4
movabsq $0x0000000c0000000b, %rcx
movq %rcx, -96(%rsp)
movq %rcx, -88(%rsp)
movq %rcx, -80(%rsp)
movabsq $0x000000080000000d, %rcx  # lane 7 of the window = 8 <= 9
movq %rcx, -72(%rsp)
movabsq $0x7fffffff0000000a, %rcx
movq %rcx, -64(%rsp)
leaq -100(%rsp), %rdi
movq $1, %rax
movdqu (%rdi,%rax,4),%xmm1
movdqu 0x10(%rdi,%rax,4),%xmm2
pminsd %xmm0,%xmm1
pminsd %xmm0,%xmm2
pcmpeqd %xmm0,%xmm1
pcmpeqd %xmm0,%xmm2
por %xmm2,%xmm1
movq %xmm1,%rdx
psrldq $8,%xmm1
movq %xmm1,%r11
or %r11,%rdx                     # hit: rdx = 0xffffffff00000000, ZF=0
setz %r12b
movq %rdx, %r13
movq $2, %rax                    # window shifted by one lane: 0b..0d,0a,7fffffff, no lane <= 9
movabsq $0x0000000c0000000d, %rcx
movq %rcx, -72(%rsp)
movdqu (%rdi,%rax,4),%xmm1
movdqu 0x10(%rdi,%rax,4),%xmm2
pminsd %xmm0,%xmm1
pminsd %xmm0,%xmm2
pcmpeqd %xmm0,%xmm1
pcmpeqd %xmm0,%xmm2
por %xmm2,%xmm1
movq %xmm1,%rdx
psrldq $8,%xmm1
movq %xmm1,%r11
or %r11,%rdx                     # no hit: rdx = 0, ZF=1
