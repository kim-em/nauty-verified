# check35 refine_cells: subl r32,r32. Exact instances subl %r14d,%eax [44 29 f0] (REX.R), subl %ebp,%ecx [29 e9].
# Destination and source carry nonzero upper 32 bits (dst upper zeroed, src upper ignored).
# Results to rsp-600+8k, flags (setc/seto/sets/setz/setp) to rsp-500+8k. No flag undefined.
# 1: 5 - 7 = fffffffe: CF=1 SF=1 OF=0 ZF=0 PF=0
movq $0xffffffff00000005, %rax
movq $0x7777777700000007, %r14
subl %r14d, %eax
movq %rax, -600(%rsp)
setc -500(%rsp)
seto -499(%rsp)
sets -498(%rsp)
setz -497(%rsp)
setp -496(%rsp)
# 2: 80000000 - 1 = 7fffffff: OF=1 CF=0 SF=0 PF=1
movq $0x1234567880000000, %rax
movq $0xffffffff00000001, %r14
subl %r14d, %eax
movq %rax, -592(%rsp)
setc -492(%rsp)
seto -491(%rsp)
sets -490(%rsp)
setz -489(%rsp)
setp -488(%rsp)
# 3: x - x = 0: ZF=1 PF=1 CF=0
movq $0xdead000012345678, %rcx
movq $0xbeef000012345678, %rbp
subl %ebp, %ecx
movq %rcx, -584(%rsp)
setc -484(%rsp)
seto -483(%rsp)
sets -482(%rsp)
setz -481(%rsp)
setp -480(%rsp)
# 4 (last; final flags incl. AF): 7fffffff - ffffffff = 80000000: OF=1 SF=1 CF=1 AF=0
movq $0x000000007fffffff, %rcx
movq $0x00000000ffffffff, %rbp
subl %ebp, %ecx
movq -600(%rsp), %rbx
movq -592(%rsp), %rdx
movq -584(%rsp), %rsi
movq -500(%rsp), %rdi
movq -492(%rsp), %r8
movq -484(%rsp), %r9
