# check35 refine_cells: subl r32,r32. Exact instances subl %edx,%eax [29 d0], subl %ecx,%edx [29 ca]; neighbours
# subl %eax,%r14d [41 29 c6] (REX.B) and subl %r14d,%r9d [45 29 f1] (REX.R+REX.B).
# Results to rsp-600+8k, flags (setc/seto/sets/setz/setp) to rsp-500+8k. No flag undefined.
# 5: 0 - 1 = ffffffff: CF=1 SF=1 PF=1 AF=1
movq $0x0000000100000000, %rax
movq $0xffffffff00000001, %rdx
subl %edx, %eax
movq %rax, -600(%rsp)
setc -500(%rsp)
seto -499(%rsp)
sets -498(%rsp)
setz -497(%rsp)
setp -496(%rsp)
# 6: subl %eax,%r14d: 100 - 300 = ffffff38: CF=1 SF=1
movq $0x4444444400000064, %r14
movq $0x000000000000012c, %rax
subl %eax, %r14d
movq %r14, -592(%rsp)
setc -492(%rsp)
seto -491(%rsp)
sets -490(%rsp)
setz -489(%rsp)
setp -488(%rsp)
# 7: subl %r14d,%r9d: 80000000 - 7fffffff = 1: OF=1? (INT_MIN - INT_MAX overflows) CF=0
movq $0x9999999980000000, %r9
movq $0x000000017fffffff, %r14
subl %r14d, %r9d
movq %r9, -584(%rsp)
setc -484(%rsp)
seto -483(%rsp)
sets -482(%rsp)
setz -481(%rsp)
setp -480(%rsp)
# 8 (last; final flags incl. AF): subl %ecx,%edx: 10 - 1 = 0f: AF=1 PF=1 CF=0
movq $0x00000abc00000010, %rdx
movq $0xfffffff000000001, %rcx
subl %ecx, %edx
movq -600(%rsp), %rbx
movq -592(%rsp), %rsi
movq -584(%rsp), %rdi
movq -500(%rsp), %r8
movq -492(%rsp), %r10
movq -484(%rsp), %r11
