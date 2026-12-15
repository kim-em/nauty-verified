# check35 refine_cells 32-bit inc forms: incl %eax [ff c0], incl %ebp [ff c5], incl (%rax) [ff 00],
# incl (%r15,%rdx,4) [41 ff 04 97] (REX.B base, negative index). Upper 32 bits of a register destination zeroed;
# adjacent memory unchanged; CF unchanged. Results to rsp-600+8k, flags to rsp-520+8k. No flag undefined.
movl $0, %r13d
movq $0xdeadbeef7fffffff, %rbx
movq %rbx, -448(%rsp)          # word at -448 = 7fffffff, -444 = deadbeef
movq $0x00000000ffffffff, %rbx
movq %rbx, -440(%rsp)          # -440 = ffffffff, -436 = 00000000
movq $0xfffffffefffffffe, %rbx
movq %rbx, -432(%rsp)          # -432 = fffffffe, -428 = fffffffe
# 1: incl %eax: ffffffff_fffffffe -> 00000000_ffffffff, CF=1 kept, SF=1
movq $0xfffffffffffffffe, %rax
cmpl $1, %r13d
incl %eax
movq %rax, -600(%rsp)
setc -520(%rsp)
seto -519(%rsp)
sets -518(%rsp)
setz -517(%rsp)
setp -516(%rsp)
# 2: incl %ebp: 12345678_7fffffff -> 00000000_80000000, CF=0 kept, OF=1 SF=1
movq $0x123456787fffffff, %rbp
cmpl $0, %r13d
incl %ebp
movq %rbp, -592(%rsp)
setc -512(%rsp)
seto -511(%rsp)
sets -510(%rsp)
setz -509(%rsp)
setp -508(%rsp)
# 3: incl (%rax), rax = rsp-448: 7fffffff -> 80000000, CF=1 kept, OF=1
leaq -448(%rsp), %rax
cmpl $1, %r13d
incl (%rax)
setc -504(%rsp)
seto -503(%rsp)
sets -502(%rsp)
setz -501(%rsp)
setp -500(%rsp)
# 4: incl (%r15,%rdx,4), r15 = rsp-428, rdx = -3: word at -440 ffffffff -> 0, CF=0 kept, ZF=1
leaq -428(%rsp), %r15
movq $-3, %rdx
cmpl $0, %r13d
incl (%r15,%rdx,4)
setc -496(%rsp)
seto -495(%rsp)
sets -494(%rsp)
setz -493(%rsp)
setp -492(%rsp)
# 5 (last; final flags incl. AF): incl (%r15,%rdx,4), rdx = -1: word at -432 fffffffe -> ffffffff, CF=1 kept
movq $-1, %rdx
cmpl $1, %r13d
incl (%r15,%rdx,4)
movq -600(%rsp), %rax
movq -592(%rsp), %rbx
movq -520(%rsp), %rcx
movq -512(%rsp), %rsi
movq -504(%rsp), %rdi
movq -496(%rsp), %r8
movq -448(%rsp), %r9           # deadbeef 80000000
movq -440(%rsp), %r10          # 00000000 00000000
movq -432(%rsp), %r11          # fffffffe ffffffff
movq -424(%rsp), %r12          # untouched fill
movq -456(%rsp), %r14          # untouched fill
