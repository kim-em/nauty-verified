# check35/check37: 64-bit incq r64 [48/49 ff c0+r]: incq %r8, %r9, %r11, %rax, %rcx, %rbx (all forms used).
# Kraken's pinned asm suite has no inc test at all. CF unchanged; flags of case k to slot rsp-600+8k
# (setc/seto/sets/setz/setp), loaded into a register at the end. No flag undefined.
movl $0, %r13d
# r8: 7fffffffffffffff -> 8000000000000000, CF=1 preset kept, OF=1 SF=1 PF=1
movq $0x7fffffffffffffff, %r8
cmpl $1, %r13d
incq %r8
setc -600(%rsp)
seto -599(%rsp)
sets -598(%rsp)
setz -597(%rsp)
setp -596(%rsp)
# r9: ffffffffffffffff -> 0, CF=0 preset kept (no carry-out), ZF=1 PF=1
movq $0xffffffffffffffff, %r9
cmpl $0, %r13d
incq %r9
setc -592(%rsp)
seto -591(%rsp)
sets -590(%rsp)
setz -589(%rsp)
setp -588(%rsp)
# r11: 00000000ffffffff -> 0000000100000000 (64-bit carry across bit 31), CF=1 kept, ZF=0 PF=1
movq $0x00000000ffffffff, %r11
cmpl $1, %r13d
incq %r11
setc -584(%rsp)
seto -583(%rsp)
sets -582(%rsp)
setz -581(%rsp)
setp -580(%rsp)
# rax: -2 -> -1, CF=0 kept, SF=1 PF=1
movq $-2, %rax
cmpl $0, %r13d
incq %rax
setc -576(%rsp)
seto -575(%rsp)
sets -574(%rsp)
setz -573(%rsp)
setp -572(%rsp)
# rcx: -1 -> 0 (bestcell loop counter reaching 0), CF=1 kept, ZF=1
movq $-1, %rcx
cmpl $1, %r13d
incq %rcx
setc -568(%rsp)
seto -567(%rsp)
sets -566(%rsp)
setz -565(%rsp)
setp -564(%rsp)
# rbx (last; final flags incl. AF): 0x123456789abcdeff -> ...df00, CF=1 kept, AF=1 PF=1
movq $0x123456789abcdeff, %rbx
cmpl $1, %r13d
incq %rbx
movq -600(%rsp), %rdx
movq -592(%rsp), %rsi
movq -584(%rsp), %rdi
movq -576(%rsp), %rbp
movq -568(%rsp), %r10
