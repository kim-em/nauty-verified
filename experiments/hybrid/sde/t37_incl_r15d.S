# check37 bestcell_core: incl %r15d [41 ff c7] (32-bit inc, REX.B register): upper 32 bits zeroed, CF unchanged
# Flags per case to slots at rsp-600+8k (setc/seto/sets/setz/setp). No flag undefined.
movl $0, %ebx
# case 0: CF=0; r15 = ffffffff_7fffffff -> 00000000_80000000, OF=1 SF=1 PF=1
movq $0xffffffff7fffffff, %r15
cmpl $0, %ebx
incl %r15d
movq %r15, %r8
setc -600(%rsp)
seto -599(%rsp)
sets -598(%rsp)
setz -597(%rsp)
setp -596(%rsp)
# case 1: CF=0; r15 = deadbeef_ffffffff -> 0, ZF=1 PF=1, CF stays 0
movq $0xdeadbeefffffffff, %r15
cmpl $0, %ebx
incl %r15d
movq %r15, %r9
setc -592(%rsp)
seto -591(%rsp)
sets -590(%rsp)
setz -589(%rsp)
setp -588(%rsp)
# case 2: CF=1; r15 = 12345678_00000041 -> 00000000_00000042, CF stays 1, PF=1
movq $0x1234567800000041, %r15
cmpl $1, %ebx
incl %r15d
movq %r15, %r10
setc -584(%rsp)
seto -583(%rsp)
sets -582(%rsp)
setz -581(%rsp)
setp -580(%rsp)
# case 3 (last; final flags incl. AF): CF=1; r15 = 0x8000000f_0000002f -> 0x30, AF=1 PF=1
movq $0x8000000f0000002f, %r15
cmpl $1, %ebx
incl %r15d
movq -600(%rsp), %rax
movq -592(%rsp), %rcx
movq -584(%rsp), %rdx
