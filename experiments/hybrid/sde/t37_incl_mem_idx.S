# check37 bestcell_core: incl disp(%r14,%rcx,4) / incl (%r14,%r11,4) (REX.B base, scale 4, negative and positive index)
# Exact instances: incl (%r14,%rcx,4) [41 ff 04 8e], incl 4(%r14,%rcx,4) [41 ff 44 8e 04],
# incl (%r14,%r11,4) [43 ff 04 9e]. No flag is undefined for inc (AF is defined, CF unchanged).
# Data region D = [rsp-448, rsp-384), 8 qwords; r14 = rsp-416, so word w is at r14 + 4w, w in -8..7.
# Per-case flags go to 8-byte slots at rsp-600+8k via setc/seto/sets/setz/setp (bytes 5..7 stay 0xff).
movq $0x0000000fa5a5a5a5, %rax
movq %rax, -448(%rsp)          # w-8 = a5a5a5a5 (sentinel), w-7 = 0000000f
movq $0xfffffffe5a5a5a5a, %rax
movq %rax, -440(%rsp)          # w-6 = 5a5a5a5a, w-5 = fffffffe
movq $0x0123456789abcdef, %rax
movq %rax, -432(%rsp)          # w-4, w-3 sentinels
movq $0xdeadbeef7fffffff, %rax
movq %rax, -424(%rsp)          # w-2 = 7fffffff, w-1 = deadbeef
movq $0xcafebabeffffffff, %rax
movq %rax, -416(%rsp)          # w0 = ffffffff, w1 = cafebabe
movq $0x12345678ffffffff, %rax
movq %rax, -408(%rsp)          # w2 = ffffffff (sentinel), w3 = 12345678
movq $0x8000000000000000, %rax
movq %rax, -400(%rsp)          # w4 = 00000000, w5 = 80000000
movq $0xfedcba9876543210, %rax
movq %rax, -392(%rsp)          # w6, w7 sentinels
leaq -416(%rsp), %r14
movl $0, %ebx
# case 0: CF=1 preset; incl (%r14,%rcx,4), rcx=-2: 7fffffff -> 80000000, OF=1 SF=1 ZF=0 PF=1, CF stays 1
movq $-2, %rcx
cmpl $1, %ebx                  # CF=1
incl (%r14,%rcx,4)
setc -600(%rsp)
seto -599(%rsp)
sets -598(%rsp)
setz -597(%rsp)
setp -596(%rsp)
# case 1: CF=0 preset; incl 4(%r14,%rcx,4), rcx=-1: ffffffff -> 0, ZF=1 PF=1 OF=0 SF=0, CF stays 0 (no carry-out)
movq $-1, %rcx
cmpl $0, %ebx                  # CF=0
incl 4(%r14,%rcx,4)
setc -592(%rsp)
seto -591(%rsp)
sets -590(%rsp)
setz -589(%rsp)
setp -588(%rsp)
# case 2: CF=1 preset; incl (%r14,%rcx,4), rcx=3: 12345678 -> 12345679, PF=0, CF stays 1
movq $3, %rcx
cmpl $1, %ebx
incl (%r14,%rcx,4)
setc -584(%rsp)
seto -583(%rsp)
sets -582(%rsp)
setz -581(%rsp)
setp -580(%rsp)
# case 3: CF=0 preset; incl 4(%r14,%rcx,4), rcx=-6: fffffffe -> ffffffff, SF=1 PF=1
movq $-6, %rcx
cmpl $0, %ebx
incl 4(%r14,%rcx,4)
setc -576(%rsp)
seto -575(%rsp)
sets -574(%rsp)
setz -573(%rsp)
setp -572(%rsp)
# case 4: CF=1 preset; incl 4(%r14,%rcx,4), rcx=4: 80000000 -> 80000001, SF=1 OF=0 PF=0
movq $4, %rcx
cmpl $1, %ebx
incl 4(%r14,%rcx,4)
setc -568(%rsp)
seto -567(%rsp)
sets -566(%rsp)
setz -565(%rsp)
setp -564(%rsp)
# case 5 (last; final flags incl. AF compared by the harness): CF=1 preset; incl (%r14,%r11,4), r11=-7:
# 0000000f -> 00000010, AF=1 PF=0 ZF=0 SF=0 OF=0, CF stays 1
movq $-7, %r11
cmpl $1, %ebx
incl (%r14,%r11,4)
setc -560(%rsp)
seto -559(%rsp)
sets -558(%rsp)
setz -557(%rsp)
setp -556(%rsp)
# read back D (independent rsp-relative addressing) and the flag slots
movq -448(%rsp), %rax          # 00000010 a5a5a5a5
movq -440(%rsp), %rbx          # ffffffff 5a5a5a5a
movq -432(%rsp), %rcx          # unchanged
movq -424(%rsp), %rdx          # deadbeef 80000000
movq -416(%rsp), %rsi          # cafebabe 00000000
movq -408(%rsp), %rdi          # 12345679 ffffffff
movq -400(%rsp), %rbp          # 80000001 00000000
movq -392(%rsp), %r8           # unchanged
movq -600(%rsp), %r9
movq -592(%rsp), %r10
movq -584(%rsp), %r11
movq -576(%rsp), %r12
movq -568(%rsp), %r13
movq -560(%rsp), %r14
movq -384(%rsp), %r15          # just above D: untouched 0xff fill
