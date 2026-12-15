# check37 refine_core (.Lc4): movl %eax, d(%rsi,%rcx,4), d = 4, 8, 12 (no REX, SIB base+index*4, disp8)
# Exact instances: movl %eax,4(%rsi,%rcx,4) [89 44 8e 04], movl %eax,8(%rsi,%rcx,4) [89 44 8e 08],
# movl %eax,12(%rsi,%rcx,4) [89 44 8e 0c]. Neighbour (old class, same loop): movl %ecx,(%rsi,%rcx,4) [89 0c 8e].
# mov defines and changes no flag, so nothing is undefined: the flags are set once by cmpl before the stores
# (CF=1 SF=1 AF=1 PF=1 ZF=0 OF=0) and the final flags compared by the harness must be exactly these.
# Data region D = [rsp-448, rsp-384), 8 qwords; rsi = rsp-432, so word w is at rsi + 4w, w in -4..11.
# Every source register has nonzero upper 32 bits; only the low 32 bits may reach memory.
movq $0x0001020304050607, %rax
movq %rax, -448(%rsp)          # w-4 = 04050607, w-3 = 00010203
movq $0x18191a1b1c1d1e1f, %rax
movq %rax, -440(%rsp)          # w-2, w-1
movq $0x2021222324252627, %rax
movq %rax, -432(%rsp)          # w0, w1
movq $0x28292a2b2c2d2e2f, %rax
movq %rax, -424(%rsp)          # w2, w3
movq $0x3031323334353637, %rax
movq %rax, -416(%rsp)          # w4, w5
movq $0x38393a3b3c3d3e3f, %rax
movq %rax, -408(%rsp)          # w6, w7
movq $0x4041424344454647, %rax
movq %rax, -400(%rsp)          # w8, w9
movq $0x48494a4b4c4d4e4f, %rax
movq %rax, -392(%rsp)          # w10, w11
leaq -432(%rsp), %rsi
movl $0, %ebx
cmpl $1, %ebx                  # 0 - 1: CF=1 SF=1 AF=1 PF=1 (low byte ff) ZF=0 OF=0
# case 0: rcx=0, movl %eax,4(%rsi,%rcx,4) -> w1 = 11111111
movq $0, %rcx
movq $0xdeadbeef11111111, %rax
movl %eax, 4(%rsi,%rcx,4)
# case 1: rcx=1, movl %eax,8(%rsi,%rcx,4) -> w3 = 80000000
movq $1, %rcx
movq $0xcafebabe80000000, %rax
movl %eax, 8(%rsi,%rcx,4)
# case 2: rcx=2, movl %eax,12(%rsi,%rcx,4) -> w5 = ffffffff
movq $2, %rcx
movq $0x00000001ffffffff, %rax
movl %eax, 12(%rsi,%rcx,4)
# case 3: negative index rcx=-4, movl %eax,12(%rsi,%rcx,4) -> rsi-4 = w-1 = 00000000
movq $-4, %rcx
movq $0xffffffff00000000, %rax
movl %eax, 12(%rsi,%rcx,4)
# case 4: negative index rcx=-3, movl %eax,4(%rsi,%rcx,4) -> rsi-8 = w-2 = 7fffffff
movq $-3, %rcx
movq $0x123456787fffffff, %rax
movl %eax, 4(%rsi,%rcx,4)
# case 5: rcx=4, movl %eax,8(%rsi,%rcx,4) -> w6 = 01234567 (8-byte aligned address)
movq $4, %rcx
movq $0x8000000001234567, %rax
movl %eax, 8(%rsi,%rcx,4)
# case 6 (neighbour form, old class): rcx=9, movl %ecx,(%rsi,%rcx,4) -> w9 = 00000009
movq $9, %rcx
movl %ecx, (%rsi,%rcx,4)
# read back D (independent rsp-relative addressing)
movq -448(%rsp), %rax          # 00010203 04050607 (unchanged)
movq -440(%rsp), %rbx          # 00000000 7fffffff
movq -432(%rsp), %rcx          # 11111111 24252627
movq -424(%rsp), %rdx          # 80000000 2c2d2e2f
movq -416(%rsp), %rdi          # ffffffff 34353637
movq -408(%rsp), %r8           # 38393a3b 01234567
movq -400(%rsp), %r9           # 00000009 44454647
movq -392(%rsp), %r10          # 48494a4b 4c4d4e4f (unchanged)
movq -456(%rsp), %r11          # just below D: ff fill
movq -384(%rsp), %r12          # just above D: ff fill
