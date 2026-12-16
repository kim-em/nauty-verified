# movslq mem[r64+r64x*4],r64x (sparse it9 0x40ee7c movslq (%rsi,%r8,4),%r8): destination = index register
# negative, positive, -1 and INT32_MIN values, positive and negative index
movq $0x7fffffff80000000, %rcx
movq %rcx, -64(%rsp)
movq $0xffffffff00000003, %rcx
movq %rcx, -56(%rsp)
leaq -64(%rsp), %rsi
movq $0, %r8
movslq (%rsi,%r8,4), %r8         # INT32_MIN: r8 = 0xffffffff80000000
movq %r8, %r9
movq $1, %r8
movslq (%rsi,%r8,4), %r8         # 0x7fffffff
movq %r8, %r10
movq $2, %r8
movslq (%rsi,%r8,4), %r8         # 3
movq %r8, %r11
leaq -48(%rsp), %rsi
movq $-1, %r8
movslq (%rsi,%r8,4), %r8         # -1 at -52(%rsp): r8 = 0xffffffffffffffff
