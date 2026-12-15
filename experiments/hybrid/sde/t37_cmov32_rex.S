# check35 refine_cells: 32-bit cmovcc r32,r32 incl. REX.B source. Exact instances: cmovg %r12d,%ebp [41 0f 4f ec]
# (after cmpl %ecx,%edx), cmovl %eax,%ebp [0f 4c e8] and cmovg %eax,%esi [0f 4f f0] (after cmpl %ebp/%esi,%eax).
# Each destination has nonzero upper 32 bits: x86 zero-extends a 32-bit cmov destination whether or not the
# condition holds; the source's upper 32 bits are ignored. Results go to slots rsp-600+8k. No flag undefined.
# A: cmovg %r12d,%ebp taken (5 > 3): rbp = 7
movq $0xffffffff00000007, %r12
movq $0xdeadbeef11111111, %rbp
movl $5, %edx
movl $3, %ecx
cmpl %ecx, %edx
cmovg %r12d, %ebp
movq %rbp, -600(%rsp)
# B: cmovg %r12d,%ebp not taken (ZF=1): rbp = 0x11111111 (upper zeroed)
movq $0xdeadbeef11111111, %rbp
movl $3, %edx
cmpl %ecx, %edx
cmovg %r12d, %ebp
movq %rbp, -592(%rsp)
# C: not taken via SF!=OF (INT_MIN - 1 overflows, OF=1 SF=0): rbp = 0x22222222
movq $0xcafe000022222222, %rbp
movl $0x80000000, %edx
movl $1, %ecx
cmpl %ecx, %edx
cmovg %r12d, %ebp
movq %rbp, -584(%rsp)
# D: taken via SF==OF=1 (INT_MAX - (-1) overflows): rbp = 0xaaaaaaaa
movq $0x99999999aaaaaaaa, %r12
movq $0x0102030405060708, %rbp
movl $0x7fffffff, %edx
movl $0xffffffff, %ecx
cmpl %ecx, %edx
cmovg %r12d, %ebp
movq %rbp, -576(%rsp)
# E: cmovl %eax,%ebp taken (-5 < 10): rbp = 0xfffffffb
movq $0x12345678fffffffb, %rax
movq $0xabcdef000000000a, %rbp
cmpl %ebp, %eax
cmovl %eax, %ebp
movq %rbp, -568(%rsp)
# F: cmovl %eax,%ebp not taken (10 < 3 false): rbp = 3
movq $0x123456780000000a, %rax
movq $0xffffffff00000003, %rbp
cmpl %ebp, %eax
cmovl %eax, %ebp
movq %rbp, -560(%rsp)
# G: cmovl not taken via overflow (INT_MAX - (-1): SF=OF=1): rbp = 0xffffffff
movq $0x000000017fffffff, %rax
movq $0xabcd0000ffffffff, %rbp
cmpl %ebp, %eax
cmovl %eax, %ebp
movq %rbp, -552(%rsp)
# H: cmovg %eax,%esi taken (7 > 2): rsi = 7
movq $0xf0f0f0f000000007, %rax
movq $0x5555555500000002, %rsi
cmpl %esi, %eax
cmovg %eax, %esi
movq %rsi, -544(%rsp)
# I (last; final flags compared): cmovg %eax,%esi not taken (2 > 2 false): rsi = 2
movq $0xf0f0f0f000000002, %rax
movq $0x5555555500000002, %rsi
cmpl %esi, %eax
cmovg %eax, %esi
movq -600(%rsp), %rbx
movq -592(%rsp), %rcx
movq -584(%rsp), %rdx
movq -576(%rsp), %rdi
movq -568(%rsp), %r8
movq -560(%rsp), %r9
movq -552(%rsp), %r10
movq -544(%rsp), %r11
movq %rbp, %r13
