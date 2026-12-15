# check37 bestcell_core (vertex scan): leaq (%rdx,%r9,4), %rsi (REX.W+REX.X, SIB base+index*4, no disp)
# Exact instance: leaq (%rdx,%r9,4),%rsi [4a 8d 34 8a]. lea reads no memory and defines/changes no flag,
# so nothing is undefined: the flags are set once by cmpl (CF=1 SF=1 AF=1 PF=1 ZF=0 OF=0) and the final flags
# compared by the harness must be exactly these.
# Neighbours (old classes, the same code): leaq 1(%rax),%rbx [48 8d 58 01], leaq -1(%rsi),%r13 [4c 8d 6e ff],
# leaq -3(%r15),%r11 [4d 8d 5f fd], leal 1/2/3(%rcx),%eax [8d 41 01/02/03] (32-bit destination: truncated, upper zeroed).
movl $0, %ebx
cmpl $1, %ebx                  # CF=1 SF=1 AF=1 PF=1 ZF=0 OF=0
# case 0: lab + e + 1 with a realistic pointer and positive index
movq $0x00007ffe12340000, %rdx
movq $0x25, %r9
leaq (%rdx,%r9,4), %rsi        # 7ffe12340094
movq %rsi, %r8
# case 1: negative index (signed)
movq $-7, %r9
leaq (%rdx,%r9,4), %rsi        # 7ffe1233ffe4
movq %rsi, %r10
# case 2: 64-bit wraparound, index with upper bits set
movq $0xfffffffffffffff0, %rdx
movq $0x4000000000000008, %r9
leaq (%rdx,%r9,4), %rsi        # (2^64-16) + 2^64 + 32 mod 2^64 = 0x10
movq %rsi, %r12
# case 3: index*4 overflow into bit 63 only
movq $0x1, %rdx
movq $0x2000000000000000, %r9
leaq (%rdx,%r9,4), %rsi        # 8000000000000001
# neighbours
movq $0xffffffffffffffff, %rax
leaq 1(%rax), %rbx             # 0
leaq -1(%rsi), %r13            # 8000000000000000 (rsi from case 3)
movq $0, %rdi
leaq -1(%rdi), %r14            # ffffffffffffffff
movq $2, %r15
leaq -3(%r15), %r11            # ffffffffffffffff
movq $0xdeadbeefffffffff, %rcx
leal 1(%rcx), %eax             # 00000000 (upper 32 zeroed, no carry into bit 32)
leal 2(%rcx), %r15d            # 00000001 (REX.R variant of the same class shape)
movq $0x000000017ffffffe, %rcx
leal 3(%rcx), %edx             # 80000001
leal 1(%rcx), %ebp             # 7fffffff
