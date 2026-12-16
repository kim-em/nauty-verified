# check40 candidate: 32-byte stores vmovdqu %ymm0, (base,index,scale) in the exact forms used, with
# ymm0's upper 128 bits zeroed by vmovq as in production.
#   VEX2 c5 fe 7f /r, SIB scale 1: rc (%rdi,%rcx,1) (%rsi,%rcx,1) (%rdx,%rcx,1), after vmovq %rax,%xmm0;
#                                  bc (%rsi,%rdx,1) (%rax,%rdx,1), after vmovq %r11,%xmm0
#   VEX3 c4 a1 7e 7f /r, SIB REX.X scale 8: ps (%rsi,%r8,8), full ymm0 (ps stores a computed ymm0, no vmovq)
# Before each store ymm0 is reloaded with P = four distinct nonzero qwords (upper 128 bits nonzero).
# vmovq zero-extends into the whole register (VEX), so each rc/bc store must write r, then 24 zero bytes:
# bytes 8..15 and 16..31 zero. r = 0 (the production value) for the first rc and bc store, nonzero otherwise.
# Region D = [rsp-512, rsp-256), initially Kraken's 0xff stack fill; the six stores leave 0xff gaps.
# D is read back into ymm1..ymm8; r9 = OR of every stored qword 2,3 (bytes 16..31) of the rc/bc stores
# (must be 0), r10 = AND of the six gap qwords and the two tail qwords (must be all ones).
movabsq $0x0123456789abcdef, %rax
movq %rax, -800(%rsp)
movabsq $0xfedcba9876543210, %rax
movq %rax, -792(%rsp)
movabsq $0x00ff00ff55aa55aa, %rax
movq %rax, -784(%rsp)
movabsq $0x8000000000000001, %rax
movq %rax, -776(%rsp)
# rc 1: (%rdi,%rcx,1), rax = 0
vmovdqu -800(%rsp), %ymm0
movq $0, %rax
vmovq %rax, %xmm0
leaq -512(%rsp), %rdi
movq $0, %rcx                         # (xor would leave AF undefined)
vmovdqu %ymm0, (%rdi,%rcx,1)          # [-512, -480)
# rc 2: (%rsi,%rcx,1), rax nonzero
vmovdqu -800(%rsp), %ymm0
movabsq $0x1122334455667788, %rax
vmovq %rax, %xmm0
leaq -400(%rsp), %rsi
movq $-72, %rcx
vmovdqu %ymm0, (%rsi,%rcx,1)          # [-472, -440)
# rc 3: (%rdx,%rcx,1), rax nonzero
vmovdqu -800(%rsp), %ymm0
movabsq $0x7f00000000000080, %rax
vmovq %rax, %xmm0
leaq -300(%rsp), %rdx
movq $-132, %rcx
vmovdqu %ymm0, (%rdx,%rcx,1)          # [-432, -400)
# bc 1: (%rsi,%rdx,1), r11 = 0
vmovdqu -800(%rsp), %ymm0
movq $0, %r11
vmovq %r11, %xmm0
movq $8, %rdx
vmovdqu %ymm0, (%rsi,%rdx,1)          # [-392, -360)
# bc 2: (%rax,%rdx,1), r11 nonzero
vmovdqu -800(%rsp), %ymm0
movabsq $0x8877665544332211, %r11
vmovq %r11, %xmm0
leaq -400(%rsp), %rax
movq $48, %rdx
vmovdqu %ymm0, (%rax,%rdx,1)          # [-352, -320)
# ps: (%rsi,%r8,8), full P
vmovdqu -800(%rsp), %ymm0
movq $12, %r8
vmovdqu %ymm0, (%rsi,%r8,8)           # [-304, -272)
# read back
vmovdqu -512(%rsp), %ymm1
vmovdqu -480(%rsp), %ymm2
vmovdqu -448(%rsp), %ymm3
vmovdqu -416(%rsp), %ymm4
vmovdqu -384(%rsp), %ymm5
vmovdqu -352(%rsp), %ymm6
vmovdqu -320(%rsp), %ymm7
vmovdqu -288(%rsp), %ymm8
# r9: bytes 16..31 of the five rc/bc stores
movq -496(%rsp), %r9
movq -488(%rsp), %r12
orq %r12, %r9
movq -456(%rsp), %r12
orq %r12, %r9
movq -448(%rsp), %r12
orq %r12, %r9
movq -416(%rsp), %r12
orq %r12, %r9
movq -408(%rsp), %r12
orq %r12, %r9
movq -376(%rsp), %r12
orq %r12, %r9
movq -368(%rsp), %r12
orq %r12, %r9
movq -336(%rsp), %r12
orq %r12, %r9
movq -328(%rsp), %r12
orq %r12, %r9
# r10: neighbours: gaps [-480,-472) [-440,-432) [-400,-392) [-360,-352) [-320,-304) [-272,-256)
movq -480(%rsp), %r10
movq -440(%rsp), %r12
andq %r12, %r10
movq -400(%rsp), %r12
andq %r12, %r10
movq -360(%rsp), %r12
andq %r12, %r10
movq -320(%rsp), %r12
andq %r12, %r10
movq -312(%rsp), %r12
andq %r12, %r10
movq -272(%rsp), %r12
andq %r12, %r10
movq -264(%rsp), %r12
andq %r12, %r10
# and just outside D: [-520,-512) and [-256,-248)
movq -520(%rsp), %r12
andq %r12, %r10
movq -256(%rsp), %r12
andq %r12, %r10
# and/or leave AF undefined; end with cmp, which defines every flag (ZF = 1 iff r9 = 0)
cmpq $0, %r9
