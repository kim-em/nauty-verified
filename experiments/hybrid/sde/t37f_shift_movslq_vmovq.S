# check37 supplementary (old encoding classes, exact production instances): shlq %cl,%rdx [48 d3 e2],
# shrq %cl,%rdi [48 d3 ef], shlq $3,%r15 [49 c1 e7 03], shlq $3,%rax [48 c1 e0 03], shrq $6,%rbp [48 c1 ed 06],
# shrq $6,%rdx [48 c1 ea 06], movslq 0(%r10,%rcx,4),%rax and movslq 4(%r10,%rcx,4),%rax [49 63 04 8a / 49 63 44 8a 04],
# movslq (%rsi,%r9,4),%rdx [4a 63 14 8e], movabsq $-9223372036854775808,%rdi [48 bf ..], movl %edx,%ecx [89 d1],
# vmovq %rax,%xmm8 / %rax,%xmm9 [c4 61 f9 6e c0/c8], vmovq %xmm8,%rax / %xmm9,%rax [c4 61 f9 7e c0/c8],
# vmovq %r15,%xmm8 [c4 41 f9 6e c7].
# Flags (SDM): shift by a masked count c = cl & 63. c = 0: no flag changes. c >= 1: CF = last bit shifted out,
# SF/ZF/PF from the result, AF undefined, OF defined only for c = 1. So OF is recorded only for c = 0 and c = 1,
# and AF never (the last flag-setting instruction is a cmpq with all flags defined). Per-case flags go to
# slots at rsp-760+8k via setc/seto/sets/setz/setp; all slots go to ymm0..ymm4 at the end (compared by the harness).
# case 0: shrq %cl,%rdi, NV_BIT(x0) with x0 = 70: count masked to 6 -> 0200000000000000; CF=0 ZF=0 SF=0 PF=1
movabsq $-9223372036854775808, %rdi
movq $70, %rcx
shrq %cl, %rdi
setc -760(%rsp)
sets -758(%rsp)
setz -757(%rsp)
setp -756(%rsp)
movq %rdi, %r8
# case 1: shrq %cl,%rdi with x0 = 63 -> 1; CF=0 (bit 62 of 8000..), ZF=0, PF=0 (low byte 01)
movabsq $-9223372036854775808, %rdi
movq $63, %rcx
shrq %cl, %rdi
setc -752(%rsp)
sets -750(%rsp)
setz -749(%rsp)
setp -748(%rsp)
movq %rdi, %r9
# case 2: count 0 (x0 = 64): flags unchanged from the preset (CF=1 SF=1 AF=1 PF=1 ZF=0 OF=0), rdi unchanged
movl $0, %ebx
cmpl $1, %ebx
movabsq $-9223372036854775808, %rdi
movq $64, %rcx
shrq %cl, %rdi
setc -744(%rsp)
seto -743(%rsp)
sets -742(%rsp)
setz -741(%rsp)
setp -740(%rsp)
# case 3: shrq %cl,%rdi count 1: 8000.. -> 4000..; CF=0, OF = MSB of the original operand = 1
movq $1, %rcx
shrq %cl, %rdi
setc -736(%rsp)
seto -735(%rsp)
sets -734(%rsp)
setz -733(%rsp)
setp -732(%rsp)
movq %rdi, %r10
# case 4: lab[j] path: movl %edx,%ecx; shrq $6,%rdx; shlq %cl,%rdx. edx = 0x45 (69): word 1, bit 5 (count 69&63 = 5)
movq $0xffffffff00000045, %rdx
movl %edx, %ecx                # ecx = 45, upper rcx zeroed
shrq $6, %rdx                  # 03fffffffc000001; CF = bit 5 of 0x45 = 0; PF (01) = 0
setc -728(%rsp)
sets -726(%rsp)
setz -725(%rsp)
setp -724(%rsp)
movq %rcx, %r11
movq $0x0400000000000000, %rdx # bit 58 set: shl by 5 moves it to bit 63
shlq %cl, %rdx                 # 8000000000000000: CF = bit 59 = 0, SF=1, ZF=0, PF=1
setc -720(%rsp)
sets -718(%rsp)
setz -717(%rsp)
setp -716(%rsp)
movq %rdx, %r12
# case 5: shlq %cl,%rdx count 1 with carry out and OF: 0x8000000000000001 -> 2: CF=1, OF = CF xor MSB(result) = 1
movq $1, %rcx
movq $0x8000000000000001, %rdx
shlq %cl, %rdx
setc -712(%rsp)
seto -711(%rsp)
sets -710(%rsp)
setz -709(%rsp)
setp -708(%rsp)
# case 6: shlq $3,%r15 (c2 << 3) and shlq $3,%rax: CF = bit 61; ZF case
movq $0x2000000000000005, %r15
shlq $3, %r15                  # 0000000000000028, CF=1
setc -704(%rsp)
sets -702(%rsp)
setz -701(%rsp)
setp -700(%rsp)
movq $0xe000000000000000, %rax
shlq $3, %rax                  # 0, CF=1 ZF=1 PF=1
setc -696(%rsp)
sets -694(%rsp)
setz -693(%rsp)
setp -692(%rsp)
# case 7: shrq $6,%rbp (SETWD(x0)): rbp = 0x7f -> 1, CF = bit 5 = 1
movq $0x7f, %rbp
shrq $6, %rbp
setc -688(%rsp)
sets -686(%rsp)
setz -685(%rsp)
setp -684(%rsp)
# case 8: movslq 0(%r10,%rcx,4) / 4(%r10,%rcx,4) / (%rsi,%r9,4): sign extension, negative and positive index
movq $0x7fffffff80000000, %rbx
movq %rbx, -480(%rsp)          # w0 = 80000000, w1 = 7fffffff
movq $0x00000005ffffffff, %rbx
movq %rbx, -472(%rsp)          # w2 = ffffffff, w3 = 00000005
leaq -472(%rsp), %r10          # r10 -> w2
movq $-2, %rcx
movslq 0(%r10,%rcx,4), %rax    # w0 -> ffffffff80000000
movq %rax, %r13
movslq 4(%r10,%rcx,4), %rax    # w1 -> 000000007fffffff
movq %rax, %r14
movq $0, %rcx
movslq 4(%r10,%rcx,4), %rax    # w3 -> 5
movq %rax, %rbx
leaq -464(%rsp), %rsi          # rsi -> w4 (one past w3)
movq $-2, %r9
movslq (%rsi,%r9,4), %rdx      # w2 -> ffffffffffffffff
movq %rdx, %rdi
# case 9: vmovq to xmm8/xmm9 zeroes bits 64..; xmm8/9 first loaded with all-ones (the 0xff stack fill)
vmovdqu -800(%rsp), %ymm8
vmovdqu -800(%rsp), %ymm9
movq $-1, %rax
vmovq %rax, %xmm8              # zmm8 = 00..00 ffffffffffffffff
vmovq %rax, %xmm9
vmovq %xmm8, %rax              # ff..ff
movq $0x123456789abcdef0, %r15
vmovq %r15, %xmm8              # zmm8 = 123456789abcdef0
vmovq %xmm8, %rcx
movq %rcx, %r11
vmovq %xmm9, %rax              # ff..ff (exact form: c4 61 f9 7e c8)
movq %rax, %rdx
# store the slots to ymm0..ymm4, then a final cmpq (all six flags defined): 5 - 0x80000005: CF=1 SF=1 PF (00) =1, AF=0
vmovdqu -760(%rsp), %ymm0
vmovdqu -728(%rsp), %ymm1
vmovdqu -696(%rsp), %ymm2
vmovdqu -664(%rsp), %ymm3
vmovdqu -632(%rsp), %ymm4
movq $5, %rsi
movq $0x80000005, %r15
cmpq %r15, %rsi
