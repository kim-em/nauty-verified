# Undefined flags: af
# cmovel r8d-r15d,r32 (sparse it9 0x40f152: cmove %r11d,%edx); both outcomes, upper halves set beforehand
movq $0xFFFFFFFF00000005, %rdx
movq $0xAAAAAAAA12345678, %r11
movq $0xBBBBBBBB00000007, %rsi
movq $3, %rax
cmpq $3, %rax                # ZF=1
cmovel %r11d, %edx           # taken: rdx = 0x12345678
cmpq $4, %rax                # ZF=0
cmovel %r11d, %esi           # not taken: rsi = 0x00000007 (upper half cleared)
movq $0xCCCCCCCC00000009, %rdi
cmove %r11d, %edi            # not taken
