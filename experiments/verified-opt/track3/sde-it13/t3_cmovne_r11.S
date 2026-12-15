# Undefined flags: af
# cmovneq r8-r15,r64 (it13 0x40b454: cmovne %r11,%rcx)
movq $0x1111, %rcx
movq $0x2222, %rdx
movq $0xDEADBEEFCAFEBABE, %r11
movq $5, %rax
cmpq $5, %rax                # ZF=1
cmovneq %r11, %rcx           # not taken: rcx = 0x1111
cmovne %r11, %rsi            # not taken (rsi keeps its value)
cmpq $6, %rax                # ZF=0
cmovneq %r11, %rdx           # taken: rdx = r11
cmovne %r11, %rbx            # taken
movq $0, %r12
testq %r12, %r12             # ZF=1
cmovne %r15, %rdi            # not taken
