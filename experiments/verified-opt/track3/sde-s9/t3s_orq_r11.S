# Undefined flags: af
# orq r64x,r64 (sparse it9 0x40efe0 or %r11,%rdx); flags captured with setcc after each case,
# CF and OF set beforehand to check that or clears them
movq $0, %rbx
cmpq $1, %rbx                    # CF=1
movq $0, %rdx
movq $0, %r11
orq %r11, %rdx                   # 0: ZF=1 PF=1 SF=0 CF=0
setz %al
setp %bl
setc %cl
movq $0x8000000000000000, %rsi
cmpq $1, %rsi                    # OF=1
movq $0x8000000000000000, %rdx
movq $0x0000000000000001, %r11
orq %r11, %rdx                   # SF=1 ZF=0 PF=0 (low byte 0x01) OF=0
sets %sil
seto %dil
setp %r8b
setz %r9b
movq $0x00000000ffffffff, %rdx
movq $0xffffffff00000000, %r11
orq %r11, %rdx                   # all ones: SF=1 PF=1
setp %r10b
movq $0x0000000000000000, %r12
movq $0x0000000000000300, %r11
orq %r11, %r12
