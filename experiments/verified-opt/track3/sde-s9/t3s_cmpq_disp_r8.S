# cmpq mem,r64x nearest to sparse it9 0x40edc3 cmp 0x434410,%r8 (absolute disp32, no base/index): Kraken's
# runner has data memory only on its stack at 0x7ffecafee200, which no disp32 absolute address reaches, so
# this uses a symbol as the disp32 plus a base register (rsi = rsp - &anchor) and a plain displacement.
# Flags captured with setcc: equal, unsigned below, signed overflow.
  leaq anchor(%rip), %rcx
anchor:
  pushq $7
  movq $0x7fffffffffffffff, %rax
  pushq %rax
  movq %rsp, %rsi
  subq %rcx, %rsi                  # rsi = rsp - &anchor
  movq $0x7fffffffffffffff, %r8
  cmpq anchor(%rsi), %r8           # equal: ZF=1
  setz %al
  setc %bl
  movq $6, %r8
  cmpq anchor+8(%rsi), %r8         # 6 - 7: CF=1 SF=1
  setc %dl
  sets %dil
  movq $-1, %r8
  cmpq anchor(%rsi), %r8           # -1 - max: SF=1, CF=0, OF=0
  seto %r9b
  setc %r10b
  movq $0x8000000000000000, %r8
  cmpq 8(%rsp), %r8                # min - 7: OF=1
  seto %r11b
  setl %r12b
  popq %r13
  popq %r14
  movl $0, %ecx
  movl $0, %esi
