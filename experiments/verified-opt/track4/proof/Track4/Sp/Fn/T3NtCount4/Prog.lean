import Kraken.X64.Syntax

set_option maxRecDepth 10000

/-!
# `t3s_ntc4` (sparse F, n16): the unrolled NT count as a literal program

`chunk086` of the n16 sparse ELF (sha256 `7c23b3b8...`), `[0x40e580, 0x40eb50)`, entered from the
stub `jmp` at `0x40dd80` (`t3s_ntcount`); generated from `chunk086_expected` (gen_dense) by
`mkntc4.py`. The exit `jmp 0x40b25b` (directive 242) is replaced by a trap `.word 5 (.int64 0)`:
same size, no labels, never steppable. Directive indices: 0 entry, 1 `.Ln_out`, 14 `andl $60`,
16..87 the dispatch tree, 90 + 9 c `.Ln_s{c}` (c ≤ 16; 234 = `.Ln_s16`, the loop end),
97 + 9 c `.Ln_h{c}`, 238 `.Ln_next`, 242 the trap, 243 + 12 c `.Ln_t{c}`, 248 + 12 c `.Ln_z{c}`.
-/

namespace Track4.Sp.Fn.T3NtCount4

/-- `t3s_ntc4` with its exit `jmp` trapped. -/
def ntcProg : Program := [
  -- 0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 1
  Kraken.Directive.label "L40e585",
  -- 2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 80 })))),
  -- 4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 })))),
  -- 5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 88 })))),
  -- 6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e86c")),
  -- 9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 104 })))),
  -- 10
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := none, idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 11
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := some { reg := Reg64.rbp, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 12
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 13
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 14
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 60)))),
  -- 15
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e6a0")),
  -- 16
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 32)))),
  -- 17
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e635")),
  -- 18
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 48)))),
  -- 19
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e602")),
  -- 20
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 56)))),
  -- 21
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e5eb")),
  -- 22
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 60)))),
  -- 23
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e5e2")),
  -- 24
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 25
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e6bb") (ConstExpr.after_current_instruction))))),
  -- 26
  Kraken.Directive.label "L40e5e2",
  -- 27
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 8)))),
  -- 28
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e6d7") (ConstExpr.after_current_instruction))))),
  -- 29
  Kraken.Directive.label "L40e5eb",
  -- 30
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 52)))),
  -- 31
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e5f9")),
  -- 32
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 12)))),
  -- 33
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e6f3") (ConstExpr.after_current_instruction))))),
  -- 34
  Kraken.Directive.label "L40e5f9",
  -- 35
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 16)))),
  -- 36
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e70f") (ConstExpr.after_current_instruction))))),
  -- 37
  Kraken.Directive.label "L40e602",
  -- 38
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 40)))),
  -- 39
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e61e")),
  -- 40
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 44)))),
  -- 41
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e615")),
  -- 42
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 20)))),
  -- 43
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e72b") (ConstExpr.after_current_instruction))))),
  -- 44
  Kraken.Directive.label "L40e615",
  -- 45
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 24)))),
  -- 46
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e747") (ConstExpr.after_current_instruction))))),
  -- 47
  Kraken.Directive.label "L40e61e",
  -- 48
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 36)))),
  -- 49
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e62c")),
  -- 50
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 28)))),
  -- 51
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e763") (ConstExpr.after_current_instruction))))),
  -- 52
  Kraken.Directive.label "L40e62c",
  -- 53
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 32)))),
  -- 54
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e77f") (ConstExpr.after_current_instruction))))),
  -- 55
  Kraken.Directive.label "L40e635",
  -- 56
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 16)))),
  -- 57
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e66d")),
  -- 58
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 24)))),
  -- 59
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e656")),
  -- 60
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 28)))),
  -- 61
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e64d")),
  -- 62
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 36)))),
  -- 63
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e79b") (ConstExpr.after_current_instruction))))),
  -- 64
  Kraken.Directive.label "L40e64d",
  -- 65
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 40)))),
  -- 66
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e7b7") (ConstExpr.after_current_instruction))))),
  -- 67
  Kraken.Directive.label "L40e656",
  -- 68
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 20)))),
  -- 69
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e664")),
  -- 70
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 44)))),
  -- 71
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e7d3") (ConstExpr.after_current_instruction))))),
  -- 72
  Kraken.Directive.label "L40e664",
  -- 73
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 48)))),
  -- 74
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e7ef") (ConstExpr.after_current_instruction))))),
  -- 75
  Kraken.Directive.label "L40e66d",
  -- 76
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 8)))),
  -- 77
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e689")),
  -- 78
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 12)))),
  -- 79
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.c) "L40e680")),
  -- 80
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 52)))),
  -- 81
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e80b") (ConstExpr.after_current_instruction))))),
  -- 82
  Kraken.Directive.label "L40e680",
  -- 83
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 56)))),
  -- 84
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e827") (ConstExpr.after_current_instruction))))),
  -- 85
  Kraken.Directive.label "L40e689",
  -- 86
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 60)))),
  -- 87
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e843") (ConstExpr.after_current_instruction))))),
  -- 88
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 11)),
  -- 89
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3)),
  -- 90
  Kraken.Directive.label "L40e6a0",
  -- 91
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 92
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 93
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 94
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e6bb")),
  -- 95
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 96
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e880")),
  -- 97
  Kraken.Directive.label "L40e6b7",
  -- 98
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 99
  Kraken.Directive.label "L40e6bb",
  -- 100
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 4 }))),
  -- 101
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 102
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 103
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e6d7")),
  -- 104
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 105
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e8ad")),
  -- 106
  Kraken.Directive.label "L40e6d3",
  -- 107
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 108
  Kraken.Directive.label "L40e6d7",
  -- 109
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 8 }))),
  -- 110
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 111
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 112
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e6f3")),
  -- 113
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 114
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e8da")),
  -- 115
  Kraken.Directive.label "L40e6ef",
  -- 116
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 117
  Kraken.Directive.label "L40e6f3",
  -- 118
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 12 }))),
  -- 119
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 120
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 121
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e70f")),
  -- 122
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 123
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e907")),
  -- 124
  Kraken.Directive.label "L40e70b",
  -- 125
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 126
  Kraken.Directive.label "L40e70f",
  -- 127
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 16 }))),
  -- 128
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 129
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 130
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e72b")),
  -- 131
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 132
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e934")),
  -- 133
  Kraken.Directive.label "L40e727",
  -- 134
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 135
  Kraken.Directive.label "L40e72b",
  -- 136
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 20 }))),
  -- 137
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 138
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 139
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e747")),
  -- 140
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 141
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e961")),
  -- 142
  Kraken.Directive.label "L40e743",
  -- 143
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 144
  Kraken.Directive.label "L40e747",
  -- 145
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 24 }))),
  -- 146
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 147
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 148
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e763")),
  -- 149
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 150
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e98e")),
  -- 151
  Kraken.Directive.label "L40e75f",
  -- 152
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 153
  Kraken.Directive.label "L40e763",
  -- 154
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 28 }))),
  -- 155
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 156
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 157
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e77f")),
  -- 158
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 159
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e9bb")),
  -- 160
  Kraken.Directive.label "L40e77b",
  -- 161
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 162
  Kraken.Directive.label "L40e77f",
  -- 163
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 32 }))),
  -- 164
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 165
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 166
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e79b")),
  -- 167
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 168
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e9e8")),
  -- 169
  Kraken.Directive.label "L40e797",
  -- 170
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 171
  Kraken.Directive.label "L40e79b",
  -- 172
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 36 }))),
  -- 173
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 174
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 175
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e7b7")),
  -- 176
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 177
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40ea15")),
  -- 178
  Kraken.Directive.label "L40e7b3",
  -- 179
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 180
  Kraken.Directive.label "L40e7b7",
  -- 181
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 40 }))),
  -- 182
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 183
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 184
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e7d3")),
  -- 185
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 186
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40ea42")),
  -- 187
  Kraken.Directive.label "L40e7cf",
  -- 188
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 189
  Kraken.Directive.label "L40e7d3",
  -- 190
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 44 }))),
  -- 191
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 192
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 193
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e7ef")),
  -- 194
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 195
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40ea6f")),
  -- 196
  Kraken.Directive.label "L40e7eb",
  -- 197
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 198
  Kraken.Directive.label "L40e7ef",
  -- 199
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 48 }))),
  -- 200
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 201
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 202
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e80b")),
  -- 203
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 204
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40ea9c")),
  -- 205
  Kraken.Directive.label "L40e807",
  -- 206
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 207
  Kraken.Directive.label "L40e80b",
  -- 208
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 52 }))),
  -- 209
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 210
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 211
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e827")),
  -- 212
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 213
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40eac9")),
  -- 214
  Kraken.Directive.label "L40e823",
  -- 215
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 216
  Kraken.Directive.label "L40e827",
  -- 217
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 56 }))),
  -- 218
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 219
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 220
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e843")),
  -- 221
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 222
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40eaf6")),
  -- 223
  Kraken.Directive.label "L40e83f",
  -- 224
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 225
  Kraken.Directive.label "L40e843",
  -- 226
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 60 }))),
  -- 227
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 228
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 229
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40e85f")),
  -- 230
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 231
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40eb23")),
  -- 232
  Kraken.Directive.label "L40e85b",
  -- 233
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 234
  Kraken.Directive.label "L40e85f",
  -- 235
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 64)))),
  -- 236
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 237
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40e6a0")),
  -- 238
  Kraken.Directive.label "L40e86c",
  -- 239
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 240
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 241
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e585")),
  -- 242
  Kraken.Directive.word 5 (ConstExpr.int64 0),
  -- 243
  Kraken.Directive.label "L40e880",
  -- 244
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 245
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 246
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 247
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 248
  Kraken.Directive.label "L40e892",
  -- 249
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 250
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 251
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 252
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 253
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e892")),
  -- 254
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e6b7") (ConstExpr.after_current_instruction))))),
  -- 255
  Kraken.Directive.label "L40e8ad",
  -- 256
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 257
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 258
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 259
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 260
  Kraken.Directive.label "L40e8bf",
  -- 261
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 262
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 263
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 264
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 265
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e8bf")),
  -- 266
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e6d3") (ConstExpr.after_current_instruction))))),
  -- 267
  Kraken.Directive.label "L40e8da",
  -- 268
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 269
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 270
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 271
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 272
  Kraken.Directive.label "L40e8ec",
  -- 273
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 274
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 275
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 276
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 277
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e8ec")),
  -- 278
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e6ef") (ConstExpr.after_current_instruction))))),
  -- 279
  Kraken.Directive.label "L40e907",
  -- 280
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 281
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 282
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 283
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 284
  Kraken.Directive.label "L40e919",
  -- 285
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 286
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 287
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 288
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 289
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e919")),
  -- 290
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e70b") (ConstExpr.after_current_instruction))))),
  -- 291
  Kraken.Directive.label "L40e934",
  -- 292
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 293
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 294
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 295
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 296
  Kraken.Directive.label "L40e946",
  -- 297
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 298
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 299
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 300
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 301
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e946")),
  -- 302
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e727") (ConstExpr.after_current_instruction))))),
  -- 303
  Kraken.Directive.label "L40e961",
  -- 304
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 305
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 306
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 307
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 308
  Kraken.Directive.label "L40e973",
  -- 309
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 310
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 311
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 312
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 313
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e973")),
  -- 314
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e743") (ConstExpr.after_current_instruction))))),
  -- 315
  Kraken.Directive.label "L40e98e",
  -- 316
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 317
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 318
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 319
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 320
  Kraken.Directive.label "L40e9a0",
  -- 321
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 322
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 323
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 324
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 325
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e9a0")),
  -- 326
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e75f") (ConstExpr.after_current_instruction))))),
  -- 327
  Kraken.Directive.label "L40e9bb",
  -- 328
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 329
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 330
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 331
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 332
  Kraken.Directive.label "L40e9cd",
  -- 333
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 334
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 335
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 336
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 337
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e9cd")),
  -- 338
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e77b") (ConstExpr.after_current_instruction))))),
  -- 339
  Kraken.Directive.label "L40e9e8",
  -- 340
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 341
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 342
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 343
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 344
  Kraken.Directive.label "L40e9fa",
  -- 345
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 346
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 347
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 348
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 349
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40e9fa")),
  -- 350
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e797") (ConstExpr.after_current_instruction))))),
  -- 351
  Kraken.Directive.label "L40ea15",
  -- 352
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 353
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 354
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 355
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 356
  Kraken.Directive.label "L40ea27",
  -- 357
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 358
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 359
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 360
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 361
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40ea27")),
  -- 362
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e7b3") (ConstExpr.after_current_instruction))))),
  -- 363
  Kraken.Directive.label "L40ea42",
  -- 364
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 365
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 366
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 367
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 368
  Kraken.Directive.label "L40ea54",
  -- 369
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 370
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 371
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 372
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 373
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40ea54")),
  -- 374
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e7cf") (ConstExpr.after_current_instruction))))),
  -- 375
  Kraken.Directive.label "L40ea6f",
  -- 376
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 377
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 378
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 379
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 380
  Kraken.Directive.label "L40ea81",
  -- 381
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 382
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 383
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 384
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 385
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40ea81")),
  -- 386
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e7eb") (ConstExpr.after_current_instruction))))),
  -- 387
  Kraken.Directive.label "L40ea9c",
  -- 388
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 389
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 390
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 391
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 392
  Kraken.Directive.label "L40eaae",
  -- 393
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 394
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 395
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 396
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 397
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40eaae")),
  -- 398
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e807") (ConstExpr.after_current_instruction))))),
  -- 399
  Kraken.Directive.label "L40eac9",
  -- 400
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 401
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 402
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 403
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 404
  Kraken.Directive.label "L40eadb",
  -- 405
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 406
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 407
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 408
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 409
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40eadb")),
  -- 410
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e823") (ConstExpr.after_current_instruction))))),
  -- 411
  Kraken.Directive.label "L40eaf6",
  -- 412
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 413
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 414
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 415
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 416
  Kraken.Directive.label "L40eb08",
  -- 417
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 418
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 419
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 420
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 421
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40eb08")),
  -- 422
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e83f") (ConstExpr.after_current_instruction))))),
  -- 423
  Kraken.Directive.label "L40eb23",
  -- 424
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 425
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 426
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 427
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 428
  Kraken.Directive.label "L40eb35",
  -- 429
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 430
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 431
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 432
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 433
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40eb35")),
  -- 434
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40e85b") (ConstExpr.after_current_instruction)))))]

/-- The sizes of `ntcProg`'s directives in the n16 ELF. -/
def ntcSizes : List Nat :=
  [5, 0, 4, 5, 4, 5, 4, 3, 6, 5, 7, 4, 4, 4, 3, 6, 3, 2, 3, 2, 3, 2, 3, 2, 4, 5, 0, 4, 5, 0, 3, 2, 4, 5, 0, 4, 5, 0, 3, 2, 3, 2, 4, 5, 0, 4, 5, 0, 3, 2, 4, 5, 0, 4, 5, 0, 3, 2, 3, 2, 3, 2, 4, 5, 0, 4, 5, 0, 3, 2, 4, 5, 0, 4, 5, 0, 3, 2, 3, 2, 4, 5, 0, 4, 5, 0, 4, 5, 11, 3, 0, 3, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 4, 3, 2, 5, 6, 0, 4, 0, 4, 3, 6, 0, 4, 5, 6, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5, 0, 5, 5, 4, 4, 0, 4, 4, 7, 5, 2, 5]

end Track4.Sp.Fn.T3NtCount4
