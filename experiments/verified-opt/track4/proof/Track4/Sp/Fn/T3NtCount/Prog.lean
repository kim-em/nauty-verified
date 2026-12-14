import Kraken.X64.Syntax

set_option maxRecDepth 10000

/-!
# `t3s_ntcount` (sparse F, NT A2): the slice as a literal program

The tail of the merged `chunk060` of the A2 sparse ELF (sha256 `6d8178f5...`), from
`L40dd80` (`t3s_ntcount`, entered by `refine_sg`'s retargeted `jg` at `0x40b255`) to the chunk's
end `0x40de5c`; generated from `chunk060_expected` (gen_dense) by `mkprog.py`. The exit
`jmp 0x40b25b` (directive 45) is replaced by a trap `.word 5 (.int64 0)`: same size, no labels,
never steppable. Directive indices: 0 entry, 2 `.Ln_out`, 19 `.Ln_in`, 26 `.Ln_h0`, 28 `.Ln_s1`,
35 `.Ln_h1`, 37 `.Ln_s2`, 41 `.Ln_next`, 45 the trap, 46 `.Ln_t0`, 51 `.Ln_z0`, 58 `.Ln_t1`,
63 `.Ln_z1`.
-/

namespace Track4.Sp.Fn.T3NtCount

/-- `t3s_ntcount` with its exit `jmp` trapped. -/
def ntProg : Program := [
  -- 0 0x40dd80
  Kraken.Directive.label "L40dd80",
  -- 1 0x40dd80
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 16 })))),
  -- 2 0x40dd85
  Kraken.Directive.label "L40dd85",
  -- 3 0x40dd85
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  -- 4 0x40dd89
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 80 })))),
  -- 5 0x40dd8e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 })))),
  -- 6 0x40dd92
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 88 })))),
  -- 7 0x40dd97
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 8 0x40dd9b
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  -- 9 0x40dd9e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40ddf8")),
  -- 10 0x40dda0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 104 })))),
  -- 11 0x40dda5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W8) (Operation.test (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W8))) (Operand.imm (ConstExpr.int64 1)))),
  -- 12 0x40dda9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rdx)), idx := some { reg := Reg64.rbp, scale := Width.W8 }, disp := ConstExpr.int64 0 })),
  -- 13 0x40ddad
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 14 0x40ddb1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rcx)), idx := some { reg := Reg64.rbp, scale := Width.W32 }, disp := ConstExpr.int64 0 })),
  -- 15 0x40ddb5
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40ddc0")),
  -- 16 0x40ddb7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 17 0x40ddbb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ddd7") (ConstExpr.after_current_instruction))))),
  -- 18 0x40ddbd
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3)),
  -- 19 0x40ddc0
  Kraken.Directive.label "L40ddc0",
  -- 20 0x40ddc0
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 0 }))),
  -- 21 0x40ddc3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 22 0x40ddc7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 23 0x40ddca
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40ddd7")),
  -- 24 0x40ddcc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 25 0x40ddd1
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40de08")),
  -- 26 0x40ddd3
  Kraken.Directive.label "L40ddd3",
  -- 27 0x40ddd3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 28 0x40ddd7
  Kraken.Directive.label "L40ddd7",
  -- 29 0x40ddd7
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdx)), idx := none, disp := ConstExpr.int64 4 }))),
  -- 30 0x40dddb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 31 0x40dddf
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 32 0x40dde2
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L40ddef")),
  -- 33 0x40dde4
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 34 0x40dde9
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40de32")),
  -- 35 0x40ddeb
  Kraken.Directive.label "L40ddeb",
  -- 36 0x40ddeb
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 1)))),
  -- 37 0x40ddef
  Kraken.Directive.label "L40ddef",
  -- 38 0x40ddef
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 8)))),
  -- 39 0x40ddf3
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  -- 40 0x40ddf6
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40ddc0")),
  -- 41 0x40ddf8
  Kraken.Directive.label "L40ddf8",
  -- 42 0x40ddf8
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 4)))),
  -- 43 0x40ddfc
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 44 0x40de01
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40dd85")),
  -- 45 0x40de03 TRAP (was `jmp 0x40b25b`, 5 bytes)
  Kraken.Directive.word 5 (ConstExpr.int64 0),
  -- 46 0x40de08
  Kraken.Directive.label "L40de08",
  -- 47 0x40de08
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 48 0x40de0d
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 49 0x40de12
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 50 0x40de16
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 51 0x40de1a
  Kraken.Directive.label "L40de1a",
  -- 52 0x40de1a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 53 0x40de1e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 54 0x40de22
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 55 0x40de29
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 56 0x40de2e
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40de1a")),
  -- 57 0x40de30
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ddd3") (ConstExpr.after_current_instruction))))),
  -- 58 0x40de32
  Kraken.Directive.label "L40de32",
  -- 59 0x40de32
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rcx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W16)))))),
  -- 60 0x40de37
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 24 })))),
  -- 61 0x40de3c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32)))))),
  -- 62 0x40de40
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 63 0x40de44
  Kraken.Directive.label "L40de44",
  -- 64 0x40de44
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  -- 65 0x40de48
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  -- 66 0x40de4c
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rsi, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.imm (ConstExpr.int64 0)))),
  -- 67 0x40de53
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r12)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W32)))))),
  -- 68 0x40de58
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40de44")),
  -- 69 0x40de5a
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40ddeb") (ConstExpr.after_current_instruction)))))]

end Track4.Sp.Fn.T3NtCount
