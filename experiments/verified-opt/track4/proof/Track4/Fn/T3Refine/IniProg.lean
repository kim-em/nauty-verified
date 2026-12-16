import Kraken.X64.Syntax

set_option maxRecDepth 10000

namespace Track3.Refine

/-- `chunk084` (t3_ini) as a literal program. -/
def t3iniProg : Program := [
  (Kraken.Directive.label "L40b940"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 4 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b978"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b973"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 4 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b970"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b96d"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 12 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b96a"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b940") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.label "L40b96a"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  (Kraken.Directive.label "L40b96d"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  (Kraken.Directive.label "L40b970"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  (Kraken.Directive.label "L40b973"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.int64 (-8169)))))),
  (Kraken.Directive.label "L40b978"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L40b989"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L40b973"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.inc (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40b978") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.label "L40b989"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.int64 (-8151))))))
]

end Track3.Refine
