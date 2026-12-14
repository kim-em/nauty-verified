import Kraken.X64.Syntax

set_option maxRecDepth 10000

namespace Track3.SpNvWrite

/-- `chunk076` of the iteration-3 sparse image (`t3s_nv_write`, [0x40dc00, 0x40dce0)) as a literal
program; generated from `chunk076_expected` (`Track4/Sparse/Code09.lean`). -/
def nwProg : Program := [
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := none, disp := ConstExpr.int64 4342112 })))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.imm (ConstExpr.int64 65512)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.a) "L40dcdb")),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.imm (ConstExpr.int64 99999999)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.a) "L40dcdb")),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 3518437209)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul none (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 45)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul (some (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 10000)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 32)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul (some (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 10486)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 20)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 545460846719)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul (some (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 100)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 16)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul (some (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))) (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.imm (ConstExpr.int64 103)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 10)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 4222189076152335)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.imul (some (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 10)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 8)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.bts (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 60)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.neg (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.bsr (Reg.low (Reg64.rcx) (Width.W64)) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 56)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 3472328296227680304)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))) (ShiftCountExpr.cl))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 4342144 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 8 })),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W8) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 4342144 }) (Operand.imm (ConstExpr.int64 10)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := none, idx := none, disp := ConstExpr.int64 4342112 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret)),
  Kraken.Directive.label "L40dcdb",
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.int64 (-51408)))))]

end Track3.SpNvWrite
