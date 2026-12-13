import Track4.Sp.Fn.Shortprune
import Track4.Sp.Lib.Nauty
import Track4.Sparse.Program
import Track4.Sparse.All
import Track4.Contract
import NautyVerified.Spec.Setwords
import HexGraphIso.Nauty.Search.State
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `longprune`

`longprune(tcell, fix, bottom, top, m)` (nauty.c): for each pair `(fix', mcr)` of `m`-word sets
stored consecutively from `bottom` to `top`, if `fix ⊆ fix'` then `tcell &= mcr`. gcc tests the
subset word by word, then and-s `mcr` into `tcell` two words per `movdqu`/`pand`/`movups` (with a
scalar last word when `m` is odd) unless `tcell == mcr + 1` or `m ≤ 2`, when it uses a scalar
loop. The result is HexGraphIso's `longprune`.
-/

open Kraken (Layout WellFormedLayout require_access)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Dense

/-- `longprune`, decoded from the sparse ELF (chunk 36). -/
def longpruneProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nc) "L4063e5"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r13) (Width.W64)) { base := none, idx := some { reg := Reg64.r12, scale := Width.W64 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 4))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rax) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r13)), idx := none, disp := ConstExpr.int64 8 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-32) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.shr (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.r14) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 (-1) }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 4294967294))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-20) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r8)), idx := none, disp := ConstExpr.int64 (-1) }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 4))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-24) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r9) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 2 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-16) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rbp) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.r15, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 5))),
  (Kraken.Directive.label "L406310"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r10) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r13)), idx := some { reg := Reg64.rdi, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.test (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L406333"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L406342") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 7))),
  (Kraken.Directive.label "L406328"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L406358"))),
  (Kraken.Directive.label "L406333"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 (-8) }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.not (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 (-8) }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L406328"))),
  (Kraken.Directive.label "L406342"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.a) "L406310"))),
  (Kraken.Directive.label "L40634a"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 3))),
  (Kraken.Directive.label "L406358"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L406342"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-32) }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r11) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L4063b3"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-24) }) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.be) "L4063b3"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 7))),
  (Kraken.Directive.label "L406378"),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movdqu (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm0))) (AvxRegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rdx, scale := Width.W8 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movdqu (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm1))) (AvxRegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rdx, scale := Width.W8 }, disp := ConstExpr.int64 0 })))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.pand (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm0))) (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm1)))))),
  (Kraken.Directive.instr (Instr.avx (Width.W64) (AvxWidth.W128) (AvxOperation.movups (AvxRegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rdx, scale := Width.W8 }, disp := ConstExpr.int64 0 }) (AvxRegOrMem.avx (AvxReg.xmm (RegMm.mm0)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 16))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L406378"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-20) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) "L406342"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.r15, scale := Width.W8 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.a) "L406310"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40634a") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.label "L4063b3"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 (-16) }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 8))),
  (Kraken.Directive.label "L4063c0"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r10)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.and (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r11)), idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L4063c0"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.a) "L406310"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L40634a") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.label "L4063e5"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 10)))]

namespace Long

open NautyVerified.Spec (SetRep setRep_subset setRep_inter)
open Hex.GraphIso.Nauty (VSet)

/-! ## The pure specification

`PairsAt`, `pruneStep` and `longprune_eq` are NautyVerified's (`Proofs/Prune/Long.lean`), copied
here (with the setwords as `BitVec 64`) because that module depends on CompCert. -/

/-- The pairs `L`, each `M` words of `fix` then `M` words of `mcr`, from word `o` of `ww`. -/
def PairsAt {n : Nat} (ww : Nat → BitVec 64) (M : Nat) : Nat → List (VSet n × VSet n) → Prop
  | _, [] => True
  | o, (fx, mc) :: L => SetRep (fun w => ww (o + w)) M fx ∧
      SetRep (fun w => ww (o + M + w)) M mc ∧ PairsAt ww M (o + M + M) L

/-- One step of `longprune`. -/
def pruneStep {n : Nat} (F : VSet n) (T : VSet n) (p : VSet n × VSet n) : VSet n :=
  if F.subset p.1 then T.inter p.2 else T

theorem longprune_eq {n : Nat} (T F : VSet n) (L : List (VSet n × VSet n)) :
    Hex.GraphIso.Nauty.longprune T F L.toArray = L.foldl (pruneStep F) T := by
  rw [Hex.GraphIso.Nauty.longprune, List.foldl_toArray]
  rfl

/-- The `fix` words `wf` are covered by the pair's `fix` at word `o` of `ww`. -/
abbrev Sub (wf ww : Nat → BitVec 64) (M o : Nat) : Prop := ∀ i < M, wf i &&& ~~~ ww (o + i) = 0

/-- One step, on words: the pair at word `o`. -/
def stepw (wf ww : Nat → BitVec 64) (M o : Nat) (wt : Nat → BitVec 64) : Nat → BitVec 64 :=
  if Sub wf ww M o then fun i => wt i &&& ww (o + M + i) else wt

/-- `K` steps, from the pair at word `o`. -/
def lpw (wf ww : Nat → BitVec 64) (M : Nat) : Nat → Nat → (Nat → BitVec 64) → Nat → BitVec 64
  | _, 0, wt => wt
  | o, K + 1, wt => lpw wf ww M (o + M + M) K (stepw wf ww M o wt)

theorem lpw_correct {n : Nat} {wf ww : Nat → BitVec 64} {M : Nat} {F : VSet n}
    (hF : SetRep wf M F) :
    ∀ (L : List (VSet n × VSet n)) (o : Nat) (wt : Nat → BitVec 64) (T : VSet n),
      PairsAt ww M o L → SetRep wt M T →
      SetRep (lpw wf ww M o L.length wt) M (L.foldl (pruneStep F) T)
  | [], _, _, _, _, hT => hT
  | (fx, mc) :: L, o, wt, T, ⟨hfx, hmc, hL⟩, hT => by
    rw [List.length_cons, lpw, List.foldl_cons]
    refine lpw_correct hF L _ _ _ hL ?_
    have hs := setRep_subset hF hfx
    unfold stepw pruneStep
    by_cases h : Sub wf ww M o
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h), ite_eq_left_of_eq_true _ _ (eq_true (hs.1 h))]
      exact setRep_inter hT hmc
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h),
        ite_eq_right_of_eq_false _ _ (eq_false (fun h' => h (hs.2 h')))]
      exact hT

/-! ## The frame

From the entry `rsp` `r`: the return address at `r`, the six saved registers (`rbx` first) at
`r - 48`, and gcc's red-zone copies below them: `8 m + 8` at `r - 80`, `m - 1` (4 bytes) at
`r - 72`, `m & ~1` (4 bytes) at `r - 68`, and `m - 1` (8 bytes) at `r - 64`. The eight 8-byte
cells from `r - 64` are `vs`: `m - 1`, an unused one, then `rbx`, `rbp`, `r12`, `r13`, `r14`,
`r15`. -/

theorem reserve80 (r : BitVec 64) :
    Reserve 80 r = Owned 8 (r - 80) ⋆ (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆ Owned 64 (r - 64))) := by
  rw [Reserve, show (80 : Nat) = 8 + (4 + (4 + 64)) from rfl, Owned.split 8 _ _ (by omega),
    Owned.split 4 _ _ (by omega), Owned.split 4 _ _ (by omega),
    show r - BitVec.ofNat 64 (8 + (4 + (4 + 64))) = r - 80 from rfl,
    show r - 80 + 8#64 = r - 72 by bv_omega, show r - 72 + 4#64 = r - 68 by bv_omega,
    show r - 68 + 4#64 = r - 64 by bv_omega]

/-- The caller's data: `tcell`, `fix`, the `K` pairs from `bot`, and the rest `R`. -/
abbrev Data (tc fp bot : BitVec 64) (wf ww : Nat → BitVec 64) (M K : Nat) (R : Mem 64 → Prop)
    (W : Nat → BitVec 64) : Mem 64 → Prop :=
  CellsAt 8 tc (words W) M ⋆ (CellsAt 8 fp (words wf) M ⋆ (CellsAt 8 bot (words ww) (2 * M * K) ⋆ R))

/-- The frame below the entry `rsp` `r`, the return address, and `Rest`. -/
def FrD (r : BitVec 64) (vs : Nat → Int) (a b c : Int) (ra : Int64) (Rest : Mem 64 → Prop) :
    Mem 64 → Prop :=
  CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆ (cell 8 (r - 80) c ⋆
    (RetCell ra r ⋆ Rest))))

/-- The caller's view at the entry, as the frame with unknown contents. -/
theorem entry_mem {m : Mem 64} {r : BitVec 64} {ra : Int64} {Rest : Mem 64 → Prop}
    (h : m =⋆ RetCell ra r ⋆ (Reserve 80 r ⋆ Rest)) :
    ∃ vs a b c, m =⋆ FrD r vs a b c ra Rest := by
  rw [reserve80] at h
  have e : (RetCell ra r ⋆ ((Owned 8 (r - 80) ⋆ (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆
      Owned 64 (r - 64)))) ⋆ Rest)) = (Owned (8 * 8) (r - 64) ⋆ (Owned 4 (r - 68) ⋆
      (Owned 4 (r - 72) ⋆ (Owned 8 (r - 80) ⋆ (RetCell ra r ⋆ Rest))))) := by ac_rfl
  rw [e] at h
  obtain ⟨m1, m2, hu, hd, h1, h2⟩ := h
  obtain ⟨vs, hvs⟩ := CellsAt.of_owned 8 (r - 64) 8 m1 (by omega) h1
  obtain ⟨m3, m4, hu3, hd3, h3, h4⟩ := h2
  obtain ⟨a, ha⟩ := cell_of_owned h3
  obtain ⟨m5, m6, hu5, hd5, h5, h6⟩ := h4
  obtain ⟨b, hb⟩ := cell_of_owned h5
  obtain ⟨m7, m8, hu7, hd7, h7, h8⟩ := h6
  obtain ⟨c, hc⟩ := cell_of_owned h7
  exact ⟨vs, a, b, c, m1, m2, hu, hd, hvs, m3, m4, hu3, hd3, ha, m5, m6, hu5, hd5, hb,
    m7, m8, hu7, hd7, hc, h8⟩

/-- Back to the caller's view at the return: the frame is the reservation again. -/
theorem ret_mem {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) :
    m =⋆ Owned 8 r ⋆ (Reserve 80 r ⋆ Rest) := by
  unfold FrD at h
  have h' : m =⋆ Owned (8 * 8) (r - 64) ⋆ (Owned 4 (r - 68) ⋆ (Owned 4 (r - 72) ⋆
      (Owned 8 (r - 80) ⋆ (Owned 8 r ⋆ Rest)))) :=
    sep_mono (fun m' h => CellsAt.owned 8 _ vs 8 m' (by omega) h) (fun _ h => sep_mono
      (fun _ h => owned_of_cell h) (fun _ h => sep_mono (fun _ h => owned_of_cell h)
      (fun _ h => sep_mono (fun _ h => owned_of_cell h) (fun _ h => sep_mono
      (fun _ h => ⟨_, Int.toBytes_length _ _, h⟩) (fun _ h => h) h) h) h) h) h
  rw [reserve80]
  have e : (Owned 8 r ⋆ ((Owned 8 (r - 80) ⋆ (Owned 4 (r - 72) ⋆ (Owned 4 (r - 68) ⋆
      Owned 64 (r - 64)))) ⋆ Rest)) = (Owned (8 * 8) (r - 64) ⋆ (Owned 4 (r - 68) ⋆
      (Owned 4 (r - 72) ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 r ⋆ Rest))))) := by ac_rfl
  rw [e]; exact h'

/-- `FrD` with a separated piece of its `Rest` pulled out. -/
theorem frD_pull (r : BitVec 64) (vs : Nat → Int) (a b c : Int) (ra : Int64) (X Y : Mem 64 → Prop) :
    FrD r vs a b c ra (X ⋆ Y) = X ⋆ FrD r vs a b c ra Y := by
  unfold FrD; ac_rfl

theorem slot_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) {i : Nat} (hi : i < 8) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (vs i)).At (cellAddr 8 (r - 64) i)) ⋆ F := by
  unfold FrD at h
  exact CellsAt.load h hi

theorem ret_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) :
    ∃ F, m =⋆ RetCell ra r ⋆ F := by
  unfold FrD at h
  refine ⟨CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆ (cell 8 (r - 80) c ⋆
    Rest))), ?_⟩
  have e : (RetCell ra r ⋆ (CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆
      (cell 8 (r - 80) c ⋆ Rest))))) = (CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆
      (cell 4 (r - 72) b ⋆ (cell 8 (r - 80) c ⋆ (RetCell ra r ⋆ Rest))))) := by ac_rfl
  rw [e]; exact h

theorem a_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 a).At (r - 68)) ⋆ F := by
  unfold FrD at h
  rw [sep_comm_l] at h
  exact ⟨_, h⟩

theorem b_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 4 b).At (r - 72)) ⋆ F := by
  unfold FrD at h
  refine ⟨CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆ (cell 8 (r - 80) c ⋆
    (RetCell ra r ⋆ Rest))), ?_⟩
  have e : (cell 4 (r - 72) b ⋆ (CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆
      (cell 8 (r - 80) c ⋆ (RetCell ra r ⋆ Rest))))) = (CellsAt 8 (r - 64) vs 8 ⋆
      (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆ (cell 8 (r - 80) c ⋆ (RetCell ra r ⋆ Rest))))) := by
    ac_rfl
  show (_ ⋆ _) m
  unfold cell at e h ⊢
  rw [e]; exact h

theorem c_load {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 c).At (r - 80)) ⋆ F := by
  unfold FrD at h
  refine ⟨CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆
    (RetCell ra r ⋆ Rest))), ?_⟩
  have e : (cell 8 (r - 80) c ⋆ (CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆
      (cell 4 (r - 72) b ⋆ (RetCell ra r ⋆ Rest))))) = (CellsAt 8 (r - 64) vs 8 ⋆
      (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆ (cell 8 (r - 80) c ⋆ (RetCell ra r ⋆ Rest))))) := by
    ac_rfl
  show (_ ⋆ _) m
  unfold cell at e h ⊢
  rw [e]; exact h

theorem sep_at_eq {m : Mem 64} {bs : List UInt8} {a a' : BitVec 64} {F : Mem 64 → Prop}
    (h : m =⋆ Eq (bs.At a) ⋆ F) (e : a = a') : m =⋆ Eq (bs.At a') ⋆ F := e ▸ h

theorem slot_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) {i : Nat} (hi : i < 8)
    {x : BitVec 64} (hx : x = cellAddr 8 (r - 64) i) (v : Int) :
    m.storeInt x 8 v =⋆ FrD r (upd vs i v) a b c ra Rest := by
  subst hx
  unfold FrD at h ⊢
  exact CellsAt.store h hi v

theorem a_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) {x : BitVec 64} (hx : x = r - 68)
    (v : Int) : m.storeInt x 4 v =⋆ FrD r vs v b c ra Rest := by
  subst hx
  unfold FrD at h ⊢
  rw [sep_comm_l] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ _ ⟨h, Int.toBytes_length _ _⟩ v

theorem b_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) {x : BitVec 64} (hx : x = r - 72)
    (v : Int) : m.storeInt x 4 v =⋆ FrD r vs a v c ra Rest := by
  subst hx
  unfold FrD at h ⊢
  have e : ∀ y : Int, (CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) y ⋆
      (cell 8 (r - 80) c ⋆ (RetCell ra r ⋆ Rest))))) = (cell 4 (r - 72) y ⋆ (CellsAt 8 (r - 64) vs 8 ⋆
      (cell 4 (r - 68) a ⋆ (cell 8 (r - 80) c ⋆ (RetCell ra r ⋆ Rest))))) := fun y => by ac_rfl
  rw [e] at h ⊢
  exact Mem.storeInt_sep _ 4 _ _ _ ⟨h, Int.toBytes_length _ _⟩ v

theorem c_store {m : Mem 64} {r : BitVec 64} {vs : Nat → Int} {a b c : Int} {ra : Int64}
    {Rest : Mem 64 → Prop} (h : m =⋆ FrD r vs a b c ra Rest) {x : BitVec 64} (hx : x = r - 80)
    (v : Int) : m.storeInt x 8 v =⋆ FrD r vs a b v ra Rest := by
  subst hx
  unfold FrD at h ⊢
  have e : ∀ y : Int, (CellsAt 8 (r - 64) vs 8 ⋆ (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆
      (cell 8 (r - 80) y ⋆ (RetCell ra r ⋆ Rest))))) = (cell 8 (r - 80) y ⋆ (CellsAt 8 (r - 64) vs 8 ⋆
      (cell 4 (r - 68) a ⋆ (cell 4 (r - 72) b ⋆ (RetCell ra r ⋆ Rest))))) := fun y => by ac_rfl
  rw [e] at h ⊢
  exact Mem.storeInt_sep _ 8 _ _ _ ⟨h, Int.toBytes_length _ _⟩ v

/-- The parameters of a call. -/
structure Args where
  t : MachineData
  ra : Int64
  R : Mem 64 → Prop
  tc : BitVec 64
  fp : BitVec 64
  bot : BitVec 64
  wf : Nat → BitVec 64
  ww : Nat → BitVec 64
  M : Nat
  K : Nat
  G : Nat → BitVec 64
  hM0 : 0 < M
  hM : M < 2 ^ 31
  hB : bot.toNat + 16 * M * K < 2 ^ 64

/-- The memory while the loop runs, with `tcell = W`. -/
abbrev LMem (A : Args) (vs : Nat → Int) (W : Nat → BitVec 64) : Mem 64 → Prop :=
  FrD A.t.regs.rsp.toBitVec vs ((2 * (A.M / 2) : Nat) : Int) ((A.M - 1 : Nat) : Int)
    ((8 * A.M + 8 : Nat) : Int) A.ra (Data A.tc A.fp A.bot A.wf A.ww A.M A.K A.R W)

/-- Returned to `ra` under the SysV convention (80 bytes of stack), with `tcell = G`. -/
def LDone (A : Args) (st : MachineState) : Prop :=
  st.pc = A.ra ∧ SysV.Ret 80 (Data A.tc A.fp A.bot A.wf A.ww A.M A.K A.R A.G) A.ra A.t st.data

/-- The saved registers and `m - 1` in the frame's cells. -/
def SlotsOk (A : Args) (vs : Nat → Int) : Prop :=
  vs 0 = ((A.M - 1 : Nat) : Int) ∧
  vs 2 = A.t.regs.rbx.toBitVec.toInt ∧ vs 3 = A.t.regs.rbp.toBitVec.toInt ∧
  vs 4 = A.t.regs.r12.toBitVec.toInt ∧ vs 5 = A.t.regs.r13.toBitVec.toInt ∧
  vs 6 = A.t.regs.r14.toBitVec.toInt ∧ vs 7 = A.t.regs.r15.toBitVec.toInt

/-- The registers fixed while the loop runs. -/
structure Regs (A : Args) (vs : Nat → Int) (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = A.t.regs.rsp.toBitVec - 48
  df : s.df = false
  r11 : s.regs.r11.toBitVec = A.tc
  rsi : s.regs.rsi.toBitVec = A.fp
  rbx : s.regs.rbx.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * A.K)
  r12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (16 * A.M)
  r13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (8 * A.M)
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 A.M
  r9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (A.M + 1)
  r14 : 2 ≤ A.M → s.regs.r14.toBitVec = BitVec.ofNat 64 (16 * (A.M / 2))
  r15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (8 * (2 * (A.M / 2)))
  rbp : s.regs.rbp.toBitVec = A.tc + BitVec.ofNat 64 (8 * (2 * (A.M / 2)))
  slots : SlotsOk A vs

theorem ofInt_toInt_bytes (x : UInt64) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 x.toBitVec.toInt))) = x := by
  rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]

/-- `cmp b, a; ja`: `b < a` unsigned. -/
theorem cond_a64 (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned) && !((a - b) == BitVec.zero 64)) =
      decide (b.toNat < a.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : b.toNat < a.toNat
  · have h1 : (a - b).unsigned = a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    have h2 : a - b ≠ 0#64 := by
      intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega
    simp [h1, h2, h, BitVec.zero]
  · simp only [h, decide_false, Bool.and_eq_false_iff, Bool.not_eq_false', bne_iff_ne, ne_eq,
      beq_iff_eq]
    by_cases he : a = b
    · right; subst he; simp [BitVec.zero]
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub]
      have : a.toNat ≠ b.toNat := fun h' => he (BitVec.eq_of_toNat_eq h')
      omega

/-- `cmp b, a; jnc`: `b ≤ a` unsigned. -/
theorem cond_nc64 (a b : BitVec 64) :
    (!((a - b).unsigned != a.unsigned - b.unsigned)) = decide (b.toNat ≤ a.toNat) := by
  have ha := a.isLt; have hb := b.isLt
  by_cases h : b.toNat ≤ a.toNat
  · have h1 : (a - b).unsigned = a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]
  · have h1 : (a - b).unsigned ≠ a.unsigned - b.unsigned := by
      simp only [BitVec.unsigned, BitVec.toNat_sub]; omega
    simp [h1, h]

/-- The address `bot + x`, without wrapping. -/
theorem toNat_add_ofNat (b : BitVec 64) {x : Nat} (h : b.toNat + x < 2 ^ 64) :
    (b + BitVec.ofNat 64 x).toNat = b.toNat + x := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat]; omega

theorem lpw_succ (wf ww : Nat → BitVec 64) (M o K : Nat) (W : Nat → BitVec 64) :
    lpw wf ww M o (K + 1) W = lpw wf ww M (o + M + M) K (stepw wf ww M o W) := rfl

open Prune (andUpto andUpto_succ andUpto_val andUpto_val' andUpto_pair ofNat_mul8 sep_pull3
  sep_pull4)

/-- The frame and the rest of the data, besides `tcell`. -/
abbrev LRest (A : Args) (vs : Nat → Int) : Mem 64 → Prop :=
  FrD A.t.regs.rsp.toBitVec vs ((2 * (A.M / 2) : Nat) : Int) ((A.M - 1 : Nat) : Int)
    ((8 * A.M + 8 : Nat) : Int) A.ra (CellsAt 8 A.fp (words A.wf) A.M ⋆
      (CellsAt 8 A.bot (words A.ww) (2 * A.M * A.K) ⋆ A.R))

theorem lmem_eq (A : Args) (vs : Nat → Int) (W : Nat → BitVec 64) :
    LMem A vs W = CellsAt 8 A.tc (words W) A.M ⋆ LRest A vs := by
  rw [LMem, Data, frD_pull]

/-- The `fix` words, out of the loop's memory. -/
theorem lmem_fix (A : Args) (vs : Nat → Int) (W : Nat → BitVec 64) :
    ∃ F, LMem A vs W = CellsAt 8 A.fp (words A.wf) A.M ⋆ F := by
  refine ⟨CellsAt 8 A.tc (words W) A.M ⋆ FrD A.t.regs.rsp.toBitVec vs ((2 * (A.M / 2) : Nat) : Int)
    ((A.M - 1 : Nat) : Int) ((8 * A.M + 8 : Nat) : Int) A.ra
    (CellsAt 8 A.bot (words A.ww) (2 * A.M * A.K) ⋆ A.R), ?_⟩
  rw [LMem, Data, frD_pull, frD_pull, sep_comm_l]

/-- The pairs, out of the loop's memory. -/
theorem lmem_pairs (A : Args) (vs : Nat → Int) (W : Nat → BitVec 64) :
    ∃ F, LMem A vs W = CellsAt 8 A.bot (words A.ww) (2 * A.M * A.K) ⋆ F := by
  refine ⟨CellsAt 8 A.tc (words W) A.M ⋆ (CellsAt 8 A.fp (words A.wf) A.M ⋆
    FrD A.t.regs.rsp.toBitVec vs ((2 * (A.M / 2) : Nat) : Int)
    ((A.M - 1 : Nat) : Int) ((8 * A.M + 8 : Nat) : Int) A.ra A.R), ?_⟩
  rw [LMem, Data, frD_pull, frD_pull, frD_pull, sep_pull3]

theorem lmem_congr (A : Args) (vs : Nat → Int) {W W' : Nat → BitVec 64}
    (h : ∀ i < A.M, W i = W' i) : LMem A vs W = LMem A vs W' := by
  rw [lmem_eq, lmem_eq, CellsAt.congr (ws := words W') (fun i hi => by simp only [words, h i hi])]

/-- A load of word `i` of `fix`. -/
theorem fix_load {A : Args} {vs : Nat → Int} {W : Nat → BitVec 64} {m : Mem 64}
    (h : m =⋆ LMem A vs W) {i : Nat} (hi : i < A.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words A.wf i)).At (cellAddr 8 A.fp i)) ⋆ F := by
  obtain ⟨F, hF⟩ := lmem_fix A vs W
  rw [hF] at h
  exact CellsAt.load h hi

/-- A load of word `i` of the pairs. -/
theorem pair_load {A : Args} {vs : Nat → Int} {W : Nat → BitVec 64} {m : Mem 64}
    (h : m =⋆ LMem A vs W) {i : Nat} (hi : i < 2 * A.M * A.K) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words A.ww i)).At (cellAddr 8 A.bot i)) ⋆ F := by
  obtain ⟨F, hF⟩ := lmem_pairs A vs W
  rw [hF] at h
  exact CellsAt.load h hi

/-- A load of word `i` of `tcell`. -/
theorem tc_load {A : Args} {vs : Nat → Int} {W : Nat → BitVec 64} {m : Mem 64}
    (h : m =⋆ LMem A vs W) {i : Nat} (hi : i < A.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words W i)).At (cellAddr 8 A.tc i)) ⋆ F := by
  rw [lmem_eq] at h
  exact CellsAt.load h hi

/-- A load of words `i`, `i + 1` of the pairs, as 16 bytes. -/
theorem pair_load2 {A : Args} {vs : Nat → Int} {W : Nat → BitVec 64} {m : Mem 64}
    (h : m =⋆ LMem A vs W) {i : Nat} (hi : i + 2 ≤ 2 * A.M * A.K) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words A.ww i) ++ Int.toBytes 8 (words A.ww (i + 1))).At
      (cellAddr 8 A.bot i)) ⋆ F := by
  obtain ⟨F, hF⟩ := lmem_pairs A vs W
  rw [hF, Prune.CellsAt.pair _ _ hi, sep_assoc] at h
  exact ⟨_, h⟩

/-- A load of words `i`, `i + 1` of `tcell`, as 16 bytes. -/
theorem tc_load2 {A : Args} {vs : Nat → Int} {W : Nat → BitVec 64} {m : Mem 64}
    (h : m =⋆ LMem A vs W) {i : Nat} (hi : i + 2 ≤ A.M) :
    ∃ F, m =⋆ Eq ((Int.toBytes 8 (words W i) ++ Int.toBytes 8 (words W (i + 1))).At
      (cellAddr 8 A.tc i)) ⋆ F := by
  rw [lmem_eq, Prune.CellsAt.pair _ _ hi, sep_assoc] at h
  exact ⟨_, h⟩

/-- `tcell[j] &= mc[j]`. -/
theorem inv_step {A : Args} {vs : Nat → Int} {W mc : Nat → BitVec 64} {m : Mem 64} {j : Nat}
    (h : m =⋆ LMem A vs (andUpto W mc j)) (hj : j < A.M) :
    m.storeInt (cellAddr 8 A.tc j) 8 (W j &&& mc j).toInt =⋆ LMem A vs (andUpto W mc (j + 1)) := by
  rw [lmem_eq] at h ⊢
  rw [← andUpto_succ]
  exact CellsAt.store h hj _

/-- `tcell[i], tcell[i + 1] &= mc[i], mc[i + 1]`. -/
theorem inv_pair {A : Args} {vs : Nat → Int} {W mc : Nat → BitVec 64} {m : Mem 64} {i : Nat}
    (h : m =⋆ LMem A vs (andUpto W mc i)) (hi : i + 2 ≤ A.M) :
    m.storeInt (cellAddr 8 A.tc i) 16 ((W (i + 1) &&& mc (i + 1)) ++ (W i &&& mc i)).toInt =⋆
      LMem A vs (andUpto W mc (i + 2)) := by
  rw [lmem_eq] at h ⊢
  rw [← andUpto_pair]
  exact Prune.CellsAt.store_pair h hi _ _

/-- The `mcr` of pair `k`. -/
abbrev mcr (A : Args) (k : Nat) : Nat → BitVec 64 := fun i => A.ww (2 * A.M * k + A.M + i)

/-- All of `mcr` and-ed in: the step of a pair whose `fix` covers `fix`. -/
theorem copy_done {A : Args} {vs : Nat → Int} {W : Nat → BitVec 64} {m : Mem 64} {k : Nat}
    (hk : k < A.K) (hS : Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G)
    (h : m =⋆ LMem A vs (andUpto W (mcr A k) A.M)) :
    (m =⋆ LMem A vs (stepw A.wf A.ww A.M (2 * A.M * k) W)) ∧
      lpw A.wf A.ww A.M (2 * A.M * (k + 1)) (A.K - (k + 1))
        (stepw A.wf A.ww A.M (2 * A.M * k) W) = A.G := by
  constructor
  · rw [lmem_congr A vs (W' := andUpto W (mcr A k) A.M)]
    · exact h
    · intro i hi
      simp only [stepw, andUpto, hi, ↓reduceIte, ite_eq_left_of_eq_true _ _ (eq_true hS)]
  · rw [show A.K - k = A.K - (k + 1) + 1 by omega, lpw_succ] at hG
    rw [show 2 * A.M * (k + 1) = 2 * A.M * k + A.M + A.M by rw [Nat.mul_succ]; omega]
    exact hG

/-- A pair whose `fix` does not cover `fix`: no change. -/
theorem skip_done {A : Args} {W : Nat → BitVec 64} {k : Nat}
    (hk : k < A.K) (hS : ¬ Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G) :
    lpw A.wf A.ww A.M (2 * A.M * (k + 1)) (A.K - (k + 1)) W = A.G := by
  rw [show A.K - k = A.K - (k + 1) + 1 by omega, lpw_succ, stepw,
    ite_eq_right_of_eq_false _ _ (eq_false hS)] at hG
  rw [show 2 * A.M * (k + 1) = 2 * A.M * k + A.M + A.M by rw [Nat.mul_succ]; omega]
  exact hG

theorem idx8 (a : BitVec 64) (o j : Nat) :
    cellAddr 8 a o + BitVec.ofNat 64 j * 8#64 = cellAddr 8 a (o + j) := by
  rw [ofNat_mul8, ← cellAddr_add]; rfl

theorem addr_idx8 (a x : BitVec 64) (j : Nat) (hx : x = BitVec.ofNat 64 j) :
    a + BitVec.ofInt 64 (x.toInt * ((8 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      cellAddr 8 a j := by
  subst hx
  rw [Prune.ofInt_toInt_mul, Prune.mul_scale8, Prune.ofInt_disp_zero, BitVec.add_zero, ofNat_mul8]; rfl

theorem addr_idx1 (a x : BitVec 64) (j : Nat) (hx : x = BitVec.ofNat 64 (16 * j)) :
    a + BitVec.ofInt 64 (x.toInt * ((1 : Nat) : Int)) + BitVec.ofInt 64 (Int64.toInt 0) =
      cellAddr 8 a (2 * j) := by
  subst hx
  rw [Prune.ofInt_toInt_mul, Prune.mul_scale1, Prune.ofInt_disp_zero, BitVec.add_zero, cellAddr,
    show 8 * (2 * j) = 16 * j by omega]

theorem dispm8 : BitVec.ofInt 64 (Int64.toInt (-8)) = 0#64 - 8#64 := by decide
theorem dispm16 : BitVec.ofInt 64 (Int64.toInt (-16)) = 0#64 - 16#64 := by decide
theorem dispm20 : BitVec.ofInt 64 (Int64.toInt (-20)) = 0#64 - 20#64 := by decide
theorem dispm24 : BitVec.ofInt 64 (Int64.toInt (-24)) = 0#64 - 24#64 := by decide
theorem dispm32 : BitVec.ofInt 64 (Int64.toInt (-32)) = 0#64 - 32#64 := by decide

theorem idx16 (a : BitVec 64) (o j : Nat) :
    cellAddr 8 a o + BitVec.ofNat 64 (16 * j) = cellAddr 8 a (o + 2 * j) := by
  rw [← cellAddr_add]
  show _ = cellAddr 8 a o + BitVec.ofNat 64 (8 * (2 * j))
  rw [show 8 * (2 * j) = 16 * j by omega]

theorem idx16z (a : BitVec 64) (j : Nat) : a + BitVec.ofNat 64 (16 * j) = cellAddr 8 a (2 * j) := by
  show _ = a + BitVec.ofNat 64 (8 * (2 * j))
  rw [show 8 * (2 * j) = 16 * j by omega]

/-- The condition of `cmp $k, %x; jbe` (carry or zero): `x ≤ k`, unsigned. -/
theorem jbe_cond32 (x : BitVec 32) (k : Nat) (hk : k < 2 ^ 32) :
    ((x - BitVec.ofNat 32 k).unsigned != x.unsigned - (BitVec.ofNat 32 k).unsigned ||
      x - BitVec.ofNat 32 k == BitVec.zero 32) = decide (x.toNat ≤ k) := by
  have hx := x.isLt
  by_cases h : x.toNat ≤ k
  · simp only [h, decide_true, Bool.or_eq_true, bne_iff_ne, ne_eq, beq_iff_eq]
    by_cases he : x.toNat = k
    · right; apply BitVec.eq_of_toNat_eq; simp [BitVec.toNat_sub]; omega
    · left; simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
  · simp only [h, decide_false, Bool.or_eq_false_iff, bne_eq_false_iff_eq, beq_eq_false_iff_ne,
      ne_eq]
    refine ⟨?_, ?_⟩
    · simp only [BitVec.unsigned, BitVec.toNat_sub, BitVec.toNat_ofNat]; omega
    · intro he; have := congrArg BitVec.toNat he; simp [BitVec.toNat_sub] at this; omega

theorem addr_m8 (a : BitVec 64) (i : Nat) :
    a + BitVec.ofNat 64 (i + 1) * 8#64 + BitVec.ofInt 64 (Int64.toInt (-8)) =
      a + BitVec.ofNat 64 (8 * i) := by
  rw [dispm8, ofNat_mul8, Nat.mul_succ, BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (8 * i) = x
  bv_omega

theorem disp8 : BitVec.ofInt 64 (Int64.toInt 8) = 8#64 := by decide

theorem and_even (M : Nat) (hM : M < 2^31) :
    BitVec.ofNat 32 M &&& 4294967294#32 = BitVec.ofNat 32 (2 * (M / 2)) := by
  have hb : ∀ (i : Nat) (h : i < 32), (4294967294#32)[i] = decide (0 < i) := by decide
  have e : ∀ x : BitVec 32, x &&& 4294967294#32 = (x >>> 1) <<< 1 := by
    intro x; ext i hi
    by_cases h0 : i = 0
    · subst h0; simp
    · simp [hb i hi, show 0 < i by omega, show ¬ i < 1 by omega,
        show 1 + (i - 1) = i by omega, BitVec.getLsbD_eq_getElem hi]
  rw [e]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ushiftRight, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (show M < 2^32 by omega), Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  omega

theorem sw64 {x : Nat} (h : x < 2^32) : BitVec.setWidth 64 (BitVec.ofNat 32 x) = BitVec.ofNat 64 x := by
  apply BitVec.eq_of_toNat_eq; simp; omega

theorem sw32 {x : Nat} : BitVec.setWidth 32 (BitVec.ofNat 64 x) = BitVec.ofNat 32 x := by
  apply BitVec.eq_of_toNat_eq; simp

theorem shr1 (M : Nat) (hM : M < 2^32) :
    (BitVec.ofNat 32 M).ushiftRight 1 = BitVec.ofNat 32 (M / 2) := by
  apply BitVec.eq_of_toNat_eq
  simp [Nat.shiftRight_eq_div_pow]; omega

theorem m1 (y : Nat) (hy : 1 ≤ y) :
    BitVec.ofNat 64 y + BitVec.ofInt 64 (Int64.toInt (-1)) = BitVec.ofNat 64 (y - 1) := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [e1, show y = (y - 1) + 1 by omega, BitVec.ofNat_add, show y - 1 + 1 - 1 = y - 1 by omega,
    BitVec.add_assoc, show (BitVec.ofNat 64 1) + -1#64 = 0#64 from rfl, BitVec.add_zero]

theorem shl4 (y : Nat) : BitVec.ofNat 64 y <<< 4 = BitVec.ofNat 64 (16 * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

/-- `r14` of the prologue: `16 ⌊m / 2⌋` once `m ≥ 2`. -/
theorem r14_val (M : Nat) (hM : M < 2^31) (h2 : 2 ≤ M) :
    (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64 ((BitVec.ofNat 32 M).ushiftRight 1) +
      BitVec.ofInt 64 (Int64.toInt (-1)))) + 1#64) <<< 4 = BitVec.ofNat 64 (16 * (M / 2)) := by
  rw [shr1 M (by omega), sw64 (by omega), m1 _ (by omega), sw32, sw64 (by omega),
    show (1#64) = BitVec.ofNat 64 1 from rfl, ← BitVec.ofNat_add, show M / 2 - 1 + 1 = M / 2 by omega,
    shl4]

theorem lea_m1 {M : Nat} (x : BitVec 64) (hx : x.setWidth 32 = BitVec.ofNat 32 M) (h : 0 < M) :
    BitVec.setWidth 32 (x + BitVec.ofInt 64 (Int64.toInt (-1))) = BitVec.ofNat 32 (M - 1) := by
  have e1 : BitVec.ofInt 64 (Int64.toInt (-1)) = -1#64 := rfl
  rw [e1, BitVec.setWidth_add _ _ (by omega), hx, show BitVec.setWidth 32 (-1#64) = -1#32 from rfl,
    show M = (M - 1) + 1 by omega, BitVec.ofNat_add, show M - 1 + 1 - 1 = M - 1 by omega,
    BitVec.add_assoc, show (BitVec.ofNat 32 1) + -1#32 = 0#32 from rfl, BitVec.add_zero]

theorem disp2 : BitVec.ofInt 64 (Int64.toInt 2) = 2#64 := by decide

theorem shl3 (y : Nat) : BitVec.ofNat 64 y <<< 3 = BitVec.ofNat 64 (8 * y) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.shiftLeft_eq]
  omega

theorem idx8z (a : BitVec 64) (j : Nat) : a + BitVec.ofNat 64 j * 8#64 = cellAddr 8 a j := by
  rw [ofNat_mul8]; rfl

section Blocks
variable [WellFormedLayout longpruneProg]

/-- `L4062fa`: the six `pop`s and `ret`. -/
theorem epi_spec (A : Args) (vs : Nat → Int) (s : MachineData) (hr : Regs A vs s)
    (hm : s.dmem =⋆ LMem A vs A.G) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 53⟩ := by
  have hrsp := hr.rsp
  have hdf := hr.df
  obtain ⟨-, e2, e3, e4, e5, e6, e7⟩ := hr.slots
  obtain ⟨F2, h2⟩ := slot_load hm (i := 2) (by omega)
  obtain ⟨F3, h3⟩ := slot_load hm (i := 3) (by omega)
  obtain ⟨F4, h4⟩ := slot_load hm (i := 4) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hm (i := 5) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hm (i := 6) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hm (i := 7) (by omega)
  obtain ⟨Fr, hrt⟩ := ret_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h2 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h3 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hrt (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, hdf, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ret_mem hm⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · rw [e2]; exact ofInt_toInt_bytes _
  · rw [e3]; exact ofInt_toInt_bytes _
  · rw [e4]; exact ofInt_toInt_bytes _
  · rw [e5]; exact ofInt_toInt_bytes _
  · rw [e6]; exact ofInt_toInt_bytes _
  · rw [e7]; exact ofInt_toInt_bytes _

/-- A continuation at the loop head `L4062c0` for the pair `k` (a definition, so that `kstep`
leaves it alone). -/
def Cont (A : Args) (vs : Nat → Int) (k : Nat) : Prop :=
  ∀ (s : MachineData) (W : Nat → BitVec 64), Regs A vs s →
    s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k) → k < A.K →
    (s.dmem =⋆ LMem A vs W) → lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G →
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 32⟩

/-- `L4062f2`: on to the next pair, or return. -/
theorem adv_spec (A : Args) (vs : Nat → Int) (k : Nat) (next : Cont A vs (k + 1))
    (s : MachineData) (W : Nat → BitVec 64) (hr : Regs A vs s)
    (hrdi : s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k)) (hk : k < A.K)
    (hm : s.dmem =⋆ LMem A vs W)
    (hG : lpw A.wf A.ww A.M (2 * A.M * (k + 1)) (A.K - (k + 1)) W = A.G) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 49⟩ := by
  sym => kstep 2; tactic =>
  rename_i v1 _ v2 _
  have hv1 : v1 = A.bot + BitVec.ofNat 64 (16 * A.M * (k + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdi, hr.r12]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  clear_value v1; subst hv1
  have hv2 : v2 = s.regs.rbx.toBitVec - (A.bot + BitVec.ofNat 64 (16 * A.M * (k + 1))) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq]
  clear_value v2; subst hv2
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [cond_a64, hr.rbx]
  have hB := A.hB
  have hMK : 16 * A.M * (k + 1) ≤ 16 * A.M * A.K := Nat.mul_le_mul_left _ hk
  rw [toNat_add_ofNat _ (by omega), toNat_add_ofNat _ (by omega)]
  by_cases hlt : k + 1 < A.K
  · have hc : A.bot.toNat + 16 * A.M * (k + 1) < A.bot.toNat + 16 * A.M * A.K := by
      have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 16 * A.M by have := A.hM0; omega)
      omega
    simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact next _ W { hr with } rfl hlt hm hG
  · have hc : ¬ A.bot.toNat + 16 * A.M * (k + 1) < A.bot.toNat + 16 * A.M * A.K := by
      have := Nat.mul_le_mul_left (16 * A.M) (show A.K ≤ k + 1 by omega); omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hK : A.K - (k + 1) = 0 := by omega
    rw [hK, lpw] at hG
    subst hG
    exact epi_spec A vs _ { hr with } hm

/-- After the scalar loop: on to the next pair, or return (as `adv_spec`). -/
theorem adv98_spec (A : Args) (vs : Nat → Int) (k : Nat) (next : Cont A vs (k + 1))
    (s : MachineData) (W : Nat → BitVec 64) (hr : Regs A vs s)
    (hrdi : s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k)) (hk : k < A.K)
    (hm : s.dmem =⋆ LMem A vs W)
    (hG : lpw A.wf A.ww A.M (2 * A.M * (k + 1)) (A.K - (k + 1)) W = A.G) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 98⟩ := by
  sym => kstep 2; tactic =>
  rename_i v1 _ v2 _
  have hv1 : v1 = A.bot + BitVec.ofNat 64 (16 * A.M * (k + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdi, hr.r12]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  clear_value v1; subst hv1
  have hv2 : v2 = s.regs.rbx.toBitVec - (A.bot + BitVec.ofNat 64 (16 * A.M * (k + 1))) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq]
  clear_value v2; subst hv2
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [cond_a64, hr.rbx]
  have hB := A.hB
  have hMK : 16 * A.M * (k + 1) ≤ 16 * A.M * A.K := Nat.mul_le_mul_left _ hk
  rw [toNat_add_ofNat _ (by omega), toNat_add_ofNat _ (by omega)]
  by_cases hlt : k + 1 < A.K
  · have hc : A.bot.toNat + 16 * A.M * (k + 1) < A.bot.toNat + 16 * A.M * A.K := by
      have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 16 * A.M by have := A.hM0; omega)
      omega
    simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact next _ W { hr with } rfl hlt hm hG
  · have hc : ¬ A.bot.toNat + 16 * A.M * (k + 1) < A.bot.toNat + 16 * A.M * A.K := by
      have := Nat.mul_le_mul_left (16 * A.M) (show A.K ≤ k + 1 by omega); omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    have hK : A.K - (k + 1) = 0 := by omega
    rw [hK, lpw] at hG
    subst hG
    exact epi_spec A vs _ { hr with } hm

/-- The scalar loop `L406370`, at word `j` of pair `k`'s `mcr`. -/
theorem scalar_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64) (hk : k < A.K)
    (hS : Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G) (next : Cont A vs (k + 1)) :
    ∀ (d j : Nat) (s : MachineData), A.M - j = d → j < A.M → Regs A vs s →
    s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k) →
    s.regs.r10.toBitVec = cellAddr 8 A.bot (2 * A.M * k + A.M) →
    s.regs.rcx.toBitVec = BitVec.ofNat 64 (A.M - 1) → s.regs.rdx.toBitVec = BitVec.ofNat 64 j →
    (s.dmem =⋆ LMem A vs (andUpto W (mcr A k) j)) →
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 91⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j s hd hj hr hrdi hr10 hrcx hrdx hm
  have hjK : 2 * A.M * k + A.M + j < 2 * A.M * A.K := by
    have := Nat.mul_le_mul_left (2 * A.M) (show k + 1 ≤ A.K by omega)
    rw [Nat.mul_succ] at this; omega
  obtain ⟨F2, h2⟩ := pair_load hm hjK
  obtain ⟨F1, h1⟩ := tc_load hm hj
  simp only [andUpto_val] at h1
  simp only [words] at h1 h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr10, hrdx, idx8]; exact h2
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr.r11, hrdx, idx8z]; exact h1
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [word_val]
  intro v
  sym =>
  kstep 0
  case h_mem => tactic =>
    paddr
    rw [hr.r11, hrdx, idx8z]; exact h1
  case h_len => exact Int.toBytes_length _ _
  kstep 3
  tactic =>
  rename_i vd _ vc _
  have hvd : vd = BitVec.ofNat 64 (j + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
    exact one_add_ofNat64 j
  clear_value vd; subst hvd
  have hvc : vc = BitVec.ofNat 64 j - BitVec.ofNat 64 (A.M - 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx, hrcx]
  clear_value vc; subst hvc
  sym => kstep 1; tactic =>
  simp only [cond_z64]
  have hm' := inv_step hm hj
  have hadr : s.regs.r11.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * ((8 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 A.tc j := by
    rw [addr_idx8 _ _ j hrdx, hr.r11]
  rw [← hadr] at hm'
  have hM := A.hM
  by_cases hlast : j + 1 = A.M
  · have hc : BitVec.ofNat 64 j = BitVec.ofNat 64 (A.M - 1) := by rw [← hlast]; rfl
    simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [hlast] at hm'
    obtain ⟨hm2, hG2⟩ := copy_done hk hS hG hm'
    exact adv98_spec A vs k next _ _ { hr with } hrdi hk hm2 hG2
  · have hc : BitVec.ofNat 64 j ≠ BitVec.ofNat 64 (A.M - 1) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ih (A.M - (j + 1)) (by omega) (j + 1) _ rfl (by omega) { hr with } hrdi hr10 hrcx rfl hm'

/-- `L406363: mov -16(%rsp), %rcx`, entering the scalar loop. -/
theorem scalar_entry_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64)
    (hk : k < A.K) (hS : Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G) (next : Cont A vs (k + 1))
    (s : MachineData) (hr : Regs A vs s)
    (hrdi : s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 A.bot (2 * A.M * k + A.M))
    (hrdx : s.regs.rdx.toBitVec = 0#64) (hm : s.dmem =⋆ LMem A vs W) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 88⟩ := by
  have hrsp := hr.rsp
  obtain ⟨F0, h0⟩ := slot_load hm (i := 0) (by omega)
  rw [hr.slots.1] at h0
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h0 (by simp (config := { zetaDelta := true }) only [cellAddr,
      Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm16, Prune.ofInt_zero64]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl, BitVec.ofInt_natCast]
  refine scalar_spec A vs k W hk hS hG next A.M 0 _ (by omega) A.hM0 { hr with } hrdi hr10 ?_ hrdx ?_
  · simp
  · rw [Prune.andUpto_zero]; exact hm

/-- `m` odd: the last word of `mcr`, then on to the next pair. -/
theorem tail_odd_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64)
    (hk : k < A.K) (hS : Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G) (next : Cont A vs (k + 1))
    (s : MachineData) (hr : Regs A vs s)
    (hrdi : s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 A.bot (2 * A.M * k + A.M)) (hev : ¬ A.M % 2 = 0)
    (hm : s.dmem =⋆ LMem A vs (andUpto W (mcr A k) (2 * (A.M / 2)))) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 82⟩ := by
  have hM := A.hM
  have hj : 2 * (A.M / 2) < A.M := by omega
  have hj1 : 2 * (A.M / 2) + 1 = A.M := by omega
  have hjK : 2 * A.M * k + A.M + 2 * (A.M / 2) < 2 * A.M * A.K := by
    have := Nat.mul_le_mul_left (2 * A.M) (show k + 1 ≤ A.K by omega)
    rw [Nat.mul_succ] at this; omega
  obtain ⟨F2, h2⟩ := pair_load hm hjK
  obtain ⟨F1, h1⟩ := tc_load hm hj
  simp only [andUpto_val] at h1
  simp only [words] at h1 h2
  sym => kstep 1; tactic =>
  rename_i v1 _
  have hv1 : v1 = A.bot + BitVec.ofNat 64 (16 * A.M * (k + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdi, hr.r12]
    rw [BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.mul_succ]
  clear_value v1; subst hv1
  sym =>
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr10, hr.r15, ← ofNat_mul8, idx8]; exact h2
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr.rbp]; exact h1
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  simp only [word_val]
  intro v
  sym =>
  kstep 0
  case h_mem => tactic =>
    paddr
    rw [hr.rbp]; exact h1
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  tactic =>
  rename_i vc _
  have hvc : vc = s.regs.rbx.toBitVec - (A.bot + BitVec.ofNat 64 (16 * A.M * (k + 1))) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq]
  clear_value vc; subst hvc
  have hm' := inv_step hm hj
  have hadr : s.regs.rbp.toBitVec + BitVec.ofInt 64 (Int64.toInt 0) =
      cellAddr 8 A.tc (2 * (A.M / 2)) := by
    rw [Prune.ofInt_disp_zero, BitVec.add_zero, hr.rbp]; rfl
  rw [← hadr] at hm'
  have e : andUpto W (mcr A k) (2 * (A.M / 2) + 1) = andUpto W (mcr A k) A.M := by rw [hj1]
  rw [e] at hm'
  obtain ⟨hm2, hG2⟩ := copy_done hk hS hG hm'
  clear hm h1 h2 e hadr
  sym => kstep 1; tactic =>
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq]
  rw [cond_a64, hr.rbx]
  have hB := A.hB
  have hMK : 16 * A.M * (k + 1) ≤ 16 * A.M * A.K := Nat.mul_le_mul_left _ hk
  rw [toNat_add_ofNat _ (by omega), toNat_add_ofNat _ (by omega)]
  by_cases hlt : k + 1 < A.K
  · have hc : A.bot.toNat + 16 * A.M * (k + 1) < A.bot.toNat + 16 * A.M * A.K := by
      have := Nat.mul_lt_mul_of_pos_left hlt (show 0 < 16 * A.M by have := A.hM0; omega)
      omega
    simp only [hc, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact next _ _ { hr with } rfl hlt hm2 hG2
  · have hc : ¬ A.bot.toNat + 16 * A.M * (k + 1) < A.bot.toNat + 16 * A.M * A.K := by
      have := Nat.mul_le_mul_left (16 * A.M) (show A.K ≤ k + 1 by omega); omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; kstep 1; tactic =>
    have hK : A.K - (k + 1) = 0 := by omega
    rw [hK, lpw] at hG2
    rw [hG2] at hm2
    exact epi_spec A vs _ { hr with } hm2

/-- After the vectorized loop: the last word of `mcr` when `m` is odd, then on to the next pair. -/
theorem tail_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64)
    (hk : k < A.K) (hS : Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G) (next : Cont A vs (k + 1))
    (s : MachineData) (hr : Regs A vs s)
    (hrdi : s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 A.bot (2 * A.M * k + A.M))
    (hm : s.dmem =⋆ LMem A vs (andUpto W (mcr A k) (2 * (A.M / 2)))) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 80⟩ := by
  have hrsp := hr.rsp
  obtain ⟨Fa, ha⟩ := a_load hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq ha (by simp (config := { zetaDelta := true }) only [
      Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm20, Prune.ofInt_zero64]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hM := A.hM
  have hz : st.zf = decide (A.M % 2 = 0) := by
    rw [← hst]
    simp only [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast, ofNat32_toNat, hr.r8, cond_z32]
    by_cases hev : A.M % 2 = 0
    · simp only [hev, decide_true, show 2 * (A.M / 2) = A.M by omega]
    · have : BitVec.ofNat 32 (2 * (A.M / 2)) ≠ BitVec.ofNat 32 A.M := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp only [this, hev, decide_false]
  clear hst ha
  sym => kstep 1; tactic =>
  simp only [hz]
  by_cases hev : A.M % 2 = 0
  · simp only [hev, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have e : andUpto W (mcr A k) (2 * (A.M / 2)) = andUpto W (mcr A k) A.M := by
      rw [show 2 * (A.M / 2) = A.M by omega]
    rw [e] at hm
    obtain ⟨hm2, hG2⟩ := copy_done hk hS hG hm
    exact adv_spec A vs k next _ _ { hr with } hrdi hk hm2 hG2
  · simp only [hev, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact tail_odd_spec A vs k W hk hS hG next _ { hr with } hrdi hr10 hev hm

/-- The vectorized loop `L406328`, at the words `2 j`, `2 j + 1` of pair `k`'s `mcr`. -/
theorem sse_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64)
    (hk : k < A.K) (hS : Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G) (next : Cont A vs (k + 1))
    (hM2 : 2 ≤ A.M) :
    ∀ (d j : Nat) (s : MachineData), A.M / 2 - j = d → j < A.M / 2 → Regs A vs s →
    s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k) →
    s.regs.r10.toBitVec = cellAddr 8 A.bot (2 * A.M * k + A.M) →
    s.regs.rdx.toBitVec = BitVec.ofNat 64 (16 * j) →
    (s.dmem =⋆ LMem A vs (andUpto W (mcr A k) (2 * j))) →
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 72⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro j s hd hj hr hrdi hr10 hrdx hm
  have hj2 : 2 * j + 2 ≤ A.M := by omega
  have hjK : 2 * A.M * k + A.M + 2 * j + 2 ≤ 2 * A.M * A.K := by
    have := Nat.mul_le_mul_left (2 * A.M) (show k + 1 ≤ A.K by omega)
    rw [Nat.mul_succ] at this; omega
  obtain ⟨F1, h1⟩ := tc_load2 hm hj2
  obtain ⟨F2, h2⟩ := pair_load2 hm hjK
  rw [andUpto_val, andUpto_val' _ _ (by omega)] at h1
  simp only [words] at h1 h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr.r11, hrdx, idx16z]; exact h1
  case h_len => exact (by simp [Int.toBytes_length])
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr10, hrdx, idx16]; exact h2
  case h_len => exact (by simp [Int.toBytes_length])
  kstep 1
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr.r11, hrdx, idx16z]; exact h1
  case h_len => exact (by simp [Int.toBytes_length])
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  sym =>
  kstep 2
  tactic =>
  simp only [Prune.low128, Prune.low128', Prune.ofBytes_pair, Prune.and_pair]
  rename_i va _ vc _
  have hva : va = BitVec.ofNat 64 (16 * (j + 1)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrdx]
    rw [show (16#64) = BitVec.ofNat 64 16 from rfl, ← BitVec.ofNat_add, Nat.mul_succ, Nat.add_comm]
  clear_value va; subst hva
  have hvc : vc = BitVec.ofNat 64 (16 * (j + 1)) - BitVec.ofNat 64 (16 * (A.M / 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr.r14 hM2]
  clear_value vc; subst hvc
  have hm' := inv_pair hm hj2
  have hadr : s.regs.r11.toBitVec + BitVec.ofInt 64 (s.regs.rdx.toBitVec.toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0) = cellAddr 8 A.tc (2 * j) := by
    rw [addr_idx1 _ _ j hrdx, hr.r11]
  rw [← hadr] at hm'
  have e : andUpto W (mcr A k) (2 * j + 2) = andUpto W (mcr A k) (2 * (j + 1)) := by
    rw [show 2 * j + 2 = 2 * (j + 1) by omega]
  rw [e] at hm'
  clear hm h1 h2 e hadr
  sym => kstep 1; tactic =>
  simp only [cond_z64]
  have hM := A.hM
  by_cases hlast : j + 1 = A.M / 2
  · have hc : BitVec.ofNat 64 (16 * (j + 1)) = BitVec.ofNat 64 (16 * (A.M / 2)) := by rw [hlast]
    simp only [hc, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    rw [hlast] at hm'
    exact tail_spec A vs k W hk hS hG next _ { hr with } hrdi hr10 hm'
  · have hc : BitVec.ofNat 64 (16 * (j + 1)) ≠ BitVec.ofNat 64 (16 * (A.M / 2)) := by
      intro h; have := congrArg BitVec.toNat h; simp at this; omega
    simp only [hc, decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact ih (A.M / 2 - (j + 1)) (by omega) (j + 1) _ rfl (by omega) { hr with } hrdi hr10 rfl hm'

/-- `L406308`: `fix` is covered; choose the vectorized or the scalar loop. -/
theorem copy_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64)
    (hk : k < A.K) (hS : Sub A.wf A.ww A.M (2 * A.M * k))
    (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G) (next : Cont A vs (k + 1))
    (s : MachineData) (hr : Regs A vs s)
    (hrdi : s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k))
    (hr10 : s.regs.r10.toBitVec = cellAddr 8 A.bot (2 * A.M * k + A.M))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 A.M)
    (hrdx : s.regs.rdx.toBitVec = 0#64) (hm : s.dmem =⋆ LMem A vs W) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 62⟩ := by
  have hrsp := hr.rsp
  sym => kstep 2; tactic =>
  rename_i v _
  have hv : v = 0#32 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr.r8, hrcx,
      BitVec.sub_self]
  clear_value v; subst hv
  simp only [show (0#32 == BitVec.zero 32) = true from rfl, Bool.not_true, Bool.false_eq_true,
    ↓reduceIte]
  obtain ⟨Fc, hc⟩ := c_load hm
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [
      Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm32, Prune.ofInt_zero64]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 2
  tactic =>
  rename_i va _
  clear_value va
  sym => kstep 1; tactic =>
  by_cases hc : (va == BitVec.zero 64) = true
  · simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact scalar_entry_spec A vs k W hk hS hG next _ { hr with } hrdi hr10 hrdx hm
  · simp only [hc, Bool.false_eq_true, ↓reduceIte]
    obtain ⟨Fb, hb⟩ := b_load hm
    sym =>
    kstep 0
    kstep 1
    case h_mem => tactic =>
      exact sep_at_eq hb (by simp (config := { zetaDelta := true }) only [
        Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm24, Prune.ofInt_zero64]; bv_omega)
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    refine gen_status _ _ fun st hst => ?_
    simp only at hst ⊢
    have hM := A.hM
    have hbe : (st.cf || st.zf) = decide (A.M - 1 ≤ 1) := by
      rw [← hst]
      simp only [ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
      rw [jbe_cond32 _ 1 (by decide), BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    clear hst hb
    sym => kstep 1; tactic =>
    simp only [hbe]
    by_cases hle : A.M - 1 ≤ 1
    · simp only [hle, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact scalar_entry_spec A vs k W hk hS hG next _ { hr with } hrdi hr10 hrdx hm
    · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 1; tactic =>
      have hm0 : s.dmem =⋆ LMem A vs (andUpto W (mcr A k) (2 * 0)) := by
        rw [Nat.mul_zero, Prune.andUpto_zero]; exact hm
      exact sse_spec A vs k W hk hS hG next (by omega) (A.M / 2) 0 _ (by omega) (by omega)
        { hr with } hrdi hr10 (by rw [hrdx]) hm0

/-- The subset test `L4062e3`, at word `i` of pair `k`'s `fix`. -/
theorem scan_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64)
    (hk : k < A.K) (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G)
    (next : Cont A vs (k + 1)) :
    ∀ (d i : Nat) (s : MachineData), A.M - i = d → i < A.M → Regs A vs s →
    s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k) →
    s.regs.r10.toBitVec = cellAddr 8 A.bot (2 * A.M * k + A.M) →
    s.regs.rax.toBitVec = BitVec.ofNat 64 (i + 1) →
    (∀ i' < i, A.wf i' &&& ~~~ A.ww (2 * A.M * k + i') = 0) →
    (s.dmem =⋆ LMem A vs W) →
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 44⟩ := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro i s hd hi hr hrdi hr10 hrax hsub hm
  have hiK : 2 * A.M * k + i < 2 * A.M * A.K := by
    have := Nat.mul_le_mul_left (2 * A.M) (show k + 1 ≤ A.K by omega)
    rw [Nat.mul_succ] at this; omega
  obtain ⟨F2, h2⟩ := pair_load hm hiK
  obtain ⟨F1, h1⟩ := fix_load hm hi
  simp only [words] at h1 h2
  sym =>
  kstep 1
  case h_mem => tactic =>
    paddr
    refine sep_at_eq h2 ?_
    rw [hrdi, hrax, addr_m8, cellAddr, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  kstep 1
  case h_mem => tactic =>
    paddr
    rw [hr.rsi, hrax, addr_m8]; exact h1
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  intro af
  rename_i vn
  have hvn : vn = ~~~ A.ww (2 * A.M * k + i) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, word_val]
  clear_value vn; subst hvn
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, word_val]
  sym => kstep 1; tactic =>
  clear h1 h2
  by_cases hz : ~~~ A.ww (2 * A.M * k + i) &&& A.wf i = 0#64
  · have hc : (~~~ A.ww (2 * A.M * k + i) &&& A.wf i == BitVec.zero 64) = true := by
      rw [hz]; rfl
    simp only [hc, ↓reduceIte]
    sym => kstep 0; kstep 3; tactic =>
    rename_i va _ vc _
    have hva : va = BitVec.ofNat 64 (i + 1 + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hrax]
      exact one_add_ofNat64 (i + 1)
    clear_value va; subst hva
    have hvc : vc = BitVec.ofNat 64 (i + 1 + 1) - BitVec.ofNat 64 (A.M + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr.r9]
    clear_value vc; subst hvc
    sym => kstep 1; tactic =>
    simp only [cond_z64]
    have hM := A.hM
    have hsub' : ∀ i' < i + 1, A.wf i' &&& ~~~ A.ww (2 * A.M * k + i') = 0 := by
      intro i' hi'
      by_cases h : i' < i
      · exact hsub i' h
      · rw [show i' = i by omega, BitVec.and_comm]; exact hz
    by_cases hlast : i + 1 = A.M
    · have hc : BitVec.ofNat 64 (i + 1 + 1) = BitVec.ofNat 64 (A.M + 1) := by rw [hlast]
      simp only [hc, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine copy_spec A vs k W hk (hlast ▸ hsub') hG next _ { hr with } hrdi hr10 ?_ hz hm
      show BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofNat 32 s.regs.rax.toNat)) = _
      rw [setWidth_setWidth32, ofNat32_toNat, hrax, ← hlast]
      apply BitVec.eq_of_toNat_eq; simp
    · have hc : BitVec.ofNat 64 (i + 1 + 1) ≠ BitVec.ofNat 64 (A.M + 1) := by
        intro h; have := congrArg BitVec.toNat h; simp at this; omega
      simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      exact ih (A.M - (i + 1)) (by omega) (i + 1) _ rfl (by omega) { hr with } hrdi hr10 rfl hsub' hm
  · have hc : (~~~ A.ww (2 * A.M * k + i) &&& A.wf i == BitVec.zero 64) = false := by
      simpa [BitVec.zero] using hz
    simp only [hc, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hS : ¬ Sub A.wf A.ww A.M (2 * A.M * k) := fun h => hz (by rw [BitVec.and_comm]; exact h i hi)
    exact adv_spec A vs k next _ W { hr with } hrdi hk hm (skip_done hk hS hG)

/-- The loop head `L4062c0`, at pair `k`. -/
theorem head_spec (A : Args) (vs : Nat → Int) (k : Nat) (W : Nat → BitVec 64)
    (hk : k < A.K) (hG : lpw A.wf A.ww A.M (2 * A.M * k) (A.K - k) W = A.G)
    (next : Cont A vs (k + 1)) (s : MachineData) (hr : Regs A vs s)
    (hrdi : s.regs.rdi.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * k))
    (hm : s.dmem =⋆ LMem A vs W) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 32⟩ := by
  sym => kstep 1; tactic =>
  paddr
  rw [hr.r13, hrdi]
  have e : BitVec.ofNat 64 (8 * A.M) + (A.bot + BitVec.ofNat 64 (16 * A.M * k)) =
      cellAddr 8 A.bot (2 * A.M * k + A.M) := by
    rw [cellAddr, BitVec.add_comm, BitVec.add_assoc, ← BitVec.ofNat_add]
    congr 2; simp only [Nat.mul_add, Nat.mul_assoc]; omega
  rw [e]
  generalize hv : cellAddr 8 A.bot (2 * A.M * k + A.M) = r10v
  sym => kstep 1; tactic =>
  sym => kstep 1; tactic =>
  rename_i vt _
  have hvt : vt = BitVec.ofNat 32 A.M := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      hr.r8, BitVec.and_self]
  clear_value vt; subst hvt
  have hM := A.hM
  have hM0 := A.hM0
  rw [msb_ofNat32 hM]
  have hz : (BitVec.ofNat 32 A.M == BitVec.zero 32) = false := by
    simp only [beq_eq_false_iff_ne, ne_eq, BitVec.zero]
    intro h; have := congrArg BitVec.toNat h; simp at this; omega
  simp only [hz]
  sym => kstep 1; tactic =>
  simp only [ite_True']
  sym => kstep 0; tactic =>
  subst hv
  exact scan_spec A vs k W hk hG next A.M 0 _ (by omega) hM0 { hr with } hrdi rfl rfl
    (fun i' h => absurd h (Nat.not_lt_zero _)) hm

/-- The loop, from any pair `k < K`. -/
theorem cont_all (A : Args) (vs : Nat → Int) : ∀ (d k : Nat), A.K - k = d → Cont A vs k := by
  intro d
  induction d using Nat.strongRecOn with
  | ind d ih =>
  intro k hd s W hr hrdi hk hm hG
  exact head_spec A vs k W hk hG (ih (A.K - (k + 1)) (by omega) (k + 1) rfl) s hr hrdi hm

/-- The second half of the set-up, from `lea -1(%r8), %eax`. -/
theorem setupC_spec (A : Args) (vs : Nat → Int) (b : Int) (W : Nat → BitVec 64)
    (hK : 0 < A.K) (hG : lpw A.wf A.ww A.M 0 A.K W = A.G) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = A.t.regs.rsp.toBitVec - 48) (hdf : s.df = false)
    (hm : s.dmem =⋆ FrD A.t.regs.rsp.toBitVec vs ((2 * (A.M / 2) : Nat) : Int) b
      ((8 * A.M + 8 : Nat) : Int) A.ra (Data A.tc A.fp A.bot A.wf A.ww A.M A.K A.R W))
    (hsv : vs 2 = A.t.regs.rbx.toBitVec.toInt ∧ vs 3 = A.t.regs.rbp.toBitVec.toInt ∧
      vs 4 = A.t.regs.r12.toBitVec.toInt ∧ vs 5 = A.t.regs.r13.toBitVec.toInt ∧
      vs 6 = A.t.regs.r14.toBitVec.toInt ∧ vs 7 = A.t.regs.r15.toBitVec.toInt)
    (hr11 : s.regs.r11.toBitVec = A.tc) (hrdi : s.regs.rdi.toBitVec = A.bot)
    (hrsi : s.regs.rsi.toBitVec = A.fp)
    (hrbx : s.regs.rbx.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * A.K))
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 A.M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (16 * A.M))
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (8 * A.M))
    (hr14 : s.regs.r14.toBitVec = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      ((BitVec.ofNat 32 A.M).ushiftRight 1) + BitVec.ofInt 64 (Int64.toInt (-1)))) + 1#64)
    (hr15 : s.regs.r15.toBitVec = BitVec.ofNat 64 (2 * (A.M / 2))) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 24⟩ := by
  have hM := A.hM
  have hM0 := A.hM0
  obtain ⟨Fb, hb⟩ := b_load hm
  sym => kstep 1; tactic =>
  paddr
  rw [lea_m1 _ hr8 hM0, sw64 (show A.M - 1 < 2 ^ 32 by omega)]
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((4 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [ite_True', ite_False']
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hb (by simp (config := { zetaDelta := true }) only [
      Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm24, Prune.ofInt_zero64]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  paddr
  simp only [BitVec.ofNat_toNat, sw32, toInt_ofNat32 (show A.M - 1 < 2 ^ 31 by omega)]
  have hm1 := b_store hm (x := s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt (-24)))
    (by rw [hrsp, dispm24]; bv_omega) ((A.M - 1 : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hm hb
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [ite_True', ite_False']
  sym => kstep 0; kstep 1; tactic =>
  paddr
  obtain ⟨F0, h0⟩ := slot_load hm1 (i := 0) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h0 (by simp (config := { zetaDelta := true }) only [cellAddr,
      Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm16, Prune.ofInt_zero64]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  paddr
  have hm2 := slot_store hm1 (i := 0) (by omega)
    (x := s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt (-16)))
    (by rw [hrsp, dispm16, cellAddr]; bv_omega) (BitVec.ofNat 64 (A.M - 1)).toInt
  rw [toInt_ofNat64 (show A.M - 1 < 2 ^ 63 by omega)] at hm2
  rw [toInt_ofNat64 (x := A.M - 1) (show A.M - 1 < 2 ^ 63 by omega)]
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear hm1 h0
  sym => kstep 2; tactic =>
  paddr
  refine head_spec A (upd vs 0 ((A.M - 1 : Nat) : Int)) 0 W hK (by simpa using hG)
    (cont_all A _ _ 1 rfl) _ ⟨hrsp, hdf, hr11, hrsi, hrbx, hr12, hr13, hr8, ?_, ?_, ?_, ?_, ?_⟩
    (by rw [hrdi]; simp) hm2
  · show BitVec.ofNat 64 (A.M - 1) + BitVec.ofInt 64 (Int64.toInt 2) = _
    rw [disp2, show (2#64) = BitVec.ofNat 64 2 from rfl, ← BitVec.ofNat_add,
      show A.M - 1 + 2 = A.M + 1 by omega]
  · intro h2
    show s.regs.r14.toBitVec <<< 4 = _
    rw [hr14]; exact r14_val A.M hM h2
  · show s.regs.r15.toBitVec <<< 3 = _
    rw [hr15, shl3]
  · show s.regs.r11.toBitVec + s.regs.r15.toBitVec <<< 3 = _
    rw [hr11, hr15, shl3]
  · obtain ⟨e2, e3, e4, e5, e6, e7⟩ := hsv
    exact ⟨by simp [upd], by simp [upd, e2], by simp [upd, e3], by simp [upd, e4], by simp [upd, e5],
      by simp [upd, e6], by simp [upd, e7]⟩

/-- After the `push`es: the red-zone copies and the loop's registers, then the loop. -/
theorem setup_spec (A : Args) (vs : Nat → Int) (a b c : Int) (W : Nat → BitVec 64)
    (hK : 0 < A.K) (hG : lpw A.wf A.ww A.M 0 A.K W = A.G) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = A.t.regs.rsp.toBitVec - 48) (hdf : s.df = false)
    (hm : s.dmem =⋆ FrD A.t.regs.rsp.toBitVec vs a b c A.ra
      (Data A.tc A.fp A.bot A.wf A.ww A.M A.K A.R W))
    (hsv : vs 2 = A.t.regs.rbx.toBitVec.toInt ∧ vs 3 = A.t.regs.rbp.toBitVec.toInt ∧
      vs 4 = A.t.regs.r12.toBitVec.toInt ∧ vs 5 = A.t.regs.r13.toBitVec.toInt ∧
      vs 6 = A.t.regs.r14.toBitVec.toInt ∧ vs 7 = A.t.regs.r15.toBitVec.toInt)
    (hr11 : s.regs.r11.toBitVec = A.tc) (hrdi : s.regs.rdi.toBitVec = A.bot)
    (hrsi : s.regs.rsi.toBitVec = A.fp)
    (hrcx : s.regs.rcx.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * A.K))
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 A.M)
    (hr12 : s.regs.r12.toBitVec = BitVec.ofNat 64 (16 * A.M))
    (hr13 : s.regs.r13.toBitVec = BitVec.ofNat 64 (8 * A.M)) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 13⟩ := by
  have hM := A.hM
  have hM0 := A.hM0
  obtain ⟨Fc, hc⟩ := c_load hm
  sym =>
  kstep 2
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hc (by simp (config := { zetaDelta := true }) only [
      Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm32, Prune.ofInt_zero64]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  paddr
  simp only [hr13, disp8]
  rw [show (8#64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_add]
  have hm1 := c_store hm (x := s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt (-32)))
    (by rw [hrsp, dispm32]; bv_omega) (BitVec.ofNat 64 (8 * A.M + 8)).toInt
  rw [toInt_ofNat64 (by omega)] at hm1
  rw [toInt_ofNat64 (x := 8 * A.M + 8) (by omega)]
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hm hc
  obtain ⟨Fa, ha⟩ := a_load hm1
  sym =>
  kstep 2
  tactic =>
  rename_i cnt
  have hcnt : cnt = 1 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((1 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [ite_True', BitVec.ofNat_toNat, BitVec.setWidth_eq, ofNat32_toNat, hr8, setWidth_setWidth32]
  sym => kstep 0; kstep 1; tactic =>
  paddr
  sym => kstep 2; tactic =>
  rename_i ve _
  have hve : ve = BitVec.ofNat 32 (2 * (A.M / 2)) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0,
      BitVec.setWidth_eq, ofNat32_toNat, hr8, setWidth_setWidth32]
    exact and_even A.M hM
  clear_value ve; subst hve
  sym => kstep 2; tactic =>
  rename_i v14 _
  have h14 : v14 = BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.setWidth 64
      ((BitVec.ofNat 32 A.M).ushiftRight 1) + BitVec.ofInt 64 (Int64.toInt (-1)))) + 1#64 := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      BitVec.add_comm]
  clear_value v14
  simp only [BitVec.ofNat_toNat, BitVec.setWidth_eq, sw64 (show 2 * (A.M / 2) < 2 ^ 32 by omega),
    sw32, signExtend_ofNat32' (show 2 * (A.M / 2) < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq ha (by simp (config := { zetaDelta := true }) only [
      Prune.ofNat_toNat_u64, BitVec.ofInt_toInt, hrsp, dispm20, Prune.ofInt_zero64]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  paddr
  simp only [BitVec.ofNat_toNat, sw32, toInt_ofNat32 (show 2 * (A.M / 2) < 2 ^ 31 by omega)]
  have hm2 := a_store hm1 (x := s.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt (-20)))
    (by rw [hrsp, dispm20]; bv_omega) ((2 * (A.M / 2) : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear hm1 ha
  exact setupC_spec A vs b W hK hG _ hrsp hdf hm2 hsv hr11 hrdi hrsi hrcx hr8 hr12 hr13 h14 rfl

/-- The `push`es, interleaved with the first register set-up. -/
theorem push_spec (A : Args) (W : Nat → BitVec 64) (hK : 0 < A.K)
    (hG : lpw A.wf A.ww A.M 0 A.K W = A.G) (s : MachineData) (hs : s.regs = A.t.regs)
    (hdf : s.df = false)
    (hmem : s.dmem =⋆ RetCell A.ra A.t.regs.rsp.toBitVec ⋆ (Reserve 80 A.t.regs.rsp.toBitVec ⋆
      Data A.tc A.fp A.bot A.wf A.ww A.M A.K A.R W))
    (hrdi : A.t.regs.rdi.toBitVec = A.tc) (hrsi : A.t.regs.rsi.toBitVec = A.fp)
    (hrdx : A.t.regs.rdx.toBitVec = A.bot)
    (hrcx : A.t.regs.rcx.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * A.K))
    (hr8 : A.t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 A.M) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨s, longpruneProg.toExecutable.addrOf 2⟩ := by
  have hM := A.hM
  obtain ⟨vs, a, b, c, hm0⟩ := entry_mem hmem
  have hrsp0 : s.regs.rsp.toBitVec = A.t.regs.rsp.toBitVec := by rw [hs]
  clear hmem
  obtain ⟨F7, hF7⟩ := slot_load hm0 (i := 7) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp0]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a7
  have ha7 : a7 = cellAddr 8 (A.t.regs.rsp.toBitVec - 64) 7 := by
    simp (config := { zetaDelta := true }) only [cellAddr, hrsp0]; bv_omega
  clear_value a7; subst ha7
  have hm1 := slot_store hm0 (i := 7) (by omega) rfl s.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  clear hm0 hF7
  obtain ⟨F6, hF6⟩ := slot_load hm1 (i := 6) (by omega)
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq hF6 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = cellAddr 8 (A.t.regs.rsp.toBitVec - 64) 6 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a6; subst ha6
  have hm2 := slot_store hm1 (i := 6) (by omega) rfl s.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 ⊢
  clear hm1 hF6
  obtain ⟨F5, hF5⟩ := slot_load hm2 (i := 5) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF5 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = cellAddr 8 (A.t.regs.rsp.toBitVec - 64) 5 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a5; subst ha5
  have hm3 := slot_store hm2 (i := 5) (by omega) rfl s.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 ⊢
  clear hm2 hF5
  obtain ⟨F4, hF4⟩ := slot_load hm3 (i := 4) (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF4 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = cellAddr 8 (A.t.regs.rsp.toBitVec - 64) 4 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a4; subst ha4
  have hm4 := slot_store hm3 (i := 4) (by omega) rfl s.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 ⊢
  clear hm3 hF4
  obtain ⟨F3, hF3⟩ := slot_load hm4 (i := 3) (by omega)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq hF3 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = cellAddr 8 (A.t.regs.rsp.toBitVec - 64) 3 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a3; subst ha3
  have hm5 := slot_store hm4 (i := 3) (by omega) rfl s.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 ⊢
  clear hm4 hF3
  simp only [ofNat32_toNat, hs, hr8, signExtend_ofNat32' hM]
  sym => kstep 1; tactic =>
  paddr
  rw [BitVec.zero_add, ofNat_mul8]
  sym => kstep 1; tactic =>
  rename_i cnt
  have hcnt : cnt = 4 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((4 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; tactic =>
  simp only [ite_True', ite_False']
  obtain ⟨F2, hF2⟩ := slot_load hm5 (i := 2) (by omega)
  sym =>
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hF2 (by simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = cellAddr 8 (A.t.regs.rsp.toBitVec - 64) 2 := by
    simp (config := { zetaDelta := true }) only [cellAddr]; bv_omega
  clear_value a2; subst ha2
  have hm6 := slot_store hm5 (i := 2) (by omega) rfl A.t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 ⊢
  clear hm5 hF2
  rw [hs] at hm6
  refine setup_spec A _ a b c W hK hG _ ?_ hdf hm6 ?_ hrdi hrdx hrsi hrcx hr8 ?_ rfl
  · simp only [cellAddr]; bv_omega
  · simp [upd]
  · show BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 A.M).toNat).toNat <<< 4 = _
    rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq, shl4]

/-- The entry: return at once if `bottom ≥ top`, else the `push`es and the set-up. -/
theorem entry_spec (A : Args) (W : Nat → BitVec 64) (hG : lpw A.wf A.ww A.M 0 A.K W = A.G)
    (hdf : A.t.df = false)
    (hmem : A.t.dmem =⋆ RetCell A.ra A.t.regs.rsp.toBitVec ⋆ (Reserve 80 A.t.regs.rsp.toBitVec ⋆
      Data A.tc A.fp A.bot A.wf A.ww A.M A.K A.R W))
    (hrdi : A.t.regs.rdi.toBitVec = A.tc) (hrsi : A.t.regs.rsi.toBitVec = A.fp)
    (hrdx : A.t.regs.rdx.toBitVec = A.bot)
    (hrcx : A.t.regs.rcx.toBitVec = A.bot + BitVec.ofNat 64 (16 * A.M * A.K))
    (hr8 : A.t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 A.M) :
    Eventually (step1 longpruneProg.toExecutable) (LDone A)
      ⟨A.t, longpruneProg.toExecutable.addrOf 0⟩ := by
  have hM := A.hM
  have hM0 := A.hM0
  have hB := A.hB
  sym => kstep 2; tactic =>
  rename_i vd _
  have hvd : vd = A.t.regs.rdx.toBitVec - A.t.regs.rcx.toBitVec := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq]
  clear_value vd; subst hvd
  rw [cond_nc64, hrdx, hrcx, toNat_add_ofNat _ hB]
  by_cases hK : A.K = 0
  · have hc : A.bot.toNat + 16 * A.M * A.K ≤ A.bot.toNat := by rw [hK]; simp
    simp only [hc, decide_true, ↓reduceIte]
    rw [hK, lpw] at hG
    subst hG
    sym =>
    kstep 0
    kstep
    tactic =>
    refine .done _ ⟨?_, ?_, hdf, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, Owned.intro hmem (Int.toBytes_length _ _)⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true })
  · have hc : ¬ A.bot.toNat + 16 * A.M * A.K ≤ A.bot.toNat := by
      have : 0 < 16 * A.M * A.K := Nat.mul_pos (by omega) (by omega)
      omega
    simp only [hc, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact push_spec A W (by omega) hG _ rfl hdf hmem hrdi hrsi hrdx hrcx hr8

end Blocks

end Long

open NautyVerified.Spec (SetRep)
open Hex.GraphIso.Nauty (VSet)

open Long in
/-- **Functional correctness of gcc's `longprune`**, for any placement of the code. Called under
the SysV convention (80 bytes of stack: the six saved registers and gcc's red-zone copies) with
`rdi` pointing at the `M` setwords `wt` of `tcell` (the set `T`), `rsi` at the `M` setwords `wf`
of `fixedpts` (the set `F`), `rdx = bot` at the pairs `L` (each `M` words of `fix` then `M`
words of `mcr`, in `ww`), `rcx = bot + 16 M |L|` and `r8d = M` (`0 < M < 2^31`, the pairs not
wrapping around the address space), all three separate, it returns to `ra` with the callee-saved
registers and stack intact, `fix` and the pairs unchanged, and `tcell` holding words `wt'` that
represent HexGraphIso's `longprune T F L`. -/
theorem longprune_spec [WellFormedLayout longpruneProg] {n : Nat} (T F : VSet n)
    (L : List (VSet n × VSet n)) (wt wf ww : Nat → BitVec 64) (M : Nat) (tc fp bot : BitVec 64)
    (R : Mem 64 → Prop) (ra : Int64) (t : MachineData)
    (hcall : SysV.Call 80 (CellsAt 8 tc (words wt) M ⋆ (CellsAt 8 fp (words wf) M ⋆
      (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t)
    (hrdi : t.regs.rdi.toBitVec = tc) (hrsi : t.regs.rsi.toBitVec = fp)
    (hrdx : t.regs.rdx.toBitVec = bot)
    (hrcx : t.regs.rcx.toBitVec = bot + BitVec.ofNat 64 (16 * M * L.length))
    (hr8 : t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M)
    (hT : SetRep wt M T) (hF : SetRep wf M F) (hL : PairsAt ww M 0 L)
    (hM0 : 0 < M) (hM : M < 2 ^ 31) (hB : bot.toNat + 16 * M * L.length < 2 ^ 64) :
    Eventually (step1 longpruneProg.toExecutable)
      (fun st => st.pc = ra ∧ ∃ wt', SetRep wt' M (Hex.GraphIso.Nauty.longprune T F L.toArray) ∧
        SysV.Ret 80 (CellsAt 8 tc (words wt') M ⋆ (CellsAt 8 fp (words wf) M ⋆
          (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t st.data)
      ⟨t, longpruneProg.toExecutable.addrOf 0⟩ := by
  let A : Args := ⟨t, ra, R, tc, fp, bot, wf, ww, M, L.length, lpw wf ww M 0 L.length wt,
    hM0, hM, hB⟩
  have h := entry_spec A wt rfl hcall.2.1 hcall.2.2 hrdi hrsi hrdx hrcx hr8
  have hS : SetRep (lpw wf ww M 0 L.length wt) M (Hex.GraphIso.Nauty.longprune T F L.toArray) := by
    rw [longprune_eq]; exact lpw_correct hF L 0 wt T hL hT
  exact eventually_weaken _ _ _ _ (fun st ⟨h1, h2⟩ => ⟨h1, _, hS, h2⟩) h

/-- The decoded `longprune` is the sparse ELF's chunk 36. -/
theorem chunk036_eq : chunk036 = longpruneProg := by decide

/-- `longprune_spec` for any program equal to `longpruneProg`, under any layout. -/
theorem longprune_spec_of_eq : ∀ (q : Program), q = longpruneProg → ∀ [WellFormedLayout q]
    {n : Nat} (T F : VSet n) (L : List (VSet n × VSet n)) (wt wf ww : Nat → BitVec 64) (M : Nat)
    (tc fp bot : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    SysV.Call 80 (CellsAt 8 tc (words wt) M ⋆ (CellsAt 8 fp (words wf) M ⋆
      (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t →
    t.regs.rdi.toBitVec = tc → t.regs.rsi.toBitVec = fp → t.regs.rdx.toBitVec = bot →
    t.regs.rcx.toBitVec = bot + BitVec.ofNat 64 (16 * M * L.length) →
    t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M →
    SetRep wt M T → SetRep wf M F → Long.PairsAt ww M 0 L →
    0 < M → M < 2 ^ 31 → bot.toNat + 16 * M * L.length < 2 ^ 64 →
    Eventually (step1 q.toExecutable)
      (fun st => st.pc = ra ∧ ∃ wt', SetRep wt' M (Hex.GraphIso.Nauty.longprune T F L.toArray) ∧
        SysV.Ret 80 (CellsAt 8 tc (words wt') M ⋆ (CellsAt 8 fp (words wf) M ⋆
          (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t st.data)
      ⟨t, q.toExecutable.addrOf 0⟩ := by
  intro q hq
  subst hq
  intro _ n T F L wt wf ww M tc fp bot R ra t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12
  exact longprune_spec T F L wt wf ww M tc fp bot R ra t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12

/-- `longprune_spec` for the sparse image's own `longprune` chunk, under any layout. -/
theorem chunk036_spec : ∀ [WellFormedLayout chunk036]
    {n : Nat} (T F : VSet n) (L : List (VSet n × VSet n)) (wt wf ww : Nat → BitVec 64) (M : Nat)
    (tc fp bot : BitVec 64) (R : Mem 64 → Prop) (ra : Int64) (t : MachineData),
    SysV.Call 80 (CellsAt 8 tc (words wt) M ⋆ (CellsAt 8 fp (words wf) M ⋆
      (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t →
    t.regs.rdi.toBitVec = tc → t.regs.rsi.toBitVec = fp → t.regs.rdx.toBitVec = bot →
    t.regs.rcx.toBitVec = bot + BitVec.ofNat 64 (16 * M * L.length) →
    t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M →
    SetRep wt M T → SetRep wf M F → Long.PairsAt ww M 0 L →
    0 < M → M < 2 ^ 31 → bot.toNat + 16 * M * L.length < 2 ^ 64 →
    Eventually (step1 chunk036.toExecutable)
      (fun st => st.pc = ra ∧ ∃ wt', SetRep wt' M (Hex.GraphIso.Nauty.longprune T F L.toArray) ∧
        SysV.Ret 80 (CellsAt 8 tc (words wt') M ⋆ (CellsAt 8 fp (words wf) M ⋆
          (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t st.data)
      ⟨t, chunk036.toExecutable.addrOf 0⟩ :=
  longprune_spec_of_eq chunk036 chunk036_eq

/-- `longprune`'s entry in the sparse image. -/
noncomputable def sparseLongprune : Int64 := sparseProg.toExecutable.addrOf 5626

/-- `longprune` in the sparse image. It makes no system call and leaves the operating system
alone. -/
theorem sparse_longprune_spec {n : Nat} (T F : VSet n) (L : List (VSet n × VSet n))
    (wt wf ww : Nat → BitVec 64) (M : Nat) (tc fp bot : BitVec 64) (R : Mem 64 → Prop)
    (ra : Int64) :
    ProcSpec sparseImage sparseLongprune ra
      (fun _ t => SysV.Call 80 (CellsAt 8 tc (words wt) M ⋆ (CellsAt 8 fp (words wf) M ⋆
          (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t ∧
        t.regs.rdi.toBitVec = tc ∧ t.regs.rsi.toBitVec = fp ∧ t.regs.rdx.toBitVec = bot ∧
        t.regs.rcx.toBitVec = bot + BitVec.ofNat 64 (16 * M * L.length) ∧
        t.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 M ∧
        SetRep wt M T ∧ SetRep wf M F ∧ Long.PairsAt ww M 0 L ∧
        0 < M ∧ M < 2 ^ 31 ∧ bot.toNat + 16 * M * L.length < 2 ^ 64)
      (fun os t os' s => os' = os ∧ ∃ wt', SetRep wt' M (Hex.GraphIso.Nauty.longprune T F L.toArray) ∧
        SysV.Ret 80 (CellsAt 8 tc (words wt') M ⋆ (CellsAt 8 fp (words wf) M ⋆
          (CellsAt 8 bot (words ww) (2 * M * L.length) ⋆ R))) ra t s) := by
  refine ProcSpec.of_step1 fun t ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩ => ?_
  rw [sparseImage_exe, sparseLongprune, ← show (letI := chunk036_WF;
    chunk036.toExecutable.addrOf 0) = sparseProg.toExecutable.addrOf 5626 from chunk036_addrOf 0
    (by omega)]
  exact chunk036_eventually
    (@chunk036_spec chunk036_WF n T F L wt wf ww M tc fp bot R ra t h1 h2 h3 h4 h5 h6 h7 h8 h9 h10 h11 h12)

end Track4.Sp.Fn
