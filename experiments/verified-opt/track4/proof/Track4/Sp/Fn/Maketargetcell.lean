import Track4.Sp.Lib.Target
import NautyVerified.Spec.Bestcell
import Track4.Sp.Lib.RomInv
import Track4.Sp.Fn.Fmptn
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.SysV
import Kraken.X64.Sep
import Kraken.SeparationTactics

/-!
# Functional correctness of gcc's `maketargetcell`

`maketargetcell(g, lab, ptn, level, tcell, tcellsize, cellpos, tc_level, digraph, hint, targetcell,
m, n)` (nautil.c, chunk 33, `0x406070`): calls `targetcell` through its function-pointer argument
(here naugraph.c's, `targetcellA`), finds the end `j` of the cell starting at the result `i`,
stores `j - i + 1` to `*tcellsize`, clears `tcell` with `memset` (guarded by `tcell < tcell + 8 m`),
adds `lab[i..j]` with `ADDELEMENT` (nautil.c's `bit[]`) and stores `i` to `*cellpos`. The result
is HexGraphIso's `maketargetcell`.

The proof is in three segments of `chunk033` (the entry up to the indirect `call`, from the
return to the `call memset`, and from `memset`'s return to the `ret`), joined in the process by
`targetcell`'s contract (`maketargetcell_of_targetcell` takes it as a hypothesis;
`sparse_maketargetcell_spec` instantiates it) and in Kraken by `memset_cells_sparse`.

The frame (entry `rsp` `r`): the six saved registers from `r - 48`, four locals from `r - 80`
(`r - 64` holds `level` (4 bytes), later the 8-byte `4 (i + 1)`), the three pushed arguments of
`targetcell` from `r - 104`, its return address at `r - 112` and its 152 reserved bytes below.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet cellEnd)
set_option maxRecDepth 10000

namespace Track4.Sp.Fn

open Track4.Sparse Track4.Sp.NautyState
open Track4.SparseDispatch (NausparseAt)
open Track4.Sp.Fn.Fmptn (sep_at_eq' idx_cell idx_m4 low32_low64 setW_ofNat32 ofInt_toInt_bytes' lab_val or_addr or_val sx_rcx Hide Hide.mk
  Hide.out)

/-- `maketargetcell`, decoded from the sparse ELF (chunk 33, 0x406070..0x406190). -/
def mtcProg : Program := [
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 32))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 136 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 136 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 128 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.push (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 128 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 120 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 40 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 144 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 32))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.r12) (Width.W32)) { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 1 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.r9) (Width.W64)) { base := none, idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.ge) "L406180"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.lea (Reg.low (Reg64.rax) (Width.W32)) { base := some (RegOrRip.reg (Reg64.r13)), idx := none, disp := ConstExpr.int64 2 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 4))),
  (Kraken.Directive.label "L4060e8"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rax, scale := Width.W32 }, disp := ConstExpr.int64 (-4) }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L4060e8"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 1))))),
  (Kraken.Directive.label "L4060fe"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 120 })))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r15)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.shl (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (ShiftCountExpr.imm8 (ConstExpr.int64 3))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rdi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rdx, scale := Width.W8 }, disp := ConstExpr.int64 0 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nc) "L406127"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.rdi) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.xor (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.call (RelRegOrMem.rel (ConstExpr.int64 (-18386)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r9) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 8 }))))),
  (Kraken.Directive.label "L406127"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.g) "L406169"))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rcx) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.r9, scale := Width.W8 }, disp := ConstExpr.int64 (-4) }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sub (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.lea (Reg.low (Reg64.rsi) (Width.W64)) { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 4 }))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6))),
  (Kraken.Directive.label "L406148"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 0 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 4))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.and (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W32))) (Operand.imm (ConstExpr.int64 63))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.sar (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (ShiftCountExpr.imm8 (ConstExpr.int64 6))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := none, idx := some { reg := Reg64.rdx, scale := Width.W64 }, disp := ConstExpr.int64 4266112 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cbw))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.or (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbx)), idx := some { reg := Reg64.rax, scale := Width.W64 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rsi) (Width.W64))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L406148"))),
  (Kraken.Directive.label "L406169"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W64))) (Operand.regOrMem (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsp)), idx := none, disp := ConstExpr.int64 80 }))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W32))))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rsp) (Width.W64))) (Operand.imm (ConstExpr.int64 24))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.rbp) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r12) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r14) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.pop (RegOrMem.reg (Reg.low (Reg64.r15) (Width.W64)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.ret))),
  (Kraken.Directive.label "L406180"),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.reg (Reg.low (Reg64.rax) (Width.W32))) (Operand.imm (ConstExpr.int64 2))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label "L4060fe") (ConstExpr.after_current_instruction)))))),
  (Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.nop 6)))]

namespace Mtc

theorem chunk033_eq : chunk033 = mtcProg := by decide

/-! ## The frame -/

/-- The six saved registers, `rbx` at `r - 48` … `r15` at `r - 8`. -/
def SavedC (r : BitVec 64) (t : MachineData) : Mem 64 → Prop :=
  cell 8 (r - 48) t.regs.rbx.toBitVec.toInt ⋆ (cell 8 (r - 40) t.regs.rbp.toBitVec.toInt ⋆
    (cell 8 (r - 32) t.regs.r12.toBitVec.toInt ⋆ (cell 8 (r - 24) t.regs.r13.toBitVec.toInt ⋆
    (cell 8 (r - 16) t.regs.r14.toBitVec.toInt ⋆ cell 8 (r - 8) t.regs.r15.toBitVec.toInt))))

/-- `maketargetcell`'s own arguments (those `targetcell` does not take). -/
def MOwn (r : BitVec 64) (tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64)
    (tw : Nat → BitVec 64) (psz ppos : BitVec 64) (sz pos : Int) (M n : Nat) : Mem 64 → Prop :=
  cell 8 (r + 8) (ptr ppos) ⋆ (ArgInt (r + 16) tcLevel ⋆ (ArgInt (r + 24) dg ⋆
    (ArgInt (r + 32) hint ⋆ (cell 8 (r + 40) targetcellA ⋆ (ArgInt (r + 48) M ⋆
    (ArgInt (r + 56) n ⋆ (CellsAt 8 tcell (words tw) M ⋆ (cell 4 psz sz ⋆ cell 4 ppos pos))))))))

/-- What `targetcell` gets as its frame: the locals (`level` at `r - 64`), the saved registers,
the return address and `maketargetcell`'s own arguments. -/
def TRest (r : BitVec 64) (t : MachineData) (ra : Int64) (level : Nat) (O R : Mem 64 → Prop) :
    Mem 64 → Prop :=
  Owned 8 (r - 80) ⋆ (Owned 8 (r - 72) ⋆ (cell 4 (r - 64) (level : Int) ⋆ (Owned 4 (r - 60) ⋆
    (Owned 8 (r - 56) ⋆ (SavedC r t ⋆ (RetCell ra r ⋆ (O ⋆ R)))))))

theorem owned_cut (i j : Nat) {n : Nat} (a b : BitVec 64) (hn : i + j = n)
    (hb : b = a + BitVec.ofNat 64 i) (h : n ≤ 2 ^ 64) : Owned n a = Owned i a ⋆ Owned j b := by
  subst hn hb; exact Owned.split i j a h

/-- The 264 reserved bytes, cut into `targetcell`'s 152, its return address, the three pushed
arguments, the locals and the saved registers. -/
theorem reserve312 (r : BitVec 64) :
    Reserve 264 r = Owned 152 (r - 264) ⋆ (Owned 8 (r - 112) ⋆ (Owned 8 (r - 104) ⋆
      (Owned 8 (r - 96) ⋆ (Owned 8 (r - 88) ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 72) ⋆
      (Owned 4 (r - 64) ⋆ (Owned 4 (r - 60) ⋆ (Owned 8 (r - 56) ⋆ (Owned 8 (r - 48) ⋆
      (Owned 8 (r - 40) ⋆ (Owned 8 (r - 32) ⋆ (Owned 8 (r - 24) ⋆ (Owned 8 (r - 16) ⋆
      Owned 8 (r - 8))))))))))))))) := by
  rw [Reserve, owned_cut 152 112 _ (r - 112) rfl (by bv_omega) (by omega),
    owned_cut 8 104 _ (r - 104) rfl (by bv_omega) (by omega),
    owned_cut 8 96 _ (r - 96) rfl (by bv_omega) (by omega),
    owned_cut 8 88 _ (r - 88) rfl (by bv_omega) (by omega),
    owned_cut 8 80 _ (r - 80) rfl (by bv_omega) (by omega),
    owned_cut 8 72 _ (r - 72) rfl (by bv_omega) (by omega),
    owned_cut 8 64 _ (r - 64) rfl (by bv_omega) (by omega),
    owned_cut 4 60 _ (r - 60) rfl (by bv_omega) (by omega),
    owned_cut 4 56 _ (r - 56) rfl (by bv_omega) (by omega),
    owned_cut 8 48 _ (r - 48) rfl (by bv_omega) (by omega),
    owned_cut 8 40 _ (r - 40) rfl (by bv_omega) (by omega),
    owned_cut 8 32 _ (r - 32) rfl (by bv_omega) (by omega),
    owned_cut 8 24 _ (r - 24) rfl (by bv_omega) (by omega),
    owned_cut 8 16 _ (r - 16) rfl (by bv_omega) (by omega),
    owned_cut 8 8 _ (r - 8) rfl (by bv_omega) (by omega)]
  congr 2

/-- At `targetcell`'s entry: its arguments in registers and on the stack, the return address
`ra'` at `r - 112`, and `TRest` as its frame. -/
structure AtTc {n : Nat} (t : MachineData) (ra ra' : Int64) (rows : Hex.SparseGraph n)
    (g : BitVec 64) (gw : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64) (tw : Nat → BitVec 64)
    (psz ppos : BitVec 64) (sz pos : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop)
    (s : MachineData) : Prop where
  rsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 112
  df : s.df = false
  rom : s.rom = t.rom
  abs1 : Absent nautilBit 512 s.dmem
  abs2 : Absent nautilBit 512 s.dmem
  mem : s.dmem =⋆ RetCell ra' (t.regs.rsp.toBitVec - 112) ⋆
    (Owned 152 (t.regs.rsp.toBitVec - 264) ⋆
    (ArgInt (t.regs.rsp.toBitVec - 104) hint ⋆ (ArgInt (t.regs.rsp.toBitVec - 96) M ⋆
    (ArgInt (t.regs.rsp.toBitVec - 88) n ⋆ (SgAt g gw rows ⋆
    (PartAt lab ptn n level labv ptnv ⋆ (NausparseAt dnSz dn ⋆ (Heap ⋆
    TRest t.regs.rsp.toBitVec t ra level
      (MOwn t.regs.rsp.toBitVec tcLevel dg hint tcell tw psz ppos sz pos M n) R))))))))
  rdi : s.regs.rdi.toBitVec = g
  rsi : s.regs.rsi.toBitVec = lab
  rdx : s.regs.rdx.toBitVec = ptn
  rcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level
  r8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 tcLevel
  rbx : s.regs.rbx.toBitVec = tcell
  rbp : s.regs.rbp.toBitVec = ptn
  r14 : s.regs.r14.toBitVec = lab
  r15 : s.regs.r15.toBitVec = psz

/-- A pushed `int` argument: the 8-byte cell of a register whose low 32 bits are `v`. -/
theorem argInt_of {m : Mem 64} {a x : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ Eq ((Int.toBytes 8 x.toInt).At a) ⋆ F) (hx : x.setWidth 32 = BitVec.ofInt 32 v) :
    m =⋆ ArgInt a v ⋆ F :=
  sep_mono (fun _ hm => ⟨x, hx, hm⟩) (fun _ h => h) h

theorem setWidth_ofInt32 (bs : List UInt8) (v : Int)
    (h : BitVec.ofInt 32 (Int.ofBytes bs) = BitVec.ofInt 32 v) :
    (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs))).setWidth 32 = BitVec.ofInt 32 v := by
  rw [BitVec.setWidth_setWidth_of_le _ (by omega), BitVec.setWidth_eq, h]

section Entry
variable [WellFormedLayout mtcProg]

set_option maxHeartbeats 2000000 in
/-- From the entry to the indirect `call *0x90(%rsp)`: six pushes, `sub $32`, the three pushed
stack arguments of `targetcell`, `r9d`/`r8d`, `level` saved at `r - 64`, and the call, which
jumps to the stack argument `targetcellA`. -/
theorem entry_spec {n : Nat} (t : MachineData) (ra : Int64) (rows : Hex.SparseGraph n)
    (g : BitVec 64) (gw : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64) (tw : Nat → BitVec 64)
    (psz ppos : BitVec 64) (sz pos : Int) (M : Nat) (dnSz dn : Int) (R : Mem 64 → Prop)
    (hcall : SysV.Call 264 (MArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level tcLevel
      dg hint tcell tw psz ppos sz pos M dnSz dn R) ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = lab)
    (hrdx : t.regs.rdx.toBitVec = ptn)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr8 : t.regs.r8.toBitVec = tcell) (hr9 : t.regs.r9.toBitVec = psz)
    (hab1 : Absent nautilBit 512 t.dmem) (hab2 : Absent nautilBit 512 t.dmem)
    (hlev : level < 2147483648) (htc : tcLevel < 2147483648) :
    Eventually (step1 mtcProg.toExecutable)
      (fun st => st.pc = Int64.ofBitVec (BitVec.ofInt 64 targetcellA) ∧
        AtTc t ra (mtcProg.toExecutable.addrOf 21) rows g gw lab ptn labv ptnv level tcLevel dg
          hint tcell tw psz ppos sz pos M dnSz dn R st.data)
      ⟨t, mtcProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨-, hdf, hmem⟩ := hcall
  rw [reserve312] at hmem
  simp only [MArgs] at hmem
  generalize hr : t.regs.rsp.toBitVec = r at hmem
  -- push %r15
  have h1 := (by ecancel : t.dmem =⋆ Owned 8 (r - 8) ⋆ _)
  obtain ⟨b1, hb1, h1⟩ := Owned.elim h1
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h1 (by simp (config := { zetaDelta := true }) only [hr]; bv_omega)
  case h_len => exact hb1
  kstep 0
  tactic =>
  rename_i a1
  have ha1 : a1 = r - 8 := by simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value a1; subst ha1
  have hm1 := Mem.storeInt_sep _ 8 b1 _ _ ⟨h1, hb1⟩ t.regs.r15.toBitVec.toInt
  have hA1 := hab1.store h1 hb1 t.regs.r15.toBitVec.toInt
  have hB1 := hab2.store h1 hb1 t.regs.r15.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 hA1 hB1 ⊢
  -- mov %r9,%r15; push %r14
  have h2 := (by ecancel : dm1 =⋆ Owned 8 (r - 16) ⋆ _)
  obtain ⟨b2, hb2, h2⟩ := Owned.elim h2
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' h2 (by simp (config := { zetaDelta := true }) only [hr]; bv_omega)
  case h_len => exact hb2
  kstep 0
  tactic =>
  rename_i a2
  have ha2 : a2 = r - 16 := by simp (config := { zetaDelta := true }) only [hr]; bv_omega
  clear_value a2; subst ha2
  have hm2 := Mem.storeInt_sep _ 8 b2 _ _ ⟨h2, hb2⟩ t.regs.r14.toBitVec.toInt
  have hA2 := hA1.store h2 hb2 t.regs.r14.toBitVec.toInt
  have hB2 := hB1.store h2 hb2 t.regs.r14.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 hA2 hB2 ⊢
  have h3 := (by ecancel : dm2 =⋆ Owned 8 (r - 24) ⋆ _)
  obtain ⟨b3, hb3, h3⟩ := Owned.elim h3
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb3
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = r - 24 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a3; subst ha3
  have hm3 := Mem.storeInt_sep _ 8 b3 _ _ ⟨h3, hb3⟩ t.regs.r13.toBitVec.toInt
  have hA3 := hA2.store h3 hb3 t.regs.r13.toBitVec.toInt
  have hB3 := hB2.store h3 hb3 t.regs.r13.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 hA3 hB3 ⊢
  have h4 := (by ecancel : dm3 =⋆ Owned 8 (r - 32) ⋆ _)
  obtain ⟨b4, hb4, h4⟩ := Owned.elim h4
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb4
  kstep 0
  tactic =>
  rename_i a4
  have ha4 : a4 = r - 32 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a4; subst ha4
  have hm4 := Mem.storeInt_sep _ 8 b4 _ _ ⟨h4, hb4⟩ t.regs.r12.toBitVec.toInt
  have hA4 := hA3.store h4 hb4 t.regs.r12.toBitVec.toInt
  have hB4 := hB3.store h4 hb4 t.regs.r12.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm4 at hm4 hA4 hB4 ⊢
  have h5 := (by ecancel : dm4 =⋆ Owned 8 (r - 40) ⋆ _)
  obtain ⟨b5, hb5, h5⟩ := Owned.elim h5
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb5
  kstep 0
  tactic =>
  rename_i a5
  have ha5 : a5 = r - 40 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a5; subst ha5
  have hm5 := Mem.storeInt_sep _ 8 b5 _ _ ⟨h5, hb5⟩ t.regs.rbp.toBitVec.toInt
  have hA5 := hA4.store h5 hb5 t.regs.rbp.toBitVec.toInt
  have hB5 := hB4.store h5 hb5 t.regs.rbp.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm5 at hm5 hA5 hB5 ⊢
  have h6 := (by ecancel : dm5 =⋆ Owned 8 (r - 48) ⋆ _)
  obtain ⟨b6, hb6, h6⟩ := Owned.elim h6
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' h6 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb6
  kstep 0
  tactic =>
  rename_i a6
  have ha6 : a6 = r - 48 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a6; subst ha6
  have hm6 := Mem.storeInt_sep _ 8 b6 _ _ ⟨h6, hb6⟩ t.regs.rbx.toBitVec.toInt
  have hA6 := hA5.store h6 hb6 t.regs.rbx.toBitVec.toInt
  have hB6 := hB5.store h6 hb6 t.regs.rbx.toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm6 at hm6 hA6 hB6 ⊢
  have hn7 := (by ecancel : dm6 =⋆ ArgInt (r + 56) (n : Int) ⋆ _)
  obtain ⟨bs7, F7, hbl7, hbv7, hbm7⟩ := StackInt.load hn7
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' hbm7 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 136) = 136#64 from by decide]
    bv_omega
  case h_len => exact hbl7
  kstep 0
  tactic =>
  rename_i vr _
  have hvr : vr = r - 80 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value vr; subst hvr
  have h8 := (by ecancel : dm6 =⋆ Owned 8 (r - 88) ⋆ _)
  obtain ⟨b8, hb8, h8⟩ := Owned.elim h8
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h8 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb8
  kstep 0
  tactic =>
  rename_i a8
  have ha8 : a8 = r - 88 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a8; subst ha8
  simp only [ofNat_toNat_bv]
  have hm8 := Mem.storeInt_sep _ 8 b8 _ _ ⟨h8, hb8⟩ (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs7))).toInt
  have hA8 := hA6.store h8 hb8 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs7))).toInt
  have hB8 := hB6.store h8 hb8 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs7))).toInt
  generalize Mem.storeInt _ _ _ _ = dm8 at hm8 hA8 hB8 ⊢
  have hn9 := (by ecancel : dm8 =⋆ ArgInt (r + 48) (M : Int) ⋆ _)
  obtain ⟨bs9, F9, hbl9, hbv9, hbm9⟩ := StackInt.load hn9
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hbm9 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 136) = 136#64 from by decide]
    bv_omega
  case h_len => exact hbl9
  kstep 0
  tactic =>
  have h10 := (by ecancel : dm8 =⋆ Owned 8 (r - 96) ⋆ _)
  obtain ⟨b10, hb10, h10⟩ := Owned.elim h10
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h10 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb10
  kstep 0
  tactic =>
  rename_i a10
  have ha10 : a10 = r - 96 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a10; subst ha10
  simp only [ofNat_toNat_bv]
  have hm10 := Mem.storeInt_sep _ 8 b10 _ _ ⟨h10, hb10⟩ (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs9))).toInt
  have hA10 := hA8.store h10 hb10 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs9))).toInt
  have hB10 := hB8.store h10 hb10 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs9))).toInt
  generalize Mem.storeInt _ _ _ _ = dm10 at hm10 hA10 hB10 ⊢
  have hn11 := (by ecancel : dm10 =⋆ ArgInt (r + 32) hint ⋆ _)
  obtain ⟨bs11, F11, hbl11, hbv11, hbm11⟩ := StackInt.load hn11
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hbm11 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 128) = 128#64 from by decide]
    bv_omega
  case h_len => exact hbl11
  kstep 0
  tactic =>
  have h12 := (by ecancel : dm10 =⋆ Owned 8 (r - 104) ⋆ _)
  obtain ⟨b12, hb12, h12⟩ := Owned.elim h12
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h12 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb12
  kstep 0
  tactic =>
  rename_i a12
  have ha12 : a12 = r - 104 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a12; subst ha12
  simp only [ofNat_toNat_bv]
  have hm12 := Mem.storeInt_sep _ 8 b12 _ _ ⟨h12, hb12⟩ (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs11))).toInt
  have hA12 := hA10.store h12 hb12 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs11))).toInt
  have hB12 := hB10.store h12 hb12 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs11))).toInt
  generalize Mem.storeInt _ _ _ _ = dm12 at hm12 hA12 hB12 ⊢
  have hn13 := (by ecancel : dm12 =⋆ ArgInt (r + 24) dg ⋆ _)
  obtain ⟨bs13, F13, hbl13, hbv13, hbm13⟩ := StackInt.load hn13
  have hn14 := (by ecancel : dm12 =⋆ ArgInt (r + 16) (tcLevel : Int) ⋆ _)
  obtain ⟨bs14, F14, hbl14, hbv14, hbm14⟩ := StackInt.load hn14
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hbm13 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 128) = 128#64 from by decide]
    bv_omega
  case h_len => exact hbl13
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hbm14 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from by decide]
    bv_omega
  case h_len => exact hbl14
  kstep 0
  tactic =>
  have h15 := (by ecancel : dm12 =⋆ Owned 4 (r - 64) ⋆ _)
  obtain ⟨b15, hb15, h15⟩ := Owned.elim h15
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h15 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from by decide]
    bv_omega
  case h_len => exact hb15
  kstep 0
  tactic =>
  kaddr
  simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 40) = 40#64 from by decide,
    show r - 104 + 40#64 = r - 64 from by bv_omega]
  rw [ofNat32_toNat, hrcx, toInt_ofNat32 hlev]
  have hm15 := Mem.storeInt_sep _ 4 b15 _ _ ⟨h15, hb15⟩ (level : Int)
  have hA15 := hA12.store h15 hb15 (level : Int)
  have hB15 := hB12.store h15 hb15 (level : Int)
  generalize Mem.storeInt _ _ _ _ = dm15 at hm15 hA15 hB15 ⊢
  generalize hst : StatusFlags.mk _ _ _ _ _ _ = st0
  have h16 := (by ecancel : dm15 =⋆ cell 8 (r + 40) targetcellA ⋆ _)
  have h17 := (by ecancel : dm15 =⋆ Owned 8 (r - 112) ⋆ _)
  obtain ⟨b17, hb17, h17⟩ := Owned.elim h17
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h16 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 144) = 144#64 from by decide]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    exact sep_at_eq' h17 (by simp (config := { zetaDelta := true }) only []; bv_omega)
  case h_len => exact hb17
  kstep 0
  tactic =>
  rename_i a18
  have ha18 : a18 = r - 112 := by simp (config := { zetaDelta := true }) only []; bv_omega
  clear_value a18; subst ha18
  have hm18 := Mem.storeInt_sep _ 8 b17 _ _ ⟨h17, hb17⟩
    (mtcProg.toExecutable.addrOf 21).toBitVec.toInt
  have hA18 := hA15.store h17 hb17 (mtcProg.toExecutable.addrOf 21).toBitVec.toInt
  have hB18 := hB15.store h17 hb17 (mtcProg.toExecutable.addrOf 21).toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm18 at hm18 hA18 hB18 ⊢
  refine .done _ ⟨?_, ?_⟩
  · exact congrArg Int64.ofBitVec (by decide)
  have e1 := argInt_of (by ecancel : dm18 =⋆ Eq ((Int.toBytes 8
    (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs11))).toInt).At (r - 104)) ⋆ _)
    (setWidth_ofInt32 _ _ hbv11)
  clear hm18
  have e2 := argInt_of (by ecancel : dm18 =⋆ Eq ((Int.toBytes 8
    (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs9))).toInt).At (r - 96)) ⋆ _)
    (setWidth_ofInt32 _ _ hbv9)
  clear e1
  have e3 := argInt_of (by ecancel : dm18 =⋆ Eq ((Int.toBytes 8
    (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes bs7))).toInt).At (r - 88)) ⋆ _)
    (setWidth_ofInt32 _ _ hbv7)
  clear e2
  refine ⟨by simp only [hr], hdf, rfl, hA18, hB18, ?_, hrdi, hrsi, hrdx, hrcx, ?_, hr8, hrdx, hrsi, hr9⟩
  · simp only [hr, TRest, MOwn, SavedC]
    ecancel
  · simp only
    rw [setWidth_ofInt32 _ _ hbv14, BitVec.ofInt_natCast]

end Entry

/-! ## After `targetcell` returns -/

/-- The fixed data of a run of `maketargetcell`: its entry state `t`, return address `ra` and
arguments (all but `*tcellsize`, `*cellpos` and the target cell's words, which it writes). -/
structure Par (n : Nat) where
  t : MachineData
  ra : Int64
  rows : Hex.SparseGraph n
  g : BitVec 64
  gw : SgLoc
  lab : BitVec 64
  ptn : BitVec 64
  labv : Array Nat
  ptnv : Array Nat
  level : Nat
  tcLevel : Nat
  dg : Int
  hint : Int
  tcell : BitVec 64
  psz : BitVec 64
  ppos : BitVec 64
  M : Nat
  dnSz : Int
  dn : Int
  R : Mem 64 → Prop

/-- The entry `rsp`. -/
def Par.r {n : Nat} (c : Par n) : BitVec 64 := c.t.regs.rsp.toBitVec

/-- The memory nothing after `targetcell` touches. -/
def Fr {n : Nat} (c : Par n) : Mem 64 → Prop :=
  Owned 8 (c.r - 112) ⋆ (Owned 152 (c.r - 264) ⋆ (ArgInt (c.r - 104) c.hint ⋆
    (ArgInt (c.r - 96) c.M ⋆ (ArgInt (c.r - 88) n ⋆ (SgAt c.g c.gw c.rows ⋆
    (NausparseAt c.dnSz c.dn ⋆ (Heap ⋆ (Owned 8 (c.r - 72) ⋆ (Owned 8 (c.r - 56) ⋆
    (SavedC c.r c.t ⋆ (RetCell c.ra c.r ⋆ (ArgInt (c.r + 16) c.tcLevel ⋆ (ArgInt (c.r + 24) c.dg ⋆
    (ArgInt (c.r + 32) c.hint ⋆ (cell 8 (c.r + 40) targetcellA ⋆ (ArgInt (c.r + 56) n ⋆
      c.R))))))))))))))))

/-- The memory after `targetcell`: `X` at `r - 80` (a callee's return address slot), `L` at
`r - 64` (8 bytes), the target cell's words `tw`, `*tcellsize = sz`, `*cellpos = pos`. -/
def MS {n : Nat} (c : Par n) (X L : Mem 64 → Prop) (tw : Nat → BitVec 64) (sz pos : Int) :
    Mem 64 → Prop :=
  X ⋆ (L ⋆ (CellsAt 8 c.tcell (words tw) c.M ⋆ (cell 4 c.psz sz ⋆ (cell 4 c.ppos pos ⋆
    (cell 8 (c.r + 8) (ptr c.ppos) ⋆ (ArgInt (c.r + 48) c.M ⋆
    (CellsAt 4 c.lab (arrInt c.labv) n ⋆ (CellsAt 4 c.ptn (arrInt c.ptnv) n ⋆ Fr c))))))))

/-- The state after `targetcell`, up to the registers that vary. -/
structure St {n : Nat} (c : Par n) (X L : Mem 64 → Prop) (tw : Nat → BitVec 64) (sz pos : Int)
    (s : MachineData) : Prop where
  df : s.df = false
  rom : s.rom = c.t.rom
  abs : Absent nautilBit 512 s.dmem
  mem : s.dmem =⋆ MS c X L tw sz pos
  rbx : s.regs.rbx.toBitVec = c.tcell
  rbp : s.regs.rbp.toBitVec = c.ptn
  r14 : s.regs.r14.toBitVec = c.lab
  r15 : s.regs.r15.toBitVec = c.psz

/-- `level` and 4 unused bytes at `r - 64`. -/
abbrev LevC {n : Nat} (c : Par n) : Mem 64 → Prop := cell 4 (c.r - 64) c.level ⋆ Owned 4 (c.r - 60)

theorem low32_succ {x : BitVec 64} {i : Nat} (h : x.setWidth 32 = BitVec.ofNat 32 i) :
    (x + 1#64).setWidth 32 = BitVec.ofNat 32 (i + 1) := by
  apply BitVec.eq_of_toNat_eq
  have := congrArg BitVec.toNat h
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat, BitVec.toNat_add] at this ⊢
  omega

theorem ofNat32_setWidth64 (x : BitVec 32) : BitVec.ofNat 32 (x.setWidth 64).toNat = x := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
  omega

theorem zero_add_mul4 (k : Nat) :
    0#64 + BitVec.ofNat 64 k * BitVec.ofInt 64 ((4 : Nat) : Int) = BitVec.ofNat 64 (4 * k) := by
  rw [BitVec.zero_add, BitVec.ofInt_natCast, ← BitVec.ofNat_mul, Nat.mul_comm]

theorem levc_owned {m : Mem 64} {a b : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (hb : b = a + 4#64) (h : m =⋆ cell 4 a v ⋆ (Owned 4 b ⋆ F)) : m =⋆ Owned 8 a ⋆ F := by
  rw [owned_cut 4 4 a b rfl hb (by omega), sep_assoc]
  exact Owned.intro h (Int.toBytes_length _ _)

/-- At `memset`'s entry (`call` at index 50): `memset(tcell, 0, 8 m)`, with `r9 = 4 (i + 1)` saved
at `r - 64`, `*tcellsize = j - i + 1` stored, `r12d = j`, `r13d = i`. -/
structure AtMs {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (pos : Int) (i j : Nat) (retA : Int64)
    (s : MachineData) : Prop where
  st : St c (RetCell retA (c.r - 80)) (cell 8 (c.r - 64) (BitVec.ofNat 64 (4 * (i + 1))).toInt) tw
    ((j - i + 1 : Nat) : Int) pos s
  rsp : s.regs.rsp.toBitVec = c.r - 80
  rdi : s.regs.rdi.toBitVec = c.tcell
  rsi : s.regs.rsi.toBitVec.setWidth 8 = 0#8
  rdx : s.regs.rdx.toBitVec.toNat = 8 * c.M
  r12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 j
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i

/-- The `r9` saved at `r - 64` across `memset`. -/
abbrev R9C {n : Nat} (c : Par n) (i : Nat) : Mem 64 → Prop :=
  cell 8 (c.r - 64) (BitVec.ofNat 64 (4 * (i + 1))).toInt

/-- At `L4060f8` (index 62), position `k` of the target cell `[i, j]`: `rcx = &lab[k]`,
`rsi = &lab[j + 1]`, and the target cell's words `tw`. -/
structure LoopAt {n : Nat} (c : Par n) (pos : Int) (i j k : Nat) (tw : Nat → BitVec 64)
    (s : MachineData) : Prop where
  st : St c (Owned 8 (c.r - 80)) (R9C c i) tw ((j - i + 1 : Nat) : Int) pos s
  rsp : s.regs.rsp.toBitVec = c.r - 72
  rcx : s.regs.rcx.toBitVec = cellAddr 4 c.lab k
  rsi : s.regs.rsi.toBitVec = cellAddr 4 c.lab (j + 1)
  r13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i

theorem rcx_lab {x lab : BitVec 64} (h : x = lab) (i : Nat) :
    x + BitVec.ofNat 64 (4 * (i + 1)) * BitVec.ofInt 64 ((1 : Nat) : Int) +
      BitVec.ofInt 64 (-4 : Int64).toInt = cellAddr 4 lab i := by
  subst h
  rw [show ((-4 : Int64).toInt) = -4 from by decide,
    show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one, cellAddr,
    show BitVec.ofInt 64 (-4) = -4#64 from rfl, show 4 * (i + 1) = 4 * i + 4 by omega,
    BitVec.ofNat_add]
  generalize BitVec.ofNat 64 (4 * i) = y
  bv_omega

theorem rsi_lab {x lab : BitVec 64} (h : x = lab) (j : Nat) :
    x + BitVec.ofNat 64 j * BitVec.ofInt 64 ((4 : Nat) : Int) +
      BitVec.ofInt 64 (Int64.toInt 4) = cellAddr 4 lab (j + 1) := by
  subst h
  rw [show Int64.toInt 4 = 4 from by decide, cellAddr,
    show BitVec.ofInt 64 ((4 : Nat) : Int) = BitVec.ofNat 64 4 from rfl,
    show BitVec.ofInt 64 (4 : Int) = BitVec.ofNat 64 4 from rfl,
    show 4 * (j + 1) = j * 4 + 4 by omega, BitVec.ofNat_add, BitVec.ofNat_mul]
  generalize BitVec.ofNat 64 j = y
  bv_omega

/-- The first `k - i` elements of the target cell `lab[i..]`, as a set. -/
def Wk (n : Nat) (labv : Array Nat) (i k : Nat) : VSet n :=
  (List.range (k - i)).foldl (fun w o => w.insert labv[i + o]!) VSet.empty

theorem wk_succ (n : Nat) (labv : Array Nat) {i k : Nat} (hik : i ≤ k) :
    Wk n labv i (k + 1) = (Wk n labv i k).insert labv[k]! := by
  unfold Wk
  rw [show k + 1 - i = (k - i) + 1 by omega, List.range_succ, List.foldl_append]
  simp only [List.foldl_cons, List.foldl_nil]
  rw [show i + (k - i) = k by omega]

theorem wk_eq (n : Nat) (labv : Array Nat) (i j : Nat) :
    Wk n labv i (j + 1) = Hex.GraphIso.Nauty.worksetOf n labv i j := rfl

theorem wk_self (n : Nat) (labv : Array Nat) (i : Nat) : Wk n labv i i = VSet.empty := by
  simp [Wk]

theorem reserve312' (r : BitVec 64) :
    Reserve 264 r = Owned 152 (r - 264) ⋆ (Owned 8 (r - 112) ⋆ (Owned 8 (r - 104) ⋆
      (Owned 8 (r - 96) ⋆ (Owned 8 (r - 88) ⋆ (Owned 8 (r - 80) ⋆ (Owned 8 (r - 72) ⋆
      (Owned 8 (r - 64) ⋆ (Owned 8 (r - 56) ⋆ (Owned 8 (r - 48) ⋆
      (Owned 8 (r - 40) ⋆ (Owned 8 (r - 32) ⋆ (Owned 8 (r - 24) ⋆ (Owned 8 (r - 16) ⋆
      Owned 8 (r - 8)))))))))))))) := by
  rw [Reserve, owned_cut 152 112 _ (r - 112) rfl (by bv_omega) (by omega),
    owned_cut 8 104 _ (r - 104) rfl (by bv_omega) (by omega),
    owned_cut 8 96 _ (r - 96) rfl (by bv_omega) (by omega),
    owned_cut 8 88 _ (r - 88) rfl (by bv_omega) (by omega),
    owned_cut 8 80 _ (r - 80) rfl (by bv_omega) (by omega),
    owned_cut 8 72 _ (r - 72) rfl (by bv_omega) (by omega),
    owned_cut 8 64 _ (r - 64) rfl (by bv_omega) (by omega),
    owned_cut 8 56 _ (r - 56) rfl (by bv_omega) (by omega),
    owned_cut 8 48 _ (r - 48) rfl (by bv_omega) (by omega),
    owned_cut 8 40 _ (r - 40) rfl (by bv_omega) (by omega),
    owned_cut 8 32 _ (r - 32) rfl (by bv_omega) (by omega),
    owned_cut 8 24 _ (r - 24) rfl (by bv_omega) (by omega),
    owned_cut 8 16 _ (r - 16) rfl (by bv_omega) (by omega),
    owned_cut 8 8 _ (r - 8) rfl (by bv_omega) (by omega)]
  congr 2

theorem cell_owned {m : Mem 64} {k : Nat} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ cell k a v ⋆ F) : m =⋆ Owned k a ⋆ F :=
  Owned.intro h (Int.toBytes_length _ _)

theorem argInt_owned {m : Mem 64} {a : BitVec 64} {v : Int} {F : Mem 64 → Prop}
    (h : m =⋆ ArgInt a v ⋆ F) : m =⋆ Owned 8 a ⋆ F :=
  sep_mono (fun _ ⟨_, _, hc⟩ => ⟨_, Int.toBytes_length _ _, hc⟩) (fun _ h => h) h

theorem ptr_bytes (p : BitVec 64) : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (ptr p))) = p := by
  rw [ofInt_ofBytes_toBytes 64 8 rfl, ptr, BitVec.ofInt_natCast, BitVec.ofNat_toNat,
    BitVec.setWidth_eq]

theorem tc_call {n : Nat} {m : Mem 64} {r : BitVec 64} {ra' : Int64} {rows : Hex.SparseGraph n}
    {g : BitVec 64} {gw : SgLoc} {lab ptn : BitVec 64} {labv ptnv : Array Nat}
    {level : Nat} {hint : Int} {M : Nat} {dnSz dn : Int} {X : Mem 64 → Prop}
    (h : m =⋆ RetCell ra' (r - 112) ⋆ (Owned 152 (r - 264) ⋆ (ArgInt (r - 104) hint ⋆
      (ArgInt (r - 96) M ⋆ (ArgInt (r - 88) n ⋆ (SgAt g gw rows ⋆
      (PartAt lab ptn n level labv ptnv ⋆ (NausparseAt dnSz dn ⋆ (Heap ⋆ X))))))))) :
    m =⋆ RetCell ra' (r - 112) ⋆ (Reserve 152 (r - 112) ⋆
      TArgsS (r - 112) rows g gw lab ptn labv ptnv level hint M dnSz dn X) := by
  rw [TArgsS_heap]; unfold Reserve
  rw [show r - 112 - BitVec.ofNat 64 152 = r - 264 by bv_omega, show r - 112 + 8 = r - 104 by bv_omega,
    show r - 112 + 16 = r - 96 by bv_omega, show r - 112 + 24 = r - 88 by bv_omega]
  exact h

theorem tc_ret {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) {m : Mem 64}
    (h : m =⋆ Owned 8 (c.r - 112) ⋆ (Reserve 152 (c.r - 112) ⋆ TArgsS (c.r - 112) c.rows c.g c.gw
      c.lab c.ptn c.labv c.ptnv c.level c.hint c.M c.dnSz c.dn (TRest c.r c.t c.ra c.level
        (MOwn c.r c.tcLevel c.dg c.hint c.tcell tw c.psz c.ppos sz pos c.M n) c.R))) :
    m =⋆ MS c (Owned 8 (c.r - 80)) (LevC c) tw sz pos := by
  rw [TArgsS_heap] at h; unfold Reserve TRest MOwn at h
  rw [show c.r - 112 - BitVec.ofNat 64 152 = c.r - 264 by bv_omega,
    show c.r - 112 + 8 = c.r - 104 by bv_omega, show c.r - 112 + 16 = c.r - 96 by bv_omega,
    show c.r - 112 + 24 = c.r - 88 by bv_omega] at h
  have h2 := (PartAt.elim (by ecancel : m =⋆ PartAt c.lab c.ptn n c.level c.labv c.ptnv ⋆ _)).2
  clear h
  have t := (by ecancel : m =⋆ Owned 8 (c.r - 80) ⋆ (cell 4 (c.r - 64) c.level ⋆ (Owned 4 (c.r - 60) ⋆ (CellsAt 8 c.tcell (words tw) c.M ⋆ (cell 4 c.psz sz ⋆ (cell 4 c.ppos pos ⋆ (cell 8 (c.r + 8) (ptr c.ppos) ⋆ (ArgInt (c.r + 48) c.M ⋆ (CellsAt 4 c.lab (arrInt c.labv) n ⋆ (CellsAt 4 c.ptn (arrInt c.ptnv) n ⋆ (Owned 8 (c.r - 112) ⋆ (Owned 152 (c.r - 264) ⋆ (ArgInt (c.r - 104) c.hint ⋆ (ArgInt (c.r - 96) c.M ⋆ (ArgInt (c.r - 88) n ⋆ (SgAt c.g c.gw c.rows ⋆ (NausparseAt c.dnSz c.dn ⋆ (Heap ⋆ (Owned 8 (c.r - 72) ⋆ (Owned 8 (c.r - 56) ⋆ (SavedC c.r c.t ⋆ (RetCell c.ra c.r ⋆ (ArgInt (c.r + 16) c.tcLevel ⋆ (ArgInt (c.r + 24) c.dg ⋆ (ArgInt (c.r + 32) c.hint ⋆ (cell 8 (c.r + 40) targetcellA ⋆ (ArgInt (c.r + 56) n ⋆ _)))))))))))))))))))))))))))
  rw [sep_emp] at t
  unfold MS Fr LevC
  rw [sep_assoc]
  exact t

/-- `memset`'s frame. -/
def MR {n : Nat} (c : Par n) (i : Nat) (sz pos : Int) : Mem 64 → Prop :=
  R9C c i ⋆ (cell 4 c.psz sz ⋆ (cell 4 c.ppos pos ⋆ (cell 8 (c.r + 8) (ptr c.ppos) ⋆
    (ArgInt (c.r + 48) c.M ⋆ (CellsAt 4 c.lab (arrInt c.labv) n ⋆
    (CellsAt 4 c.ptn (arrInt c.ptnv) n ⋆ Fr c))))))

theorem ms_pre {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (i : Nat) (sz pos : Int)
    {m : Mem 64} {X : Mem 64 → Prop} (a : BitVec 64) (h : m =⋆ MS c X (R9C c i) tw sz pos) :
    m =⋆ X ⋆ (Reserve 0 a ⋆ (CellsAt 8 c.tcell (words tw) c.M ⋆ MR c i sz pos)) := by
  simp only [Reserve, Owned.zero, emp_sep]
  unfold MS at h
  unfold MR
  ecancel

theorem ms_post {n : Nat} (c : Par n) (i : Nat) (sz pos : Int) {m : Mem 64} (a : BitVec 64)
    (h : m =⋆ Owned 8 (c.r - 80) ⋆ (Reserve 0 a ⋆ (CellsAt 8 c.tcell (fun _ => 0) c.M ⋆
      MR c i sz pos))) :
    m =⋆ MS c (Owned 8 (c.r - 80)) (R9C c i) (fun _ => 0#64) sz pos := by
  simp only [Reserve, Owned.zero, emp_sep] at h
  rw [words_zero] at h
  unfold MR at h
  unfold MS
  ecancel

section B
variable [WellFormedLayout mtcProg]

/-- What follows the scan for the end `j` of the target cell, at `L4060ae` (index 40). -/
def KB {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) (i : Nat)
    (P : MachineState → Prop) : Prop :=
  ∀ s', St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s' →
    s'.regs.rsp.toBitVec = c.r - 72 →
    s'.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 (cellEnd c.ptnv c.level (i + 1)) →
    s'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
    s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (cellEnd c.ptnv c.level (i + 1) - i + 1) →
    s'.regs.r9.toBitVec = BitVec.ofNat 64 (4 * (i + 1)) →
    Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 40⟩

set_option pp.rawOnError true in
set_option maxHeartbeats 2000000 in
/-- `L406098`: `mov %eax,%r12d; add $1,%rax; cmp %ecx,-4(%rbp,%rax,4); jg L406098`, at
position `k` of the scan; at the cell's end `j = k`, `eax = j - i + 1`. -/
theorem scan_step {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) (i : Nat)
    (hok : PartOk n c.level c.labv c.ptnv) (hn : n < 2 ^ 30) (hlev : c.level < 2 ^ 31)
    (hi : i + 1 < n) {P : MachineState → Prop} (hK : KB c tw sz pos i P)
    (k : Nat) (s : MachineData) (hik : i + 2 ≤ k) (hkj : k ≤ cellEnd c.ptnv c.level (i + 1))
    (ha : St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 72)
    (hrax : s.regs.rax.toBitVec = BitVec.ofNat 64 k)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (4 * (i + 1)))
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level)
    (hnext : ∀ s', St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s' →
      k < cellEnd c.ptnv c.level (i + 1) →
      s'.regs.rsp.toBitVec = c.r - 72 → s'.regs.rax.toBitVec = BitVec.ofNat 64 (k + 1) →
      s'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      s'.regs.r9.toBitVec = BitVec.ofNat 64 (4 * (i + 1)) →
      s'.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level →
      Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 32⟩) :
    Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 32⟩ := by
  replace hK := Hide.mk hK
  replace hnext := Hide.mk hnext
  have hce := NautyVerified.Spec.cellEnd_spec hok.ptnSize hi hok.ptnLast
  have hkn : k < n := by omega
  have hm := ha.mem
  unfold MS at hm
  obtain ⟨Fp, hFp⟩ := CellsAt.load (by ecancel : s.dmem =⋆ CellsAt 4 c.ptn (arrInt c.ptnv) n ⋆ _) hkn
  sym =>
  kstep 2
  tactic =>
  rename_i v1 _
  have hv1 : v1 = BitVec.ofNat 64 (k + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', hrax, one_add_ofNat64]
    apply BitVec.eq_of_toNat_eq; simp; try omega
  clear_value v1; subst hv1
  simp only [ofNat32_toNat, hrax]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFp ?_
    kaddr
    rw [ha.rbp, idx_m4]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hok.ptnSmall k hkn
  have hcnd : (!st.zf && (st.sf == st.of)) = decide (c.level < c.ptnv[k]!) := by
    rw [← hst]
    simp only
    rw [cond_g32]
    simp only [ofNat32_toNat, hrcx, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_lt]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  by_cases hlt : c.level < c.ptnv[k]!
  · simp only [hlt, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    have hkj' : k < cellEnd c.ptnv c.level (i + 1) := by
      rcases Nat.lt_or_ge k (cellEnd c.ptnv c.level (i + 1)) with h | h
      · exact h
      · exact absurd hce.2.2.1 (by rw [show cellEnd c.ptnv c.level (i + 1) = k by omega]; omega)
    exact hnext.out _ ⟨ha.df, ha.rom, ha.abs, ha.mem, ha.rbx, ha.rbp, ha.r14, ha.r15⟩ hkj' hrsp rfl
      hr13 hr9 hrcx
  · simp only [hlt, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hkj' : k = cellEnd c.ptnv c.level (i + 1) := by
      rcases Nat.lt_or_ge k (cellEnd c.ptnv c.level (i + 1)) with h | h
      · exact absurd (hce.2.2.2 k (by omega) h) hlt
      · omega
    sym =>
    kstep 3
    tactic =>
    rename_i va _
    have hva : va = BitVec.ofNat 32 (k - i + 1) := by
      simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq, hr13]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_add, BitVec.toNat_sub, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    clear_value va; subst hva
    subst hkj'
    refine hK.out _ ⟨ha.df, ha.rom, ha.abs, ha.mem, ha.rbx, ha.rbp, ha.r14, ha.r15⟩ hrsp ?_ hr13
      (by simp only; exact low32_low64) hr9
    show (BitVec.setWidth 64 (BitVec.setWidth 32 (BitVec.ofNat 64 _))).setWidth 32 = _
    rw [low32_low64]
    apply BitVec.eq_of_toNat_eq; simp

/-- The scan from position `k`. -/
theorem scan_loop {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) (i : Nat)
    (hok : PartOk n c.level c.labv c.ptnv) (hn : n < 2 ^ 30) (hlev : c.level < 2 ^ 31)
    (hi : i + 1 < n) {P : MachineState → Prop} (hK : KB c tw sz pos i P) :
    ∀ (d k : Nat) (s : MachineData), cellEnd c.ptnv c.level (i + 1) - k = d → i + 2 ≤ k →
      k ≤ cellEnd c.ptnv c.level (i + 1) →
      St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s → s.regs.rsp.toBitVec = c.r - 72 →
      s.regs.rax.toBitVec = BitVec.ofNat 64 k →
      s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      s.regs.r9.toBitVec = BitVec.ofNat 64 (4 * (i + 1)) →
      s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 c.level →
      Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 32⟩ := by
  intro d
  induction d with
  | zero =>
    intro k s hd hik hkj ha hrsp hrax hr13 hr9 hrcx
    exact scan_step c tw sz pos i hok hn hlev hi hK k s hik hkj ha hrsp hrax hr13 hr9 hrcx
      fun _ _ hlt => absurd hlt (by omega)
  | succ d ih =>
    intro k s hd hik hkj ha hrsp hrax hr13 hr9 hrcx
    exact scan_step c tw sz pos i hok hn hlev hi hK k s hik hkj ha hrsp hrax hr13 hr9 hrcx
      fun s' ha' hlt hrsp' hrax' hr13' hr9' hrcx' =>
        ih (k + 1) s' (by omega) (by omega) (by omega) ha' hrsp' hrax' hr13' hr9' hrcx'

set_option maxHeartbeats 2000000 in
/-- `add $32,%rsp; mov 8(%rsp),%ecx; lea 1(%rax),%r12d; mov %eax,%r13d; movslq %r12d,%rax;
lea (,%rax,4),%r9; cmp (%rbp,%rax,4),%ecx; jge`: `i = targetcell(..)` in `eax`. -/
theorem b1_spec {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) (s : MachineData)
    (i : Nat) (ha : St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 104)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hok : PartOk n c.level c.labv c.ptnv) (hi : i + 1 < n) (hn : n < 2 ^ 30)
    (hlev : c.level < 2 ^ 31) {P : MachineState → Prop} (hK : KB c tw sz pos i P) :
    Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 21⟩ := by
  have hloop := scan_loop c tw sz pos i hok hn hlev hi hK
  replace hK := Hide.mk hK
  replace hloop := Hide.mk hloop
  have hce := NautyVerified.Spec.cellEnd_spec hok.ptnSize hi hok.ptnLast
  have hm := ha.mem
  unfold MS LevC at hm
  have hl := (by ecancel : s.dmem =⋆ cell 4 (c.r - 64) c.level ⋆ _)
  sym =>
  kstep 2
  case h_mem => tactic =>
    refine sep_at_eq' hl ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v1 _
  have hv1 : v1 = c.r - 72 := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value v1; subst hv1
  obtain ⟨Fp, hFp⟩ := CellsAt.load (by ecancel : s.dmem =⋆ CellsAt 4 c.ptn (arrInt c.ptnv) n ⋆ _) hi
  sym =>
  kstep 4
  tactic =>
  kaddr
  simp only [show BitVec.ofInt 64 (Int64.toInt 1) = 1#64 from by decide,
    show BitVec.ofInt 64 (Int64.toInt 0) = 0#64 from by decide, BitVec.add_zero]
  simp only [low32_succ hrax, ofNat32_setWidth64, signExtend_ofNat32 (show i + 1 < 2 ^ 31 by omega),
    ofNat32_toNat, hrax, idx_cell, ofInt_ofBytes_toBytes 32 4 rfl, BitVec.ofInt_natCast]
  generalize StatusFlags.mk _ _ _ _ _ _ = st1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFp ?_
    kaddr
    rw [idx_cell, ha.rbp]
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
  refine gen_status _ _ fun st hst => ?_
  simp only at hst ⊢
  have hpc := hok.ptnSmall (i + 1) hi
  have hcnd : (st.sf == st.of) = decide (c.ptnv[i + 1]! ≤ c.level) := by
    rw [← hst]
    simp only
    rw [cond_ge32]
    simp only [ofNat_toNat_bv, ofNat32_setWidth64, ofInt_ofBytes_toBytes 32 4 rfl, arrInt, toInt_ofInt32_nat hpc,
      toInt_ofNat32 hlev, Int.ofNat_le]
  sym => kstep 1; tactic =>
  simp only [hcnd]
  have hr9 : (0#64 + BitVec.ofNat 64 (i + 1) * 4#64) = BitVec.ofNat 64 (4 * (i + 1)) := by
    rw [BitVec.zero_add, show (4#64) = BitVec.ofNat 64 4 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  by_cases hle : c.ptnv[i + 1]! ≤ c.level
  · simp only [hle, decide_true, ↓reduceIte]
    have hj : cellEnd c.ptnv c.level (i + 1) = i + 1 := by
      rcases Nat.lt_or_ge (i + 1) (cellEnd c.ptnv c.level (i + 1)) with h | h
      · exact absurd hle (by have := hce.2.2.2 (i + 1) (by omega) h; omega)
      · omega
    sym =>
    kstep 2
    tactic =>
    refine hK.out _ ⟨ha.df, ha.rom, ha.abs, ha.mem, ha.rbx, ha.rbp, ha.r14, ha.r15⟩ rfl ?_ ?_ ?_ hr9
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 (i + 1))).setWidth 32 = _
      rw [low32_low64, hj]
    · show (BitVec.setWidth 64 (BitVec.ofNat 32 i)).setWidth 32 = _
      rw [low32_low64]
    · show (2#64).setWidth 32 = _
      rw [hj, show i + 1 - i + 1 = 2 by omega]
      rfl
  · simp only [hle, decide_false, Bool.false_eq_true, ↓reduceIte]
    have hj : i + 2 ≤ cellEnd c.ptnv c.level (i + 1) := by
      rcases Nat.lt_or_ge (i + 1) (cellEnd c.ptnv c.level (i + 1)) with h | h
      · omega
      · exact absurd hce.2.2.1 (by rw [show cellEnd c.ptnv c.level (i + 1) = i + 1 by omega]; omega)
    sym =>
    kstep 3
    tactic =>
    rename_i a
    have hav : a.setWidth 32 = BitVec.ofNat 32 (i + 2) := by
      simp (config := { zetaDelta := true }) only [address_size, ofNat_toNat_bv,
        show BitVec.ofInt 64 (Int64.toInt 2) = 2#64 from by decide, BitVec.ofInt_toInt,
        ofInt_zero64, BitVec.add_zero]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_setWidth, BitVec.toNat_add, BitVec.toNat_ofNat]
      omega
    exact hloop.out _ (i + 2) _ rfl (Nat.le_refl _) hj
      ⟨ha.df, ha.rom, ha.abs, ha.mem, ha.rbx, ha.rbp, ha.r14, ha.r15⟩ rfl
      (by show BitVec.signExtend 64 (BitVec.setWidth 32 a) = _
          rw [hav, signExtend_ofNat32 (by omega)])
      (by show (BitVec.setWidth 64 (BitVec.ofNat 32 i)).setWidth 32 = _
          rw [low32_low64]) hr9
      (by show (BitVec.setWidth 64 (BitVec.ofNat 32 c.level)).setWidth 32 = _
          rw [low32_low64])


set_option maxHeartbeats 2000000 in
/-- `L4060ae`: `*tcellsize = j - i + 1`, then `EMPTYSET(tcell, m)` (`memset`): the guard
`tcell < tcell + 8 m` holds. -/
theorem b3_spec {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) (i j : Nat)
    (s : MachineData) (ha : St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 72)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 j)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (j - i + 1))
    (hr9 : s.regs.r9.toBitVec = BitVec.ofNat 64 (4 * (i + 1)))
    (hij : i < j) (hjn : j < n) (hn : n < 2 ^ 30) (hM0 : 0 < c.M) (hM : c.M < 33554432)
    (htc : c.tcell.toNat + 8 * c.M < 2 ^ 64) :
    Eventually (step1 mtcProg.toExecutable)
      (fun st => st.pc = mtcProg.toExecutable.addrOf 51 + -18386 ∧
        AtMs c tw pos i j (mtcProg.toExecutable.addrOf 51) st.data)
      ⟨s, mtcProg.toExecutable.addrOf 40⟩ := by
  have hm := ha.mem
  unfold MS at hm
  have hnM := (by ecancel : s.dmem =⋆ ArgInt (c.r + 48) c.M ⋆ _)
  obtain ⟨bsM, FM, hblM, hbvM, hbmM⟩ := StackInt.load hnM
  have hps := (by ecancel : s.dmem =⋆ cell 4 c.psz sz ⋆ _)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hbmM ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 120) = 120#64 from by decide]
    bv_omega
  case h_len => exact hblM
  kstep 0
  tactic =>
  simp only [hbvM, BitVec.ofInt_natCast, signExtend_ofNat32 (show c.M < 2 ^ 31 by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hps ?_
    kaddr
    rw [ha.r15]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [ofNat32_toNat, hrax, ha.r15, toInt_ofNat32 (show j - i + 1 < 2 ^ 31 by omega)]
  have hm1 := Mem.storeInt_sep _ 4 _ _ _ ⟨hps, Int.toBytes_length _ _⟩ ((j - i + 1 : Nat) : Int)
  have hA1 := ha.abs.store hps (Int.toBytes_length _ _) ((j - i + 1 : Nat) : Int)
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 hA1 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i cnt
  have hcnt : cnt = 3 := by simp (config := { zetaDelta := true })
  clear_value cnt; subst hcnt
  simp only [show ((3 : Nat) == 0) = false from rfl, show ((3 : Nat) == 1) = false from rfl,
    show (3 : Nat) < 64 from by decide, Bool.false_eq_true, ↓reduceIte]
  have hw : BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofNat 64 c.M).toNat).toNat <<< 3 =
      BitVec.ofNat 64 (8 * c.M) := by
    rw [ofNat_toNat_bv, ofNat_toNat_bv, BitVec.shiftLeft_eq_mul_twoPow]
    apply BitVec.eq_of_toNat_eq
    simp
    omega
  simp only [hw]
  sym =>
  kstep 2
  tactic =>
  rename_i vs st
  have hcf : st.cf = true := by
    simp (config := { zetaDelta := true }) only [st, vs, address_size, ofNat_toNat_u64,
      BitVec.ofInt_toInt, BitVec.setWidth_eq, ofInt_toInt_mul, ofInt_zero64, ofNat_toNat_bv,
      ofInt_disp_zero, BitVec.add_zero, ofNat_toNat_shr0', ha.rbx]
    rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
    simp only [show ∀ x : BitVec 64, x.unsigned = (x.toNat : Int) from fun _ => rfl]
    rw [cond_b64]
    simp only [decide_eq_true_eq, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  clear_value st vs
  sym =>
  kstep 1
  tactic =>
  simp only [hcf, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  kaddr
  rw [show BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 from rfl, BitVec.mul_one]
  simp only [ha.rbx]
  have h64 := levc_owned (F := _) (show c.r - 60 = c.r - 64 + 4#64 by bv_omega)
    (by ecancel : dm1 =⋆ cell 4 (c.r - 64) c.level ⋆ (Owned 4 (c.r - 60) ⋆ _))
  obtain ⟨b64, hb64, h64⟩ := Owned.elim h64
  sym =>
  kstep 3
  case h_mem => tactic =>
    refine sep_at_eq' h64 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide, hrsp]
    bv_omega
  case h_len => exact hb64
  kstep 0
  tactic =>
  rename_i vdi _ vsi _
  have hvdi : vdi = c.tcell := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_bv]
    bv_omega
  have hvsi : vsi = 0#32 := by
    simp (config := { zetaDelta := true }) only [BitVec.xor_self]
  clear_value vdi vsi; subst hvdi hvsi
  kaddr
  simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide, hrsp,
    show c.r - 72 + 8#64 = c.r - 64 from by bv_omega, hr9]
  have hm2 := Mem.storeInt_sep _ 8 b64 _ _ ⟨h64, hb64⟩ (BitVec.ofNat 64 (4 * (i + 1))).toInt
  have hA2 := hA1.store h64 hb64 (BitVec.ofNat 64 (4 * (i + 1))).toInt
  generalize Mem.storeInt _ _ _ _ = dm2 at hm2 hA2 ⊢
  generalize StatusFlags.mk _ _ _ _ _ _ = st2
  have h80 := (by ecancel : dm2 =⋆ Owned 8 (c.r - 80) ⋆ _)
  obtain ⟨b80, hb80, h80⟩ := Owned.elim h80
  sym =>
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h80 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact hb80
  kstep 0
  tactic =>
  rename_i a3
  have ha3 : a3 = c.r - 80 := by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  clear_value a3; subst ha3
  have hm3 := Mem.storeInt_sep _ 8 b80 _ _ ⟨h80, hb80⟩
    (mtcProg.toExecutable.addrOf 51).toBitVec.toInt
  have hA3 := hA2.store h80 hb80 (mtcProg.toExecutable.addrOf 51).toBitVec.toInt
  generalize Mem.storeInt _ _ _ _ = dm3 at hm3 hA3 ⊢
  refine .done _ ⟨rfl, ⟨⟨ha.df, ha.rom, hA3, ?_, ha.rbx, ha.rbp, ha.r14, ha.r15⟩, rfl, rfl, rfl,
    ?_, hr12, hr13⟩⟩
  · unfold MS
    ecancel
  · show (BitVec.ofNat 64 (8 * c.M)).toNat = _
    simp only [BitVec.toNat_ofNat]
    omega



set_option maxHeartbeats 2000000 in
/-- `cltq; or %rdx,(%rbx,%rax,8); cmp %rsi,%rcx; jne L4060f8`: `ADDELEMENT(tcell, v)`
(`eax = v / 64`, `rdx = bit[v % 64]`), at position `k` (`rcx = &lab[k + 1]`). -/
theorem add_spec {n : Nat} (c : Par n) (pos : Int) (i j k v : Nat) (tw : Nat → BitVec 64)
    (s : MachineData) (hkj : k ≤ j) (hjn : j < n) (hn : n < 2 ^ 30) (hvM : v / 64 < c.M)
    (hM : c.M < 33554432)
    (ha : St c (Owned 8 (c.r - 80)) (R9C c i) tw ((j - i + 1 : Nat) : Int) pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 72)
    (hrcx : s.regs.rcx.toBitVec = cellAddr 4 c.lab (k + 1))
    (hrsi : s.regs.rsi.toBitVec = cellAddr 4 c.lab (j + 1))
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (v / 64))
    (hrdx : s.regs.rdx.toBitVec = bitAt (v % 64)) {P : MachineState → Prop}
    (hnext : ∀ s', LoopAt c pos i j (k + 1) (addW tw v) s' → k + 1 ≤ j →
      Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 62⟩)
    (hexit : ∀ s', St c (Owned 8 (c.r - 80)) (R9C c i) (addW tw v) ((j - i + 1 : Nat) : Int) pos s' →
      s'.regs.rsp.toBitVec = c.r - 72 → s'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      k = j → Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 73⟩) :
    Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 69⟩ := by
  replace hnext := Hide.mk hnext
  replace hexit := Hide.mk hexit
  have hm := ha.mem
  unfold MS at hm
  obtain ⟨Ft, hFt⟩ := CellsAt.load
    (by ecancel : s.dmem =⋆ CellsAt 8 c.tcell (words tw) c.M ⋆ _) hvM
  sym =>
  kstep 1
  tactic =>
  rename_i a
  have hav : a = s.regs.rax.toBitVec := by simp (config := { zetaDelta := true })
  clear_value a; subst hav
  rw [hrax, signExtend_ofNat32 (by omega)]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFt ?_
    kaddr
    rw [ha.rbx, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  case h_mem => tactic =>
    refine sep_at_eq' hFt ?_
    kaddr
    rw [ha.rbx, idx_cell]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [ha.rbx, idx_cell, or_val, hrdx]
  have hm1 := CellsAt.addW (by ecancel : s.dmem =⋆ CellsAt 8 c.tcell (words tw) c.M ⋆ _) hvM
  have hA1 := ha.abs.store hFt (Int.toBytes_length _ _) (tw (v / 64) ||| bitAt (v % 64)).toInt
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 hA1 ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i st
  have hz : st.zf = decide (k = j) := by
    simp (config := { zetaDelta := true }) only [st, ofNat_toNat_shr0', ofNat_toNat_bv]
    rw [cond_z64, hrcx, hrsi]
    by_cases h : k = j
    · subst h; simp
    · have : cellAddr 4 c.lab (k + 1) ≠ cellAddr 4 c.lab (j + 1) := by
        intro he
        simp only [cellAddr] at he
        have := congrArg BitVec.toNat he
        simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at this
        omega
      simp [h, this]
  clear_value st
  sym =>
  kstep 1
  tactic =>
  simp only [hz]
  have hl : St c (Owned 8 (c.r - 80)) (R9C c i) (addW tw v) ((j - i + 1 : Nat) : Int) pos
      { s with regs := { s.regs with rax := { toBitVec := BitVec.ofNat 64 (v / 64) } },
               status := st, dmem := dm1 } := by
    refine ⟨ha.df, ha.rom, hA1, ?_, ha.rbx, ha.rbp, ha.r14, ha.r15⟩
    unfold MS
    ecancel
  by_cases hkj' : k = j
  · simp only [hkj', decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hexit.out _ hl hrsp hr13 hkj'
  · simp only [hkj', decide_false, Bool.not_false, ↓reduceIte]
    sym => kstep 0; tactic =>
    exact hnext.out _ ⟨hl, hrsp, hrcx, hrsi, hr13⟩ (by omega)


set_option maxHeartbeats 2000000 in
/-- `L4060f8`: `mov (%rcx),%edx; add $4,%rcx; mov %edx,%eax; and $63,%edx; sar $6,%eax`:
`v = lab[k]`, `edx = v % 64`, `eax = v / 64`. -/
theorem lab_spec {n : Nat} (c : Par n) (pos : Int) (i j k : Nat) (tw : Nat → BitVec 64)
    (s : MachineData) (hkj : k ≤ j) (hjn : j < n) (hn : n < 2 ^ 30)
    (hok : PartOk n c.level c.labv c.ptnv)
    (ha : LoopAt c pos i j k tw s) {P : MachineState → Prop}
    (hK : ∀ s', St c (Owned 8 (c.r - 80)) (R9C c i) tw ((j - i + 1 : Nat) : Int) pos s' →
      s'.regs.rsp.toBitVec = c.r - 72 →
      s'.regs.rcx.toBitVec = cellAddr 4 c.lab (k + 1) →
      s'.regs.rsi.toBitVec = cellAddr 4 c.lab (j + 1) →
      s'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      s'.regs.rdx.toBitVec = BitVec.ofNat 64 (c.labv[k]! % 64) →
      s'.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 (c.labv[k]! / 64) →
      Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 68⟩) :
    Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 62⟩ := by
  replace hK := Hide.mk hK
  have hm := ha.st.mem
  unfold MS at hm
  obtain ⟨Fl, hFl⟩ := CellsAt.load
    (by ecancel : s.dmem =⋆ CellsAt 4 c.lab (arrInt c.labv) n ⋆ _) (show k < n by omega)
  have hv := hok.labSmall k (by omega)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hFl ?_
    kaddr
    rw [ha.rcx]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [lab_val]
  sym =>
  kstep 4
  tactic =>
  rename_i vc _ vd _ cnt
  have hvc : vc = cellAddr 4 c.lab (k + 1) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_bv, ha.rcx]
    apply BitVec.eq_of_toNat_eq
    simp only [cellAddr, BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have hvd : vd = BitVec.ofNat 32 (c.labv[k]! % 64) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0, BitVec.setWidth_eq,
      ofNat_toNat_bv, ofNat32_setWidth64, low32_low64]
    exact and63_ofNat32 _
  have hcnt : cnt = 6 := by simp (config := { zetaDelta := true })
  clear_value vc vd cnt; subst hvc hvd hcnt
  simp only [show ((6 : Nat) == 0) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [show ((6 : Nat) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
  simp only [Kraken.Effects.All]
  intro _
  simp only [ofNat_toNat_bv, ofNat32_setWidth64,
    sar6_ofNat32 (show c.labv[k]! < 2 ^ 31 by omega)]
  exact hK.out _ ⟨ha.st.df, ha.st.rom, ha.st.abs, ha.st.mem, ha.st.rbx, ha.st.rbp, ha.st.r14,
    ha.st.r15⟩ ha.rsp rfl ha.rsi ha.r13 (setW_ofNat32 (by omega)) low32_low64

end B

section Bit
variable [WellFormedLayout mtcProg]
use_load_rom

/-- `mov bit(,%rdx,8),%rdx`: `bit[v % 64]` from `.rodata`. -/
theorem bit_spec (s : MachineData) (v : Nat) (hrdx : s.regs.rdx.toBitVec = BitVec.ofNat 64 (v % 64))
    (habs : Absent nautilBit 512 s.dmem) (hbit : RomCells 8 nautilBit bitU 64 s.rom)
    {P : MachineState → Prop}
    (hK : Eventually (step1 mtcProg.toExecutable) P
      ⟨{ s with regs := { s.regs with rdx := ⟨bitAt (v % 64)⟩ } }, mtcProg.toExecutable.addrOf 69⟩) :
    Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 68⟩ := by
  replace hK := Hide.mk hK
  have hj : v % 64 < 64 := Nat.mod_lt _ (by omega)
  sym =>
  kstep 1
  case h_none => tactic =>
    simp only [ofNat_toNat_u64, BitVec.setWidth_eq, hrdx]
    rw [nautilBit_addr hj]
    exact loadInt_none (by decide) (habs (8 * (v % 64)) (by omega))
  case h_rom => tactic =>
    simp only [ofNat_toNat_u64, BitVec.setWidth_eq, hrdx]
    rw [nautilBit_addr hj]
    exact hbit _ hj
  kstep 0
  tactic =>
  simp only [ofInt_bitU]
  exact hK.out

end Bit

section C
variable [WellFormedLayout mtcProg]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2000000 in
/-- After `memset`: `mov 8(%rsp),%r9; cmp %r12d,%r13d; jg; mov %r12d,%r8d; movslq %r13d,%rax;
lea -4(%r14,%r9),%rcx; sub %r13d,%r8d; add %rax,%r8; lea 4(%r14,%r8,4),%rsi`: the loop over
`lab[i..j]` starts (`i < j`, so the guard `i > j` fails). -/
theorem c1_spec {n : Nat} (c : Par n) (pos : Int) (i j : Nat) (s : MachineData)
    (ha : St c (Owned 8 (c.r - 80)) (R9C c i) (fun _ => 0#64) ((j - i + 1 : Nat) : Int) pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 72)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 j)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hij : i < j) (hjn : j < n) (hn : n < 2 ^ 30) {P : MachineState → Prop}
    (hK : ∀ s', LoopAt c pos i j i (fun _ => 0#64) s' →
      Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 62⟩) :
    Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 51⟩ := by
  replace hK := Hide.mk hK
  have hm := ha.mem
  unfold MS R9C at hm
  have h9 := (by ecancel : s.dmem =⋆ cell 8 (c.r - 64) (BitVec.ofNat 64 (4 * (i + 1))).toInt ⋆ _)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h9 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 8) = 8#64 from by decide, hrsp]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  sym =>
  kstep 1
  tactic =>
  rename_i vs st
  have hcnd : (!st.zf && (st.sf == st.of)) = false := by
    simp (config := { zetaDelta := true }) only [st, vs]
    rw [cond_g32]
    have e12 : BitVec.ofNat 32 ((BitVec.ofNat 64 (s.regs.r12.toBitVec.toNat >>> 0)).toNat >>> 0) =
        BitVec.ofNat 32 j := by rw [ofNat_toNat_shr0', ofNat_toNat_shr0, hr12]
    have e13 : BitVec.ofNat 32 ((BitVec.ofNat 64 (s.regs.r13.toBitVec.toNat >>> 0)).toNat >>> 0) =
        BitVec.ofNat 32 i := by rw [ofNat_toNat_shr0', ofNat_toNat_shr0, hr13]
    simp only [e12, e13, toInt_ofNat32 (show i < 2 ^ 31 by omega),
      toInt_ofNat32 (show j < 2 ^ 31 by omega), decide_eq_false_iff_not, Int.ofNat_lt]
    omega
  clear_value st vs
  sym =>
  kstep 1
  tactic =>
  simp only [hcnd, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 6
  tactic =>
  rename_i va _ vb _
  have hva : va = BitVec.ofNat 32 (j - i) := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_shr0,
      BitVec.setWidth_eq, hr12, hr13, low32_low64, ofNat32_toNat]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
    omega
  clear_value va; subst hva
  have hvb : vb = BitVec.ofNat 64 j := by
    simp (config := { zetaDelta := true }) only [ofNat_toNat_shr0', ofNat_toNat_shr0,
      BitVec.setWidth_eq, ofNat32_toNat, hr13, signExtend_ofNat32 (show i < 2 ^ 31 by omega)]
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  clear_value vb; subst hvb
  kaddr
  have hcx := rcx_lab ha.r14 i
  have hsi := rsi_lab ha.r14 j
  simp only [hcx, hsi]
  sym =>
  kstep 1
  tactic =>
  exact hK.out _ ⟨⟨ha.df, ha.rom, ha.abs, ha.mem, ha.rbx, ha.rbp, ha.r14, ha.r15⟩, hrsp, rfl, rfl,
    hr13⟩


/-- One element of the target cell: `lab_spec`, `bit_spec`, `add_spec`. -/
theorem loop_step {n : Nat} (c : Par n) (pos : Int) (i j k : Nat) (tw : Nat → BitVec 64)
    (s : MachineData) (hkj : k ≤ j) (hjn : j < n) (hn : n < 2 ^ 30)
    (hok : PartOk n c.level c.labv c.ptnv) (hnM : n ≤ 64 * c.M) (hM : c.M < 33554432)
    (hbit : RomCells 8 nautilBit bitU 64 c.t.rom) (ha : LoopAt c pos i j k tw s)
    {P : MachineState → Prop}
    (hnext : ∀ s', LoopAt c pos i j (k + 1) (addW tw c.labv[k]!) s' → k + 1 ≤ j →
      Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 62⟩)
    (hexit : ∀ s', St c (Owned 8 (c.r - 80)) (R9C c i) (addW tw c.labv[k]!)
        ((j - i + 1 : Nat) : Int) pos s' →
      s'.regs.rsp.toBitVec = c.r - 72 → s'.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      k = j → Eventually (step1 mtcProg.toExecutable) P ⟨s', mtcProg.toExecutable.addrOf 73⟩) :
    Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 62⟩ := by
  have hv := hok.labSmall k (by omega)
  refine lab_spec c pos i j k tw s hkj hjn hn hok ha fun s1 h1 hrsp hrcx hrsi hr13 hrdx hrax => ?_
  refine bit_spec s1 _ hrdx h1.abs (by rw [h1.rom]; exact hbit) ?_
  exact add_spec c pos i j k _ tw { s1 with regs := { s1.regs with rdx := ⟨bitAt (c.labv[k]! % 64)⟩ } }
    hkj hjn hn (by omega) hM
    ⟨h1.df, h1.rom, h1.abs, h1.mem, h1.rbx, h1.rbp, h1.r14, h1.r15⟩ hrsp hrcx hrsi hr13 hrax rfl
    hnext hexit

/-- The loop over the target cell `lab[i..j]`, from position `k`. -/
theorem loop_all {n : Nat} (c : Par n) (pos : Int) (i j : Nat) (hjn : j < n) (hn : n < 2 ^ 30)
    (hok : PartOk n c.level c.labv c.ptnv) (hnM : n ≤ 64 * c.M) (hM : c.M < 33554432)
    (hbit : RomCells 8 nautilBit bitU 64 c.t.rom) {P : MachineState → Prop}
    (hK : ∀ s tw', SetRep tw' c.M (Hex.GraphIso.Nauty.worksetOf n c.labv i j) →
      St c (Owned 8 (c.r - 80)) (R9C c i) tw' ((j - i + 1 : Nat) : Int) pos s →
      s.regs.rsp.toBitVec = c.r - 72 → s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i →
      Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 73⟩) :
    ∀ (d k : Nat) (tw : Nat → BitVec 64) (s : MachineData), j - k = d → i ≤ k → k ≤ j →
      SetRep tw c.M (Wk n c.labv i k) → LoopAt c pos i j k tw s →
      Eventually (step1 mtcProg.toExecutable) P ⟨s, mtcProg.toExecutable.addrOf 62⟩ := by
  intro d
  induction d with
  | zero =>
    intro k tw s hd hik hkj hrep ha
    have hv := hok.labSmall k (by omega)
    refine loop_step c pos i j k tw s hkj hjn hn hok hnM hM hbit ha
      (fun _ _ h => absurd h (by omega)) fun s' h hrsp hr13 hkj' => ?_
    subst hkj'
    refine hK s' _ ?_ h hrsp hr13
    rw [← wk_eq, wk_succ n c.labv hik]
    exact setRep_addW hrep hv
  | succ d ih =>
    intro k tw s hd hik hkj hrep ha
    have hv := hok.labSmall k (by omega)
    refine loop_step c pos i j k tw s hkj hjn hn hok hnM hM hbit ha
      (fun s' h' hk1 => ih (k + 1) _ s' (by omega) (by omega) hk1 ?_ h')
      fun _ _ _ _ hkj' => absurd hkj' (by omega)
    rw [wk_succ n c.labv hik]
    exact setRep_addW hrep hv


set_option maxHeartbeats 4000000 in
/-- `L406119`: `*cellpos = i`, then the epilogue: the frame is given back and `maketargetcell`
returns. -/
theorem exit_spec {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) (i : Nat)
    (s : MachineData) (ha : St c (Owned 8 (c.r - 80)) (R9C c i) tw sz pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 72)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i) (hi : i < 2 ^ 31)
    (hok : PartOk n c.level c.labv c.ptnv) :
    Eventually (step1 mtcProg.toExecutable)
      (fun st => st.pc = c.ra ∧ SysV.Ret 264 (MArgs c.r c.rows c.g c.gw c.lab c.ptn c.labv c.ptnv
        c.level c.tcLevel c.dg c.hint c.tcell tw c.psz c.ppos sz (i : Int) c.M c.dnSz c.dn c.R)
        c.ra c.t st.data)
      ⟨s, mtcProg.toExecutable.addrOf 73⟩ := by
  have hm := ha.mem
  unfold MS Fr SavedC R9C at hm
  have h8 := (by ecancel : s.dmem =⋆ cell 8 (c.r + 8) (ptr c.ppos) ⋆ _)
  have hp4 := (by ecancel : s.dmem =⋆ cell 4 c.ppos pos ⋆ _)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' h8 ?_
    kaddr
    simp only [ofNat_toNat_shr0', show BitVec.ofInt 64 (Int64.toInt 80) = 80#64 from by decide, hrsp]
    bv_omega
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rw [ptr_bytes]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine sep_at_eq' hp4 ?_
    kaddr
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [ofNat32_toNat, hr13, toInt_ofNat32 hi]
  have hm1 := Mem.storeInt_sep _ 4 _ _ _ ⟨hp4, Int.toBytes_length _ _⟩ (i : Int)
  generalize Mem.storeInt _ _ _ _ = dm1 at hm1 ⊢
  have h3 := (by ecancel : dm1 =⋆ cell 8 (c.r - 48) c.t.regs.rbx.toBitVec.toInt ⋆ _)
  have h4 := (by ecancel : dm1 =⋆ cell 8 (c.r - 40) c.t.regs.rbp.toBitVec.toInt ⋆ _)
  have h5 := (by ecancel : dm1 =⋆ cell 8 (c.r - 32) c.t.regs.r12.toBitVec.toInt ⋆ _)
  have h6 := (by ecancel : dm1 =⋆ cell 8 (c.r - 24) c.t.regs.r13.toBitVec.toInt ⋆ _)
  have h7 := (by ecancel : dm1 =⋆ cell 8 (c.r - 16) c.t.regs.r14.toBitVec.toInt ⋆ _)
  have h8' := (by ecancel : dm1 =⋆ cell 8 (c.r - 8) c.t.regs.r15.toBitVec.toInt ⋆ _)
  have hr := (by ecancel : dm1 =⋆ RetCell c.ra c.r ⋆ _)
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at_eq' h3 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h4 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h5 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h6 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h7 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' h8' (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq' hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ?_, ha.df, ⟨ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _,
    ofInt_toInt_bytes' _, ofInt_toInt_bytes' _, ofInt_toInt_bytes' _⟩, ?_⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 c.ra.toBitVec.toInt))) = c.ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]
    show _ = c.r + 8
    bv_omega
  · clear h3 h4 h5 h6 h7 h8' hr
    have e1 := cell_owned (by ecancel : dm1 =⋆ cell 8 (c.r - 48) c.t.regs.rbx.toBitVec.toInt ⋆ _)
    clear hm1
    have e2 := cell_owned (by ecancel : dm1 =⋆ cell 8 (c.r - 40) c.t.regs.rbp.toBitVec.toInt ⋆ _)
    clear e1
    have e3 := cell_owned (by ecancel : dm1 =⋆ cell 8 (c.r - 32) c.t.regs.r12.toBitVec.toInt ⋆ _)
    clear e2
    have e4 := cell_owned (by ecancel : dm1 =⋆ cell 8 (c.r - 24) c.t.regs.r13.toBitVec.toInt ⋆ _)
    clear e3
    have e5 := cell_owned (by ecancel : dm1 =⋆ cell 8 (c.r - 16) c.t.regs.r14.toBitVec.toInt ⋆ _)
    clear e4
    have e6 := cell_owned (by ecancel : dm1 =⋆ cell 8 (c.r - 8) c.t.regs.r15.toBitVec.toInt ⋆ _)
    clear e5
    have e7 := cell_owned (by ecancel : dm1 =⋆ cell 8 (c.r - 64)
      (BitVec.ofNat 64 (4 * (i + 1))).toInt ⋆ _)
    clear e6
    have e8 := cell_owned (by ecancel : dm1 =⋆ RetCell c.ra c.r ⋆ _)
    clear e7
    have e9 := argInt_owned (by ecancel : dm1 =⋆ ArgInt (c.r - 104) c.hint ⋆ _)
    clear e8
    have e10 := argInt_owned (by ecancel : dm1 =⋆ ArgInt (c.r - 96) c.M ⋆ _)
    clear e9
    have e11 := argInt_owned (by ecancel : dm1 =⋆ ArgInt (c.r - 88) n ⋆ _)
    clear e10
    have e12 := PartAt.intro hok (by ecancel : dm1 =⋆ CellsAt 4 c.lab (arrInt c.labv) n ⋆
      CellsAt 4 c.ptn (arrInt c.ptnv) n ⋆ _)
    clear e11
    show dm1 =⋆ Owned 8 c.r ⋆ (Reserve 264 c.r ⋆ _)
    rw [reserve312']
    unfold MArgs
    ecancel

end C


section Seg
variable [WellFormedLayout mtcProg]

/-- From `targetcell`'s return to `memset`'s entry. -/
theorem seg2_spec {n : Nat} (c : Par n) (tw : Nat → BitVec 64) (sz pos : Int) (s : MachineData)
    (i : Nat) (ha : St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 104)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hok : PartOk n c.level c.labv c.ptnv) (hi : i + 1 < n) (hn : n < 2 ^ 30)
    (hlev : c.level < 2 ^ 31) (hM0 : 0 < c.M) (hM : c.M < 33554432)
    (htc : c.tcell.toNat + 8 * c.M < 2 ^ 64) :
    Eventually (step1 mtcProg.toExecutable)
      (fun st => st.pc = mtcProg.toExecutable.addrOf 51 + -18386 ∧
        AtMs c tw pos i (cellEnd c.ptnv c.level (i + 1)) (mtcProg.toExecutable.addrOf 51) st.data)
      ⟨s, mtcProg.toExecutable.addrOf 21⟩ := by
  have hce := NautyVerified.Spec.cellEnd_spec hok.ptnSize hi hok.ptnLast
  exact b1_spec c tw sz pos s i ha hrsp hrax hok hi hn hlev fun s' h1 h2 h3 h4 h5 h6 =>
    b3_spec c tw sz pos i _ s' h1 h2 h3 h4 h5 h6 (by omega) hce.2.1 hn hM0 hM htc

/-- From `memset`'s return to `maketargetcell`'s. -/
theorem seg3_spec {n : Nat} (c : Par n) (pos : Int) (i j : Nat) (s : MachineData)
    (ha : St c (Owned 8 (c.r - 80)) (R9C c i) (fun _ => 0#64) ((j - i + 1 : Nat) : Int) pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 72)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 j)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hij : i < j) (hjn : j < n) (hn : n < 2 ^ 30) (hok : PartOk n c.level c.labv c.ptnv)
    (hnM : n ≤ 64 * c.M) (hM : c.M < 33554432) (hbit : RomCells 8 nautilBit bitU 64 c.t.rom) :
    Eventually (step1 mtcProg.toExecutable)
      (fun st => st.pc = c.ra ∧ ∃ tw' : Nat → BitVec 64,
        SetRep tw' c.M (Hex.GraphIso.Nauty.worksetOf n c.labv i j) ∧
        SysV.Ret 264 (MArgs c.r c.rows c.g c.gw c.lab c.ptn c.labv c.ptnv c.level c.tcLevel c.dg
          c.hint c.tcell tw' c.psz c.ppos ((j - i + 1 : Nat) : Int) (i : Int) c.M c.dnSz c.dn c.R)
          c.ra c.t st.data)
      ⟨s, mtcProg.toExecutable.addrOf 51⟩ := by
  refine c1_spec c pos i j s ha hrsp hr12 hr13 hij hjn hn fun s' hl => ?_
  refine loop_all c pos i j hjn hn hok hnM hM hbit (fun s2 tw' hrep h2 hrsp2 hr132 => ?_)
    (j - i) i _ s' rfl (Nat.le_refl _) (by omega) (by rw [wk_self]; exact NautyVerified.Spec.setRep_empty hnM) hl
  exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2⟩ => ⟨h1, tw', hrep, h2⟩)
    (exit_spec c tw' _ pos i s2 h2 hrsp2 hr132 (by omega) hok)

end Seg

theorem chunk033_seg1 [WellFormedLayout chunk033] {n : Nat} (t : MachineData) (ra : Int64)
    (rows : Hex.SparseGraph n) (g : BitVec 64) (gw : SgLoc) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64)
    (tw : Nat → BitVec 64) (psz ppos : BitVec 64) (sz pos : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop)
    (hcall : SysV.Call 264 (MArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level tcLevel
      dg hint tcell tw psz ppos sz pos M dnSz dn R) ra t)
    (hrdi : t.regs.rdi.toBitVec = g) (hrsi : t.regs.rsi.toBitVec = lab)
    (hrdx : t.regs.rdx.toBitVec = ptn)
    (hrcx : t.regs.rcx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hr8 : t.regs.r8.toBitVec = tcell) (hr9 : t.regs.r9.toBitVec = psz)
    (hab1 : Absent nautilBit 512 t.dmem) (hab2 : Absent nautilBit 512 t.dmem)
    (hlev : level < 2147483648) (htc : tcLevel < 2147483648) :
    Eventually (step1 chunk033.toExecutable)
      (fun st => st.pc = Int64.ofBitVec (BitVec.ofInt 64 targetcellA) ∧
        AtTc t ra (chunk033.toExecutable.addrOf 21) rows g gw lab ptn labv ptnv level tcLevel dg
          hint tcell tw psz ppos sz pos M dnSz dn R st.data)
      ⟨t, chunk033.toExecutable.addrOf 0⟩ := by
  have key : ∀ (q : Program), q = mtcProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => st.pc = Int64.ofBitVec (BitVec.ofInt 64 targetcellA) ∧
          AtTc t ra (q.toExecutable.addrOf 21) rows g gw lab ptn labv ptnv level tcLevel dg
            hint tcell tw psz ppos sz pos M dnSz dn R st.data)
        ⟨t, q.toExecutable.addrOf 0⟩ := by
    intro q hq; subst hq; intro _
    exact entry_spec t ra rows g gw lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz
      pos M dnSz dn R hcall hrdi hrsi hrdx hrcx hr8 hr9 hab1 hab2 hlev htc
  exact key chunk033 chunk033_eq

theorem chunk033_seg2 [WellFormedLayout chunk033] {n : Nat} (c : Par n) (tw : Nat → BitVec 64)
    (sz pos : Int) (s : MachineData)
    (i : Nat) (ha : St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 104)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hok : PartOk n c.level c.labv c.ptnv) (hi : i + 1 < n) (hn : n < 2 ^ 30)
    (hlev : c.level < 2 ^ 31) (hM0 : 0 < c.M) (hM : c.M < 33554432)
    (htc : c.tcell.toNat + 8 * c.M < 2 ^ 64) :
    Eventually (step1 chunk033.toExecutable)
      (fun st => st.pc = chunk033.toExecutable.addrOf 51 + -18386 ∧
        AtMs c tw pos i (cellEnd c.ptnv c.level (i + 1)) (chunk033.toExecutable.addrOf 51) st.data)
      ⟨s, chunk033.toExecutable.addrOf 21⟩ := by
  have key : ∀ (q : Program), q = mtcProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => st.pc = q.toExecutable.addrOf 51 + -18386 ∧
          AtMs c tw pos i (cellEnd c.ptnv c.level (i + 1)) (q.toExecutable.addrOf 51) st.data)
        ⟨s, q.toExecutable.addrOf 21⟩ := by
    intro q hq; subst hq; intro _
    exact seg2_spec c tw sz pos s i ha hrsp hrax hok hi hn hlev hM0 hM htc
  exact key chunk033 chunk033_eq

theorem chunk033_seg3 [WellFormedLayout chunk033] {n : Nat} (c : Par n) (pos : Int) (i j : Nat)
    (s : MachineData)
    (ha : St c (Owned 8 (c.r - 80)) (R9C c i) (fun _ => 0#64) ((j - i + 1 : Nat) : Int) pos s)
    (hrsp : s.regs.rsp.toBitVec = c.r - 72)
    (hr12 : s.regs.r12.toBitVec.setWidth 32 = BitVec.ofNat 32 j)
    (hr13 : s.regs.r13.toBitVec.setWidth 32 = BitVec.ofNat 32 i)
    (hij : i < j) (hjn : j < n) (hn : n < 2 ^ 30) (hok : PartOk n c.level c.labv c.ptnv)
    (hnM : n ≤ 64 * c.M) (hM : c.M < 33554432) (hbit : RomCells 8 nautilBit bitU 64 c.t.rom) :
    Eventually (step1 chunk033.toExecutable)
      (fun st => st.pc = c.ra ∧ ∃ tw' : Nat → BitVec 64,
        SetRep tw' c.M (Hex.GraphIso.Nauty.worksetOf n c.labv i j) ∧
        SysV.Ret 264 (MArgs c.r c.rows c.g c.gw c.lab c.ptn c.labv c.ptnv c.level c.tcLevel c.dg
          c.hint c.tcell tw' c.psz c.ppos ((j - i + 1 : Nat) : Int) (i : Int) c.M c.dnSz c.dn c.R)
          c.ra c.t st.data)
      ⟨s, chunk033.toExecutable.addrOf 51⟩ := by
  have key : ∀ (q : Program), q = mtcProg → ∀ [WellFormedLayout q],
      Eventually (step1 q.toExecutable)
        (fun st => st.pc = c.ra ∧ ∃ tw' : Nat → BitVec 64,
          SetRep tw' c.M (Hex.GraphIso.Nauty.worksetOf n c.labv i j) ∧
          SysV.Ret 264 (MArgs c.r c.rows c.g c.gw c.lab c.ptn c.labv c.ptnv c.level c.tcLevel c.dg
            c.hint c.tcell tw' c.psz c.ppos ((j - i + 1 : Nat) : Int) (i : Int) c.M c.dnSz c.dn
            c.R) c.ra c.t st.data)
        ⟨s, q.toExecutable.addrOf 51⟩ := by
    intro q hq; subst hq; intro _
    exact seg3_spec c pos i j s ha hrsp hr12 hr13 hij hjn hn hok hnM hM hbit
  exact key chunk033 chunk033_eq

/-! ## Addresses in the sparse program -/

/-- The return address of the call to `targetcell` (`chunk033`'s index 21). -/
noncomputable abbrev mtcRet1 : Int64 := (letI := chunk033_WF; chunk033.toExecutable.addrOf 21)

/-- The return address of the call to `memset` (`chunk033`'s index 51). -/
noncomputable abbrev mtcRet2 : Int64 := (letI := chunk033_WF; chunk033.toExecutable.addrOf 51)

theorem mtcRet2_target :
    mtcRet2 + -18386 = (letI := chunk004_WF; chunk004.toExecutable.addrOf 0) := by
  rw [mtcRet2, chunk033_exe, chunk004_exe]
  decide +kernel

/-- `targetcellA` is `targetcell_sg`'s entry. -/
theorem targetcellA_entry : Int64.ofBitVec (BitVec.ofInt 64 targetcellA) =
    Int64.ofInt targetcellSgA := by decide


end Mtc


open Mtc in
set_option maxHeartbeats 4000000 in
/-- **`maketargetcell` in the sparse image**, from `targetcell`'s contract (`htc`, for any
frame and return address): `tcell` ends as words representing the target cell,
`*tcellsize` holds its size and `*cellpos` its position (HexGraphIso's `maketargetcell`). The
call to `memset` is discharged by `sparse_memset_spec` (`memset_cells_sparse`); there are no other
calls. -/
theorem maketargetcell_of_targetcell
    (htc : ∀ {n : Nat} (G : Hex.SparseGraph n) (sg : BitVec 64) (L : SgLoc)
      (lab ptn : BitVec 64) (labv ptnv : Array Nat) (level tcLevel : Nat) (hint : Int) (M : Nat)
      (snSz sn : Int) (R : Mem 64 → Prop) (ra : Int64),
      TargetcellSgC (Int64.ofInt targetcellSgA) G sg L lab ptn labv ptnv level tcLevel hint M
        snSz sn R ra)
    {n : Nat} (rows : Hex.SparseGraph n) (g : BitVec 64) (gw : SgLoc) (lab ptn : BitVec 64)
    (labv ptnv : Array Nat) (level tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64)
    (tw : Nat → BitVec 64) (psz ppos : BitVec 64) (sz pos : Int) (M : Nat) (dnSz dn : Int)
    (R : Mem 64 → Prop) (ra : Int64) :
    maketargetcellContract rows g gw lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz
      pos M dnSz dn R ra := by
  intro os t ⟨hcall, hrdi, hrsi, hrdx, hrcx, hr8, hr9, hrom, hab2, hb, htcM, hperm, hcnt⟩
  have hab1 := hab2
  have hbit : RomCells 8 nautilBit bitU 64 t.rom := hrom ▸ sparse_nautilBit
  have hal : t.regs.rsp.toBitVec.toNat % 16 = 8 := hcall.1
  have hok : PartOk n level labv ptnv := by
    have hm := hcall.2.2
    unfold MArgs at hm
    exact (PartAt.elim (by ecancel : t.dmem =⋆ PartAt lab ptn n level labv ptnv ⋆ _)).1
  have hti := Track4.Sp.NautyState.sparse_targetcell_lt rows labv ptnv level tcLevel hint hperm
    hok.ptnSize hok.ptnLast hcnt
  generalize hi : Hex.GraphIso.Nauty.Sparse.targetcell (.ofGraph rows) labv ptnv level tcLevel
    hint = i at hti
  have hi1 : i + 1 < n := by
    rcases Nat.lt_or_ge (i + 1) n with h | h
    · exact h
    · have he : i = n - 1 := by omega
      have := hok.ptnLast
      rw [← he] at this
      omega
  have hce := NautyVerified.Spec.cellEnd_spec hok.ptnSize hi1 hok.ptnLast
  have hMlt := hb.Mlt
  let c : Par n := ⟨t, ra, rows, g, gw, lab, ptn, labv, ptnv, level, tcLevel, dg, hint, tcell, psz,
    ppos, M, dnSz, dn, R⟩
  rw [sparseMaketargetcell, ← show (letI := chunk033_WF; chunk033.toExecutable.addrOf 0) =
    sparseProg.toExecutable.addrOf 5445 from chunk033_addrOf 0 (by omega)]
  refine call_proc (img := sparseImage)
    (Q := fun s => AtTc t ra mtcRet1 rows g gw lab ptn labv ptnv level tcLevel dg hint tcell tw psz
      ppos sz pos M dnSz dn R s) ?_
    ((htc rows g gw lab ptn labv ptnv level tcLevel hint M dnSz dn
      (TRest t.regs.rsp.toBitVec t ra level
        (MOwn t.regs.rsp.toBitVec tcLevel dg hint tcell tw psz ppos sz pos M n) R) mtcRet1).romInv
      sparse_nautilBit_inRom) ?_ ?_
  · rw [sparseImage_exe]
    exact eventually_weaken _ _ _ _ (fun _ ⟨h1, h2⟩ => ⟨h1.trans targetcellA_entry, h2⟩)
      (chunk033_eventually (@chunk033_seg1 chunk033_WF n t ra rows g gw lab ptn labv ptnv level
        tcLevel dg hint tcell tw psz ppos sz pos M dnSz dn R hcall hrdi hrsi hrdx hrcx hr8 hr9 hab1
        hab2 hb.levlt hb.tclt))
  · intro s hs
    refine ⟨⟨⟨?_, hs.df, ?_⟩, hs.rdi, hs.rsi, hs.rdx, hs.rcx, hs.r8, hb⟩,
      hs.rom.trans hrom, hs.abs2⟩
    · show s.regs.rsp.toBitVec.toNat % 16 = 8
      rw [hs.rsp]; bv_omega
    · rw [hs.rsp]; exact tc_call hs.mem
  · intro s os' d hs ⟨⟨hos, hret, hrax⟩, hrom', habs'⟩
    obtain ⟨hrsp', hdf', ⟨sbx, sbp, s12, s13, s14, s15⟩, hm'⟩ := hret
    rw [hs.rsp] at hm' hrsp'
    have hst : St c (Owned 8 (c.r - 80)) (LevC c) tw sz pos d :=
      ⟨hdf', hrom'.trans hrom.symm, habs', tc_ret c tw sz pos hm', by rw [sbx]; exact hs.rbx,
        by rw [sbp]; exact hs.rbp, by rw [s14]; exact hs.r14, by rw [s15]; exact hs.r15⟩
    have hrsp2 : d.regs.rsp.toBitVec = c.r - 104 := by
      rw [hrsp']; show t.regs.rsp.toBitVec - 112 + 8 = t.regs.rsp.toBitVec - 104; bv_omega
    rw [hi] at hrax
    refine lift (img := sparseImage) (os := os')
      (Q := fun st => st.pc = ra ∧ ∃ tw' : Nat → BitVec 64,
        SetRep tw' M (Hex.GraphIso.Nauty.worksetOf n labv i (cellEnd ptnv level (i + 1))) ∧
        SysV.Ret 264 (MArgs t.regs.rsp.toBitVec rows g gw lab ptn labv ptnv level tcLevel dg hint
          tcell tw' psz ppos ((cellEnd ptnv level (i + 1) - i + 1 : Nat) : Int) (i : Int) M dnSz dn
          R) ra t st.data) ?_ ?_
    · rw [sparseImage_exe]
      refine eventually_trans _ _ _ _ (chunk033_eventually (@chunk033_seg2 chunk033_WF n c tw sz pos
        d i hst hrsp2 hrax hok hi1 (by have := hb.nlt; omega) hb.levlt hb.M0 hMlt htcM))
        fun st hst2 => ?_
      obtain ⟨s2, pc2⟩ := st
      obtain ⟨hpc2, ha2⟩ := hst2
      simp only at hpc2 ha2
      subst hpc2
      show Eventually _ _ ({ data := s2, pc := mtcRet2 + -18386 } : MachineState)
      rw [mtcRet2_target]
      have hcall1 : SysV.Call 0 (CellsAt 8 tcell (words tw) M ⋆
          MR c i ((cellEnd ptnv level (i + 1) - i + 1 : Nat) : Int) pos) mtcRet2 s2 := by
        refine ⟨?_, ha2.st.df, ?_⟩
        · show s2.regs.rsp.toBitVec.toNat % 16 = 8
          rw [ha2.rsp]; show (t.regs.rsp.toBitVec - 80).toNat % 16 = 8; bv_omega
        · rw [ha2.rsp]; exact ms_pre c tw i _ pos _ ha2.st.mem
      refine call_step1 (Q := fun d => d = s2) (ra := mtcRet2)
        (Post := fun t' d' => SysV.Ret 0 (CellsAt 8 tcell (fun _ => 0) M ⋆
          MR c i ((cellEnd ptnv level (i + 1) - i + 1 : Nat) : Int) pos) mtcRet2 t' d' ∧
          d'.regs.rax.toBitVec = tcell ∧ d'.rom = t'.rom ∧ Absent nautilBit 512 d'.dmem)
        (.done _ ⟨rfl, rfl⟩)
        (fun d (hd : d = s2) => by
          subst hd
          exact memset_cells_sparse 8 M tcell (words tw) _ mtcRet2 d hcall1 ha2.rdi ha2.rsi ha2.rdx
            (by omega) nautilBit 512 ha2.st.abs)
        (fun _ h => h) fun _ d3 (hd : _ = s2) ⟨hret3, _, hrm3, hab3⟩ => ?_
      subst hd
      obtain ⟨hrsp3, hdf3, ⟨b3, p3, r12_3, r13_3, r14_3, r15_3⟩, hm3⟩ := hret3
      rw [ha2.rsp] at hm3
      have hst3 : St c (Owned 8 (c.r - 80)) (R9C c i) (fun _ => 0#64)
          ((cellEnd ptnv level (i + 1) - i + 1 : Nat) : Int) pos d3 :=
        ⟨hdf3, by rw [hrm3]; exact ha2.st.rom, hab3, ms_post c i _ pos _ hm3,
          by rw [b3]; exact ha2.st.rbx, by rw [p3]; exact ha2.st.rbp, by rw [r14_3]; exact ha2.st.r14,
          by rw [r15_3]; exact ha2.st.r15⟩
      exact chunk033_eventually (@chunk033_seg3 chunk033_WF n c pos i _ d3 hst3
        (by rw [hrsp3, ha2.rsp]; bv_omega) (by rw [r12_3]; exact ha2.r12)
        (by rw [r13_3]; exact ha2.r13) (by omega) hce.2.1 (by have := hb.nlt; omega) hok hb.nM hMlt
        hbit)
    · intro m' ⟨hpc, tw', hrep, hret⟩
      refine .done _ ⟨rfl, hpc, hos, ?_⟩
      simp only [Track4.Sp.Hx.maketargetcell, Track4.Sp.Hx.targetcell, hi]
      exact ⟨tw', hrep, hret⟩

/-- **`maketargetcell` in the sparse image** with the dispatch bundle's `targetcell_sg`
(`hD.targetcell`, `TargetcellSgC` at `targetcellSgA`), reservation `112 + targetcellSgD`. -/
theorem sparse_maketargetcell_spec {UA : Prop}
    (hD : Track4.SparseDispatch.SparseDispatchBundle UA) {n : Nat} (G : Hex.SparseGraph n)
    (sg : BitVec 64) (L : SgLoc) (lab ptn : BitVec 64) (labv ptnv : Array Nat)
    (level tcLevel : Nat) (dg hint : Int) (tcell : BitVec 64) (tw : Nat → BitVec 64)
    (psz ppos : BitVec 64) (sz pos : Int) (M : Nat) (snSz sn : Int) (R : Mem 64 → Prop)
    (ra : Int64) :
    maketargetcellContract G sg L lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz
      pos M snSz sn R ra :=
  maketargetcell_of_targetcell (fun G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra =>
    hD.targetcell G sg L lab ptn labv ptnv level tcLevel hint M snSz sn R ra)
    G sg L lab ptn labv ptnv level tcLevel dg hint tcell tw psz ppos sz pos M snSz sn R ra

end Track4.Sp.Fn
