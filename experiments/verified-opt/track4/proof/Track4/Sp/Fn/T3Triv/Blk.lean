import Track4.Sp.Fn.T3Triv.Prog
import Track4.Lib.Unroll

set_option maxRecDepth 100000

/-!
# TPMC's x16 scan: the copies as templates

The 16 scan copies (`qBlk c` at `qI c = 131 + 8 c`: `.L{c}: movslq 4c(%rax),%rdx;
movslq (%rbp,%rdx,4),%r10; cmpl %r10d,%r8d; je .L{c+1}; movw %r13w,(%r14,%rdx,2);
cmpw %bx,(%rdi,%r10,2); jne .N{c}`) and the 16 out-of-line new-cell blocks (`nBlk c` at
`nI c = 406 + 5 c`: `.N{c}: movw %bx,(%rdi,%r10,2); movl %r10d,(%r9,%rcx,4); addq $1,%rcx;
jmp .L{c+1}`) of `tpProg` differ only in the displacement `4 c` and in their hex labels
(UR's `genblk.py` tables, `T3Unroll/RealTp.lean`). `.L16` is the loop end (259). One
`decide +kernel` each: the program holds the templates, and the label tables resolve.
-/

namespace Track4.Sp.Fn.T3Triv
open Kraken (Layout WellFormedLayout)

/-- The copy labels `.L{c}` (`c ≤ 16`; `.L16` = the loop end, 259). -/
def qLs : List String := ["L40e060", "L40e07d", "L40e09b", "L40e0b9", "L40e0d7", "L40e0f5",
  "L40e113", "L40e131", "L40e14f", "L40e16d", "L40e18b", "L40e1a9", "L40e1c7", "L40e1e5",
  "L40e203", "L40e221", "L40e23f"]
/-- The new-cell labels `.N{c}`. -/
def nLs : List String := ["L40e45b", "L40e46d", "L40e47f", "L40e491", "L40e4a3", "L40e4b5",
  "L40e4c7", "L40e4d9", "L40e4eb", "L40e4fd", "L40e50f", "L40e521", "L40e533", "L40e545",
  "L40e557", "L40e569"]

abbrev qL (c : Nat) : String := qLs.getD c ""
abbrev nL (c : Nat) : String := nLs.getD c ""

/-- Copy `c`'s first directive (its label). -/
abbrev qI (c : Nat) : Nat := 131 + 8 * c
/-- New-cell block `c`'s first directive (its label). -/
abbrev nI (c : Nat) : Nat := 406 + 5 * c

/-- Scan copy `c`. -/
def qBlk (c : Nat) : List Directive := [
  Kraken.Directive.label (qL c),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rax)), idx := none, disp := ConstExpr.int64 (Int64.ofNat (4 * c)) }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rbp)), idx := some { reg := Reg64.rdx, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.cmp (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W32))) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.z) (qL (c + 1)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r14)), idx := some { reg := Reg64.rdx, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r13) (Width.W16)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r10, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W16)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) (nL c)))]

/-- New-cell block `c`. -/
def nBlk (c : Nat) : List Directive := [
  Kraken.Directive.label (nL c),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r10, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rbx) (Width.W16)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W32) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.r9)), idx := some { reg := Reg64.rcx, scale := Width.W32 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.r10) (Width.W32)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.add (RegOrMem.reg (Reg.low (Reg64.rcx) (Width.W64))) (Operand.imm (ConstExpr.int64 1)))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jmp (RelRegOrMem.rel (ConstExpr.sub (ConstExpr.label (qL (c + 1))) (ConstExpr.after_current_instruction)))))]

theorem qBlk_length (c : Nat) : (qBlk c).length = 8 := rfl
theorem nBlk_length (c : Nat) : (nBlk c).length = 5 := rfl

/-- **The scan copies, once for all `c < 16`**. -/
theorem tp_qBlk_all : ∀ c : Fin 16, ∀ i : Fin 8, tpProg[qI c + i]? = (qBlk c)[i]? := by
  decide +kernel

/-- **The new-cell blocks, once for all `c < 16`**. -/
theorem tp_nBlk_all : ∀ c : Fin 16, ∀ i : Fin 5, tpProg[nI c + i]? = (nBlk c)[i]? := by
  decide +kernel

theorem tp_lblQ_all : ∀ c : Fin 17, tpProg.findIdx? (·.isLabel (qL c)) = some (qI c) := by
  decide +kernel

theorem tp_lblN_all : ∀ c : Fin 16, tpProg.findIdx? (·.isLabel (nL c)) = some (nI c) := by
  decide +kernel

theorem tp_qBlk (c i : Nat) (hc : c < 16) (hi : i < 8) :
    tpProg[qI c + i]? = some ((qBlk c)[i]'(by rw [qBlk_length]; exact hi)) :=
  Track4.Unroll.fetch tp_qBlk_all qBlk_length c i hc hi

theorem tp_nBlk (c i : Nat) (hc : c < 16) (hi : i < 5) :
    tpProg[nI c + i]? = some ((nBlk c)[i]'(by rw [nBlk_length]; exact hi)) :=
  Track4.Unroll.fetch tp_nBlk_all nBlk_length c i hc hi

section
variable [WellFormedLayout tpProg]

theorem tp_lblQ (c : Nat) (hc : c ≤ 16) :
    @Kraken.Labels.label! tpProg.toExecutable.labels (qL c) = tpProg.toExecutable.addrOf (qI c) :=
  Track4.Unroll.label_tbl (lbl := qL) tp_lblQ_all c (by omega)

theorem tp_lblN (c : Nat) (hc : c < 16) :
    @Kraken.Labels.label! tpProg.toExecutable.labels (nL c) = tpProg.toExecutable.addrOf (nI c) :=
  Track4.Unroll.label_tbl (lbl := nL) tp_lblN_all c hc

end

-- `qS i` / `nS i`: step directive `i` of scan copy / new-cell block `c` (`hc : c < 16` in scope).
set_option hygiene false in
macro "qS" i:num : tactic => `(tactic| (refine step_at (k := qI c + $i) (tp_qBlk c $i hc (by omega)) ?_; simp only [qBlk, List.getElem_cons_zero, List.getElem_cons_succ]))

set_option hygiene false in
macro "nS" i:num : tactic => `(tactic| (refine step_at (k := nI c + $i) (tp_nBlk c $i hc (by omega)) ?_; simp only [nBlk, List.getElem_cons_zero, List.getElem_cons_succ]))

end Track4.Sp.Fn.T3Triv
