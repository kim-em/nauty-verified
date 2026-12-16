import Track4.Sp.Fn.T3Isautom.Prog
import Track4.Lib.Unroll

set_option maxRecDepth 100000

/-!
# `t3s_isautom`: the slots of the two x4 loops as templates

The marking loop's four slots (`mBlk s` at `mI s = 53 + 4 s`: `.Liam_s{s}: movslq 4s(%rcx),%r8;
movslq (%rsi,%r8,4),%r8; movw %dx,(%rdi,%r8,2)`) and the checking loop's four slots (`cBlk s` at
`cI s = 88 + 4 s`: `.Liac_s{s}: movslq 4s(%rcx),%r8; cmpw %dx,(%rdi,%r8,2); jne .Lia_false`) differ
only in the displacement `4 s` and their labels. One `decide +kernel` each says the literal holds
them (`ia_mBlk_all`, `ia_cBlk_all`); `Track4.Unroll.fetch` gives the fetch at a symbolic `s`.
-/

namespace Track3.SpIsautom
open Kraken (Layout WellFormedLayout)

def mLs : List String := ["L40ee79", "L40ee85", "L40ee92", "L40ee9f"]
def cLs : List String := ["L40eee0", "L40eeea", "L40eef5", "L40ef00"]

abbrev mL (s : Nat) : String := mLs.getD s ""
abbrev cL (s : Nat) : String := cLs.getD s ""

/-- Slot `s` of the marking loop (`s = 4` is the back edge at 69). -/
abbrev mI (s : Nat) : Nat := 53 + 4 * s
/-- Slot `s` of the checking loop (`s = 4` is the back edge at 104). -/
abbrev cI (s : Nat) : Nat := 88 + 4 * s

/-- Marking slot `s`: `MARK1(p[e[vi + j]])`. -/
def mBlk (s : Nat) : List Directive := [
  Kraken.Directive.label (mL s),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 (Int64.ofNat (4 * s)) }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rsi)), idx := some { reg := Reg64.r8, scale := Width.W32 }, disp := ConstExpr.int64 0 }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.mov (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r8, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W16))))))]

/-- Checking slot `s`: `if (!ISMARKED1(e[vpi + j])) goto false`. -/
def cBlk (s : Nat) : List Directive := [
  Kraken.Directive.label (cL s),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (@Operation.movsx (Width.W64) (Width.W32) (RegOrMem.reg (Reg.low (Reg64.r8) (Width.W64))) (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rcx)), idx := none, disp := ConstExpr.int64 (Int64.ofNat (4 * s)) }))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W16) (Operation.cmp (RegOrMem.mem { base := some (RegOrRip.reg (Reg64.rdi)), idx := some { reg := Reg64.r8, scale := Width.W16 }, disp := ConstExpr.int64 0 }) (Operand.regOrMem (RegOrMem.reg (Reg.low (Reg64.rdx) (Width.W16)))))),
  Kraken.Directive.instr (Instr.regular (Width.W64) (Width.W64) (Operation.jcc (CondCode.nz) "L40ef28"))]

theorem mBlk_length (s : Nat) : (mBlk s).length = 4 := rfl
theorem cBlk_length (s : Nat) : (cBlk s).length = 4 := rfl

/-- **The fetch of every marking slot** (one kernel decision). -/
theorem ia_mBlk_all : ∀ s : Fin 4, ∀ i : Fin 4, iaProg[mI s + i]? = (mBlk s)[i]? := by
  decide +kernel

/-- **The fetch of every checking slot** (one kernel decision). -/
theorem ia_cBlk_all : ∀ s : Fin 4, ∀ i : Fin 4, iaProg[cI s + i]? = (cBlk s)[i]? := by
  decide +kernel

theorem ia_mBlk (s i : Nat) (hs : s < 4) (hi : i < 4) :
    iaProg[mI s + i]? = some ((mBlk s)[i]'(by rw [mBlk_length]; exact hi)) :=
  Track4.Unroll.fetch ia_mBlk_all mBlk_length s i hs hi

theorem ia_cBlk (s i : Nat) (hs : s < 4) (hi : i < 4) :
    iaProg[cI s + i]? = some ((cBlk s)[i]'(by rw [cBlk_length]; exact hi)) :=
  Track4.Unroll.fetch ia_cBlk_all cBlk_length s i hs hi

theorem pc_mI [WellFormedLayout iaProg] (s : Nat) :
    iaProg.toExecutable.addrOf (mI s + 3 + 1) = iaProg.toExecutable.addrOf (mI (s + 1)) := by
  rw [show mI s + 3 + 1 = mI (s + 1) by simp only [mI]; omega]

theorem pc_cI [WellFormedLayout iaProg] (s : Nat) :
    iaProg.toExecutable.addrOf (cI s + 3 + 1) = iaProg.toExecutable.addrOf (cI (s + 1)) := by
  rw [show cI s + 3 + 1 = cI (s + 1) by simp only [cI]; omega]

theorem ia_lblF_idx : iaProg.findIdx? (·.isLabel "L40ef28") = some 113 := by decide +kernel

theorem ia_lblF [WellFormedLayout iaProg] :
    @Kraken.Labels.label! iaProg.toExecutable.labels "L40ef28" = iaProg.toExecutable.addrOf 113 :=
  Track4.Unroll.label_one ia_lblF_idx

end Track3.SpIsautom
