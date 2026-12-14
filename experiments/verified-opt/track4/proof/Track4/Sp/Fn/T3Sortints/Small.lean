import Track4.Sp.Fn.T3Sortints.Frame
import Track4.Sp.Fn.Sortints

/-!
# `t3s_sortints`: the small path (any layout)

`small1_spec`: `k ≤ 1` (`cmp $2,%esi; ja; jb .Lsi_ret; ret`) returns with `Z = X`.
-/

namespace Track3.SpSortints

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr arrInt)
open Track4.SparseDispatch (sortD)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000
open Track4.Fn (ofNat32_toNat ofNat_toNat_u64 ofInt_toInt_mul ofInt_zero64 ofNat_toNat_bv ofInt_disp_zero)

section
variable [WellFormedLayout siProg]

set_option maxHeartbeats 2000000 in
theorem small1_spec (P : Par) (hok : P.Ok) (hl : P.len ≤ 1) (tgt : Int64) :
    Eventually (step1 siProg.toExecutable) (fun st => Done P st ∨ Old P tgt st)
      ⟨P.t, siProg.toExecutable.addrOf 0⟩ := by
  obtain ⟨⟨-, hdf, hm⟩, hrdi, hrsi, hb, hl31, hx, hp4, hp⟩ := hok
  have hlen32 : P.t.regs.rsi.toBitVec.setWidth 32 = BitVec.ofNat 32 P.len := hrsi
  sym => kstep 1; tactic =>
  rename_i v st0
  have hcf : st0.cf = decide (P.len < 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi, cf_sub32, BitVec.toNat_ofNat]
    try (simp only [decide_eq_decide]; omega)
  have hzf : st0.zf = decide (P.len = 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrsi, zf_sub32, decide_eq_decide]
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value st0 v
  sym => kstep 1; tactic =>
  simp only [hcf, hzf, show decide (P.len < 2) = true by simp; omega, Bool.not_true, Bool.false_and,
    Bool.false_eq_true, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  simp only [hcf, show decide (P.len < 2) = true by simp; omega, ↓reduceIte]
  sym => kstep 0; kstep 1; tactic =>
  refine .done _ (.inl ⟨?_, P.X, rfl, Track4.Sp.Fn.Sortints.post_small P.X P.start P.len hl,
    fun _ _ => rfl, ?_, hdf, ?_, ?_⟩)
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true })
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact Owned.intro hm (Int.toBytes_length _ _)


end
end Track3.SpSortints
