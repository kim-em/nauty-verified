import Track4.Fn.T3Refine.RcntBlk

/-!
# `t3_rcnt`'s pair loop (loop 0, `.Lrc_p`): the count blocks

The three copies (at 0, 16, 34) of the old `.Ln_pelem` body (`t7_pcount` of iteration 12):
`rax = [row bit v1] + [row bit v2]` by `test`/`setne`, which is `vcount` in pair mode with the
two vertices in different words.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

variable [WellFormedLayout t3rcntProg]
attribute [local instance] L54

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The pair count blocks** (`rdi = stride`). -/
theorem rc_cntP (t : MachineData) (P : TP) (sp : Spl) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = true) (hm2 : ncMode sp ≠ 2) :
    RcCnt 0 t P sp (fun d => d.regs.rdi.toBitVec = BitVec.ofNat 64 (8 * P.M)) := by
  intro k hk s fr d i v ha hN hdi hi hvn hlv h8
  simp only [rcF, rcE, rcM, rcD, rcB, Nat.reduceAdd] at hk ⊢
  have hlab : 0 ≤ s.lab i ∧ s.lab i < P.n := by rw [hlv]; omega
  have hMl := hF.Mlt; have hnl := hF.nlt
  have hl2 : s.lab i < 2147483648 := by
    have h1 := hlab.2
    have h2 : ((P.n : Nat) : Int) < ((1073741824 : Nat) : Int) := Int.ofNat_lt.mpr hnl
    omega
  have hm := hN.mode
  have hw : ¬ sp.v1 / 64 = sp.v2 / 64 := fun e => hm2 (by simp [ncMode, hp, e])
  unfold ModeRegs at hm
  simp only [hp, ↓reduceIte] at hm
  rw [if_neg hw] at hm
  obtain ⟨F, hF1⟩ := lab_load ha.mem hi
  rcases hk with rfl | rfl | rfl <;> simp only [Nat.reduceAdd, Nat.reduceSub] <;>
  · sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp; rw [hN.r12, h8, idx_addrK 4 i (by omega), cellAddr]
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, nc_sx (s.lab i) ⟨by omega, hl2⟩]
    sym =>
    kstep 1
    tactic =>
    rename_i w _ _ _ _ _
    have hrd : w = BitVec.ofNat 64 (8 * (P.M * v)) := by
      simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hdi,
        hlv, BitVec.ofInt_natCast, nc_mul]
      congr 1
      simp only [BitVec.toNat_ofNat]
      rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega), Nat.mul_comm v, Nat.mul_assoc]
    clear_value w; subst hrd
    have hMv : P.M * v + P.M ≤ P.M * P.n := by
      rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hvn
    have hMn : P.M * P.n < 2 ^ 55 := by
      calc P.M * P.n < 33554432 * 1073741824 := Nat.mul_lt_mul'' hMl hnl
        _ = 2 ^ 55 := by decide
    have hv1 : sp.v1 / 64 < P.M := by have := hS.v1; have := hF.nM; omega
    have hv2 : sp.v2 / 64 < P.M := by have := hS.v2; have := hF.nM; omega
    obtain ⟨F1, hF1⟩ := g_load ha.mem (i := P.M * v + sp.v1 / 64) (by omega)
    sym =>
    kstep 2
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF1 ?_
      tsimp
      rw [hm.2.1, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
      congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    obtain ⟨F2, hF2⟩ := g_load ha.mem (i := P.M * v + sp.v2 / 64) (by omega)
    sym =>
    kstep 1
    tactic =>
    sym =>
    kstep 1
    case h_mem => tactic =>
      refine at_eq hF2 ?_
      tsimp
      rw [hm.2.2.2.1, idx_addrK 1 _ (by omega), BitVec.add_assoc, nc_add, cellAddr]
      congr 2; omega
    case h_len => exact Int.toBytes_length _ _
    tactic =>
    simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All]
    sym =>
    kstep 2
    tactic =>
    rename_i x6 _ x4 _ _ _ w _
    have hx6 : x6 = 0#32 := by simp (config := {zetaDelta := true}) only [x6, BitVec.xor_self]
    have hx4 : x4 = 0#32 := by simp (config := {zetaDelta := true}) only [x4, BitVec.xor_self]
    clear_value x6 x4; subst hx6 hx4
    have hw : w = BitVec.ofNat 64 (vcount P.par s.ws sp v) := by
      simp (config := {zetaDelta := true}) only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        nc_setb, nc_setb', nc_ofInt8, wd, BitVec.ofInt_toInt, hm.2.2.1, hm.2.2.2.2, nc_add]
      simp only [vcount, hp, ↓reduceIte, adj, TP.par_m, TP.par_g]
      congr 1
      by_cases h12 : sp.v2 = sp.v1
      · exact absurd (by rw [h12]) hw
      · simp [h12]
        by_cases e1 : P.gw (P.M * v + sp.v1 / 64) &&& bit sp.v1 = 0#64 <;>
          by_cases e2 : P.gw (P.M * v + sp.v2 / 64) &&& bit sp.v2 = 0#64 <;>
          simp [e1, e2, beq_false_of_ne]
    clear_value w; subst hw
    exact .done _ ⟨rfl, rfl, NcKeepW.refl d, hdi⟩

end Track3.Refine
