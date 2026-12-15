import Track4.Fn.T3Targetcell.TcRSegs

/-!
# `TSegPs`: `t3_tcR`'s same-word test after the pair setup

`cmpq %rdi, %r9; je .Ltr_P1s` (`ga = gb` iff `a / 64 = b / 64`), and on the same word
`.Ltr_P1s`: `orq %r8, %rsi` (`mAB`), `leaq -1(%rsi), %r8`.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track3.Refine (cond_z64)

variable [WellFormedLayout t3tcRProg]

theorem ps_word (g : BitVec 64) {a b : Nat} (ha : a < 2 ^ 40) (hb : b < 2 ^ 40) :
    (g + BitVec.ofNat 64 (8 * (b / 64)) = g + BitVec.ofNat 64 (8 * (a / 64))) ↔ a / 64 = b / 64 := by
  constructor
  · intro h
    have e := congrArg BitVec.toNat h
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat] at e
    have := g.isLt
    omega
  · intro h; rw [h]

set_option maxHeartbeats 1000000 in
/-- **`TSegPs`** proved. -/
theorem tsegPs_ok : TSegPs := by
  intro t P s fr d nnt a b v2 hF ha hm han hbn
  have hnl := hF.nlt
  have hab := ps_word P.g (a := a) (b := b) (by omega) (by omega)
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hz : st.zf = decide (a / 64 = b / 64) := by
    simp (config := {zetaDelta := true}) only [st, v, hm.r9, hm.rdi, cond_z64, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
    exact decide_eq_decide.mpr hab
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases he : a / 64 = b / 64
  · simp only [hz, decide_eq_true he, ↓reduceIte]
    sym =>
    kstep 2
    tactic =>
    refine .done _ (Or.inr ⟨he, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨hm.rcx, hm.rdx, ?_, hm.rdi, ?_, hm.r11, hm.rbp, hm.rbx, hm.r15⟩⟩)
    · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, hm.rsi, hm.r8,
        Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
    · simp (config := {zetaDelta := true}) only [Track4.Fn.ofNat_toNat_bv, hm.rsi, hm.r8,
        Nat.shiftRight_zero, BitVec.ofNat_toNat, BitVec.setWidth_eq]
      simp only [BitVec.ofInt_toInt]
      have e : ∀ y : BitVec 64, y + BitVec.ofInt 64 0 + BitVec.ofInt 64 (-1) = y - 1#64 := by
        intro y; bv_omega
      exact e _
  · simp only [hz, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    exact .done _ (Or.inl ⟨he, rfl, ha.kbCongr rfl rfl rfl rfl,
      ⟨hm.rcx, hm.rdx, hm.rsi, hm.rdi, hm.r8, hm.r9, hm.r11, hm.rbp, hm.rbx, hm.r15⟩⟩)

end Track3.Targetcell
