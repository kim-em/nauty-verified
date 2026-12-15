import Track4.Fn.T3Targetcell.TcRSegs

/-!
# `TSegWs`: `t3_tcR`'s choice after W1

`cmpq %rdi, %r8; je .Ltr_W1w` (one word), else `2 k = 2 (e - s + 1)` against
`nw = whi - wlo + 1`: `jg .Ltr_W2j` (then `jmp .Ltc_W2init`), else Wv.
-/

namespace Track3.Targetcell

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track3.Refine (cond_z64 cond_g64 toInt_ofNat64)

set_option linter.unusedSimpArgs false

theorem lea2 (x : Nat) (hx : x < 2 ^ 62) :
    BitVec.ofNat 64 x + BitVec.ofInt 64 ((BitVec.ofNat 64 x).toInt * ((1 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 2) = BitVec.ofNat 64 (2 * x + 2) := by
  rw [toInt_ofNat64 (by omega), show (Int64.toInt 2) = 2 from rfl]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofInt]
  omega

variable [WellFormedLayout t3tcRProg]

set_option maxHeartbeats 1000000 in
/-- **`TSegWs`** proved. -/
theorem tsegWs_ok : TSegWs := by
  intro t P s fr d st v2 e lo hi hF ha hm hse hen hlh hhM
  have hnl := hF.nlt
  have hMl := hF.Mlt
  sym =>
  kstep 1
  tactic =>
  rename_i v sf
  have hz : sf.zf = decide (lo = hi) := by
    simp (config := {zetaDelta := true}) only [sf, v, hm.r8, hm.rdi, cond_z64, Nat.shiftRight_zero,
      BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
    apply decide_eq_decide.mpr
    constructor
    · intro h; have := congrArg BitVec.toNat h; simp at this; omega
    · intro h; rw [h]
  clear_value sf v
  sym =>
  kstep 1
  tactic =>
  by_cases he : lo = hi
  · simp only [hz, decide_eq_true he, ↓reduceIte]
    exact .done _ ⟨ha.kbCongr rfl rfl rfl rfl,
      ⟨⟨hm.c.rax, hm.c.r11, hm.c.r12, hm.c.r13, hm.c.rdx, hm.c.rbx, hm.c.r15⟩, hm.rsi, hm.rdi, hm.r8⟩,
      Or.inl ⟨he, rfl⟩⟩
  · simp only [hz, decide_eq_false he, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 6
    tactic =>
    rename_i x9 s9 x1 s1 x s
    have hx9 : x9 = BitVec.ofNat 64 (e - st) := by
      simp (config := {zetaDelta := true}) only [x9, hm.rsi, hm.c.rax, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_ofNat]
      omega
    have hx : x = BitVec.ofNat 64 (hi + 1 - lo) := by
      simp (config := {zetaDelta := true}) only [x, x1, hm.r8, hm.rdi, Nat.shiftRight_zero,
        BitVec.ofNat_toNat, BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
      apply BitVec.eq_of_toNat_eq
      simp only [BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat]
      have : (1 : BitVec 64).toNat = 1 := rfl
      omega
    clear_value s x s1 x1 s9 x9
    subst hx9 hx
    simp only [address_size, BitVec.ofNat_toNat, BitVec.setWidth_eq, Int.mul_one, BitVec.ofInt_toInt,
      Track4.Fn.ofNat_toNat_bv]
    rw [lea2 _ (by omega)]
    sym =>
    kstep 1
    tactic =>
    rename_i v sf
    have hg : (!sf.zf && (sf.sf == sf.of)) = decide (hi + 1 - lo < 2 * (e + 1 - st)) := by
      simp (config := {zetaDelta := true}) only [sf, v, Nat.shiftRight_zero, BitVec.ofNat_toNat,
        BitVec.setWidth_eq, Track4.Fn.ofNat_toNat_bv]
      rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
      simp only [decide_eq_decide]; omega
    clear_value sf v
    sym =>
    kstep 1
    tactic =>
    have hlt : lo < hi := by omega
    by_cases hc : hi + 1 - lo < 2 * (e + 1 - st)
    · simp only [hg, decide_eq_true hc, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      exact .done _ ⟨ha.kbCongr rfl rfl rfl rfl,
        ⟨⟨hm.c.rax, hm.c.r11, hm.c.r12, hm.c.r13, hm.c.rdx, hm.c.rbx, hm.c.r15⟩, hm.rsi, hm.rdi,
          hm.r8⟩, Or.inr (Or.inl ⟨hlt, hc, rfl⟩)⟩
    · simp only [hg, decide_eq_false hc, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨ha.kbCongr rfl rfl rfl rfl,
        ⟨⟨hm.c.rax, hm.c.r11, hm.c.r12, hm.c.r13, hm.c.rdx, hm.c.rbx, hm.c.r15⟩, hm.rsi, hm.rdi,
          hm.r8⟩, Or.inr (Or.inr ⟨hlt, by omega, rfl⟩)⟩

end Track3.Targetcell
