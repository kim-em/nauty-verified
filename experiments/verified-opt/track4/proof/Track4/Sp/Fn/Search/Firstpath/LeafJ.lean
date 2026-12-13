import Track4.Sp.Fn.Search.Firstpath.LeafI

/-!
# `firstpathnode0`'s leaf path: `canoncode[0..level] := firstcode[0..level]` (482 to 540)

`cc_copy`: whichever loop the alias and size tests pick; `level < 2 ^ 31`, so the `js` at
485 is not taken.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Firstpath

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.IO (rip_addr ite_True' ite_False')
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section C
attribute [local instance] chunk020_layout
use_sp_prune_avx

set_option maxHeartbeats 8000000 in
set_option maxRecDepth 100000 in
/-- **`canoncode[0..level] := firstcode[0..level]`** (482 to `L4037f7`, 540). -/
theorem cc_copy (s : MachineData) {n : Nat} (S : SLoc)
    (B : NautyF → Int) (T : StatsF → Int) (lab fl cl fc cc tz : Nat → Int) (Y : Mem 64 → Prop)
    (level : Nat) (hl : level ≤ n) (hn : n < 2 ^ 30) (hBcc : B .canoncode = ptr S.pCC)
    (hrbx : s.regs.rbx.toBitVec.setWidth 32 = BitVec.ofNat 32 level)
    (hrbp : s.regs.rbp.toBitVec = BitVec.ofNat 64 level)
    (hrsi : s.regs.rsi.toBitVec = S.pFC)
    (hm : s.dmem =⋆ LV S n B T lab fl cl fc cc tz Y) (Q : MachineState → Prop)
    (hK : ∀ s', LK s s' → s'.regs.rdi.toBitVec = S.pCC →
      (s'.dmem =⋆ LV S n B T lab fl cl fc (lcp fc cc (level + 1)) tz Y) →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 540⟩) :
    Eventually (step1 chunk020.toExecutable) Q ⟨s, chunk020.toExecutable.addrOf 482⟩ := by
  have hmc := hm
  rw [lv_cpCC] at hmc
  have fin : ∀ s1 s', CCPost S.pFC S.pCC fc cc _ (n + 2) s1 (level + 1) s' → LK s s1 →
      s1.regs.rdi.toBitVec = S.pCC →
      Eventually (step1 chunk020.toExecutable) Q ⟨s', chunk020.toExecutable.addrOf 540⟩ :=
    fun s1 s' h' h1 hd => hK s' (h1.trans h'.lk) (by rw [h'.rdi]; exact hd)
      (by rw [lv_cpCC]; exact h'.mem)
  have hK' : Track4.Fn.Refine1.Place.Hd _ := fin
  clear hK fin
  have hN : n + 2 < 2 ^ 31 := by omega
  obtain ⟨F1, h1⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, nautyR.load hm .canoncode⟩
  have e2 : BitVec.ofNat 32 s.regs.rbx.toNat = BitVec.ofNat 32 level := by
    rw [← hrbx]; exact BitVec.ofNat_toNat _ _
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c20a484]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canoncode) (B .canoncode))) =
      S.pCC := by
    rw [show nautyR.width .canoncode = 8 from rfl, hBcc, ofInt_bytes8]; exact ofInt_ptr _
  simp only [hv1]
  sym =>
  kstep 1
  tactic =>
  rename_i z _
  have hz : z = BitVec.ofNat 32 level := by
    simp (config := { zetaDelta := true }) only [Track4.Sp.Fn.ofNat_toNat_u64, e2, BitVec.and_self,
      Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_shr0', BitVec.ofNat_toNat, BitVec.setWidth_eq, hrbx]
  clear_value z; subst hz
  simp only [lf_msb32 level (by omega)]
  sym =>
  kstep 1
  tactic =>
  simp only [Bool.false_eq_true, ite_False']
  sym =>
  kstep 1
  tactic =>
  have e9 : ∀ x : UInt64, x.toBitVec = S.pFC →
      BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 x.toNat).toInt + BitVec.ofInt 64 0 +
        BitVec.ofInt 64 (Int64.toInt 2)) = S.pFC + 2#64 := by
    intro x hx
    rw [Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero,
      BitVec.setWidth_eq, hx]; rfl
  simp only [address_size, e9 _ hrsi]
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hx : x = S.pCC - (S.pFC + 2#64) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv]
  clear_value x; subst hx
  sym =>
  kstep 1
  tactic =>
  rename_i y _
  have hy : y = S.pCC - (S.pFC + 2#64) - BitVec.ofNat 64 12 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv]
  clear_value y; subst hy
  sym =>
  kstep 1
  tactic =>
  simp only [Track4.Sp.Fn.ofNat_toNat_bv]
  rw [Track4.Sp.Fn.jbe_cond _ 12 (by decide)]
  by_cases hal : (S.pCC - (S.pFC + 2#64)).toNat ≤ 12
  · simp only [decide_eq_true hal, ite_True']
    sym => kstep 0; tactic =>
    refine cc_s S.pFC S.pCC fc cc _ (n + 2) (level + 1) hN (by omega) (by omega) _ ?_ ?_ ?_ ?_ Q
      fun s' h' => hK' _ s' h' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    · exact hrsi
    · rfl
    · exact hrbp
    · exact hmc
  simp only [decide_eq_false hal, Bool.false_eq_true, ite_False']
  sym =>
  kstep 1
  tactic =>
  rename_i u _
  have hu : u = BitVec.ofNat 32 level - BitVec.ofNat 32 2 := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, Track4.Sp.Fn.ofNat_toNat_u64,
      Track4.Sp.Fn.ofNat_toNat_bv, BitVec.ofNat_toNat, lf_sww, lf_cp_val, e2]
    rw [hrbx]
  clear_value u; subst hu
  sym =>
  kstep 1
  tactic =>
  simp only [e2]
  rw [lf_jbe32 _ 2 (by decide), show (BitVec.ofNat 32 level).toNat = level by
    rw [BitVec.toNat_ofNat]; omega]
  by_cases h2 : level ≤ 2
  · simp only [decide_eq_true h2, ite_True']
    sym => kstep 0; tactic =>
    refine cc_s S.pFC S.pCC fc cc _ (n + 2) (level + 1) hN (by omega) (by omega) _ ?_ ?_ ?_ ?_ Q
      fun s' h' => hK' _ s' h' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
    · exact hrsi
    · rfl
    · exact hrbp
    · exact hmc
  simp only [decide_eq_false h2, Bool.false_eq_true, ite_False']
  sym => kstep 0; tactic =>
  refine cc_q S.pFC S.pCC fc cc _ (n + 2) (level + 1) hN (by omega) (by omega) _ ?_ ?_ ?_ ?_ Q
    fun s' h' => hK' _ s' h' ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ rfl
  · exact hrsi
  · rfl
  · exact hrbx
  · exact hmc

end C
end Track4.Sp.Search.Firstpath
