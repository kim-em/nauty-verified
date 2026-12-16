import Track4.Sp.Fn.Search.Othernode.BetterTail
import Track4.Shared.Fn.Refine1.PlaceAct

/-!
# `othernode0`: the better leaf's copy `canonlab := lab` (132 to 170)

* `ocopy_b` (138): the size test `n - 1 ≤ 2`, then the scalar loop (`ocs_path`) or the 16-byte
  loop (`ocq_entry`, `ocq_tail`).
* `ocopy` (132): the alias test, then `ocs_path` or `ocopy_b`.

The 32-bit `lea -0x1(%r9),%eax` at 138 is normalised and its value generalised right after the
step: otherwise the kernel hits a deep recursion comparing the post-`lea` registers.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Sp.Search.Othernode

open Track4.Sp.NautyState Track4.Sparse Track4.Sp.Search
open Track4.Sp.Search.Firstpath (fp_conv ofInt_ptr)
open Track4.Sp.IO (rip_addr)
open Track4.Sp.Fn.Doref (sep_at store_at ofInt_bytes8)

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 138 to 170: the size test `n - 1 ≤ 2`, then the scalar or the 16-byte copy. -/
theorem ocopy_b (bs : NautyF → Int) (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop)
    (n : Nat) (hn : n < 2 ^ 31) (hn1 : 0 < n) (s : MachineData)
    (hr12 : s.regs.r12.toBitVec = pL) (hrdx : s.regs.rdx.toBitVec = pD)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hmc : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ (nautyR.At bs ⋆ K)))
    (Q : MachineState → Prop)
    (hK' : ∀ s', OCpOut bs pL pD vs K n s s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 170⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 138⟩ := by
  sym =>
  kstep 1
  tactic =>
  simp only [address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
    Track4.Sp.Fn.ofInt_zero64, BitVec.add_zero, odm1]
  have hra : (BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r9.toBitVec + -1#64))).setWidth 32 =
      BitVec.ofNat 32 (n - 1) := by
    rw [BitVec.setWidth_setWidth_of_le _ (show 32 ≤ 64 by decide)]
    bv_omega
  generalize BitVec.setWidth 64 (BitVec.setWidth 32 (s.regs.r9.toBitVec + -1#64)) = w at hra ⊢
  sym =>
  kstep 1
  tactic =>
  rename_i v st0
  have hcf : st0.cf = decide (n - 1 < 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.Refine1.Place.u64_ofNat, hra]
    refine (cond_b32 _ _).trans ?_
    simp only [BitVec.toNat_ofNat, decide_eq_decide]; omega
  have hzf : st0.zf = decide (n - 1 = 2) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, Track4.Fn.Refine1.Place.u64_ofNat, hra]
    exact (cond_z32 _ _).trans (Track4.Fn.Refine1.Place.ofN32_inj (by omega) (by omega))
  clear_value st0 v
  sym =>
  kstep 1
  tactic =>
  by_cases hle : n - 1 ≤ 2
  · have e : (st0.cf || st0.zf) = true := by
      rw [hcf, hzf]; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega
    simp only [e, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ocs_path pL pD vs wd (nautyR.At bs ⋆ K) n hn hn1 _ ?_ ?_ ?_ ?_ Q ?_
    · exact hr12
    · exact hrdx
    · exact hmc
    · exact hr9
    · intro s' h'
      exact hK' s' (OCpOut.of h' rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · have e : (st0.cf || st0.zf) = false := by
      rw [hcf, hzf]; simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not]; omega
    simp only [e, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ocq_entry pL pD vs wd (nautyR.At bs ⋆ K) n hn (by omega) _ ?_ ?_ ?_ ?_ Q ?_
    · exact hr12
    · exact hrdx
    · exact hmc
    · exact hr9
    · intro s2 h2
      refine ocq_tail pL pD vs wd (nautyR.At bs ⋆ K) n _ ?_ ?_ ?_ hn s2 h2 Q ?_
      · exact hr12
      · exact hrdx
      · exact hr9
      · intro s' h'
        exact hK' s' (OCpOut.of h' rfl rfl rfl rfl rfl rfl rfl rfl rfl)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 132 to 170: `canonlab := lab`, by whichever loop the alias and size tests pick. -/
theorem ocopy (bs : NautyF → Int) (pL pD : BitVec 64) (vs wd : Nat → Int) (K : Mem 64 → Prop)
    (n : Nat) (hn : n < 2 ^ 31) (hn1 : 0 < n) (s : MachineData)
    (hr12 : s.regs.r12.toBitVec = pL) (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 n)
    (hbcl : bs .canonlab = ptr pD)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ (CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ K)))
    (Q : MachineState → Prop)
    (hK : ∀ s', OCpOut bs pL pD vs K n s s' →
      Eventually (step1 chunk019.toExecutable) Q ⟨s', chunk019.toExecutable.addrOf 170⟩) :
    Eventually (step1 chunk019.toExecutable) Q ⟨s, chunk019.toExecutable.addrOf 132⟩ := by
  have hK' : Track4.Fn.Refine1.Place.Hd _ := hK
  clear hK
  have h1 := nautyR.load hm .canonlab
  have hmc : s.dmem =⋆ CellsAt 4 pL vs n ⋆ (CellsAt 4 pD wd n ⋆ (nautyR.At bs ⋆ K)) :=
    fp_conv (by ac_rfl) hm
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a133]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  have hv1 : BitVec.ofInt 64 (Int.ofBytes (Int.toBytes (nautyR.width .canonlab) (bs .canonlab))) =
      pD := by
    rw [show nautyR.width .canonlab = 8 from rfl, ofInt_bytes8, hbcl]; exact ofInt_ptr _
  simp only [hv1]
  clear h1
  sym =>
  kstep 4
  tactic =>
  rename_i v1 st1 v2 st2
  clear_value v1 st1 v2 st2
  sym =>
  kstep 1
  tactic =>
  by_cases hc : (st2.cf || st2.zf) = true
  · simp only [hc, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine ocs_path pL pD vs wd (nautyR.At bs ⋆ K) n hn hn1 _ ?_ ?_ ?_ ?_ Q ?_
    · exact hr12
    · rfl
    · exact hmc
    · exact hr9
    · intro s' h'
      exact hK' s' (OCpOut.of h' rfl rfl rfl rfl rfl rfl rfl rfl rfl)
  · simp only [hc, Bool.false_eq_true, ↓reduceIte, ite_false]
    sym => kstep 0; tactic =>
    refine ocopy_b bs pL pD vs wd K n hn hn1 _ ?_ ?_ ?_ ?_ Q ?_
    · exact hr12
    · rfl
    · exact hr9
    · exact hmc
    · intro s' h'
      exact hK' s' ⟨h'.mem, h'.rsp, h'.rbx, h'.rbp, h'.r12, h'.r13, h'.r14, h'.r15, h'.r9, h'.df⟩

end C

end Track4.Sp.Search.Othernode
