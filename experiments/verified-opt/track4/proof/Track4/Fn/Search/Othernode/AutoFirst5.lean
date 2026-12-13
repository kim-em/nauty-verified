import Track4.Fn.Search.Othernode.LeafCanon
import Track4.Fn.Search.Othernode.LeafAutoB2

/-!
# `othernode0`: `L4023be` (115) for any `comp_canon` (chunk-level)

* `oseg_s0m`: as `LeafCanon.oseg_s0` without `0 ≤ comp_canon`. The `autoFirst` leaf's failed
  `isautom` (682) jumps to 115, where `comp_canon` may be `-1`.
* `oseg_af682i`: `AutoFirst2.oseg_af682` with `comp_canon : Int`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.NautyState Track4.Dense Track4.Search
open Hex.GraphIso.Nauty (Search)
open Track4.Search.Firstpath (Env Outer fp_conv ofInt_ptr storeInt_val)
open Track4.IO (rip_addr ite_True' ite_False')
open Track4.Fn.Doref (sep_at store_at ofInt_bytes8)

private theorem sw682 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  rw [BitVec.setWidth_setWidth_of_le _ (by decide : 32 ≤ 64), BitVec.setWidth_eq]

section C
attribute [local instance] chunk019_layout

set_option maxHeartbeats 4000000 in
/-- 115 (`L4023be`), `LeafCanon.oseg_s0` without `0 ≤ comp_canon` (`comp_canon ∈ {-1, 0, 1}`): the
`sr` slot := 0, then `test %ecx,%ecx; jne L402c5c`. -/
theorem oseg_s0m (E : Env) (b : OP → Int) (s : MachineData) {n : Nat} (S : SLoc)
    (ctx : Hex.GraphIso.Nauty.Ctx n) (st : Search n) (pre nsp : Bool) (chain : List TcNode)
    (Y : Mem 64 → Prop) (hrsp : s.regs.rsp.toBitVec = E.a)
    (hrcx : s.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 st.compCanon)
    (hm : OBody E b (NautyStatics S ctx st pre nsp chain ⋆ Y) s) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = (if st.compCanon = 0 then chunk019.toExecutable.addrOf 119
        else chunk019.toExecutable.addrOf 656) ∧
      OBody E (setF b .sr 0) (NautyStatics S ctx st pre nsp chain ⋆ Y) t.data ∧
      t.data.regs = s.regs ∧ t.data.df = s.df)
      ⟨s, chunk019.toExecutable.addrOf 115⟩ := by
  have hm0 : s.dmem =⋆ NautyStatics S ctx st pre nsp chain ⋆ ((oframeR E.a).At b ⋆ (Outer E ⋆ Y)) :=
    fp_conv (by ac_rfl) hm
  have hsc := (NautyStatics.open hm0).1.scalars
  have hm1 : s.dmem =⋆ (oframeR E.a).At b ⋆ (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := hm
  obtain ⟨F3, h3⟩ : ∃ F, s.dmem =⋆ _ ⋆ F := ⟨_, oframe_load hm1 .sr⟩
  sym =>
  kstep 2
  case h_mem => tactic =>
    exact sep_at h3 (by simp only [OP.off]; daddr)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  generalize hA : Mem.storeInt s.dmem _ 4 _ = dm1
  have hdm1 : dm1 =⋆ (oframeR E.a).At (setF b .sr 0) ⋆
      (Outer E ⋆ (NautyStatics S ctx st pre nsp chain ⋆ Y)) := by
    rw [← hA]
    exact store_at (by simp only [OP.off]; daddr) (oframe_store hm1 .sr _)
  clear hA
  sym =>
  kstep 1
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 32) = decide (st.compCanon = 0) := by
    simp (config := { zetaDelta := true }) only [Nat.shiftRight_zero, BitVec.ofNat_toNat,
      BitVec.setWidth_eq, hrcx]
    rcases (show st.compCanon = -1 ∨ st.compCanon = 0 ∨ st.compCanon = 1 by omega) with h | h | h <;>
      rw [h] <;> decide
  clear_value x
  simp only [hz]
  sym =>
  kstep 1
  tactic =>
  by_cases h0 : st.compCanon = 0
  · simp only [h0, decide_true, Bool.not_true, Bool.false_eq_true, ite_false, ite_true]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp [h0], hdm1, rfl, rfl⟩
  · simp only [h0, decide_false, Bool.not_false, ite_true, ite_false]
    sym => kstep 0; tactic =>
    exact .done _ ⟨by simp [h0], hdm1, rfl, rfl⟩


set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L402cc7` (682 to `L4023be`, 115): `getcanon = 1`, so the `je` to `L4025d0` is not taken;
`ecx = comp_canon` (an `Int`, possibly `-1`). -/
theorem oseg_af682i (s : MachineData) (bs : NautyF → Int) (R : Mem 64 → Prop) (cc : Int)
    (hcc1 : -1 ≤ cc) (hcc : cc ≤ 1) (hbg : bs .getcanon = 1) (hbc : bs .compCanon = cc)
    (hm : s.dmem =⋆ nautyR.At bs ⋆ R) :
    Eventually (step1 chunk019.toExecutable) (fun t =>
      t.pc = chunk019.toExecutable.addrOf 115 ∧ t.data.dmem = s.dmem ∧
      t.data.regs.rcx.toBitVec.setWidth 32 = BitVec.ofInt 32 cc ∧
      t.data.regs.rsp = s.regs.rsp ∧ t.data.df = s.df ∧
      t.data.regs.rdi = s.regs.rdi ∧ t.data.regs.rsi = s.regs.rsi ∧
      t.data.regs.rdx = s.regs.rdx ∧ t.data.regs.r8 = s.regs.r8 ∧ t.data.regs.r9 = s.regs.r9 ∧
      t.data.regs.rbx = s.regs.rbx ∧ t.data.regs.rbp = s.regs.rbp ∧
      t.data.regs.r12 = s.regs.r12 ∧ t.data.regs.r13 = s.regs.r13 ∧
      t.data.regs.r14 = s.regs.r14 ∧ t.data.regs.r15 = s.regs.r15)
      ⟨s, chunk019.toExecutable.addrOf 682⟩ := by
  have h1 := nautyR.load hm .getcanon
  have h2 := nautyR.load hm .compCanon
  have hv1 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .getcanon) (bs .getcanon))) =
      1#32 := by
    rw [show nautyR.width .getcanon = 4 from rfl, hbg]; rfl
  have hv2 : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes (nautyR.width .compCanon) (bs .compCanon))) =
      BitVec.ofInt 32 cc := by
    rw [show nautyR.width .compCanon = 4 from rfl, hbc, ofInt_ofBytes_toBytes 32 4 rfl]
  sym =>
  kstep 2
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a684]
    exact sep_at h1 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  simp only [hv1]
  sym =>
  kstep 2
  tactic =>
  rename_i x _
  have hz : (x == BitVec.zero 32) = false := by
    first | (simp (config := { zetaDelta := true }); done) | (simp (config := { zetaDelta := true }); decide)
  clear_value x
  simp only [hz, Bool.not_false, Bool.false_eq_true, ite_false, ite_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    simp only [address_size, rip_addr, c19a687]
    exact sep_at h2 (by decide)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, by simp only [hv2, sw682], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl⟩

end C

end Track4.Search.Othernode
