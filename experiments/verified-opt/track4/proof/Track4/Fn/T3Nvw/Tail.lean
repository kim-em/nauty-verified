import Track4.Fn.T3Nvw.Store

/-!
# `t3_nvw`: the newline, `outlen` and `ret` (directives 122..126)
-/

namespace Track3.Nvw
open Kraken (WellFormedLayout Layout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell)
open Track4.IO
open Track4.Fn (lsd ovw nvw_swap nvw_rot3 byte_focus cell_store ofNat_toNat_u64 ofNat_toNat_bv ofInt_zero64
  ofInt_disp_zero)
open Track3.NvWrite (Hid Fx Fr bv_ofNat_toNat bv_mul bv_add at_eq)
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

theorem store_byte10 {m : Mem 64} {A B : BitVec 64} (hA : A = B) :
    Mem.storeInt m A 1 10 = m.storeBytes B [10] := by
  subst hA; rfl

theorem r9_toNat (d : MachineData) (P : Nat) (hP : P + 1 ≤ 65536)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P) : d.regs.r9.toNat = 4325728 + P := by
  show d.regs.r9.toBitVec.toNat = _; rw [hr9]
  show (BitVec.ofNat 64 4325728 + BitVec.ofNat 64 P).toNat = _
  rw [bv_add, bv_ofNat_toNat _ (by omega)]

theorem lea_out (P : Nat) (hP : P + 1 ≤ 65536) :
    BitVec.ofInt 64 (BitVec.ofNat 64 (4325728 + P)).toInt + BitVec.ofInt 64 0 +
      BitVec.ofInt 64 (Int64.toInt (-4325727)) = BitVec.ofNat 64 (P + 1) := by
  rw [BitVec.ofInt_toInt, show BitVec.ofInt 64 0 = 0#64 from rfl, BitVec.add_zero,
    show BitVec.ofInt 64 (Int64.toInt (-4325727)) = -(BitVec.ofNat 64 4325727) from by decide,
    ← BitVec.sub_eq_add_neg, bv_sub _ _ (by omega) (by omega)]
  rw [show 4325728 + P - 4325727 = P + 1 by omega]

section
variable {kq kh kt kc km kd kw kM kA kp kr : Int64}
  [WellFormedLayout (nvwProgK kq kh kt kc km kd kw kM kA kp kr)]
local notation "NP" => nvwProgK kq kh kt kc km kd kw kM kA kp kr
local notation "nA " k:max => nvA kq kh kt kc km kd kw kM kA kp kr k

set_option maxHeartbeats 4000000 in
theorem v_fin (d : MachineData) (P L : Nat) (hP : P + 1 ≤ 65536)
    (hr9 : d.regs.r9.toBitVec = outbufA + BitVec.ofNat 64 P)
    (B : List UInt8) (hb : B.length = 65536) (ra : Int64) (G : Mem 64 → Prop)
    (hm : d.dmem =⋆ cell 8 outlenA L ⋆ (Eq (B.At outbufA) ⋆ (RetCell ra d.regs.rsp.toBitVec ⋆ G))) :
    Eventually (step1 (NP).toExecutable)
      (fun st => st.pc = ra ∧ st.data.regs.rsp.toBitVec = d.regs.rsp.toBitVec + 8 ∧
        SavedRegs d st.data ∧ st.data.df = d.df ∧ st.data.rom = d.rom ∧
        (st.data.dmem =⋆ cell 8 outlenA ((P + 1 : Nat) : Int) ⋆
          (Eq ((ovw B P [10]).At outbufA) ⋆ (RetCell ra d.regs.rsp.toBitVec ⋆ G))) ∧
        SameKeys d.dmem st.data.dmem)
      ⟨d, nA 122⟩ := by
  have hm2 := nvw_swap hm
  obtain ⟨G2, hG2⟩ := byte_focus hm2 P (by omega) (by omega)
  have hs1 := Track4.IO.bytes_store hm2 P [10] (by simp; omega) (by omega)
  have hk1 := Track4.IO.bytes_sameKeys hm2 P [10] (by simp; omega) (by omega)
  have hS : Mem.storeInt d.dmem (d.regs.r9.toBitVec + BitVec.ofInt 64 (Int64.toInt 0)) 1 10 =
      d.dmem.storeBytes (outbufA + BitVec.ofNat 64 P) [10] := by
    apply store_byte10
    rw [ofInt_disp_zero, BitVec.add_zero, hr9]
  generalize hM1 : d.dmem.storeBytes (outbufA + BitVec.ofNat 64 P) [10] = m1 at hs1 hk1
  have hs1' := nvw_swap hs1
  change m1 =⋆ cell 8 outlenA L ⋆ (Eq ((ovw B P [10]).At outbufA) ⋆ _) at hs1'
  obtain ⟨hs2, hk2⟩ := cell_store 8 hs1' (P + 1)
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hG2 ?_
    kaddr
    rw [hr9]
  case h_len => exact rfl
  kstep 0
  tactic =>
  have hr9n := r9_toNat d P hP hr9
  have hS' : Mem.storeInt d.dmem d.regs.r9.toBitVec 1 10 = m1 := by
    rw [store_byte10 hr9, hM1]
  have hrax := lea_out P hP
  rw [← hr9n] at hrax
  nws [hS']
  sym => kstep 1; tactic =>
  nws [hrax]
  sym =>
  kstep 1
  case h_mem => tactic =>
    kaddr
    rw [show (0#64 + BitVec.ofInt 64 (Int64.toInt 4325696)) = outlenA from by decide, hS']
    exact hs1'
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  kaddr
  rw [show (0#64 + BitVec.ofInt 64 (Int64.toInt 4325696)) = outlenA from by decide, hS']
  have hs2' : Mem.storeInt m1 outlenA 8 (BitVec.ofNat 64 (P + 1)).toInt =⋆
      RetCell ra d.regs.rsp.toBitVec ⋆ (cell 8 outlenA ((P + 1 : Nat) : Int) ⋆
        (Eq ((ovw B P [10]).At outbufA) ⋆ G)) := nvw_rot3 hs2
  sym =>
  kstep 1
  kstep 0
  tactic =>
  refine .done _ ⟨?_, rfl, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, ?_, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · exact hs2
  · exact sameKeys_trans hk1 hk2
end
end Track3.Nvw
