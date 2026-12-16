import Track4.Sp.Fn.T3Cheapautom2.Prog
import Track4.Sp.Fn.T3Cheapautom.Lib

/-!
# `t3s_cheapautom2`: the exits (any layout)

`fin_spec` (56..64): `movl $1, %eax; cmpl $1, %r9d; jbe; cmpl $4, %r8d; jbe; xorl %eax, %eax;
ret`, with `r8d = K`, `r9d = J`: returns `J ≤ 1 ∨ K ≤ 4`. `ret0_spec` (50..51): `xorl %eax,
%eax; ret`, returning false.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000
set_option linter.unusedSimpArgs false

namespace Track3.SpCheapautom2
open Track3.SpCheapautom
open Track4 Track4.Sp.Fn Track4.Sp.Fn.Cheap

variable [WellFormedLayout ca2Prog]
variable {t : MachineData} {R : Mem 64 → Prop} {ra : Int64}
  (hcall : t.dmem =⋆ RetCell ra t.regs.rsp.toBitVec ⋆ (Reserve 0 t.regs.rsp.toBitVec ⋆ R))

include hcall in
theorem ret0_spec (s : MachineData) (hf : Frame t s) :
    Eventually (step1 ca2Prog.toExecutable) (CheapDone t R ra false)
      ⟨s, ca2Prog.toExecutable.addrOf 50⟩ := by
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  have hm : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ R) := by rw [hdmem, hrsp]; exact hcall
  sym => kstep 2; tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, ?_, hdmem⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) [hrsp]
  · exact hdmem ▸ Owned.intro hcall (Int.toBytes_length _ _)
  · simp (config := { zetaDelta := true })

include hcall in
theorem fin_spec (K J : Nat) (hk : K < 2^31) (hj : J < 2^31) (s : MachineData) (hf : Frame t s)
    (hr8 : s.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 K)
    (hr9 : s.regs.r9.toBitVec.setWidth 32 = BitVec.ofNat 32 J) :
    Eventually (step1 ca2Prog.toExecutable) (CheapDone t R ra (decide (J ≤ 1 ∨ K ≤ 4)))
      ⟨s, ca2Prog.toExecutable.addrOf 56⟩ := by
  obtain ⟨hrsp, hdf, hsaved, hdmem⟩ := hf
  have hm : s.dmem =⋆ Eq ((Int.toBytes 8 ra.toBitVec.toInt).At s.regs.rsp.toBitVec) ⋆
      (Reserve 0 t.regs.rsp.toBitVec ⋆ R) := by rw [hdmem, hrsp]; exact hcall
  have hret : ∀ (v : UInt64) (st : StatusFlags) (b : Bool), v.toBitVec.setWidth 32 = (if b then 1#32 else 0#32) →
      Eventually (step1 ca2Prog.toExecutable) (CheapDone t R ra b)
        ⟨{ s with regs := { s.regs with rax := v }, status := st }, ca2Prog.toExecutable.addrOf 63⟩ := by
    intro v st b hv
    sym => kstep 1; tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, hsaved, ?_⟩, hv, hdmem⟩
    · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
    · simp (config := { zetaDelta := true }) [hrsp]
    · exact hdmem ▸ Owned.intro hcall (Int.toBytes_length _ _)
  sym => kstep 2; tactic =>
  rename_i v st
  have hst : (st.cf || st.zf) = decide (J ≤ 1) := by
    simp (config := { zetaDelta := true }) only [r32, hr9]
    exact be32 J 1 (by omega) (by omega)
  clear_value v st
  sym => kstep 1; tactic =>
  simp only [hst]
  by_cases hJ : J ≤ 1
  · simp only [hJ, decide_true, ↓reduceIte]
    sym => kstep 0; tactic =>
    refine hret _ st _ ?_
    simp [hJ]
  · simp only [hJ, decide_false, Bool.false_eq_true, ↓reduceIte]
    sym => kstep 1; tactic =>
    rename_i v2 st2
    have hst2 : (st2.cf || st2.zf) = decide (K ≤ 4) := by
      simp (config := { zetaDelta := true }) only [r32, hr8]
      exact be32 K 4 (by omega) (by omega)
    clear_value v2 st2
    sym => kstep 1; tactic =>
    simp only [hst2]
    by_cases hK : K ≤ 4
    · simp only [hK, decide_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      refine hret _ st2 _ ?_
      simp [hK]
    · simp only [hK, decide_false, Bool.false_eq_true, ↓reduceIte]
      sym => kstep 0; tactic =>
      sym => kstep 1; tactic =>
      refine hret _ _ _ ?_
      simp (config := { zetaDelta := true })

end Track3.SpCheapautom2
