import Track4.Sp.Fn.TestcanlabSgBase

/-!
# `testcanlab_sg`: the three returns (chunk 54, indices 141, 185, 209)

`add $0x68, %rsp`, the result into `eax` (`xor %eax, %eax`: 0; `mov $1`: 1; `mov $-1`: -1), the
six `pop`s and `ret`.
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.TestcanlabSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (sep_at_eq ofInt_toInt_bytes)

attribute [local instance] chunk054_layout

/-- The saved registers in the frame's slots 13..18. -/
def SavedOk (t : MachineData) (vs : Nat → Int) : Prop :=
  vs 13 = t.regs.rbx.toBitVec.toInt ∧ vs 14 = t.regs.rbp.toBitVec.toInt ∧
  vs 15 = t.regs.r12.toBitVec.toInt ∧ vs 16 = t.regs.r13.toBitVec.toInt ∧
  vs 17 = t.regs.r14.toBitVec.toInt ∧ vs 18 = t.regs.r15.toBitVec.toInt

theorem slots_regs {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) :
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 13)))) = t.regs.rbx ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 14)))) = t.regs.rbp ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 15)))) = t.regs.r12 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 16)))) = t.regs.r13 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 17)))) = t.regs.r14 ∧
    UInt64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 (vs 18)))) = t.regs.r15 := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h
  rw [h4, h5, h6, h7, h8, h9]
  exact ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
    ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩

theorem savedOk_upd {t : MachineData} {vs : Nat → Int} (h : SavedOk t vs) {i : Nat} (hi : i < 13)
    (v : Int) : SavedOk t (upd vs i v) := by
  obtain ⟨h4, h5, h6, h7, h8, h9⟩ := h
  simp only [SavedOk, upd]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> (rw [if_neg (by omega)]; assumption)

/-- Returned to `ra` (184 bytes of stack) with `eax` = `res`. -/
def TDone (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (res : Int) (st : MachineState) :
    Prop :=
  st.pc = ra ∧ SysV.Ret 184 X ra t st.data ∧
  st.data.regs.rax.toBitVec.setWidth 32 = BitVec.ofInt 32 res

section Exits
variable (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (vs : Nat → Int)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `add $0x68, %rsp; xor %eax, %eax`, the pops, `ret` (index 141). -/
theorem exit0_spec (hsl : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152) (hdf : s.df = false)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 chunk054.toExecutable) (TDone t X ra 0)
      ⟨s, chunk054.toExecutable.addrOf 141⟩ := by
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 13) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 14) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 15) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 16) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 17) (by omega)
  obtain ⟨F9, h9⟩ := slot_load hmem (i := 18) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h9 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · simp (config := { zetaDelta := true })

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `add $0x68, %rsp; mov $1, %eax`, the pops, `ret` (index 185). -/
theorem exit1_spec (hsl : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152) (hdf : s.df = false)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 chunk054.toExecutable) (TDone t X ra 1)
      ⟨s, chunk054.toExecutable.addrOf 185⟩ := by
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 13) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 14) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 15) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 16) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 17) (by omega)
  obtain ⟨F9, h9⟩ := slot_load hmem (i := 18) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h9 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · simp (config := { zetaDelta := true })

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `add $0x68, %rsp; mov $-1, %eax`, the pops, `ret` (index 209). -/
theorem exitm_spec (hsl : SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 152) (hdf : s.df = false)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 chunk054.toExecutable) (TDone t X ra (-1))
      ⟨s, chunk054.toExecutable.addrOf 209⟩ := by
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 13) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 14) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 15) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 16) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 17) (by omega)
  obtain ⟨F9, h9⟩ := slot_load hmem (i := 18) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := slots_regs hsl
  sym =>
  kstep 3
  case h_mem => tactic =>
    exact sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h6 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h7 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h8 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq h9 (by simp (config := { zetaDelta := true }) only [cellAddr, hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, ret_mem hmem⟩, ?_⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega
  · simp (config := { zetaDelta := true })

end Exits

end Track4.Sp.Fn.TestcanlabSg
