import Track4.Sp.Fn.UpdatecanSgAlloc

/-!
# `updatecan_sg`: the exit (chunk 48, index 106)
-/

open Kraken (Layout WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
set_option maxRecDepth 10000

namespace Track4.Sp.Fn.UpdatecanSg

open Track4.Sparse Track4.NautyState Track4.SparseDispatch Track4.Fn
open Track4.Sp.Fn.IsautomSg (BodyMem slot_load sep_at_eq ret_load)

attribute [local instance] chunk048_layout

/-- Returned to `ra` with 152 bytes of stack. -/
def UpdDone (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (st : MachineState) : Prop :=
  st.pc = ra ∧ SysV.Ret 152 X ra t st.data

section Exits
variable (t : MachineData) (X : Mem 64 → Prop) (ra : Int64) (vs : Nat → Int)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `L40937f` (index 106): `add $0x48, %rsp`, the six `pop`s and `ret`. -/
theorem exit_spec (hsl : IsautomSg.SavedOk t vs) (s : MachineData)
    (hrsp : s.regs.rsp.toBitVec = t.regs.rsp.toBitVec - 120) (hdf : s.df = false)
    (hmem : s.dmem =⋆ BodyMem t.regs.rsp.toBitVec vs ra X) :
    Eventually (step1 chunk048.toExecutable) (UpdDone t X ra)
      ⟨s, chunk048.toExecutable.addrOf 106⟩ := by
  obtain ⟨F4, h4⟩ := slot_load hmem (i := 9) (by omega)
  obtain ⟨F5, h5⟩ := slot_load hmem (i := 10) (by omega)
  obtain ⟨F6, h6⟩ := slot_load hmem (i := 11) (by omega)
  obtain ⟨F7, h7⟩ := slot_load hmem (i := 12) (by omega)
  obtain ⟨F8, h8⟩ := slot_load hmem (i := 13) (by omega)
  obtain ⟨F9, h9⟩ := slot_load hmem (i := 14) (by omega)
  obtain ⟨Fr', hr⟩ := ret_load hmem
  obtain ⟨e4, e5, e6, e7, e8, e9⟩ := IsautomSg.slots_regs hsl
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
  refine .done _ ⟨?_, ⟨?_, hdf, ⟨e4, e5, e6, e7, e8, e9⟩, IsautomSg.ret_mem hmem⟩⟩
  · rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl, Int64.ofBitVec_toBitVec]
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

end Exits

end Track4.Sp.Fn.UpdatecanSg
