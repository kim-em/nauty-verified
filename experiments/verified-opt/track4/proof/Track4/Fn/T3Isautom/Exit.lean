import Track4.Fn.T3Isautom.Frame

/-!
# `t3_isautom`: the two exits `.Lia_true` / `.Lia_false` (Tier A, any layout)
-/

namespace Track3.Isautom

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout iaProg]

set_option maxHeartbeats 2000000 in
/-- `pop r12; pop rbp; pop rbx; ret` (indices 55..58 or 61..64) with `eax` already set. -/
theorem pops_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (b : Bool) (k : Nat)
    (hk : k = 55 ∨ k = 61) (s : MachineData) (hfx : Fix t ra Rest s)
    (hrax : s.regs.rax.toBitVec.setWidth 32 = (if b then 1#32 else 0#32)) :
    Eventually (step1 iaProg.toExecutable) (Done t Rest ra b)
      ⟨s, iaProg.toExecutable.addrOf k⟩ := by
  obtain ⟨hrsp, hdf, hmem, h13, h14, h15⟩ := hfx
  obtain ⟨F2, h2⟩ := ld_b2 hmem
  obtain ⟨F1, h1⟩ := ld_b1 hmem
  obtain ⟨F0, h0⟩ := ld_b0 hmem
  obtain ⟨Fr, hr⟩ := ld_ret hmem
  rcases hk with rfl | rfl
  all_goals
    sym =>
    kstep 1
    case h_mem => tactic => exact Track4.sep_at_eq h2 (by simp (config := { zetaDelta := true }) only [hrsp])
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      exact Track4.sep_at_eq h1 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      exact Track4.sep_at_eq h0 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 1
    case h_mem => tactic =>
      exact Track4.sep_at_eq hr (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
    case h_len => exact Int.toBytes_length _ _
    kstep 0
    tactic =>
    refine .done _ ⟨?_, ⟨?_, hdf, ⟨ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _,
      h13, h14, h15⟩, fr3_ret hmem⟩, hrax⟩
    · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt))) = ra
      rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]; rfl
    · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

end

end Track3.Isautom

namespace Track3.Isautom
open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
section
variable [WellFormedLayout iaProg]

set_option maxHeartbeats 1000000 in
/-- `.Lia_true: mov $1, %eax; pop…; ret`. -/
theorem true_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (s : MachineData)
    (hfx : Fix t ra Rest s) :
    Eventually (step1 iaProg.toExecutable) (Done t Rest ra true)
      ⟨s, iaProg.toExecutable.addrOf 53⟩ := by
  sym => kstep 1; tactic =>
  exact pops_spec t ra Rest true 55 (Or.inl rfl) _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14,
    hfx.r15⟩ rfl

set_option maxHeartbeats 1000000 in
/-- `.Lia_false: xor %eax, %eax; pop…; ret`. -/
theorem false_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (s : MachineData)
    (hfx : Fix t ra Rest s) :
    Eventually (step1 iaProg.toExecutable) (Done t Rest ra false)
      ⟨s, iaProg.toExecutable.addrOf 59⟩ := by
  sym => kstep 1; tactic =>
  exact pops_spec t ra Rest false 61 (Or.inr rfl) _ ⟨hfx.rsp, hfx.df, hfx.mem, hfx.r13, hfx.r14,
    hfx.r15⟩ (by simp (config := { zetaDelta := true }))

end
end Track3.Isautom
