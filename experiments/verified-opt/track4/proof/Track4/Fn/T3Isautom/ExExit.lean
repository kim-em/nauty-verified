import Track4.Fn.T3Isautom.ExFrame

/-!
# `t3_iaex`: the exits `.Lex_false` (181), `.Lex_true` (184) and `.Lex_ret` (186..194)
(Tier A, any layout)

`.Lex_ret: add $8, %rsp; pop %r15 .. pop %rbx; ret` with `eax` already set; the slot is any
8 owned bytes (`Owned` in phase 1, the cell `64 w` in phase 2).
-/

namespace Track3.Isautom.Ex

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (CellsAt cell cellAddr)
open Track3.Isautom (IRest Done owned_of_cell ofInt_toInt_bytes)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

section
variable [WellFormedLayout iaexProg]

set_option maxHeartbeats 4000000 in
/-- `.Lex_ret` (186..194) with `eax` already set. -/
theorem ret_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (b : Bool) (s : MachineData) (hfx : Fix2 t ra Rest S s)
    (hS : ∀ m', S m' → Owned 8 (t.regs.rsp.toBitVec - 56#64) m')
    (hrax : s.regs.rax.toBitVec.setWidth 32 = (if b then 1#32 else 0#32)) :
    Eventually (step1 iaexProg.toExecutable) (Done t Rest ra b)
      ⟨s, iaexProg.toExecutable.addrOf 186⟩ := by
  obtain ⟨hrsp, hdf, hmem⟩ := hfx
  obtain ⟨F5, h5⟩ := ld_b5 hmem
  obtain ⟨F4, h4⟩ := ld_b4 hmem
  obtain ⟨F3, h3⟩ := ld_b3 hmem
  obtain ⟨F2, h2⟩ := ld_b2 hmem
  obtain ⟨F1, h1⟩ := ld_b1 hmem
  obtain ⟨F0, h0⟩ := ld_b0 hmem
  obtain ⟨Fr, hr⟩ := ld_ret hmem
  sym =>
  kstep 1
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq h5 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq h4 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq h3 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
  case h_len => exact Int.toBytes_length _ _
  kstep 1
  case h_mem => tactic =>
    exact Track4.sep_at_eq h2 (by simp (config := { zetaDelta := true }) only [hrsp]; bv_omega)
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
    ofInt_toInt_bytes _, ofInt_toInt_bytes _, ofInt_toInt_bytes _⟩, fr_ret hS hmem⟩, hrax⟩
  · show Int64.ofBitVec (BitVec.ofInt 64 (Int.ofBytes (Int.toBytes 8 ra.toBitVec.toInt))) = ra
    rw [BitVec.ofInt_ofBytes_toBytes 64 8 rfl]; rfl
  · simp (config := { zetaDelta := true }) only [hrsp]; bv_omega

set_option maxHeartbeats 1000000 in
/-- `.Lex_true: mov $1, %eax` (184..185), then `.Lex_ret`. -/
theorem true_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (s : MachineData) (hfx : Fix2 t ra Rest S s)
    (hS : ∀ m', S m' → Owned 8 (t.regs.rsp.toBitVec - 56#64) m') :
    Eventually (step1 iaexProg.toExecutable) (Done t Rest ra true)
      ⟨s, iaexProg.toExecutable.addrOf 184⟩ := by
  sym => kstep 1; tactic =>
  exact ret_spec t ra Rest S true _ ⟨hfx.rsp, hfx.df, hfx.mem⟩ hS rfl

set_option maxHeartbeats 1000000 in
/-- `.Lex_false: xor %eax, %eax; jmp .Lex_ret` (181..183). -/
theorem false_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (S : Mem 64 → Prop)
    (s : MachineData) (hfx : Fix2 t ra Rest S s)
    (hS : ∀ m', S m' → Owned 8 (t.regs.rsp.toBitVec - 56#64) m') :
    Eventually (step1 iaexProg.toExecutable) (Done t Rest ra false)
      ⟨s, iaexProg.toExecutable.addrOf 181⟩ := by
  sym => kstep 2; tactic =>
  exact ret_spec t ra Rest S false _ ⟨hfx.rsp, hfx.df, hfx.mem⟩ hS
    (by simp (config := { zetaDelta := true }))

/-- Phase 1's frame as phase 2's (the slot unused). -/
theorem Fix.fix2 {t : MachineData} {ra : Int64} {Rest : Mem 64 → Prop} {s : MachineData}
    (h : Fix t ra Rest s) : Fix2 t ra Rest (Owned 8 (t.regs.rsp.toBitVec - 56#64)) s :=
  ⟨h.rsp, h.df, h.mem⟩

/-- `.Lex_false` from phase 1. -/
theorem false1_spec (t : MachineData) (ra : Int64) (Rest : Mem 64 → Prop) (s : MachineData)
    (hfx : Fix t ra Rest s) :
    Eventually (step1 iaexProg.toExecutable) (Done t Rest ra false)
      ⟨s, iaexProg.toExecutable.addrOf 181⟩ :=
  false_spec t ra Rest _ s hfx.fix2 (fun _ h => h)

end

end Track3.Isautom.Ex
