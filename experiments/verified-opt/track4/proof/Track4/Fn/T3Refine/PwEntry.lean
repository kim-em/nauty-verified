import Track4.Fn.T3Refine.WeEntry

/-!
# `t3_pw` entry (0..2), `.Lpw_re` (2) and `t3_we`'s `.Lwe_re` (21)

`pw_entry`: `r8 = r11 = 0`, `rdi = S_LC`, to the walk head (3). `pw_re` / `we_re`: the re-entry
after a split cell (from `.Lm_r`): `rdi = S_LC` (the split path keeps the longcode in `S_LC`), to
the walk head.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)
open Track3.Refine.Nc (RegK)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section
variable [WellFormedLayout pwProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `.Lpw_re` (2): `rdi = S_LC`, to the walk head (3). -/
theorem pw_re (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (ha : At t P s fr d) :
    Eventually (step1 pwProg.toExecutable) (fun st => st.pc = pA 3 ∧ At t P s fr st.data ∧
      st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (fr .lc) ∧ RegK [.rdi] d st.data ∧
      st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, pA 2⟩ := by
  have hl := fr_load ha.mem .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 64 8 rfl]
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, by regk, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `t3_pw`'s entry (0..2): `r8 = r11 = 0`, `rdi = S_LC`. -/
theorem pw_entry (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (ha : At t P s fr d) :
    Eventually (step1 pwProg.toExecutable) (fun st => st.pc = pA 3 ∧ At t P s fr st.data ∧
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 0 ∧
      st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (fr .lc) ∧ RegK [.r8, .r11, .rdi] d st.data ∧
      st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, pA 0⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine eventually_weaken _ _ _ _ ?_ (pw_re t P s fr _ ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩)
  rintro st ⟨hpc, ha', hdi, hk, hro, hdf⟩
  refine ⟨hpc, ha', ?_, ?_, hdi, RegK.trans ?_ (hk.mono (by simp)), by rw [hro], by rw [hdf]⟩
  · exact hk.v .r8 (by simp) (by simp (config := {zetaDelta := true}) [Reg64s.get64])
  · exact hk.v .r11 (by simp) (by simp (config := {zetaDelta := true}) [Reg64s.get64])
  · regk

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `t3_pw`'s entry (0..1) to `.Lpw_re` (2): `r8 = r11 = 0`, nothing else changed. -/
theorem pw_entry0 (d : MachineData) :
    Eventually (step1 pwProg.toExecutable) (fun st => st.pc = pA 2 ∧
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 0 ∧
      RegK [.r8, .r11] d st.data ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, pA 0⟩ := by
  sym =>
  kstep 2
  tactic =>
  refine .done _ ⟨rfl, ?_, ?_, by regk, rfl, rfl, rfl⟩
  · simp (config := {zetaDelta := true}) [Reg64s.get64]
  · simp (config := {zetaDelta := true}) [Reg64s.get64]

end

section
variable [WellFormedLayout weProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- `.Lwe_re` (21): `rdi = S_LC`, to the walk head (22). -/
theorem we_re (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (ha : At t P s fr d) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 22 ∧ At t P s fr st.data ∧
      st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (fr .lc) ∧ RegK [.rdi] d st.data ∧
      st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, wA 21⟩ := by
  have hl := fr_load ha.mem .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 64 8 rfl]
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, by regk, rfl, rfl⟩

end

end Track3.Refine
