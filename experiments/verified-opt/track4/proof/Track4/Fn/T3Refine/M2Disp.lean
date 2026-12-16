import Track4.Fn.T3Refine.NcCountT2
import Track4.Fn.T3Refine.M2Layout

/-!
# `.Lm_r` (iteration 16, M2): `.Ln_subdone`'s `S_MODE` dispatcher

`cmpq $2, S_MODE; je .Lm_re; cmpq $3, S_MODE; je .Lm_we; cmpq $1, S_MODE; je .Lm_pw;
jmp .Ln_cell`, `.Lm_pw: jmp .Lpw_re`, `.Lm_we: jmp .Lwe_re`. Registers, memory, `rom`, `df`
unchanged (only the flags).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section
variable [WellFormedLayout t3m2Prog]

/-- Where `.Lm_r` goes for `S_MODE = fr .mode`. -/
def M2Disp (fr : SF → Int) (d : MachineData) (st : MachineState) : Prop :=
  st.data.regs = d.regs ∧ st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧ st.data.df = d.df ∧
  ((fr .mode = 2 ∧ st.pc = mA 2) ∨ (fr .mode = 3 ∧ st.pc = mA 80 + 92) ∨
    (fr .mode = 1 ∧ st.pc = mA 78 + 483) ∨ (fr .mode = 0 ∧ st.pc = mA 76 + -8166))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 100000 in
/-- **`.Lm_r`** (`mA 69`): `S_MODE` 2 to `.Lm_re` (`mA 2`), 3 to `.Lwe_re` (`mA 80 + 92`),
1 to `.Lpw_re` (`mA 78 + 483`), 0 to `.Ln_cell` (`mA 76 + -8166`). -/
theorem m2_disp (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (ha : At t P s fr d)
    (hmode : fr .mode = 0 ∨ fr .mode = 1 ∨ fr .mode = 2 ∨ fr .mode = 3) :
    Eventually (step1 t3m2Prog.toExecutable) (M2Disp fr d) ⟨d, mA 69⟩ := by
  have hl := fr_load ha.mem .mode
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp; exact slot_eq ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i w st
  have hz : st.zf = decide (fr .mode = 2) := by
    rcases hmode with h0 | h0 | h0 | h0 <;>
      simp (config := {zetaDelta := true}) only [st, w, nc_ofInt8, h0] <;> decide
  clear_value st w
  by_cases h2 : fr .mode = 2
  · rw [decide_eq_true h2] at hz
    sym =>
    kstep 1
    tactic =>
    simp only [hz, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, rfl, Or.inl ⟨h2, rfl⟩⟩
  rw [decide_eq_false h2] at hz
  sym =>
  kstep 1
  tactic =>
  simp only [hz, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp; exact slot_eq ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i w3 st3
  have hz3 : st3.zf = decide (fr .mode = 3) := by
    rcases hmode with h0 | h0 | h0 | h0 <;>
      simp (config := {zetaDelta := true}) only [st3, w3, nc_ofInt8, h0] <;> decide
  clear_value st3 w3
  by_cases h3 : fr .mode = 3
  · rw [decide_eq_true h3] at hz3
    sym =>
    kstep 1
    tactic =>
    simp only [hz3, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inl ⟨h3, rfl⟩)⟩
  rw [decide_eq_false h3] at hz3
  sym =>
  kstep 1
  tactic =>
  simp only [hz3, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp; exact slot_eq ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i w1 st1
  have hz1 : st1.zf = decide (fr .mode = 1) := by
    rcases hmode with h0 | h0 | h0 | h0 <;>
      simp (config := {zetaDelta := true}) only [st1, w1, nc_ofInt8, h0] <;> decide
  clear_value st1 w1
  by_cases h1 : fr .mode = 1
  · rw [decide_eq_true h1] at hz1
    sym =>
    kstep 1
    tactic =>
    simp only [hz1, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    exact .done _ ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inl ⟨h1, rfl⟩))⟩
  rw [decide_eq_false h1] at hz1
  have h0 : fr .mode = 0 := by omega
  sym =>
  kstep 1
  tactic =>
  simp only [hz1, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl, rfl, rfl, Or.inr (Or.inr (Or.inr ⟨h0, rfl⟩))⟩

end

end Track3.Refine
