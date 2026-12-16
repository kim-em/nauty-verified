import Track4.Fn.T3Refine.WeCheck

/-!
# `t3_we` (D16-WE2): the entry (0..21)

`we_entry`: from `t3_we`'s entry with `r9 = wn`, `r13 = workset + 8 (wlo + wn)`, `r15 = -wn`:
* `wn = 1`: `jmp .Lrs_w` (`wA 15 + -4487`), state unchanged;
* `wn = 2`, or `wn ≥ 3` with a nonzero interior word: `jmp .Lnt_go` (`wA 17 + -8253`), memory
  unchanged, only `rax`, `rcx` written;
* `wn ≥ 3`, interior zero (`WeZero`): at the walk head (22) with `S_MODE = 3`, `r8 = r11 = 0`,
  `rdi = S_LC`.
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

variable [WellFormedLayout weProg]

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 0..4: the `wn` tests and `rcx = -(wn - 1)`. -/
theorem we_head (d : MachineData) (wn : Nat) (hw1 : 1 ≤ wn) (hw : wn < 2 ^ 62)
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 wn) (h15 : d.regs.r15.toBitVec = -BitVec.ofNat 64 wn) :
    Eventually (step1 weProg.toExecutable) (fun st => st.data.dmem = d.dmem ∧ st.data.rom = d.rom ∧
      st.data.df = d.df ∧ RegK [.rcx] d st.data ∧
      ((wn = 1 ∧ st.pc = wA 13 ∧ st.data.regs = d.regs) ∨ (wn = 2 ∧ st.pc = wA 15 ∧ st.data.regs = d.regs) ∨
       (3 ≤ wn ∧ st.pc = wA 5 ∧ st.data.regs.rcx.toBitVec = -BitVec.ofNat 64 (wn - 1))))
      ⟨d, wA 0⟩ := by
  sym =>
  kstep 1
  tactic =>
  rename_i w st
  have hz1 : st.zf = decide (wn = 1) := by
    simp (config := {zetaDelta := true}) only [st, w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h9]
    exact we_zf_pos wn 1 _ (by decide) hw (by decide)
  clear_value w st
  sym =>
  kstep 1
  tactic =>
  by_cases e1 : wn = 1
  · simp only [hz1, decide_eq_true e1, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, by regk, Or.inl ⟨e1, rfl, rfl⟩⟩
  simp only [hz1, decide_eq_false e1, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  rename_i w st
  have hz2 : st.zf = decide (wn = 2) := by
    simp (config := {zetaDelta := true}) only [st, w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h9]
    exact we_zf_pos wn 2 _ (by decide) hw (by decide)
  clear_value w st
  sym =>
  kstep 1
  tactic =>
  by_cases e2 : wn = 2
  · simp only [hz2, decide_eq_true e2, ↓reduceIte]
    exact .done _ ⟨rfl, rfl, rfl, by regk, Or.inr (Or.inl ⟨e2, rfl, rfl⟩)⟩
  simp only [hz2, decide_eq_false e2, Bool.false_eq_true, ↓reduceIte]
  sym =>
  kstep 1
  tactic =>
  try tsimp
  simp only [h15, show BitVec.ofInt 64 (Int64.toInt 1) = 1 from rfl, nc_negsucc wn (by omega) (by omega)]
  exact .done _ ⟨rfl, rfl, rfl, by regk, Or.inr (Or.inr ⟨by omega, rfl, rfl⟩)⟩

/-- 13..14: `jmp .Lrs_w`. -/
theorem we_rsw (d : MachineData) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 15 + -4487 ∧ st.data = d) ⟨d, wA 13⟩ := by
  rw [we_label 13 "L40bd65" (by decide)]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- 15..16: `jmp .Lnt_go`. -/
theorem we_go (d : MachineData) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 17 + -8253 ∧ st.data = d) ⟨d, wA 15⟩ := by
  rw [we_label 15 "L40bd6a" (by decide)]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 17..21: `S_MODE := 3`, `r8 = r11 = 0`, `rdi = S_LC`, on to the walk head (22). -/
theorem we_m3 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (ha : At t P s fr d) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 22 ∧
      At t P s (setF fr .mode 3) st.data ∧
      st.data.regs.r8.toBitVec = BitVec.ofNat 64 0 ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 0 ∧
      st.data.regs.rdi.toBitVec = BitVec.ofInt 64 (fr .lc) ∧
      RegK [.r8, .r11, .rdi] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, wA 17⟩ := by
  rw [we_label 17 "L40bd6f" (by decide)]
  have hfm := fr_load ha.mem .mode
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hfm ?_
    tsimp; exact slot_eq ha.rsp .mode rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_write_access, Kraken.Effects.All]
  tsimp
  rw [show (3#64).toInt = 3 from rfl]
  have hm := fr_store' ha.mem ha.rsp .mode (k := 128) rfl 3
  generalize Mem.storeInt d.dmem (d.regs.rsp.toBitVec + BitVec.ofInt 64 (Int64.toInt 128)) 8 3 = dm at hm ⊢
  sym =>
  kstep 2
  tactic =>
  have hl := fr_load hm .lc
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hl ?_
    tsimp; exact slot_eq ha.rsp .lc rfl
  case h_len => exact Int.toBytes_length _ _
  tactic =>
  simp only [Kraken.Effects.All_require_read_access, Kraken.Effects.All, ofInt_ofBytes_toBytes 64 8 rfl]
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, hm, ha.fix.set .mode rfl _⟩, by tsimp; simp, by tsimp; simp, rfl,
    by regk, rfl, rfl⟩

end Track3.Refine
