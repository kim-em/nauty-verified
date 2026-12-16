import Track4.Fn.T3Refine.PwCnt
import Track4.Fn.T3Refine.NcRelink

/-!
# `t3_pw` (D16-PW2): the count loop of one cell

`pw_first` (12..24): the first member's count `b = count[cell1]`, `i = cell1 + 1`, on to `.Lpw_eq`
(25). `pw_eq` (25..40, by induction): while the counts equal `b` (compared with `count[cell1]` in
memory, PW2); out at `.Lpw_same` (41, no split) or at `.Lpw_diff` (63, the first different count,
already stored). The invariant is the count loop's `NcCI` (as in `t3_rcnt`'s loops).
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

/-- `cmpl %eax, mem` with `mem` an `int` cell holding `x` and `rax = c` small. -/
theorem pw_zf32 (x : Int) (hx : I32 x) (c : Nat) (hc : c < 2 ^ 31) :
    ((BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) - BitVec.ofNat 32 c) ==
      BitVec.zero 32) = decide (x = (c : Int)) := by
  rw [cond_z32]
  have h1 := nc_toInt32 x hx
  have h2 := nc_low32n hc
  rw [setWidth32_ofNat] at h2
  by_cases h : x = c
  · have : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) = BitVec.ofNat 32 c :=
      BitVec.toInt_inj.1 (by rw [h1, h2, h])
    rw [decide_eq_true this, decide_eq_true h]
  · have : BitVec.ofInt 32 (Int.ofBytes (Int.toBytes 4 x)) ≠ BitVec.ofNat 32 c :=
      fun e => h (by rw [← h1, ← h2, e])
    rw [decide_eq_false this, decide_eq_false h]

section
variable [WellFormedLayout pwProg]

/-- A label of `t3_pw` takes no space. -/
theorem pw_label (k : Nat) (l : String) (h : pwProg[k]? = some (.label l)) : pA k = pA (k + 1) := by
  have hc : pwProg.toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  show pwProg.toExecutable.addrOf k = pwProg.toExecutable.addrOf (k + 1)
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- 22..24: `i = cell1 + 1 ≤ cell2`, on to `.Lpw_eq` (25). -/
theorem pw_i1 (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (ha : At t P s fr d) (h12 : cell1 < cell2) (hc2 : cell2 < 2 ^ 62)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) :
    Eventually (step1 pwProg.toExecutable) (fun st => st.pc = pA 25 ∧ At t P s fr st.data ∧
      st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (cell1 + 1) ∧ RegK [.rsi] d st.data ∧
      st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, pA 22⟩ := by
  have hi1 : cell1 + 1 < 2 ^ 63 := by omega
  sym =>
  kstep 1
  tactic =>
  try tsimp
  simp only [h8, Nc.lea_d1 cell1 (by omega)]
  sym =>
  kstep 1
  tactic =>
  rename_i v st
  have hg : (!st.zf && (st.sf == st.of)) = decide (cell2 < cell1 + 1) := by
    simp (config := {zetaDelta := true}) only [h9, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
    rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
    simp only [decide_eq_decide]; omega
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  simp only [hg, decide_eq_false (show ¬ cell2 < cell1 + 1 by omega), Bool.false_eq_true, ↓reduceIte]
  exact .done _ ⟨rfl, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, by regk, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lpw_eq`'s test** (36..40): `count[cell1] = b` against the stored count `c` (`rax`). Equal:
`++i`, back to 25 or out to `.Lpw_same` (41); different: to `.Lpw_diff` (63). -/
theorem pw_eqtail (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 i c b cell2 : Nat) (ha : At t P s fr d) (hF : Fx P) (hc1 : cell1 < P.n)
    (hcb : s.count cell1 = b) (hb : b < 2 ^ 31) (hc : c < 2 ^ 31) (hi : i ≤ cell2)
    (hc2 : cell2 < 2 ^ 62)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 i)
    (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) (h14 : d.regs.r14.toBitVec = P.pcnt)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 pwProg.toExecutable) (fun st =>
      ((c = b ∧ st.data.regs.rsi.toBitVec = BitVec.ofNat 64 (i + 1) ∧
          ((i + 1 ≤ cell2 ∧ st.pc = pA 25) ∨ (cell2 < i + 1 ∧ st.pc = pA 41))) ∨
        (c ≠ b ∧ st.pc = pA 63 ∧ st.data.regs.rsi = d.regs.rsi)) ∧
      At t P s fr st.data ∧ RegK [.rsi] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, pA 36⟩ := by
  have hnl := hF.nlt
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hc263 : cell2 < 2 ^ 63 := by omega
  have hbI : I32 (s.count cell1) := by rw [hcb]; constructor <;> omega
  obtain ⟨F, hF1⟩ := count_load ha.mem hc1
  sym =>
  kstep 1
  case h_mem => tactic =>
    refine at_eq hF1 ?_
    tsimp; rw [h14, h8, idx_addrK 4 cell1 (by omega), cellAddr]
  case h_len => exact Int.toBytes_length _ _
  kstep 0
  tactic =>
  rename_i v st
  have hraxn : d.regs.rax.toNat = c := by
    rw [← UInt64.toNat_toBitVec, hax, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have hz : st.zf = decide (s.count cell1 = (c : Int)) := by
    simp (config := {zetaDelta := true}) only [st, v, hraxn]
    exact pw_zf32 _ hbI c hc
  clear_value st v
  sym =>
  kstep 1
  tactic =>
  by_cases he : s.count cell1 = (c : Int)
  · have hcb' : c = b := by have := he.symm.trans hcb; exact_mod_cast this
    simp only [hz, decide_eq_true he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (i + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, hsi]; exact nc_succ i
    clear_value w; subst hw
    sym =>
    kstep 1
    kstep 0
    tactic =>
    rename_i w st
    have hle : ((st.sf != st.of) || st.zf) = decide (((i + 1 : Nat) : Int) ≤ cell2) := by
      have := cond_le64 (BitVec.ofNat 64 (i + 1)) (BitVec.ofNat 64 cell2)
      rw [toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)] at this
      rw [← this]
      simp (config := {zetaDelta := true}) only [st, w, h9, Nat.shiftRight_zero,
        Track4.Fn.ofNat_toNat_bv, toInt_ofNat64 hi1, toInt_ofNat64 hc263]
    clear_value st w
    sym =>
    kstep 1
    tactic =>
    by_cases hic : ((i + 1 : Nat) : Int) ≤ cell2
    · simp only [hle, decide_eq_true hic, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨hcb', rfl, Or.inl ⟨by omega, rfl⟩⟩,
        ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, by regk, rfl, rfl⟩
    · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
      exact .done _ ⟨Or.inl ⟨hcb', rfl, Or.inr ⟨by omega, rfl⟩⟩,
        ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, by regk, rfl, rfl⟩
  · simp only [hz, decide_eq_false he, Bool.not_false, ↓reduceIte]
    exact .done _ ⟨Or.inr ⟨fun e => he (by rw [hcb, e]), rfl, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, by regk,
      rfl, rfl⟩

end

end Track3.Refine
