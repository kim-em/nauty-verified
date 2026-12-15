import Track4.Fn.T3Refine.RselLoop
import Track4.Fn.T3Refine.RcntLayout

/-!
# The count loops of `t3_rcnt` (iteration 13, DN-EQ/WS): the shared eq/mm structure

`t3_rcnt` has five count loops (`v`): `0` pair (`.Lrc_p`), `1`, `2`, `3` the straight-line windows
`wn = 2, 3, 4` (`.Lrc_k2/3/4`), `4` the general window (`.Lrc_wg`). Each is laid out as
`t3_rsel`'s loop (DM-M1):

* the first count block at `rcF v` (`rcB v` directives), then `rc_first`: `r10 = r11 = count`,
  `++i`, on to `.Lrc_*eq` (`rcE v`) or out;
* `.Lrc_*eq` (`rcE v`): the block, then `rc_eqtail` (equal: `++i`, on or out; else into `rcM1 v`);
* `.Lrc_*mm` (`rcM v`): the block, then `rc_mmtail` at `rcM1 v` (the `cmov` min/max).

The exits jump to `.Ln_counted` from `rcXE v` and `rcXM v` (`jmp_rcx`). `rc_loop` composes
these for any variant given its three count blocks (`RcMem`, the analogue of `rs_member`); `Q` is a
register fact that the blocks need and keep and that the tails keep since they do not write
`rdi` (pair mode: `rdi = stride`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- The first count block of loop `v`. -/
def rcF : Nat → Nat
  | 0 => 0 | 1 => 60 | 2 => 114 | 3 => 180 | 4 => 258 | _ => 0

/-- The length of loop `v`'s count block (directives, with the `count[i]` store). -/
def rcB : Nat → Nat
  | 0 => 10 | 1 => 10 | 2 => 14 | 3 => 18 | 4 => 46 | _ => 0

/-- `.Lrc_*eq`, the label before the exit `jmp`, `.Lrc_*mm`, `.Lrc_*mm1`. -/
def rcE (v : Nat) : Nat := rcF v + rcB v + 5
def rcD (v : Nat) : Nat := rcE v + rcB v + 6
def rcM (v : Nat) : Nat := rcD v + 2
def rcM1 (v : Nat) : Nat := rcM v + rcB v + 1

/-- The exit displacements. -/
def rcdE : Nat → Int64
  | 0 => -3854 | 1 => -4060 | 2 => -4282 | 3 => -4555 | 4 => -5037 | _ => 0
def rcdM : Nat → Int64
  | 0 => -3914 | 1 => -4130 | 2 => -4369 | 3 => -4659 | 4 => -5235 | _ => 0

theorem rc_cases {v : Nat} (hv : v < 5) : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3 ∨ v = 4 := by omega

section
variable [WellFormedLayout t3rcntProg]

/-- The two exits of loop `v`. -/
noncomputable def rcXE (v : Nat) : Int64 := cA (rcD v + 2) + rcdE v
noncomputable def rcXM (v : Nat) : Int64 := cA (rcM1 v + 9) + rcdM v

/-- A label of `t3_rcnt` takes no space. -/
theorem rc_label (k : Nat) (l : String) (h : t3rcntProg[k]? = some (.label l)) : cA k = cA (k + 1) := by
  have hc : t3rcntProg.toExecutable.program[k]? = some ⟨.label l, 0⟩ := by
    simp only [Kraken.Layout.apply, List.getElem?_mapIdx, h, Option.map_some]
    congr
    simp only [Kraken.Layout.size, h]
  show t3rcntProg.toExecutable.addrOf k = t3rcntProg.toExecutable.addrOf (k + 1)
  rw [Kraken.Executable.addrOf_succ _ hc]
  simp

theorem rc_lE {v : Nat} (hv : v < 5) : cA (rcE v) = cA (rcE v + 1) := by
  rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [rcE, rcF, rcB, Nat.reduceAdd]
  · exact rc_label 15 "L40ad6f" (by decide)
  · exact rc_label 75 "L40ae33" (by decide)
  · exact rc_label 133 "L40af00" (by decide)
  · exact rc_label 203 "L40b000" (by decide)
  · exact rc_label 309 "L40b180" (by decide)

theorem rc_lM {v : Nat} (hv : v < 5) : cA (rcM v) = cA (rcM v + 1) := by
  rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;> simp only [rcM, rcD, rcE, rcF, rcB, Nat.reduceAdd]
  · exact rc_label 33 "L40ada2" (by decide)
  · exact rc_label 93 "L40ae70" (by decide)
  · exact rc_label 155 "L40af4e" (by decide)
  · exact rc_label 229 "L40b05f" (by decide)
  · exact rc_label 363 "L40b241" (by decide)

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- After the first count (`rcF v + rcB v`): `r10 = r11 = c`, `++i`, on to `.Lrc_*eq` or out. -/
theorem rc_first (v : Nat) (hv : v < 5) (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (d : MachineData) (i c cell2 : Nat) (ha : At t P s fr d) (hi : i ≤ cell2) (hc2 : cell2 < 2 ^ 62)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = cA (rcE v)) ∨ (cell2 < i + 1 ∧ st.pc = rcXE v)) ∧
      At t P s fr st.data ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      st.data.regs.r10.toBitVec = BitVec.ofNat 64 c ∧ st.data.regs.r11.toBitVec = BitVec.ofNat 64 c ∧
      st.data.regs.rdi = d.regs.rdi ∧ NcKeepD d st.data)
      ⟨d, cA (rcF v + rcB v)⟩ := by
  have hi1 : i + 1 < 2 ^ 63 := by omega
  rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;>
  simp only [rcXE, rcdE, rcD, rcE, rcF, rcB, Nat.reduceAdd] <;>
  · sym =>
    kstep 2
    tactic =>
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (i + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h8]; exact nc_succ i
    clear_value w; subst hw
    sym =>
    kstep 1
    tactic =>
    rename_i v st
    have hg : (!st.zf && (st.sf == st.of)) = decide (cell2 < i + 1) := by
      simp (config := {zetaDelta := true}) only [h9, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      rw [cond_g64, toInt_ofNat64 (by omega), toInt_ofNat64 (by omega)]
      simp only [decide_eq_decide]; omega
    clear_value st v
    sym =>
    kstep 1
    tactic =>
    by_cases hic : cell2 < i + 1
    · simp only [hg, decide_eq_true hic, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      refine .done _ ⟨Or.inr ⟨hic, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, ?_, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using hax
    · simp only [hg, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
      refine .done _ ⟨Or.inl ⟨by omega, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, ?_, ?_,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩ <;>
      simpa [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv] using hax

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lrc_*eq`'s test** (`rcE v + 1 + rcB v`): a count equal to the first (`r10`) leaves the
min and max alone (`++i`, on or out); a different count goes to the `cmov` tail `rcM1 v`. -/
theorem rc_eqtail (v : Nat) (hv : v < 5) (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (d : MachineData) (i c c0 cell2 : Nat) (ha : At t P s fr d) (hi : i ≤ cell2) (hc2 : cell2 < 2 ^ 62)
    (hc : c < 2 ^ 62) (hc0 : c0 < 2 ^ 62)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c) (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 c0) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((c = c0 ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
          ((i + 1 ≤ cell2 ∧ st.pc = cA (rcE v)) ∨ (cell2 < i + 1 ∧ st.pc = rcXE v))) ∨
        (c ≠ c0 ∧ st.pc = cA (rcM1 v) ∧ st.data.regs.r8 = d.regs.r8)) ∧
      At t P s fr st.data ∧ st.data.regs.rax = d.regs.rax ∧ st.data.regs.r10 = d.regs.r10 ∧
      st.data.regs.r11 = d.regs.r11 ∧ st.data.regs.rdi = d.regs.rdi ∧ NcKeepD d st.data)
      ⟨d, cA (rcE v + 1 + rcB v)⟩ := by
  have hi1 : i + 1 < 2 ^ 63 := by omega
  have hc263 : cell2 < 2 ^ 63 := by omega
  rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;>
  simp only [rcXE, rcdE, rcM1, rcM, rcD, rcE, rcF, rcB, Nat.reduceAdd] <;>
  · sym =>
    kstep 1
    tactic =>
    rename_i v st
    have hz : st.zf = decide (c0 = c) := by
      simp (config := {zetaDelta := true}) only [h10, hax, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv]
      exact nc_zf (by omega) (by omega)
    clear_value st v
    sym =>
    kstep 1
    tactic =>
    by_cases he : c0 = c
    · simp only [hz, decide_eq_true he, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      rename_i w _
      have hw : w = BitVec.ofNat 64 (i + 1) := by
        simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h8]; exact nc_succ i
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
        exact .done _ ⟨Or.inl ⟨he.symm, rfl, Or.inl ⟨by omega, rfl⟩⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
        sym =>
        kstep 1
        tactic =>
        exact .done _ ⟨Or.inl ⟨he.symm, rfl, Or.inr ⟨Nat.lt_of_not_le (fun h => hic (Int.ofNat_le.mpr h)), rfl⟩⟩,
          ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hz, decide_eq_false he, Bool.not_false, ↓reduceIte]
      exact .done _ ⟨Or.inr ⟨fun e => he e.symm, rfl, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **`.Lrc_*mm1`** (`rcM1 v`): the `cmov` min/max, `++i`, back to `.Lrc_*mm` or out. -/
theorem rc_mmtail (v : Nat) (hv : v < 5) (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (d : MachineData) (i c cell2 : Nat) (bminI bmaxI : Int) (ha : At t P s fr d) (hi : i ≤ cell2)
    (hc2 : cell2 < 2 ^ 62) (hc : c < 2 ^ 62)
    (hb1 : 0 ≤ bminI ∧ bminI ≤ 2147483647) (hb2 : -1 ≤ bmaxI ∧ bmaxI ≤ 2147483647)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 bminI)
    (h11 : d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI) :
    Eventually (step1 t3rcntProg.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = cA (rcM v)) ∨ (cell2 < i + 1 ∧ st.pc = rcXM v)) ∧
      At t P s fr st.data ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      st.data.regs.r10.toBitVec = BitVec.ofInt 64 (min bminI (c : Int)) ∧
      st.data.regs.r11.toBitVec = BitVec.ofInt 64 (max bmaxI (c : Int)) ∧
      st.data.regs.rdi = d.regs.rdi ∧ NcKeepD d st.data)
      ⟨d, cA (rcM1 v)⟩ := by
  have hbm : -2^63 ≤ bminI ∧ bminI < 2^63 := by omega
  have hbx : -2^63 ≤ bmaxI ∧ bmaxI < 2^63 := by omega
  have hc63 : c < 2^63 := by omega
  have hi1 : i + 1 < 2^63 := by omega
  have hc263 : cell2 < 2^63 := by omega
  have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
  have hmI : (BitVec.ofInt 64 bminI).toInt = bminI := rs_toInt64 hbm.1 hbm.2
  have hxI : (BitVec.ofInt 64 bmaxI).toInt = bmaxI := rs_toInt64 hbx.1 hbx.2
  rcases rc_cases hv with rfl | rfl | rfl | rfl | rfl <;>
  simp only [rcXM, rcdM, rcM1, rcM, rcD, rcE, rcF, rcB, Nat.reduceAdd] <;>
  · sym =>
    kstep 4
    tactic =>
    rename_i w1 st1 w2 w3 st2 w4
    have hw2 : w2 = BitVec.ofInt 64 (min bminI (c : Int)) := by
      simp (config := {zetaDelta := true}) only [w2, w1, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        h10, hax]
      simp only [cond_g64]
      simp only [hcI, hmI]
      by_cases hlt : (c : Int) < bminI
      · rw [if_pos (by simpa using hlt), Int.min_eq_right (by omega)]; simp
      · rw [if_neg (by simpa using hlt), Int.min_eq_left (by omega)]
    have hw4 : w4 = BitVec.ofInt 64 (max bmaxI (c : Int)) := by
      simp (config := {zetaDelta := true}) only [w4, w3, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv,
        h11, hax]
      simp only [cond_l64]
      simp only [hcI, hxI]
      by_cases hlt : bmaxI < (c : Int)
      · rw [if_pos (by simpa using hlt), Int.max_eq_right (by omega)]; simp
      · rw [if_neg (by simpa using hlt), Int.max_eq_left (by omega)]
    clear_value w1 st1 w2 w3 st2 w4
    subst hw2 hw4
    sym =>
    kstep 1
    tactic =>
    rename_i w _
    have hw : w = BitVec.ofNat 64 (i + 1) := by
      simp only [w, Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h8]; exact nc_succ i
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
      exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · simp only [hle, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
      sym =>
      kstep 1
      tactic =>
      exact .done _ ⟨Or.inr ⟨Nat.lt_of_not_le (fun h => hic (Int.ofNat_le.mpr h)), rfl⟩,
        ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The end of loop `v`: on the way back to `.Ln_counted` with the count loop's invariant after
the last member. -/
def RcEnd (v : Nat) (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  (st.pc = rcXE v ∨ st.pc = rcXM v) ∧ ∃ (cnt : Nat → Int) (bminI bmaxI : Int),
    NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (cell2 + 1) cnt bminI bmaxI ∧
    At t P { s0 with count := cnt } fr st.data ∧ MapN P sp s0.ws fr st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧
    st.data.regs.r10.toBitVec = BitVec.ofInt 64 bminI ∧ st.data.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI

/-- Loop `v`'s three count blocks (at `rcF v`, `rcE v + 1`, `rcM v + 1`) in model terms: the
member's `c = vcount … lab[i]` stored, the invariant's step; `Q` needed and kept. -/
def RcMem (v : Nat) (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (Q : MachineData → Prop) : Prop :=
  ∀ k, (k = rcF v ∨ k = rcE v + 1 ∨ k = rcM v + 1) →
  ∀ (i : Nat) (cnt : Nat → Int) (bminI bmaxI : Int) (d : MachineData), i ≤ cell2 →
    NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt bminI bmaxI →
    At t P { s0 with count := cnt } fr d → MapN P sp s0.ws fr d → Q d →
    d.regs.r8.toBitVec = BitVec.ofNat 64 i →
    Eventually (step1 t3rcntProg.toExecutable) (fun st => st.pc = cA (k + rcB v) ∧ ∃ c : Nat,
      c ≤ P.n + 1 ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 c ∧
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (i + 1) (upd cnt i (c : Int))
        (min bminI (c : Int)) (max bmaxI (c : Int)) ∧
      At t P { s0 with count := upd cnt i (c : Int) } fr st.data ∧
      st.data.regs.r8 = d.regs.r8 ∧ st.data.regs.r10 = d.regs.r10 ∧ st.data.regs.r11 = d.regs.r11 ∧
      NcKeepD d st.data ∧ Q st.data)
      ⟨d, cA k⟩

set_option maxRecDepth 100000 in
/-- **`.Lrc_*mm`** (`rcM v`): the general min/max loop. -/
theorem rc_mm (v : Nat) (hv : v < 5) (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P)
    (hc2 : cell2 < P.n) (Q : MachineData → Prop)
    (hQ : ∀ d d' : MachineData, Q d → d'.regs.rdi = d.regs.rdi → Q d')
    (hmem : RcMem v t P sp s0 fr cell1 cell2 r Q) :
    ∀ (m i : Nat) (cnt : Nat → Int) (bminI bmaxI : Int) (d : MachineData),
      cell2 + 1 - i = m → i ≤ cell2 →
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt bminI bmaxI →
      At t P { s0 with count := cnt } fr d → MapN P sp s0.ws fr d → Q d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.r10.toBitVec = BitVec.ofInt 64 bminI →
      d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI →
      Eventually (step1 t3rcntProg.toExecutable) (RcEnd v t P sp s0 fr cell1 cell2 r) ⟨d, cA (rcM v)⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  intro m
  induction m with
  | zero => intro i _ _ _ _ hm hi; omega
  | succ m ih =>
    intro i cnt bminI bmaxI d hm hi hCI ha hN hq h8 h9 h10 h11
    obtain ⟨hb1, hb1', hb2, hb2'⟩ := hCI.ranges hnl
    rw [rc_lM hv]
    refine eventually_trans _ _ _ _ (hmem _ (Or.inr (Or.inr rfl)) i cnt bminI bmaxI d hi hCI ha hN hq h8) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, c, hc, hax, hCI', ha1, h81, h101, h111, hk1, hq1⟩
    have e : rcM v + 1 + rcB v = rcM1 v := by simp only [rcM1]; omega
    have hpc1' : pc1 = cA (rcM1 v) := by
      have h := hpc1; simp only at h; rw [h, e]
    subst hpc1'
    refine eventually_trans _ _ _ _ (rc_mmtail v hv t P _ fr d1 i c cell2 bminI bmaxI ha1 hi (by omega)
      (by omega) ⟨hb1, hb1'⟩ ⟨hb2, by omega⟩ (by rw [h81]; exact h8) (by rw [hk1.2.1]; exact h9) hax
      (by rw [h101]; exact h10) (by rw [h111]; exact h11)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, ha2, h82, h102, h112, hdi2, hk2⟩
    have hq2 := hQ _ _ hq1 hdi2
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hk1.trans hk2
    have hN2 : MapN P sp s0.ws fr d2 := hN.ncCongr k3 k5 k7 k4 k6 k8
    rcases hpc2 with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
    · simp only at hpc; subst hpc
      exact ih (i + 1) _ _ _ d2 (by omega) hlt hCI' ha2 hN2 hq2 h82 (by rw [k2]; exact h9) h102 h112
    · simp only at hpc; subst hpc
      have hie : i + 1 = cell2 + 1 := by omega
      rw [hie] at hCI'
      exact .done _ ⟨Or.inr rfl, _, _, _, hCI', ha2, hN2, by rw [k2]; exact h9, h102, h112⟩

set_option maxRecDepth 100000 in
/-- **`.Lrc_*eq`** (`rcE v`, DM-M1): while the counts equal the first count `c0`. -/
theorem rc_eq (v : Nat) (hv : v < 5) (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P)
    (hc2 : cell2 < P.n) (Q : MachineData → Prop)
    (hQ : ∀ d d' : MachineData, Q d → d'.regs.rdi = d.regs.rdi → Q d')
    (hmem : RcMem v t P sp s0 fr cell1 cell2 r Q) (c0 : Nat) :
    ∀ (m i : Nat) (cnt : Nat → Int) (d : MachineData),
      cell2 + 1 - i = m → i ≤ cell2 →
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt (c0 : Int) (c0 : Int) →
      At t P { s0 with count := cnt } fr d → MapN P sp s0.ws fr d → Q d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.r10.toBitVec = BitVec.ofNat 64 c0 → d.regs.r11.toBitVec = BitVec.ofNat 64 c0 →
      Eventually (step1 t3rcntProg.toExecutable) (RcEnd v t P sp s0 fr cell1 cell2 r) ⟨d, cA (rcE v)⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  intro m
  induction m with
  | zero => intro i _ _ _ hm hi; omega
  | succ m ih =>
    intro i cnt d hm hi hCI ha hN hq h8 h9 h10 h11
    obtain ⟨hb1, hb1', hb2, hb2'⟩ := hCI.ranges hnl
    rw [rc_lE hv]
    refine eventually_trans _ _ _ _ (hmem _ (Or.inr (Or.inl rfl)) i cnt _ _ d hi hCI ha hN hq h8) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, c, hc, hax, hCI', ha1, h81, h101, h111, hk1, hq1⟩
    obtain rfl : pc1 = cA (rcE v + 1 + rcB v) := hpc1
    refine eventually_trans _ _ _ _ (rc_eqtail v hv t P _ fr d1 i c c0 cell2 ha1 hi (by omega) (by omega)
      (by omega) (by rw [h81]; exact h8) (by rw [hk1.2.1]; exact h9) hax (by rw [h101]; exact h10)) ?_
    rintro ⟨d2, pc2⟩ ⟨hor, ha2, hax2, h102, h112, hdi2, hk2⟩
    have hq2 := hQ _ _ hq1 hdi2
    have hk12 := hk1.trans hk2
    have ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hk12
    have hN2 : MapN P sp s0.ws fr d2 := hN.ncCongr k3 k5 k7 k4 k6 k8
    rcases hor with ⟨hce, h82, hpc⟩ | ⟨hne, hpc, h82⟩
    · rw [hce, Int.min_self, Int.max_self] at hCI'
      rw [hce] at ha2
      rcases hpc with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
      · simp only at hpc; subst hpc
        exact ih (i + 1) _ d2 (by omega) hlt hCI' ha2 hN2 hq2 h82 (by rw [k2]; exact h9)
          (by rw [h102, h101]; exact h10) (by rw [h112, h111]; exact h11)
      · simp only at hpc; subst hpc
        have hie : i + 1 = cell2 + 1 := by omega
        rw [hie] at hCI'
        exact .done _ ⟨Or.inl rfl, _, _, _, hCI', ha2, hN2, by rw [k2]; exact h9,
          by rw [h102, h101, h10, BitVec.ofInt_natCast], by rw [h112, h111, h11, BitVec.ofInt_natCast]⟩
    · simp only at hpc; subst hpc
      refine eventually_trans _ _ _ _ (rc_mmtail v hv t P _ fr d2 i c cell2 c0 c0 ha2 hi (by omega) (by omega)
        ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [h82, h81]; exact h8) (by rw [k2]; exact h9)
        (by rw [hax2]; exact hax) (by rw [h102, h101, h10, BitVec.ofInt_natCast])
        (by rw [h112, h111, h11, BitVec.ofInt_natCast])) ?_
      rintro ⟨d3, pc3⟩ ⟨hpc3, ha3, h83, h103, h113, hdi3, hk3⟩
      have hq3 := hQ _ _ hq2 hdi3
      obtain ⟨j1, j2, j3, j4, j5, j6, j7, j8, j9, j10⟩ := hk12.trans hk3
      have hN3 : MapN P sp s0.ws fr d3 := hN.ncCongr j3 j5 j7 j4 j6 j8
      rcases hpc3 with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
      · simp only at hpc; subst hpc
        exact rc_mm v hv t P sp s0 fr cell1 cell2 r hF hc2 Q hQ hmem _ (i + 1) _ _ _ d3 rfl hlt hCI' ha3
          hN3 hq3 h83 (by rw [j2]; exact h9) h103 h113
      · simp only at hpc; subst hpc
        have hie : i + 1 = cell2 + 1 := by omega
        rw [hie] at hCI'
        exact .done _ ⟨Or.inr rfl, _, _, _, hCI', ha3, hN3, by rw [j2]; exact h9, h103, h113⟩

/-- **Count loop `v`** (from `rcF v`): from the count loop's start (`i = cell1`) to `RcEnd`. -/
theorem rc_loop (v : Nat) (hv : v < 5) (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P)
    (hc2 : cell2 < P.n) (h12 : cell1 < cell2) (Q : MachineData → Prop)
    (hQ : ∀ d d' : MachineData, Q d → d'.regs.rdi = d.regs.rdi → Q d')
    (hmem : RcMem v t P sp s0 fr cell1 cell2 r Q) (cnt : Nat → Int) (bminI bmaxI : Int)
    (d : MachineData)
    (hCI : NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r cell1 cnt bminI bmaxI)
    (hb : bminI = 2147483647 ∧ bmaxI = -1)
    (ha : At t P { s0 with count := cnt } fr d) (hN : MapN P sp s0.ws fr d) (hq : Q d)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2) :
    Eventually (step1 t3rcntProg.toExecutable) (RcEnd v t P sp s0 fr cell1 cell2 r) ⟨d, cA (rcF v)⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  refine eventually_trans _ _ _ _ (hmem _ (Or.inl rfl) cell1 cnt bminI bmaxI d (by omega) hCI ha hN hq h8) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, c, hc, hax, hCI', ha1, h81, h101, h111, hk1, hq1⟩
  obtain rfl : pc1 = cA (rcF v + rcB v) := hpc1
  obtain ⟨rfl, rfl⟩ := hb
  rw [show min (2147483647 : Int) (c : Int) = c by omega, show max (-1 : Int) (c : Int) = c by omega] at hCI'
  refine eventually_trans _ _ _ _ (rc_first v hv t P _ fr d1 cell1 c cell2 ha1 (by omega) (by omega)
    (by rw [h81]; exact h8) (by rw [hk1.2.1]; exact h9) hax) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc, ha2, h82, h102, h112, hdi2, hk2⟩
  have hq2 := hQ _ _ hq1 hdi2
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hk1.trans hk2
  have hN2 : MapN P sp s0.ws fr d2 := hN.ncCongr k3 k5 k7 k4 k6 k8
  rcases hpc with ⟨hlt, hpc⟩ | ⟨hgt, _⟩
  · simp only at hpc; subst hpc
    exact rc_eq v hv t P sp s0 fr cell1 cell2 r hF hc2 Q hQ hmem c _ (cell1 + 1) _ d2 rfl hlt hCI' ha2 hN2
      hq2 h82 (by rw [k2]; exact h9) h102 h112
  · omega

end

end Track3.Refine
