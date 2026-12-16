import Track4.Fn.T3Refine.WeEq
import Track4.Fn.T3Refine.RcntLoop
import Track4.Fn.T3Refine.RselLoop

/-!
# `t3_we` (D16-WE2): the cmov remainder of a split cell (92..113)

After `.Lwe_diff` the remaining members run in `t3_we`'s own loop: `.Lwe_mm` (92) folds the last
count `rax` into `bmin`/`bmax` (`cmovg`/`cmovl`, as `t3_rcnt`'s `rc_mmtail`), `++i`, and counts
member `i` with the two-word block (100..110) until `i > cell2`; then `jmp .Ln_counted` (113).
`we_mm`, by induction on `cell2 - i`, ends at `WeEnd` (the count loop's invariant after the last
member, as `RcEnd`).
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
/-- 92..99: `bmin = min bmin rax`, `bmax = max bmax rax`, `++i`; on to the block (100) or out (112). -/
theorem we_mmtail (t : MachineData) (P : TP) (s : St) (fr : SF → Int)
    (d : MachineData) (i c cell2 : Nat) (bminI bmaxI : Int) (ha : At t P s fr d) (hi : i ≤ cell2)
    (hc2 : cell2 < 2 ^ 62) (hc : c < 2 ^ 62)
    (hb1 : 0 ≤ bminI ∧ bminI ≤ 2147483647) (hb2 : -1 ≤ bmaxI ∧ bmaxI ≤ 2147483647)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hax : d.regs.rax.toBitVec = BitVec.ofNat 64 c)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 bminI)
    (h11 : d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI) :
    Eventually (step1 weProg.toExecutable) (fun st =>
      ((i + 1 ≤ cell2 ∧ st.pc = wA 100) ∨ (cell2 < i + 1 ∧ st.pc = wA 112)) ∧
      At t P s fr st.data ∧ st.data.regs.r8.toBitVec = BitVec.ofNat 64 (i + 1) ∧
      st.data.regs.r10.toBitVec = BitVec.ofInt 64 (min bminI (c : Int)) ∧
      st.data.regs.r11.toBitVec = BitVec.ofInt 64 (max bmaxI (c : Int)) ∧
      RegK [.r8, .r10, .r11] d st.data ∧ st.data.rom = d.rom ∧ st.data.df = d.df)
      ⟨d, wA 92⟩ := by
  have hbm : -2^63 ≤ bminI ∧ bminI < 2^63 := by omega
  have hbx : -2^63 ≤ bmaxI ∧ bmaxI < 2^63 := by omega
  have hc63 : c < 2^63 := by omega
  have hi1 : i + 1 < 2^63 := by omega
  have hc263 : cell2 < 2^63 := by omega
  have hcI : (BitVec.ofNat 64 c).toInt = (c : Int) := toInt_ofNat64 hc63
  have hmI : (BitVec.ofInt 64 bminI).toInt = bminI := rs_toInt64 hbm.1 hbm.2
  have hxI : (BitVec.ofInt 64 bmaxI).toInt = bmaxI := rs_toInt64 hbx.1 hbx.2
  rw [we_label 92 "L40be85" (by decide)]
  sym =>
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
    exact .done _ ⟨Or.inr ⟨hic, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, rfl, rfl,
      by regk, rfl, rfl⟩
  · simp only [hg, decide_eq_false hic, Bool.false_eq_true, ↓reduceIte]
    exact .done _ ⟨Or.inl ⟨by omega, rfl⟩, ⟨ha.rsp, ha.df, ha.rom, ha.mem, ha.fix⟩, rfl, rfl, rfl,
      by regk, rfl, rfl⟩

/-- 111: `jmp .Lwe_mm` (92). -/
theorem we_back (d : MachineData) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 92 ∧ st.data = d) ⟨d, wA 111⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- 112..113: `jmp .Ln_counted`. -/
theorem we_exit (d : MachineData) :
    Eventually (step1 weProg.toExecutable) (fun st => st.pc = wA 114 + -8251 ∧ st.data = d)
      ⟨d, wA 112⟩ := by
  rw [we_label 112 "L40beca" (by decide)]
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- The end of `t3_we`'s count loop: on the way to `.Ln_counted`, the count loop's invariant after
the last member (as `RcEnd`). -/
def WeEnd (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  st.pc = wA 114 + -8251 ∧ ∃ (cnt : Nat → Int) (bminI bmaxI : Int),
    NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (cell2 + 1) cnt bminI bmaxI ∧
    At t P { s0 with count := cnt } fr st.data ∧ MapN P sp s0.ws fr st.data ∧
    st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧
    st.data.regs.r10.toBitVec = BitVec.ofInt 64 bminI ∧ st.data.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI

set_option maxRecDepth 100000 in
/-- **`.Lwe_mm`** (92), by induction on `cell2 - i`: member `i`'s count `c` (in `rax`) stored and
the invariant at `i + 1` with `min bmin c`, `max bmax c`. -/
theorem we_mm (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P) (hS : SpOk P sp)
    (hp : sp.pair = false) (hw : 2 ≤ sp.wn) (hz : WeZero s0.ws sp.wlo sp.wn) (hc2 : cell2 < P.n)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) :
    ∀ (m i c : Nat) (cnt : Nat → Int) (bminI bmaxI : Int) (d : MachineData), cell2 - i = m → i ≤ cell2 →
      c ≤ P.n + 1 → (0 ≤ bminI ∧ bminI ≤ 2147483647) → (-1 ≤ bmaxI ∧ bmaxI ≤ 2147483647) →
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (i + 1) cnt (min bminI (c : Int)) (max bmaxI (c : Int)) →
      At t P { s0 with count := cnt } fr d → MapN P sp s0.ws fr d →
      d.regs.r8.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.rax.toBitVec = BitVec.ofNat 64 c →
      d.regs.r10.toBitVec = BitVec.ofInt 64 bminI → d.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI →
      Eventually (step1 weProg.toExecutable) (WeEnd t P sp s0 fr cell1 cell2 r) ⟨d, wA 92⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  intro m
  induction m with
  | zero =>
    intro i c cnt bminI bmaxI d hm hi hc hb1 hb2 hCI ha hN h8 h9 hax h10 h11
    refine eventually_trans _ _ _ _ (we_mmtail t P _ fr d i c cell2 bminI bmaxI ha hi (by omega) (by omega)
      hb1 hb2 h8 h9 hax h10 h11) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, ha2, h82, h102, h112, hk2, hro2, hdf2⟩
    simp only at hpc2 ha2 h82 h102 h112 hk2 hro2 hdf2
    rcases hpc2 with ⟨hlt, _⟩ | ⟨hgt, hpc⟩
    · omega
    subst hpc
    refine eventually_weaken _ _ _ _ ?_ (we_exit d2)
    rintro st ⟨hpc, hst⟩
    have hie : i + 1 = cell2 + 1 := by omega
    rw [hie] at hCI
    refine ⟨hpc, _, _, _, hCI, hst ▸ ha2, hst ▸ Nc.RegK.mapN hk2 (by simp) hN,
      by rw [hst]; exact hk2.v .r9 (by simp) h9, hst ▸ h102, hst ▸ h112⟩
  | succ m ih =>
    intro i c cnt bminI bmaxI d hm hi hc hb1 hb2 hCI ha hN h8 h9 hax h10 h11
    refine eventually_trans _ _ _ _ (we_mmtail t P _ fr d i c cell2 bminI bmaxI ha hi (by omega) (by omega)
      hb1 hb2 h8 h9 hax h10 h11) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, ha2, h82, h102, h112, hk2, hro2, hdf2⟩
    simp only at hpc2 ha2 h82 h102 h112 hk2 hro2 hdf2
    obtain ⟨hlt, hpc⟩ : i + 1 ≤ cell2 ∧ pc2 = wA 100 := by
      rcases hpc2 with h | ⟨hgt, _⟩
      · exact h
      · omega
    subst hpc
    have hN2 : MapN P sp s0.ws fr d2 := Nc.RegK.mapN hk2 (by simp) hN
    have hin : i + 1 < P.n := by omega
    obtain ⟨hl0, hl1⟩ := hlab (i + 1) hin
    have hlv : s0.lab (i + 1) = ((s0.lab (i + 1)).toNat : Int) := (Int.toNat_of_nonneg hl0).symm
    obtain ⟨hcle, hCI'⟩ := hCI.step hlt hnl
    refine eventually_trans _ _ _ _ (we_blk 100 t P sp { s0 with count := cnt } fr d2 (i + 1)
      (s0.lab (i + 1)).toNat hF hS hp hw hz ha2 hN2 hin (by omega) hlv (Or.inr (Or.inl ⟨rfl, h82⟩))) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, hax3, ha3, hk3, hro3, hdf3⟩
    simp only at hpc3 hax3 ha3 hk3 hro3 hdf3
    subst hpc3
    refine eventually_trans _ _ _ _ (we_back d3) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc4, hd4⟩
    simp only at hpc4 hd4
    subst hpc4 hd4
    generalize vcount P.par s0.ws sp (s0.lab (i + 1)).toNat = c' at hax3 ha3 hcle hCI'
    have hk23 : RegK [.rax, .rcx, .rdx, .r8, .r10, .r11] d2 d4 := hk3.mono (by simp)
    have hN4 : MapN P sp s0.ws fr d4 := Nc.RegK.mapN hk3 (by simp) hN2
    refine ih (i + 1) c' _ (min bminI (c : Int)) (max bmaxI (c : Int)) d4 (by omega) hlt hcle
      ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hCI' ha3 hN4
      (hk3.v .r8 (by simp) h82) (hk3.v .r9 (by simp) (hk2.v .r9 (by simp) h9)) hax3
      (hk3.v .r10 (by simp) h102) (hk3.v .r11 (by simp) h112)

end Track3.Refine
