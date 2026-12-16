import Track4.Fn.T3Refine.M2Segs
import Track4.Fn.T3Refine.NcLoopCell

/-!
# `t3_m2`'s member loop (iteration 16, M2)

`m2_member0` / `m2_member1`: the count blocks (`mA 13`, `mA 24`) in model terms (`NcCI.step`,
`rs_mode2`). `m2_eq`: `.Lm_eq` (`mA 23`) while every count equals the first count `c0`, to
`M2EqEnd`: `.Lm_same` (`mA 35`, all members counted, all equal) or `.Lm_diff` (`mA 56`, member
`i` with a different count `c`, the invariant at `i + 1` with `min c0 c`, `max c0 c`, as
`t3_rsel`'s `.Lrs_mm1` continues it).
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.NautyState (setF)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

section
variable [WellFormedLayout t3m2Prog]

/-- The first count block (`mA 13`, index `r8 = i`) in model terms. -/
theorem m2_member0 (t : MachineData) (P : TP) (sp : Spl)
    (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (hS : SpOk P sp) (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n)
    (hc2 : cell2 < P.n) (h2 : ncMode sp = 2) (i : Nat) (cnt : Nat → Int) (bminI bmaxI : Int)
    (d : MachineData) (hi : i ≤ cell2)
    (hCI : NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt bminI bmaxI)
    (ha : At t P { s0 with count := cnt } fr d) (hN : MapN P sp s0.ws fr d)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 19 ∧ ∃ c : Nat,
      c ≤ P.n + 1 ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 c ∧
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (i + 1) (upd cnt i (c : Int))
        (min bminI (c : Int)) (max bmaxI (c : Int)) ∧
      At t P { s0 with count := upd cnt i (c : Int) } fr st.data ∧ RegK [.rax, .rdx] d st.data)
      ⟨d, mA 13⟩ := by
  obtain ⟨hc, hCI'⟩ := hCI.step hi hF.nlt
  obtain ⟨w, mask, hw, hbx, h13, hbp, hv⟩ := rs_mode2 hN.mode hS hF h2
  have hin : i < P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hin
  have hlv : s0.lab i = (((s0.lab i).toNat : Nat) : Int) := by omega
  refine eventually_weaken _ _ _ _ ?_ (m2_cnt0 t P { s0 with count := cnt } fr d i (s0.lab i).toNat
    w mask ha hF hin (by omega) hlv hw h8 hN.r12 hN.r14 hbx h13 hbp)
  rintro st ⟨hpc, hax, ha', hk'⟩
  rw [← hv] at hax ha'
  exact ⟨hpc, _, hc, hax, hCI', ha', hk'⟩

/-- `.Lm_eq`'s count block (`mA 24`, index `rsi = i`) in model terms. -/
theorem m2_member1 (t : MachineData) (P : TP) (sp : Spl)
    (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (hS : SpOk P sp) (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n)
    (hc2 : cell2 < P.n) (h2 : ncMode sp = 2) (i : Nat) (cnt : Nat → Int) (bminI bmaxI : Int)
    (d : MachineData) (hi : i ≤ cell2)
    (hCI : NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt bminI bmaxI)
    (ha : At t P { s0 with count := cnt } fr d) (hN : MapN P sp s0.ws fr d)
    (hsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 i) :
    Eventually (step1 t3m2Prog.toExecutable) (fun st => st.pc = mA 30 ∧ ∃ c : Nat,
      c ≤ P.n + 1 ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 c ∧
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (i + 1) (upd cnt i (c : Int))
        (min bminI (c : Int)) (max bmaxI (c : Int)) ∧
      At t P { s0 with count := upd cnt i (c : Int) } fr st.data ∧ RegK [.rax, .rdx] d st.data)
      ⟨d, mA 24⟩ := by
  obtain ⟨hc, hCI'⟩ := hCI.step hi hF.nlt
  obtain ⟨w, mask, hw, hbx, h13, hbp, hv⟩ := rs_mode2 hN.mode hS hF h2
  have hin : i < P.n := by omega
  obtain ⟨hl0, hl1⟩ := hlab i hin
  have hlv : s0.lab i = (((s0.lab i).toNat : Nat) : Int) := by omega
  refine eventually_weaken _ _ _ _ ?_ (m2_cnt1 t P { s0 with count := cnt } fr d i (s0.lab i).toNat
    w mask ha hF hin (by omega) hlv hw hsi hN.r12 hN.r14 hbx h13 hbp)
  rintro st ⟨hpc, hax, ha', hk'⟩
  rw [← hv] at hax ha'
  exact ⟨hpc, _, hc, hax, hCI', ha', hk'⟩

/-- The end of `.Lm_eq` (relative to the loop's start state `d0`, which holds `rdi = c0`):
`.Lm_same` with all members counted, or `.Lm_diff` at member `i` with count `c ≠ c0`. -/
def M2EqEnd (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (c0 : Nat) (d0 : MachineData) (st : MachineState) :
    Prop :=
  (st.pc = mA 35 ∧ ∃ cnt : Nat → Int,
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (cell2 + 1) cnt (c0 : Int) (c0 : Int) ∧
      At t P { s0 with count := cnt } fr st.data ∧ RegK [.rax, .rdx, .rsi] d0 st.data) ∨
  (st.pc = mA 56 ∧ ∃ (i c : Nat) (cnt : Nat → Int), i ≤ cell2 ∧ c ≤ P.n + 1 ∧
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (i + 1) cnt (min (c0 : Int) (c : Int))
        (max (c0 : Int) (c : Int)) ∧
      At t P { s0 with count := cnt } fr st.data ∧
      st.data.regs.rsi.toBitVec = BitVec.ofNat 64 i ∧ st.data.regs.rax.toBitVec = BitVec.ofNat 64 c ∧
      RegK [.rax, .rdx, .rsi] d0 st.data)

set_option maxRecDepth 100000 in
/-- **`.Lm_eq`** (`mA 23`): while the counts equal the first count `c0`. -/
theorem m2_eq (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) (hc2 : cell2 < P.n) (h2 : ncMode sp = 2)
    (c0 : Nat) (hc0 : c0 ≤ P.n + 1) (d0 : MachineData) (hN0 : MapN P sp s0.ws fr d0)
    (h90 : d0.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hdi0 : d0.regs.rdi.toBitVec = BitVec.ofNat 64 c0) :
    ∀ (m i : Nat) (cnt : Nat → Int) (d : MachineData),
      cell2 + 1 - i = m → i ≤ cell2 →
      NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r i cnt (c0 : Int) (c0 : Int) →
      At t P { s0 with count := cnt } fr d → RegK [.rax, .rdx, .rsi] d0 d →
      d.regs.rsi.toBitVec = BitVec.ofNat 64 i →
      Eventually (step1 t3m2Prog.toExecutable) (M2EqEnd t P sp s0 fr cell1 cell2 r c0 d0) ⟨d, mA 23⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  intro m
  induction m with
  | zero => intro i _ _ _ hm hi; omega
  | succ m ih =>
    intro i cnt d hm hi hCI ha hk hsi
    rw [m2_l23]
    have hN : MapN P sp s0.ws fr d := RegK.mapN hk (by simp) hN0
    refine eventually_trans _ _ _ _ (m2_member1 t P sp s0 fr cell1 cell2 r hF hS hlab hc2 h2
      i cnt _ _ d hi hCI ha hN hsi) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, c, hc, hax, hCI', ha1, hk1⟩
    obtain rfl : pc1 = mA 30 := hpc1
    have hk01 : RegK [.rax, .rdx, .rsi] d0 d1 := hk.trans (hk1.mono (by simp))
    refine eventually_trans _ _ _ _ (m2_eqtail d1 i c c0 cell2 hi (by omega) (by omega) (by omega)
      (hk1.v .rsi (by simp) hsi) (hk01.v .r9 (by simp) h90) hax (hk01.v .rdi (by simp) hdi0)) ?_
    rintro ⟨d2, pc2⟩ ⟨hor, hk2, hm2, hro2, hdf2⟩
    simp only at hor hk2 hm2 hro2 hdf2
    have hk02 : RegK [.rax, .rdx, .rsi] d0 d2 := hk01.trans (hk2.mono (by simp))
    have ha2 : At t P { s0 with count := upd cnt i (c : Int) } fr d2 :=
      ha1.ncCongr (by have := hk2 .rsp (by simp); simpa [Reg64s.get64] using UInt64.toBitVec_inj.mp this)
        hdf2 hro2 hm2
    rcases hor with ⟨hce, hsi2, hpc⟩ | ⟨hne, hpc, hsi2⟩
    · subst hce
      rw [Int.min_self, Int.max_self] at hCI'
      rcases hpc with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
      · subst hpc
        exact ih (i + 1) _ d2 (by omega) hlt hCI' ha2 hk02 hsi2
      · subst hpc
        have hie : i + 1 = cell2 + 1 := by omega
        rw [hie] at hCI'
        exact .done _ (Or.inl ⟨rfl, _, hCI', ha2, hk02⟩)
    · subst hpc
      refine .done _ (Or.inr ⟨rfl, i, c, _, hi, hc, hCI', ha2, ?_, ?_, hk02⟩)
      · rw [hsi2]; exact hk1.v .rsi (by simp) hsi
      · have := hk2 .rax (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hax

end

end Track3.Refine.Nc
