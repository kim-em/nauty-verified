import Track4.Fn.T3Refine.NcCountBlocks

/-!
# `SegNcCount` (K4, iteration 7)

`.Ln_split` (`t7_split`), the count loop (`t7_loop`: `count`, `bmin`, `bmax` as `members`'; then `rdi = bucket`),
`.Ln_counted` (`t7_counted`). If `bmin = bmax` the store `bucket[bmin] = cell2 + 1 - cell1` is
`members`' bucket (all counts are `bmin`, `ncHist_all`); otherwise `.Ln_fill`, `.Ln_zero`
(`t7_zero`) and `.Ln_tally` (`t7_tally`) write the histogram into `[bmin, bmax]`, which is
`members`' bucket by `NcH.bk`. The `none` case of `members` (a count `> n + 1`) contradicts the
hypothesis `members ... = some r` (`NcCI.step`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

/-- `members`' bucket is in the `int` range: the histogram inside, the input outside. -/
theorem NcH.i32 {P : TP} {B0 : Nat → Int} {cell1 cell2 : Nat} {cnt bk : Nat → Int} {bmin bmax : Nat}
    (h : NcH P B0 cell1 (cell2 + 1) cnt bk bmin bmax) (hc2 : cell2 < P.n) (hn : P.n < 1073741824)
    (hB : ∀ i < P.n + 2, I32 (B0 i)) : ∀ i < P.n + 2, I32 (bk i) := by
  intro j hj
  rw [h.bk j]
  split
  · have h1 := ncHist_nonneg cnt cell1 (cell2 + 1 - cell1) j
    have h2 := ncHist_le cnt cell1 (cell2 + 1 - cell1) j
    have h3 : ((cell2 + 1 - cell1 : Nat) : Int) < 2147483648 := by omega
    constructor <;> omega
  · exact hB j hj

variable [WellFormedLayout t3Prog]

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- `SegNcCount`'s post (since iteration 12 the count loop may run in `t3_rsel`; the composition
is `seg_ncCountD`, over the dense image). -/
def NcCountPost (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  At t P { s with count := r.1, bucket := r.2.1 } (ncFr fr cell1 next) st.data ∧
  MapN P sp s.ws (ncFr fr cell1 next) st.data ∧
  st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
  st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧
  st.data.regs.r10.toBitVec = BitVec.ofNat 64 r.2.2.1 ∧
  st.data.regs.r11.toBitVec = BitVec.ofNat 64 r.2.2.2 ∧
  st.data.regs.rdi.toBitVec = P.pB ∧
  (∀ i < P.n, I32 (r.1 i)) ∧ (∀ i < P.n + 2, I32 (r.2.1 i)) ∧
  r.2.2.1 ≤ r.2.2.2 ∧ r.2.2.2 ≤ P.n + 1 ∧
  ((st.pc = tA kNMash ∧ r.2.2.1 = r.2.2.2) ∨ (st.pc = tA kNGroups ∧ r.2.2.1 ≠ r.2.2.2))

/-- At `.Ln_fill` (`bmin ≠ bmax`, iteration 13): the counts are `r.1`, the bucket is still the
input's; `.Ln_fill` jumps to `t3_rb2`. -/
def NcFillPre (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (d : MachineData) : Prop :=
  At t P { s with count := r.1 } (ncFr fr cell1 next) d ∧
  MapN P sp s.ws (ncFr fr cell1 next) d ∧
  d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
  d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧
  d.regs.r10.toBitVec = BitVec.ofNat 64 r.2.2.1 ∧
  d.regs.r11.toBitVec = BitVec.ofNat 64 r.2.2.2 ∧
  d.regs.rdi.toBitVec = P.pB ∧
  (∀ i < P.n, I32 (r.1 i)) ∧ (∀ i < P.n + 2, I32 (r.2.1 i)) ∧
  r.2.2.1 ≠ r.2.2.2 ∧ NcH P s.bucket cell1 (cell2 + 1) r.1 r.2.1 r.2.2.1 r.2.2.2

/-- **After the count loop** (`.Ln_counted`, any mode): `t7_counted`; if `bmin = bmax` the
bucket store (`NcCountPost` at `.Ln_mash`), else `.Ln_fill` (`NcFillPre`). -/
theorem nc_countTail (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (hbI : ∀ i < P.n + 2, I32 (s.bucket i)) (h12 : cell1 < cell2) (h2 : cell2 < P.n)
    (st : MachineState)
    (hE : NcLEnd t P sp s (ncFr fr cell1 next) cell1 cell2 r st) :
    Eventually (step1 t3Prog.toExecutable) (fun st' => NcCountPost t P sp s fr cell1 cell2 next r st' ∨
      (st'.pc = tA kNFill ∧ NcFillPre t P sp s fr cell1 cell2 next r st'.data)) st := by
  have hnl : P.n < 1073741824 := hF.nlt
  have hfc : ncFr fr cell1 next .cell1 = cell1 := by simp [ncFr, setF]
  obtain ⟨d2, pc2⟩ := st
  obtain ⟨hpc2, ha2, hN2, h92, hdi2, h102, h112, hcnt, hH⟩ := hE
  simp only at hpc2 ha2 hN2 h92 hdi2 h102 h112
  subst hpc2
  have hbI' := hH.i32 h2 hnl hbI
  have hle := hH.le
  have hhi := hH.hi
  refine eventually_trans _ _ _ _ (t7_counted t P _ _ d2 cell1 cell2 r.2.2.1 r.2.2.2 ha2 hF hfc
    (by omega) h2 hle hhi h92 h102 h112 hdi2) ?_
  rintro ⟨d3, pc3⟩ ⟨h83, hk3, hor⟩
  simp only at h83 hk3 hor
  obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10, k11, k12, k13⟩ := hk3
  have hN3 : MapN P sp s.ws (ncFr fr cell1 next) d3 := hN2.ncCongr k6 k8 k10 k7 k9 k11
  rcases hor with ⟨hbe, hpc3, ha3⟩ | ⟨hbe, hpc3, ha3⟩
  · -- `bmin = bmax`: the store is `members`' bucket
    obtain rfl : pc3 = tA kNMash := hpc3
    have e : r.2.1 = upd s.bucket r.2.2.1 ((cell2 + 1 - cell1 : Nat) : Int) := by
      funext j
      rw [hH.bk j]
      simp only [upd]
      by_cases hj : j = r.2.2.1
      · subst hj
        rw [if_pos ⟨Nat.le_refl _, hle⟩, if_pos rfl]
        apply ncHist_all
        intro x hx
        have := hH.rng (cell1 + x) (by omega) (by omega)
        rw [← hbe] at this
        omega
      · rw [if_neg hj, if_neg (by omega)]
    refine .done _ (Or.inl ⟨by rw [e]; exact ha3, hN3, h83, by rw [k3]; exact h92, by rw [k4]; exact h102,
      by rw [k5]; exact h112, by rw [k1]; exact hdi2, hcnt, hbI', hle, hhi, Or.inl ⟨rfl, hbe⟩⟩)
  · -- `bmin ≠ bmax`: `.Ln_fill`
    obtain rfl : pc3 = tA kNFill := hpc3
    exact .done _ (Or.inr ⟨rfl, ha3, hN3, h83, by rw [k3]; exact h92, by rw [k4]; exact h102,
      by rw [k5]; exact h112, by rw [k1]; exact hdi2, hcnt, hbI', hbe, hH⟩)

set_option maxHeartbeats 400000 in
/-- `.Ln_fill` (iteration 13, DN-B2): `jmp t3_rb2` (directive 426; the target is `jmp_rb2`). -/
theorem nc_fillJ (d : MachineData) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA 427 + 5211 ∧ st.data = d)
      ⟨d, tA kNFill⟩ := by
  sym =>
  kstep 1
  tactic =>
  exact .done _ ⟨rfl, rfl⟩

/-- **`.Ln_zero` and `.Ln_tally`** (`bmax ≠ bmin + 1`, back from `t3_rb2` with `rax = bmin`, as the
old `.Ln_fill`): the histogram, `members`' bucket, at `.Ln_groups`. -/
theorem nc_zeroTally (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (hF : Fx P) (h12 : cell1 < cell2) (h2 : cell2 < P.n) (d3 d4 : MachineData)
    (hpre : NcFillPre t P sp s fr cell1 cell2 next r d3)
    (hax4 : d4.regs.rax.toBitVec = BitVec.ofNat 64 r.2.2.1) (hk4 : NcKeepB d3 d4)
    (h84 : d4.regs.r8 = d3.regs.r8) (hm4 : d4.dmem = d3.dmem) :
    Eventually (step1 t3Prog.toExecutable) (NcCountPost t P sp s fr cell1 cell2 next r) ⟨d4, tA kNZero⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  obtain ⟨ha3, hN3, h83, h93, h103, h113, hdi3, hcnt, hbI', hbe, hH⟩ := hpre
  have hle := hH.le
  have hhi := hH.hi
  have ha4 := ha3.ncCongr hk4.2.1 hk4.2.2.2.2.2.2.2.2.2.2.2.2 hk4.2.2.2.2.2.2.2.2.2.2.2.1 hm4
  refine eventually_trans _ _ _ _ (t7_zero t P _ hF r.2.2.2 hhi (r.2.2.2 + 1 - r.2.2.1) r.2.2.1 _ d4
    rfl hle ha4 hax4 (by rw [hk4.2.2.2.2.1]; exact h113) (by rw [hk4.1]; exact hdi3)) ?_
  rintro ⟨d5, pc5⟩ ⟨hpc5, ha5, hk5, hax5, h85⟩
  simp only at hpc5 ha5 hk5 hax5 h85
  obtain rfl : pc5 = tA kNTally := hpc5
  have hk35 := hk4.trans hk5
  have e0 : (fun x => if r.2.2.1 ≤ x ∧ x ≤ r.2.2.2 then (0 : Int) else s.bucket x) =
      ncTB r.1 s.bucket cell1 r.2.2.1 r.2.2.2 (cell1 - cell1) := by
    funext x; simp [ncTB, ncHist_zero]
  have ha5' : At t P { s with count := r.1, bucket := ncTB r.1 s.bucket cell1 r.2.2.1 r.2.2.2 (cell1 - cell1) }
      (ncFr fr cell1 next) d5 := by
    rw [← e0]; exact ha5
  refine eventually_trans _ _ _ _ (t7_tally t P _ hF cell1 cell2 r.2.2.1 r.2.2.2 s.bucket
    { s with count := r.1 } h2 hhi (fun x h1 h2' => hH.rng x h1 (by omega))
    (cell2 + 1 - cell1) cell1 d5 rfl (Nat.le_refl _) (by omega) ha5'
    (by rw [hax5, h84, h83]) (by rw [hk35.2.2.1]; exact h93)
    (by rw [hk35.2.2.2.2.2.2.2.1]; exact hN3.r14) (by rw [hk35.1]; exact hdi3)) ?_
  rintro ⟨d6, pc6⟩ ⟨hpc6, ha6, hk6, h86⟩
  simp only at hpc6 ha6 hk6 h86
  obtain rfl : pc6 = tA kNGroups := hpc6
  have e : r.2.1 = ncTB r.1 s.bucket cell1 r.2.2.1 r.2.2.2 (cell2 + 1 - cell1) := by
    funext j; rw [hH.bk j]; rfl
  have hk36 := hk35.trans hk6
  obtain ⟨m1, m2, m3, m4, m5, m6, m7, m8, m9, m10, m11, m12, m13⟩ := hk36
  refine .done _ ⟨by rw [e]; exact ha6, hN3.ncCongr m6 m8 m10 m7 m9 m11, by rw [h86, h85, h84]; exact h83,
    by rw [m3]; exact h93, by rw [m4]; exact h103, by rw [m5]; exact h113,
    by rw [m1]; exact hdi3, hcnt, hbI', hle, hhi, Or.inr ⟨rfl, hbe⟩⟩

end Track3.Refine
