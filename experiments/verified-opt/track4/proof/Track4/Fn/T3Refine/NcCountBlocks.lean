import Track4.Fn.T3Refine.NcCountT3

/-!
# The iteration-7 count part: the loops (K4)

* `t7_end`: `.Ln_counted`'s bucket load (`kNCounted2`) after the last member (the count loops
  themselves run in `t3_rcnt` and `t3_rsel` since iteration 13);
* `t7_zero`: `.Ln_zero` (`bucket[j..bmax] = 0`) to `.Ln_tally`;
* `t7_tally`: `.Ln_tally` from member `i` to `kNGroups`, the bucket the histogram `ncTB`.
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

theorem ncHist_succ' (cnt : Nat → Int) (cell1 len j : Nat) :
    ncHist cnt cell1 (len + 1) j =
      ncHist cnt cell1 len j + (if cnt (cell1 + len) = (j : Int) then 1 else 0) := by
  simp only [ncHist, List.range_succ, List.countP_append]
  by_cases h : cnt (cell1 + len) = (j : Int) <;> simp [h]

/-- The bucket after the tally of the members `[cell1, cell1 + len)`: their histogram inside
`[bmin, bmax]`, `B0` outside. -/
def ncTB (cnt B0 : Nat → Int) (cell1 bmin bmax len : Nat) : Nat → Int :=
  fun j => if bmin ≤ j ∧ j ≤ bmax then ncHist cnt cell1 len j else B0 j

theorem NcKeepB.trans {d1 d2 d3 : MachineData} (h1 : NcKeepB d1 d2) (h2 : NcKeepB d2 d3) :
    NcKeepB d1 d3 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12, a13⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12, b13⟩ := h2
  exact ⟨b1.trans a1, b2.trans a2, b3.trans a3, b4.trans a4, b5.trans a5, b6.trans a6,
    b7.trans a7, b8.trans a8, b9.trans a9, b10.trans a10, b11.trans a11, b12.trans a12,
    b13.trans a13⟩

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 400000 in
theorem t7_fill (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData) (bmin : Nat)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) :
    Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNZero ∧
      st.data.regs.rax.toBitVec = BitVec.ofNat 64 bmin ∧ NcKeepB d st.data ∧
      st.data.regs.r8 = d.regs.r8 ∧ st.data.dmem = d.dmem)
      ⟨d, tA kNFill⟩ := by
  sym =>
  kstep 1
  tactic =>
  refine .done _ ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
  simp only [Nat.shiftRight_zero, Track4.Fn.ofNat_toNat_bv, h10]

theorem t7_zero (t : MachineData) (P : TP) (fr : SF → Int) (hF : Fx P) (bmax : Nat)
    (hb2 : bmax ≤ P.n + 1) :
    ∀ (m j : Nat) (s : St) (d : MachineData), bmax + 1 - j = m → j ≤ bmax → At t P s fr d →
      d.regs.rax.toBitVec = BitVec.ofNat 64 j → d.regs.r11.toBitVec = BitVec.ofNat 64 bmax →
      d.regs.rdi.toBitVec = P.pB →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNTally ∧
        At t P { s with bucket := fun x => if j ≤ x ∧ x ≤ bmax then 0 else s.bucket x } fr st.data ∧
        NcKeepB d st.data ∧ st.data.regs.rax = d.regs.r8 ∧ st.data.regs.r8 = d.regs.r8)
      ⟨d, tA kNZero⟩ := by
  intro m
  induction m with
  | zero => intro j s d hm hj; omega
  | succ m ih =>
    intro j s d hm hj ha hax h11 hdi
    refine eventually_trans _ _ _ _ (t7_zero_step t P s fr d j bmax ha hF hj hb2 hax h11 hdi) ?_
    rintro ⟨d1, pc1⟩ ⟨ha1, hk1, h81, hor⟩
    simp only at ha1 hk1 h81 hor
    rcases hor with ⟨hlt, hpc, hax1⟩ | ⟨hgt, hpc, hax1⟩
    · obtain rfl : pc1 = tA kNZero := hpc
      refine eventually_weaken _ _ _ _ ?_ (ih (j + 1) _ d1 (by omega) hlt ha1 hax1
        (by rw [hk1.2.2.2.2.1]; exact h11) (by rw [hk1.1]; exact hdi))
      rintro st ⟨h1, h2, h3, h4, h5⟩
      refine ⟨h1, ?_, hk1.trans h3, h4.trans h81, h5.trans h81⟩
      have e : (fun x => if j + 1 ≤ x ∧ x ≤ bmax then (0 : Int) else
          ({ s with bucket := upd s.bucket j 0 } : St).bucket x) =
          (fun x => if j ≤ x ∧ x ≤ bmax then 0 else s.bucket x) := by
        funext x
        simp only [upd]
        by_cases h : x = j
        · subst h; simp [hj]
        · by_cases h' : j + 1 ≤ x ∧ x ≤ bmax
          · rw [if_pos h', if_pos (by omega)]
          · rw [if_neg h', if_neg h, if_neg (by omega)]
      rw [e] at h2; exact h2
    · obtain rfl : pc1 = tA kNTally := hpc
      have e : (fun x => if j ≤ x ∧ x ≤ bmax then (0 : Int) else s.bucket x) = upd s.bucket j 0 := by
        funext x
        simp only [upd]
        by_cases h : x = j
        · subst h; simp [hj]
        · rw [if_neg h, if_neg (by omega)]
      refine .done _ ⟨rfl, ?_, hk1, hax1, h81⟩
      rw [e]; exact ha1

theorem t7_tally (t : MachineData) (P : TP) (fr : SF → Int) (hF : Fx P) (cell1 cell2 bmin bmax : Nat)
    (B0 : Nat → Int) (s : St) (hc2 : cell2 < P.n) (hb2 : bmax ≤ P.n + 1)
    (hrng : ∀ x, cell1 ≤ x → x ≤ cell2 → (bmin : Int) ≤ s.count x ∧ s.count x ≤ bmax) :
    ∀ (m i : Nat) (d : MachineData), cell2 + 1 - i = m → cell1 ≤ i → i ≤ cell2 →
      At t P { s with bucket := ncTB s.count B0 cell1 bmin bmax (i - cell1) } fr d →
      d.regs.rax.toBitVec = BitVec.ofNat 64 i → d.regs.r9.toBitVec = BitVec.ofNat 64 cell2 →
      d.regs.r14.toBitVec = P.pcnt → d.regs.rdi.toBitVec = P.pB →
      Eventually (step1 t3Prog.toExecutable) (fun st => st.pc = tA kNGroups ∧
        At t P { s with bucket := ncTB s.count B0 cell1 bmin bmax (cell2 + 1 - cell1) } fr st.data ∧
        NcKeepB d st.data ∧ st.data.regs.r8 = d.regs.r8)
      ⟨d, tA kNTally⟩ := by
  have hnl := hF.nlt
  intro m
  induction m with
  | zero => intro i d hm hi1 hi2; omega
  | succ m ih =>
    intro i d hm hi1 hi2 ha hax h9 h14 hdi
    obtain ⟨hr1, hr2⟩ := hrng i hi1 hi2
    have hk : s.count i = (((s.count i).toNat : Nat) : Int) := by omega
    generalize (s.count i).toNat = k at hk
    have hkb : bmin ≤ k ∧ k ≤ bmax := by omega
    have hbk : 0 ≤ ncTB s.count B0 cell1 bmin bmax (i - cell1) k ∧
        ncTB s.count B0 cell1 bmin bmax (i - cell1) k ≤ P.n := by
      simp only [ncTB, if_pos hkb]
      have := ncHist_le s.count cell1 (i - cell1) k
      exact ⟨ncHist_nonneg _ _ _ _, by omega⟩
    refine eventually_trans _ _ _ _ (t7_tally_step t P _ fr d i k cell2 ha hF hi2 hc2 hk (by omega)
      hbk hax h9 h14 hdi) ?_
    rintro ⟨d1, pc1⟩ ⟨ha1, hk1, h81, hor⟩
    simp only at ha1 hk1 h81 hor
    have e : upd (ncTB s.count B0 cell1 bmin bmax (i - cell1)) k
        (ncTB s.count B0 cell1 bmin bmax (i - cell1) k + 1) =
        ncTB s.count B0 cell1 bmin bmax (i + 1 - cell1) := by
      funext j
      simp only [upd, ncTB]
      rw [show i + 1 - cell1 = (i - cell1) + 1 by omega, ncHist_succ',
        show cell1 + (i - cell1) = i by omega, hk]
      by_cases h : j = k
      · subst h; simp [hkb]
      · have h' : ((k : Nat) : Int) ≠ (j : Int) := by omega
        rw [if_neg h, if_neg h']
        split <;> simp
    have ha1' : At t P { s with bucket := ncTB s.count B0 cell1 bmin bmax (i + 1 - cell1) } fr d1 := by
      rw [← e]; exact ha1
    rcases hor with ⟨hlt, hpc, hax1⟩ | ⟨hgt, hpc⟩
    · obtain rfl : pc1 = tA kNTally := hpc
      refine eventually_weaken _ _ _ _ ?_ (ih (i + 1) d1 (by omega) (by omega) hlt ha1' hax1
        (by rw [hk1.2.2.1]; exact h9) (by rw [hk1.2.2.2.2.2.2.2.1]; exact h14) (by rw [hk1.1]; exact hdi))
      rintro st ⟨h1, h2, h3, h4⟩
      exact ⟨h1, h2, hk1.trans h3, h4.trans h81⟩
    · obtain rfl : pc1 = tA kNGroups := hpc
      have hie : i + 1 = cell2 + 1 := by omega
      rw [hie] at ha1'
      exact .done _ ⟨rfl, ha1', hk1, h81⟩


/-- `NcKeepC` without `rdi` (the window count clobbers it). -/
def NcKeepD (d d' : MachineData) : Prop :=
  d'.regs.rsp = d.regs.rsp ∧ d'.regs.r9 = d.regs.r9 ∧ d'.regs.r12 = d.regs.r12 ∧
    d'.regs.r13 = d.regs.r13 ∧ d'.regs.r14 = d.regs.r14 ∧ d'.regs.r15 = d.regs.r15 ∧
    d'.regs.rbx = d.regs.rbx ∧ d'.regs.rbp = d.regs.rbp ∧ d'.rom = d.rom ∧ d'.df = d.df

/-- The end of the count loop (at `.Ln_counted`): the counts `r.1`, `r10 = bmin`, `r11 = bmax`
of `members`' result `r`, and `NcH` (the bucket `r.2.1` is the histogram inside `[bmin, bmax]`). -/
def NcLEnd (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  st.pc = tA kNCounted2 ∧ At t P { s0 with count := r.1 } fr st.data ∧ MapN P sp s0.ws fr st.data ∧
  st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧ st.data.regs.rdi.toBitVec = P.pB ∧
  st.data.regs.r10.toBitVec = BitVec.ofNat 64 r.2.2.1 ∧
  st.data.regs.r11.toBitVec = BitVec.ofNat 64 r.2.2.2 ∧
  (∀ j < P.n, I32 (r.1 j)) ∧ NcH P s0.bucket cell1 (cell2 + 1) r.1 r.2.1 r.2.2.1 r.2.2.2

/-- **The count loop's end** at `.Ln_counted` (any mode): from the invariant after the last
member to `NcLEnd` (`rdi = bucket`). -/
theorem t7_end (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (cnt : Nat → Int)
    (bminI bmaxI : Int) (d2 : MachineData) (h12 : cell1 < cell2)
    (hCI' : NcCI P s0.ws sp s0.lab s0.bucket cell1 cell2 r (cell2 + 1) cnt bminI bmaxI)
    (ha2 : At t P { s0 with count := cnt } fr d2) (hN2 : MapN P sp s0.ws fr d2)
    (h9 : d2.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h102 : d2.regs.r10.toBitVec = BitVec.ofInt 64 bminI)
    (h112 : d2.regs.r11.toBitVec = BitVec.ofInt 64 bmaxI) :
    Eventually (step1 t3Prog.toExecutable) (NcLEnd t P sp s0 fr cell1 cell2 r) ⟨d2, tA kNCounted⟩ := by
  obtain ⟨e1, e2, e3, hH⟩ := hCI'.last h12
  refine eventually_trans _ _ _ _ (t9_bload t P _ fr d2 ha2) ?_
  rintro ⟨d3, pc3⟩ ⟨hpc3, hdi3, hk3⟩
  simp only at hpc3 hdi3 hk3
  obtain rfl : pc3 = tA kNCounted2 := hpc3
  refine .done _ ⟨rfl, by rw [e1]; exact hk3.at ha2, hk3.mapN hN2,
    by rw [hk3.2.2.1]; exact h9, hdi3,
    by rw [hk3.2.2.2.1, h102, e2, BitVec.ofInt_natCast],
    by rw [hk3.2.2.2.2.1, h112, e3, BitVec.ofInt_natCast],
    by rw [e1]; exact hCI'.hcnt, by rw [e1]; exact hH⟩

end Track3.Refine
