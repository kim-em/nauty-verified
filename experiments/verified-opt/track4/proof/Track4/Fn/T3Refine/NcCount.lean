import Track4.Fn.T3Refine.NcCountSplit

/-!
# The member loop and `SegNcCount` (K4)

`nc_members`: induction on `members`' fuel from `.Ln_elem`, one member per step (`nc_count`, then
`nc_counted` for the first member or `nc_bmin`, `nc_bmax`, `nc_bump`, then `nc_after` =
`nc_enext` and the next member or the end). The `none` case of `members` (a count `> n + 1`)
contradicts the hypothesis `members ... = some r`; the bucket's `int` range is the invariant
`NcMI` (the window cells count members, so stay in `[0, n]`).
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The member loop's machine state (`At`, Map N, `r8 = i`, `r9 = cell2`, `rdi = bucket`). -/
structure NcMS (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (i cell2 : Nat)
    (d : MachineData) : Prop where
  ha : At t P s fr d
  hN : MapN P sp fr d
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 i
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2
  rdi : d.regs.rdi.toBitVec = P.pB

theorem NcMS.keep {t : MachineData} {P : TP} {sp : Spl} {s s' : St} {fr : SF → Int} {i cell2 : Nat}
    {d d' : MachineData} (h : NcMS t P sp s fr i cell2 d) (hk : NcKeepR d d')
    (hm : d'.dmem =⋆ Body P s' fr) : NcMS t P sp s' fr i cell2 d' :=
  ⟨hk.at h.ha hm, hk.mapN h.hN, by rw [hk.2.2.1]; exact h.r8, by rw [hk.2.2.2.1]; exact h.r9,
    by rw [hk.1]; exact h.rdi⟩

variable [WellFormedLayout t3Prog]

/-- The end of the member loop: `SegNcCount`'s post with frame `fr`. -/
def NcEnd (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (cell1 cell2 : Nat)
    (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (st : MachineState) : Prop :=
  At t P { s with count := r.1, bucket := r.2.1 } fr st.data ∧
  MapN P sp fr st.data ∧
  st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
  st.data.regs.r9.toBitVec = BitVec.ofNat 64 cell2 ∧
  st.data.regs.r10.toBitVec = BitVec.ofNat 64 r.2.2.1 ∧
  st.data.regs.r11.toBitVec = BitVec.ofNat 64 r.2.2.2 ∧
  st.data.regs.rdi.toBitVec = P.pB ∧
  (∀ i < P.n, I32 (r.1 i)) ∧ (∀ i < P.n + 2, I32 (r.2.1 i)) ∧
  r.2.2.1 ≤ r.2.2.2 ∧ r.2.2.2 ≤ P.n + 1 ∧
  ((st.pc = tA kNMash ∧ r.2.2.1 = r.2.2.2) ∨ (st.pc = tA kNGroups ∧ r.2.2.1 ≠ r.2.2.2))

set_option linter.unusedSimpArgs false
set_option linter.deprecated false

set_option maxRecDepth 100000 in
/-- After `.Ln_enext` (`i` done, window `[bmin, bmax]`): back at `.Ln_elem` for `i + 1` (by
`ih`) or the end. -/
theorem nc_after (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (hF : Fx P) (hc2 : cell2 < P.n) (hfc : fr .cell1 = cell1)
    (k i : Nat) (cnt bk : Nat → Int) (bmin bmax : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat)
    (d : MachineData) (hk : cell2 + 1 - (i + 1) = k) (hi1 : cell1 < i + 1) (hi2 : i ≤ cell2)
    (hMI : NcMI P cell1 (i + 1) cnt bk bmin bmax)
    (hMS : NcMS t P sp { s0 with count := cnt, bucket := bk } fr i cell2 d)
    (h10 : d.regs.r10.toBitVec = BitVec.ofNat 64 bmin) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax)
    (hr : members P.par s0.ws sp s0.lab cell1 k (i + 1) cnt bk bmin bmax = some r)
    (ih : ∀ (i : Nat) (cnt bk : Nat → Int) (bmin bmax : Nat) (d : MachineData),
      cell2 + 1 - i = k → cell1 ≤ i → i ≤ cell2 → NcMI P cell1 i cnt bk bmin bmax →
      NcMS t P sp { s0 with count := cnt, bucket := bk } fr i cell2 d →
      (cell1 < i → d.regs.r10.toBitVec = BitVec.ofNat 64 bmin ∧
        d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) →
      members P.par s0.ws sp s0.lab cell1 k i cnt bk bmin bmax = some r →
      Eventually (step1 t3Prog.toExecutable) (NcEnd t P sp s0 fr cell1 cell2 r) ⟨d, tA kNElem⟩) :
    Eventually (step1 t3Prog.toExecutable) (NcEnd t P sp s0 fr cell1 cell2 r) ⟨d, tA kNEnext⟩ := by
  obtain ⟨hw1, hw2, _⟩ := hMI.hwin hi1
  refine eventually_trans _ _ _ _ (nc_enext t P _ fr d i cell1 cell2 bmin bmax hMS.ha hF hi2 hc2 hfc
    (by omega) hw2 hMS.r8 hMS.r9 h10 h11) ?_
  rintro ⟨d1, pc1⟩ (⟨hlt, hpc, hr1, hm, hro, hdf⟩ | ⟨hgt, hbr, h8', hr1, hm, hro, hdf⟩)
  · simp only at hpc hr1 hm hro hdf
    obtain rfl : pc1 = tA kNElem := hpc
    refine ih (i + 1) cnt bk bmin bmax d1 hk (by omega) hlt hMI ⟨hMS.ha.ncCongr (by rw [hr1]) hdf hro hm,
      hMS.hN.ncCongr (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]),
      by rw [hr1], by rw [hr1]; exact hMS.r9, by rw [hr1]; exact hMS.rdi⟩
      (fun _ => ⟨by rw [hr1]; exact h10, by rw [hr1]; exact h11⟩) hr
  · simp only at hbr h8' hr1 hm hro hdf
    have hk0 : k = 0 := by omega
    subst hk0
    simp only [members, Option.some.injEq] at hr
    subst hr
    refine .done _ ⟨hMS.ha.ncCongr (by rw [hr1]) hdf hro hm,
      hMS.hN.ncCongr (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]) (by rw [hr1]),
      h8', by rw [hr1]; exact hMS.r9, by rw [hr1]; exact h10, by rw [hr1]; exact h11,
      by rw [hr1]; exact hMS.rdi, hMI.hcnt, hMI.hbk, hw1, hw2, hbr⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 1000000 in
/-- **The member loop** from `.Ln_elem` at member `i` (fuel `k = cell2 + 1 - i`). -/
theorem nc_members (t : MachineData) (P : TP) (sp : Spl) (s0 : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (r : (Nat → Int) × (Nat → Int) × Nat × Nat) (hF : Fx P) (hS : SpOk P sp)
    (hlab : ∀ i < P.n, 0 ≤ s0.lab i ∧ s0.lab i < P.n) (hc2 : cell2 < P.n) (hfc : fr .cell1 = cell1) :
    ∀ (k i : Nat) (cnt bk : Nat → Int) (bmin bmax : Nat) (d : MachineData),
      cell2 + 1 - i = k → cell1 ≤ i → i ≤ cell2 → NcMI P cell1 i cnt bk bmin bmax →
      NcMS t P sp { s0 with count := cnt, bucket := bk } fr i cell2 d →
      (cell1 < i → d.regs.r10.toBitVec = BitVec.ofNat 64 bmin ∧
        d.regs.r11.toBitVec = BitVec.ofNat 64 bmax) →
      members P.par s0.ws sp s0.lab cell1 k i cnt bk bmin bmax = some r →
      Eventually (step1 t3Prog.toExecutable) (NcEnd t P sp s0 fr cell1 cell2 r) ⟨d, tA kNElem⟩ := by
  have hnl := hF.nlt
  intro k
  induction k with
  | zero => intro i _ _ _ _ _ hk _ hi2; omega
  | succ k ih =>
    intro i cnt bk bmin bmax d hk hi1 hi2 hMI hMS hreg hr
    have hin : i < P.n := by omega
    obtain ⟨hl0, hl1⟩ := hlab i hin
    have hv : s0.lab i = ((s0.lab i).toNat : Nat) := by omega
    have hvn : (s0.lab i).toNat < P.n := by omega
    generalize (s0.lab i).toNat = v at hv hvn
    rw [members] at hr
    simp only [hv, Int.toNat_natCast, TP.par_n] at hr
    generalize hcv : vcount P.par s0.ws sp v = c at hr
    by_cases hcn : c > P.n + 1
    · simp [hcn] at hr
    have hc : c ≤ P.n + 1 := by omega
    rw [if_neg hcn] at hr
    refine eventually_trans _ _ _ _ (nc_count t P sp _ fr d i v hMS.ha hMS.hN hF hS hin hvn hv hMS.r8) ?_
    rintro ⟨d1, pc1⟩ ⟨hpc1, hax1, hk1⟩
    simp only at hpc1 hax1 hk1
    obtain rfl : pc1 = tA kNCounted := hpc1
    rw [hcv] at hax1
    have hMS1 := hMS.keep hk1.toR (hk1.2.2.2.2.2.2.2.2.2.2.2.2.1 ▸ hMS.ha.mem)
    refine eventually_trans _ _ _ _ (nc_counted t P _ fr d1 i cell1 c hMS1.ha hF hin hc (by omega) hfc
      hMS1.r8 hax1 hMS1.hN.r14 hMS1.rdi) ?_
    rintro ⟨d2, pc2⟩ (⟨he, hpc2, ha2, h10, h11, hk2⟩ | ⟨hne, hpc2, hr2, hm2, hro2, hdf2⟩)
    · simp only at hpc2 ha2 h10 h11 hk2
      obtain rfl : pc2 = tA kNEnext := hpc2
      subst he
      rw [if_pos rfl] at hr
      exact nc_after t P sp s0 fr i cell2 hF hc2 hfc k i _ _ c c r d2 (by omega) (by omega) hi2
        (hMI.first hc hnl) (hMS1.keep hk2 ha2.mem) h10 h11 hr ih
    · simp only at hpc2 hr2 hm2 hro2 hdf2
      obtain rfl : pc2 = tA kNBmin := hpc2
      have hci : cell1 < i := by omega
      rw [if_neg hne] at hr
      obtain ⟨hr10, hr11⟩ := hreg hci
      have e10 : d1.regs.r10 = d.regs.r10 := hk1.2.2.2.2.1
      have e11 : d1.regs.r11 = d.regs.r11 := hk1.2.2.2.2.2.1
      obtain ⟨hw1, hw2, _⟩ := hMI.hwin hci
      have ha2 := hMS1.ha.ncCongr (by rw [hr2]) hdf2 hro2 hm2
      refine eventually_trans _ _ _ _ (nc_bmin t P fr hF c hc (bmin - c) bmin _ d2 rfl (by omega) ha2
        (by rw [hr2, e10]; exact hr10) (by rw [hr2]; exact hax1) (by rw [hr2]; exact hMS1.rdi)) ?_
      rintro ⟨d3, pc3⟩ ⟨hpc3, ha3, h10', hax3, h11', hk3⟩
      simp only at hpc3 ha3 h10' hax3 h11' hk3
      obtain rfl : pc3 = tA kNBmax := hpc3
      refine eventually_trans _ _ _ _ (nc_bmax t P fr hF c hc (c - bmax) bmax _ d3 rfl hw2 ha3
        (by rw [h11', hr2, e11]; exact hr11) (by rw [hax3, hr2]; exact hax1)
        (by rw [hk3.1, hr2]; exact hMS1.rdi)) ?_
      rintro ⟨d4, pc4⟩ ⟨hpc4, ha4, h11'', hax4, h10'', hk4⟩
      simp only at hpc4 ha4 h11'' hax4 h10'' hk4
      obtain rfl : pc4 = tA kNBump := hpc4
      have hst := hMI.step hci hin hc hnl
      simp only at hst
      have hk24 : NcKeepR d1 d4 := by
        rw [NcKeepR, ← hr2, ← hro2, ← hdf2]; exact hk3.trans hk4
      have hMS4 := hMS1.keep hk24 ha4.mem
      refine eventually_trans _ _ _ _ (nc_bump t P _ fr d4 i c ha4 hF hin hc hst.1 hMS4.r8
        (by rw [hax4, hax3, hr2]; exact hax1) hMS4.hN.r14 hMS4.rdi) ?_
      rintro ⟨d5, pc5⟩ ⟨hpc5, ha5, hr5⟩
      simp only at hpc5 ha5 hr5
      obtain rfl : pc5 = tA kNEnext := hpc5
      have hMS5 : NcMS t P sp _ fr i cell2 d5 := hMS4.keep (by
        rw [NcKeepR, hr5]
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ha5.rom.trans ha4.rom.symm,
          ha5.df.trans ha4.df.symm⟩) ha5.mem
      exact nc_after t P sp s0 fr cell1 cell2 hF hc2 hfc k i _ _ _ _ r d5 (by omega) (by omega) hi2
        hst.2 hMS5 (by rw [hr5, h10'', h10']) (by rw [hr5, h11'']) hr ih

theorem seg_ncCount : SegNcCount := by
  intro t P sp s fr d cell1 cell2 next r hF ha hN hS hlab hcI hbI hnx h12 h2 h8 h9 h10 hr
  have hnl := hF.nlt
  refine eventually_trans _ _ _ _ (nc_split t P s fr d cell1 next ha (by omega) hnx h8 h10) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, ha1, hdi, e8, e9, e10, e11, e12, e13, e14, e15, ebx, ebp⟩
  simp only at hpc ha1 hdi e8 e9 e10 e11 e12 e13 e14 e15 ebx ebp
  obtain rfl : pc1 = tA kNElem := hpc
  have hfc : ncFr fr cell1 next .cell1 = cell1 := by simp [ncFr, setF]
  have hN1 : MapN P sp (ncFr fr cell1 next) d1 :=
    (hN.ncCongr e12 e14 ebx e13 e15 ebp).ncFr (by simp [ncFr, setF])
  refine eventually_weaken _ _ _ _ (fun st h => h) (nc_members t P sp s (ncFr fr cell1 next)
    cell1 cell2 r hF hS hlab h2 hfc (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 d1 rfl
    (Nat.le_refl _) (by omega) ⟨hcI, hbI, fun h => absurd h (Nat.lt_irrefl _)⟩
    ⟨ha1, hN1, by rw [e8]; exact h8, by rw [e9]; exact h9, hdi⟩
    (fun h => absurd h (Nat.lt_irrefl _)) hr)

end Track3.Refine
