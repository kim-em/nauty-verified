import Track4.Fn.T3Refine.NcLoop
import Track4.Fn.T3Refine.M2Loop

/-!
# The mode-2 cell walk `t3_m2` (iteration 16, M2): statements

`SegM2` (at `.Lm_re`, `mA 2`) and `SegM2C` (at `.Lm_cell`, `mA 5`, longcode in `rcx`, `S_LC`
stale): from a mode-2 pass state, `ntCellsE` with fuel `k`, to `.Ln_done` with the post of
`SegNCellKE`. Proof plan (by induction on `k`, proving `SegM2C k`, `SegM2` from `SegM2C` by the
two loads of `.Lm_re`): see `~/track3-scratch/l12/p16a/HANDOFF.txt`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.Dense (denseProg)

attribute [local instance] L54 L72 L78 L86 L90

open Track4.NautyState (setF setF_ne)

set_option linter.deprecated false

/-- The cell loop's post at `.Ln_done` (as in `SegNCellKE`). -/
def NcDone (t : MachineData) (P : TP) (s' : St) (st : MachineState) : Prop :=
  st.pc = tA kNDone ∧
    ∃ fr', At t P s' fr' st.data ∧ Loc s' fr' ∧ st.data.regs.r12.toBitVec = P.pl ∧
      st.data.regs.r14.toBitVec = P.pcnt ∧ Scr P s'

/-- **`.Lm_re` to `.Ln_done`** (mode 2, fuel `k`). -/
def SegM2 (k : Nat) : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp s.ws fr d → fr .mode = 2 → SpOk P sp → NcInv P s →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, mA 2⟩

/-- **`.Lm_cell` to `.Ln_done`** (mode 2, fuel `k`): the frame's `S_LC` is stale, the longcode is
in `rcx`, `r15 = level`. -/
def SegM2C (k : Nat) : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → fr .hint = s.hint → fr .maxpos = s.maxpos → MapN P sp s.ws fr d →
    fr .mode = 2 → SpOk P sp → NcInv P s →
    d.regs.rcx.toBitVec = BitVec.ofNat 64 s.longcode →
    d.regs.r15.toBitVec = BitVec.ofNat 64 P.level →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, mA 5⟩

theorem at_regK {t : MachineData} {P : TP} {s : St} {fr : SF → Int} {l : List Reg64} {d d' : MachineData}
    (h : At t P s fr d) (hk : RegK l d d') (hl : Reg64.rsp ∉ l) (hm : d'.dmem = d.dmem)
    (hro : d'.rom = d.rom) (hdf : d'.df = d.df) : At t P s fr d' :=
  h.ncCongr (by have := hk .rsp hl; simp only [Reg64s.get64] at this; exact UInt64.toBitVec_inj.mp this)
    hdf hro hm

theorem regs_regK {l : List Reg64} {d d' : MachineData} (h : d'.regs = d.regs) : RegK l d d' :=
  fun r _ => by simp only [Reg64s.get64, h]

theorem mode2_of {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int} {d : MachineData}
    (hN : MapN P sp ws fr d) (hm : fr .mode = 2) : ncMode sp = 2 := by
  rcases hN.mode.mode_eq with e | ⟨e, _⟩ <;> rw [hm] at e
  · omega
  · exact absurd e (by decide)

/-- **Back to `.Lm_re`** (mode 2): from `CellPostE` at `.Lm_r`, `m2_disp` with `S_MODE = 2`. -/
theorem m2_back (t : MachineData) (P : TP) (sp : Spl) (s1 : St) (prev : Nat) (nx : Int) (m : Int)
    (hm : m = 2) (Q : MachineState → Prop) (st2 : MachineState)
    (h2 : CellPostE t P sp m s1 prev nx st2)
    (hk : ∀ (fr2 : SF → Int) (d3 : MachineData), At t P s1 fr2 d3 → Loc s1 fr2 →
      MapN P sp s1.ws fr2 d3 → fr2 .mode = 2 → NcInv P s1 → prev < P.n →
      d3.regs.r8.toBitVec = BitVec.ofInt 64 nx → d3.regs.r11.toBitVec = BitVec.ofNat 64 prev →
      Eventually (step1 denseProg.toExecutable) Q ⟨d3, mA 2⟩) :
    Eventually (step1 denseProg.toExecutable) Q st2 := by
  obtain ⟨hpc2, fr2, ha2, hl2, hN2, hmo2, h82, h112, hI2, hp2⟩ := h2
  have hmo : fr2 .mode = 2 := hmo2.trans hm
  refine ev_at (pc := mA 69) (by rw [hpc2]; exact jmp_lmr) ?_
  refine eventually_trans _ _ _ _ (lift90 (m2_disp t P _ fr2 st2.data ha2 (Or.inr (Or.inr (Or.inl hmo))))) ?_
  rintro st3 ⟨hr3, hm3, hro3, hdf3, hd⟩
  have hpc3 : st3.pc = mA 2 := by
    rcases hd with ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · exact h
    all_goals (rw [hmo] at h; exact absurd h (by decide))
  have k3 : RegK [] st2.data st3.data := regs_regK hr3
  exact ev_at hpc3 (hk fr2 st3.data (ha2.ncCongr (by rw [hr3]) hdf3 hro3 hm3) hl2
    (RegK.mapN k3 (by simp) hN2) hmo hI2 hp2 (by rw [hr3]; exact h82) (by rw [hr3]; exact h112))

/-- **`.Lm_done` to `.Ln_done`** (`cell1 ≥ n`). -/
theorem m2_fin (t : MachineData) (P : TP) (s : St) (fr : SF → Int) (d : MachineData)
    (ha : At t P s fr d) (hh : fr .hint = s.hint) (hmp : fr .maxpos = s.maxpos)
    (h12 : d.regs.r12.toBitVec = P.pl) (h14 : d.regs.r14.toBitVec = P.pcnt) (hsc : Scr P s)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 s.longcode) :
    Eventually (step1 denseProg.toExecutable) (NcDone t P s) ⟨d, mA 66⟩ := by
  refine eventually_trans _ _ _ _ (lift90 (m2_done t P s fr d s.longcode ha
    (by have := hsc.lc; omega) hcx)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hr2, ha2⟩
  simp only at hpc2 hr2 ha2
  refine .done _ ⟨by rw [hpc2]; exact jmp_m2done, _, ha2, ⟨by simp [setF], ?_, ?_⟩,
    by rw [hr2]; exact h12, by rw [hr2]; exact h14, hsc⟩
  · rw [setF_ne _ _ (by decide)]; exact hh
  · rw [setF_ne _ _ (by decide)]; exact hmp

theorem rk_r {l : List Reg64} {d d' : MachineData} (h : RegK l d d') (r : Reg64) (hr : r ∉ l)
    {x : BitVec 64} (hx : d.regs.get64 r = x) : d'.regs.get64 r = x := h.v r hr hx

/-- From `RsEnd` (`t3_rsel`'s count loop done) through `.Ln_counted` (`t7_end`), the split path
`nc_cellL` and the `S_MODE = 2` dispatch, to `.Lm_re` and `SegM2 k`. -/
theorem m2_rsEnd (k : Nat) (ihR : SegM2 k) (t : MachineData) (P : TP) (sp : Spl) (s : St)
    (fr : SF → Int) (cell1 cell2 : Nat) (nx : Int) (s1 : St) (b : Bool) (C B : Nat → Int)
    (bmin bmax : Nat) (s' : St)
    (hF : Fx P) (hl : Loc s fr) (hmo : fr .mode = 2) (hS : SpOk P sp)
    (hI : NcInv P s) (hc12 : cell1 < cell2) (hc2 : cell2 < P.n) (hnx : I32 nx) (hnx1 : (cell1 : Int) < nx)
    (hmem : members P.par s.ws sp s.lab cell1 (cell2 + 1 - cell1) cell1 s.count s.bucket 0 0 =
      some (C, B, bmin, bmax))
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, b))
    (h : ntCellsE P.par sp k nx.toNat (ncNext P s1 b cell1 cell2 nx).2 (ncNext P s1 b cell1 cell2 nx).1 = some s')
    (hfin : s'.numcells < 2 * P.n) (st : MachineState)
    (hE : letI := L72; RsEnd t P sp s (ncFr fr cell1 nx) cell1 cell2 (C, B, bmin, bmax) st) :
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') st := by
  obtain ⟨d6, pc6⟩ := st
  obtain ⟨hpc6, cnt', bminI, bmaxI, hCI', ha6, hN6, h96, h106, h116⟩ := hE
  have hpc6' : pc6 = tA kNCounted := by
    rcases hpc6 with h | h <;> (simp only at h; rw [h]) <;> first | exact jmp_cnt1 | exact jmp_cnt2
  subst hpc6'
  have hnc : s1.numcells < 2147483648 := by
    have := ntCellsE_nc P.par sp k _ _ _ _ h
    have := hF.nlt
    cases b <;> simp [ncNext] at this <;> omega
  refine eventually_trans _ _ _ _ (lift54 (t7_end t P sp s (ncFr fr cell1 nx) cell1 cell2 _ cnt' bminI bmaxI
    d6 hc12 hCI' ha6 hN6 h96 h106 h116)) ?_
  intro st hL
  refine eventually_trans _ _ _ _ (nc_cellL t P sp s fr cell1 cell2 nx s1 b C B bmin bmax hF hl hI hc12 hc2
    hnx hmem hcell hnc st hL) ?_
  intro st2 h2
  refine m2_back t P sp _ _ _ (fr .mode) hmo _ st2 h2 ?_
  intro fr2 d3 ha2 hl2 hN2 hmo2 hI2 hp2 h82 h112
  exact ihR t P sp _ fr2 d3 _ _ s' hF ha2 hl2 hN2 hmo2 hS hI2 hp2
    (by have := hnx.2; omega) (by rw [h82, ofInt_toNat64 (by omega)]) h112 h hfin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **One nonsingleton cell of `t3_m2`** (from the first count block, `mA 13`): the member loop,
then `.Lm_same` (all counts equal: back to `.Lm_cell`, `SegM2C k`) or `.Lm_diff` (on in
`t3_rsel` and the split path, back to `.Lm_re`, `SegM2 k`). -/
theorem m2_cell (k : Nat) (ihR : SegM2 k) (ihC : SegM2C k) (t : MachineData) (P : TP) (sp : Spl)
    (s : St) (fr : SF → Int) (d : MachineData) (cell1 cell2 : Nat) (s1 : St) (b : Bool) (s' : St)
    (hF : Fx P) (ha : At t P s fr d) (hh : fr .hint = s.hint) (hmp : fr .maxpos = s.maxpos)
    (hN : MapN P sp s.ws fr d) (hmo : fr .mode = 2) (hS : SpOk P sp) (hI : NcInv P s)
    (hcx : d.regs.rcx.toBitVec = BitVec.ofNat 64 s.longcode)
    (h15 : d.regs.r15.toBitVec = BitVec.ofNat 64 P.level)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1))
    (hnx1 : (cell1 : Int) < s.count cell1)
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, b))
    (h : ntCellsE P.par sp k (s.count cell1).toNat (ncNext P s1 b cell1 cell2 (s.count cell1)).2
      (ncNext P s1 b cell1 cell2 (s.count cell1)).1 = some s')
    (hfin : s'.numcells < 2 * P.n) :
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, mA 13⟩ := by
  have hnl := hF.nlt
  have hnc2 := mode2_of hN hmo
  have hnx : I32 (s.count cell1) := hI.scr.count cell1 (by omega)
  have hc0 := hcell
  unfold ntCell at hc0
  split at hc0
  · exact absurd hc0 (by simp)
  rename_i C B bmin bmax hmem
  have hCI0 : NcCI P s.ws sp s.lab s.bucket cell1 cell2 (C, B, bmin, bmax) cell1 s.count 2147483647 (-1) :=
    ⟨hI.scr.count, Or.inl ⟨rfl, rfl, rfl, hmem⟩⟩
  refine eventually_trans _ _ _ _ (lift90 (m2_member0 t P sp s fr cell1 cell2 _ hF hS hI.lab hc2 hnc2
    cell1 s.count _ _ d (by omega) hCI0 ha hN h8)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc1, c0, hc0', hax1, hCI1, ha1, hk1⟩
  obtain rfl : pc1 = mA 19 := hpc1
  rw [show min (2147483647 : Int) (c0 : Int) = c0 by omega, show max (-1 : Int) (c0 : Int) = c0 by omega] at hCI1
  refine eventually_trans _ _ _ _ (lift90 (m2_first d1 cell1 c0 cell2 (by omega) (by omega)
    (rk_r hk1 .r8 (by simp) h8) (rk_r hk1 .r9 (by simp) h9) hax1)) ?_
  rintro ⟨d2, pc2⟩ ⟨hpc2, hdi2, hsi2, hk2, hm2, hro2, hdf2⟩
  simp only at hpc2 hdi2 hsi2 hk2 hm2 hro2 hdf2
  have hpc2' : pc2 = mA 23 := by
    rcases hpc2 with ⟨_, h⟩ | ⟨h, _⟩
    · exact h
    · omega
  subst hpc2'
  have ha2 := at_regK ha1 hk2 (by simp) hm2 hro2 hdf2
  have hk02 : RegK [.rax, .rdx, .rdi, .rsi] d d2 := (hk1.mono (by simp)).trans (hk2.mono (by simp))
  have hN2 : MapN P sp s.ws fr d2 := RegK.mapN hk02 (by simp) hN
  refine eventually_trans _ _ _ _ (lift90 (m2_eq t P sp s fr cell1 cell2 _ hF hS hI.lab hc2 hnc2 c0 hc0' d2
    hN2 (rk_r hk02 .r9 (by simp) h9) hdi2 _ (cell1 + 1) _ d2 rfl (by omega) hCI1 ha2 (RegK.refl _ _) hsi2)) ?_
  rintro ⟨d3, pc3⟩ hE
  rcases hE with ⟨hpc3, cnt, hCI3, ha3, hk3⟩ | ⟨hpc3, i, c, cnt, hi, hc, hCI3, ha3, hsi3, hax3, hk3⟩
  · -- `.Lm_same`
    simp only at hpc3 ha3 hk3
    subst hpc3
    have hk03 : RegK [.rax, .rdx, .rdi, .rsi] d d3 := hk02.trans (hk3.mono (by simp))
    obtain ⟨e1, e2, e3, hH⟩ := hCI3.last hc12
    simp only at e1 e2 e3
    have eb1 : c0 = bmin := by omega
    have eb2 : c0 = bmax := by omega
    subst eb1 eb2
    subst e1
    rw [if_pos rfl] at hc0
    simp only [Option.some.injEq, Prod.mk.injEq] at hc0
    obtain ⟨rfl, rfl⟩ := hc0
    have hB : B = upd s.bucket c0 ((cell2 + 1 - cell1 : Nat) : Int) := by
      funext j
      have hbk := hH.bk j
      simp only at hbk
      rw [hbk]
      simp only [upd]
      by_cases hj : j = c0
      · subst hj
        rw [if_pos ⟨Nat.le_refl _, Nat.le_refl _⟩, if_pos rfl]
        exact ncHist_all _ _ _ _ fun x hx => by
          have := hH.rng (cell1 + x) (by omega) (by omega); simp only at this; omega
      · rw [if_neg (by omega), if_neg hj]
    subst hB
    refine eventually_trans _ _ _ _ (lift90 (m2_same t P { s with count := C } fr d3 cell1 cell2 c0 s.longcode
      (s.count cell1) ha3 hnl hc12 hc2 hH.hi hnx (by have := hI.lc; omega)
      (rk_r hk03 .r8 (by simp) h8) (rk_r hk03 .r9 (by simp) h9) (rk_r hk3 .rdi (by simp) hdi2)
      (rk_r hk03 .r10 (by simp) h10) (rk_r hk03 .rcx (by simp) hcx) (rk_r hk03 .r14 (by simp) hN.r14))) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc4, ha4, hcx4, h84, h114, hk4⟩
    simp only at hpc4 ha4 hcx4 h84 h114 hk4
    subst hpc4
    have hk04 : RegK cellRegs d d4 := (hk03.mono (by simp)).trans (hk4.mono (by simp))
    have hCI : ∀ i < P.n, I32 (upd (upd C cell1 (s.count cell1)) (cell1 + 1) (cell2 : Int) i) := by
      intro i hi; simp only [upd]; split
      · exact ⟨by omega, by omega⟩
      · split
        · exact hnx
        · exact hCI3.hcnt i hi
    have hBI : ∀ i < P.n + 2, I32 (upd s.bucket c0 ((cell2 + 1 - cell1 : Nat) : Int) i) := by
      intro i hi; simp only [upd]; split
      · exact ⟨by omega, by omega⟩
      · exact hI.scr.bucket i hi
    let S2 : St := { s with count := upd (upd C cell1 (s.count cell1)) (cell1 + 1) cell2, bucket := upd s.bucket c0 ((cell2 + 1 - cell1 : Nat) : Int), longcode := mash s.longcode (c0 + cell1) }
    have ha4' : At t P S2 fr d4 := ⟨ha4.rsp, ha4.df, ha4.rom, ha4.mem, ha4.fix⟩
    have hI2 : NcInv P S2 := ⟨hI.lab, hI.ptn, hI.last, hI.nc, ⟨hCI, hBI, hI.scr.workperm,
      by have := mash_lt s.longcode (c0 + cell1); simp only [S2]; omega⟩, mash_lt _ _⟩
    exact ihC t P sp S2 fr d4 (s.count cell1).toNat cell1 s' hF ha4' hh hmp (RegK.mapN hk04 (by simp) hN)
      hmo hS hI2 hcx4 (rk_r hk04 .r15 (by simp) h15) (by omega) (by have := hnx.2; omega)
      (by rw [h84, ofInt_toNat64 (by omega)]) h114 h hfin
  · -- `.Lm_diff`
    simp only at hpc3 ha3 hsi3 hax3 hk3
    subst hpc3
    have hk03 : RegK [.rax, .rdx, .rdi, .rsi] d d3 := hk02.trans (hk3.mono (by simp))
    refine eventually_trans _ _ _ _ (lift90 (m2_diff t P { s with count := cnt } fr d3 cell1 s.longcode
      (s.count cell1) ha3 (by have := hI.lc; omega) (by omega) hnx (rk_r hk03 .r8 (by simp) h8)
      (rk_r hk03 .r10 (by simp) h10) (rk_r hk03 .rcx (by simp) hcx))) ?_
    rintro ⟨d4, pc4⟩ ⟨hpc4, ha4, h84, h104, h114, hk4⟩
    simp only at hpc4 ha4 h84 h104 h114 hk4
    rw [jmp_m2mm1] at hpc4
    subst hpc4
    have hk04 : RegK cellRegs d d4 := (hk03.mono (by simp)).trans (hk4.mono (by simp))
    have hN4 : MapN P sp s.ws (ncFr (setF fr .lc (s.longcode : Int)) cell1 (s.count cell1)) d4 :=
      (RegK.mapN hk04 (by simp) hN).ncFr (by simp [ncFr, setF])
    have hdi3 : d3.regs.rdi.toBitVec = BitVec.ofNat 64 c0 := rk_r hk3 .rdi (by simp) hdi2
    have h94 := rk_r hk4 .r9 (by simp) (rk_r hk03 .r9 (by simp) h9)
    refine eventually_trans _ _ _ _ (lift72 (rs_mmtail t P _ _ d4 i c cell2 c0 c0 ha4 hi (by omega)
      (by omega) ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ (by rw [h84]; exact hsi3) h94
      (rk_r hk4 .rax (by simp) hax3) (by rw [h104, hdi3, BitVec.ofInt_natCast])
      (by rw [h114, hdi3, BitVec.ofInt_natCast]))) ?_
    rintro ⟨d5, pc5⟩ ⟨hpc5, ha5, h85, h105, h115, hk5⟩
    obtain ⟨k1, k2, k3, k4, k5, k6, k7, k8, k9, k10⟩ := hk5
    have hN5 := hN4.ncCongr k3 k5 k7 k4 k6 k8
    have hl' : Loc s (setF fr .lc (s.longcode : Int)) :=
      ⟨by simp [setF], by rw [setF_ne _ _ (by decide)]; exact hh, by rw [setF_ne _ _ (by decide)]; exact hmp⟩
    have hmo' : (setF fr .lc (s.longcode : Int)) .mode = 2 := by rw [setF_ne _ _ (by decide)]; exact hmo
    have hcont := m2_rsEnd k ihR t P sp s (setF fr .lc (s.longcode : Int)) cell1 cell2 (s.count cell1) s1 b
      C B bmin bmax s' hF hl' hmo' hS hI hc12 hc2 hnx hnx1 hmem hcell h hfin
    rcases hpc5 with ⟨hlt, hpc⟩ | ⟨hgt, hpc⟩
    · simp only at hpc; subst hpc
      exact eventually_trans _ _ _ _ (lift72 (rs_mm t P sp s _ cell1 cell2 _ hF hS hI.lab hc2 hnc2 _ (i + 1)
        _ _ _ d5 rfl hlt hCI3 ha5 hN5 h85 (by rw [k2]; exact h94) h105 h115)) hcont
    · simp only at hpc; subst hpc
      have hie : i + 1 = cell2 + 1 := by omega
      rw [hie] at hCI3
      exact hcont _ ⟨Or.inr rfl, _, _, _, hCI3, ha5, hN5, by rw [k2]; exact h94, h105, h115⟩

theorem regK_r8 {d d' : MachineData} {v : UInt64} (h : d'.regs = { d.regs with r8 := v }) : RegK [.r8] d d' := by
  intro r hr; cases r <;> first | (simp only [Reg64s.get64, h]; done) | (exfalso; exact hr (by simp))

theorem regK_r9 {d d' : MachineData} {v : UInt64} (h : d'.regs = { d.regs with r9 := v }) : RegK [.r9] d d' := by
  intro r hr; cases r <;> first | (simp only [Reg64s.get64, h]; done) | (exfalso; exact hr (by simp))

/-- Mode 2's Map N does not see `r15` (`.Lm_re` loads `level` into it). -/
theorem mapN_m2 {l : List Reg64} {P : TP} {sp : Spl} {ws : Nat → BitVec 64} {fr : SF → Int}
    {d d' : MachineData} (h : MapN P sp ws fr d) (hm : fr .mode = 2) (hk : RegK l d d')
    (hl : ∀ r ∈ l, r = .rcx ∨ r = .r15) : MapN P sp ws fr d' := by
  have g : ∀ r : Reg64, r ≠ .rcx → r ≠ .r15 → d'.regs.get64 r = d.regs.get64 r :=
    fun r h1 h2 => hk r fun h' => by rcases hl r h' with e | e <;> contradiction
  have e12 : d'.regs.r12.toBitVec = d.regs.r12.toBitVec := g .r12 (by decide) (by decide)
  have e14 : d'.regs.r14.toBitVec = d.regs.r14.toBitVec := g .r14 (by decide) (by decide)
  have ebx : d'.regs.rbx.toBitVec = d.regs.rbx.toBitVec := g .rbx (by decide) (by decide)
  have e13 : d'.regs.r13.toBitVec = d.regs.r13.toBitVec := g .r13 (by decide) (by decide)
  have ebp : d'.regs.rbp.toBitVec = d.regs.rbp.toBitVec := g .rbp (by decide) (by decide)
  refine ⟨by rw [e12]; exact h.r12, by rw [e14]; exact h.r14, ?_⟩
  have hmr := h.mode
  unfold ModeRegs at hmr ⊢
  by_cases hp : sp.pair
  · by_cases he : sp.v1 / 64 = sp.v2 / 64
    · rw [if_pos hp, if_pos he] at hmr ⊢
      exact ⟨hmr.1, by rw [ebx]; exact hmr.2.1, by rw [e13]; exact hmr.2.2.1, by rw [ebp]; exact hmr.2.2.2⟩
    · rw [if_pos hp, if_neg he] at hmr
      exact absurd (hmr.1.symm.trans hm) (by decide)
  · by_cases hw : sp.wn = 1
    · rw [if_neg hp, if_pos hw] at hmr ⊢
      exact ⟨hmr.1, by rw [ebx]; exact hmr.2.1, by rw [e13]; exact hmr.2.2.1, by rw [ebp]; exact hmr.2.2.2⟩
    · rw [if_neg hp, if_neg hw] at hmr
      rcases hmr.1 with e | e <;> rw [hm] at e <;> exact absurd e (by decide)

/-- `SegM2` from `SegM2C` (`.Lm_re`'s two loads). -/
theorem segM2_of (k : Nat) (hC : SegM2C k) : SegM2 k := by
  intro t P sp s fr d cell1 prev s' hF ha hl hN hmo hS hI hp hc1 h8 h11 h hfin
  refine eventually_trans _ _ _ _ (lift90 (m2_re t P s fr d ha hF.levlt)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, hcx, h15, hk, hm, hro, hdf⟩
  simp only at hpc hcx h15 hk hm hro hdf
  subst hpc
  exact hC t P sp s fr d1 cell1 prev s' hF (at_regK ha hk (by simp) hm hro hdf) hl.hint hl.maxpos
    (mapN_m2 hN hmo hk (by simp)) hmo hS hI (by rw [hcx, hl.lc, BitVec.ofInt_natCast]) h15 hp hc1
    (rk_r hk .r8 (by simp) h8) (rk_r hk .r11 (by simp) h11) h hfin

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- **The `t3_m2` cell walk** (by induction on the fuel): `SegM2C k` and `SegM2 k`. -/
theorem seg_m2CR : ∀ k, SegM2C k ∧ SegM2 k := by
  intro k
  induction k with
  | zero =>
    have hC : SegM2C 0 := by
      intro t P sp s fr d cell1 prev s' hF ha hh hmp hN hmo hS hI hcx h15 hp hc1 h8 h11 h hfin
      refine eventually_trans _ _ _ _ (lift90 (m2_hd t P s fr d cell1 ha hF.nlt hI.scr.count hc1 h8 hN.r14)) ?_
      rintro ⟨d1, pc1⟩ (⟨hge, hpc, hr, hm, hro, hdf⟩ | ⟨hcl, -⟩)
      · simp only at hpc hr hm hro hdf
        subst hpc
        simp only [ntCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact m2_fin t P s fr d1 (ha.ncCongr (by rw [hr]) hdf hro hm) hh hmp (by rw [hr]; exact hN.r12)
          (by rw [hr]; exact hN.r14) hI.scr (by rw [hr]; exact hcx)
      · simp [ntCellsE, hcl] at h
    exact ⟨hC, segM2_of 0 hC⟩
  | succ k ih =>
    obtain ⟨ihC, ihR⟩ := ih
    have hC : SegM2C (k + 1) := by
      intro t P sp s fr d cell1 prev s' hF ha hh hmp hN hmo hS hI hcx h15 hp hc1 h8 h11 h hfin
      refine eventually_trans _ _ _ _ (lift90 (m2_hd t P s fr d cell1 ha hF.nlt hI.scr.count hc1 h8 hN.r14)) ?_
      rintro ⟨d1, pc1⟩ (⟨hge, hpc, hr, hm, hro, hdf⟩ | ⟨hcl, hpc, h10, hax, hk1, hm1, hro1, hdf1⟩)
      · simp only at hpc hr hm hro hdf
        subst hpc
        simp only [ntCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
        subst h
        exact m2_fin t P s fr d1 (ha.ncCongr (by rw [hr]) hdf hro hm) hh hmp (by rw [hr]; exact hN.r12)
          (by rw [hr]; exact hN.r14) hI.scr (by rw [hr]; exact hcx)
      simp only at hpc h10 hax hk1 hm1 hro1 hdf1
      subst hpc
      have ha1 := at_regK ha hk1 (by simp) hm1 hro1 hdf1
      have hnx := hI.scr.count cell1 hcl
      refine eventually_trans _ _ _ _ (lift90 (m2_ptn t P s fr d1 cell1 ha1 hF.nlt hF.levlt hcl hI.ptn hI.last
        hI.scr.count (rk_r hk1 .r8 (by simp) h8) hax (rk_r hk1 .r15 (by simp) h15)
        (rk_r hk1 .r14 (by simp) hN.r14))) ?_
      rintro ⟨d2, pc2⟩ (⟨hle, hpc2, hr2, hm2, hro2, hdf2⟩ | ⟨hgt, hc1n, hpc2, hr2, hm2, hro2, hdf2⟩)
      · -- a singleton
        simp only at hpc2 hr2 hm2 hro2 hdf2
        subst hpc2
        have hk2 : RegK [.rax, .r10] d d2 := hk1.trans ((regs_regK (l := []) hr2).mono (by simp))
        have ha2 := at_regK ha hk2 (by simp) (hm2.trans hm1) (hro2.trans hro1) (hdf2.trans hdf1)
        refine eventually_trans _ _ _ _ (lift90 (m2_scanned t P s fr d2 cell1 prev (s.count cell1) ha2 hF.nlt
          hcl hp hnx (rk_r hk2 .r8 (by simp) h8) (by rw [hr2]; exact h10) (rk_r hk2 .r11 (by simp) h11)
          (rk_r hk2 .r14 (by simp) hN.r14))) ?_
        rintro ⟨d3, pc3⟩ ⟨hpc3, hr3, ha3⟩
        simp only at hpc3 hr3 ha3
        subst hpc3
        have hk3 : RegK [.rax, .r8, .r10] d d3 := (hk2.mono (by simp)).trans ((regK_r8 hr3).mono (by simp))
        have h83 : d3.regs.r8.toBitVec = BitVec.ofInt 64 (s.count cell1) := by
          rw [hr3, hr2]; exact h10
        simp only [ntCellsE, TP.par_n, TP.par_level, hcl, ↓reduceIte] at h
        split at h
        · exact absurd h (by simp)
        rename_i hgt
        simp only [hle, ↓reduceIte] at h
        refine ihC t P sp _ fr d3 _ prev s' hF ha3 (by split <;> exact hh) (by split <;> exact hmp)
          (by split <;> exact RegK.mapN hk3 (by simp) hN) hmo hS ?_ (by split <;> exact rk_r hk3 .rcx (by simp) hcx)
          (rk_r hk3 .r15 (by simp) h15) hp (by have := hnx.2; omega)
          (by rw [h83, ofInt_toNat64 (by omega)]) (rk_r hk3 .r11 (by simp) h11) h hfin
        split
        · exact hI
        · refine ⟨hI.lab, hI.ptn, hI.last, hI.nc, ⟨fun i hi => ?_, hI.scr.bucket, hI.scr.workperm,
            hI.scr.lc⟩, hI.lc⟩
          simp only [upd]; split
          · exact hnx
          · exact hI.scr.count i hi
      · -- a nonsingleton cell
        simp only at hpc2 hr2 hm2 hro2 hdf2
        subst hpc2
        have hk2 : RegK [.rax, .r9, .r10] d d2 := (hk1.mono (by simp)).trans ((regK_r9 hr2).mono (by simp))
        have ha2 := at_regK ha hk2 (by simp) (hm2.trans hm1) (hro2.trans hro1) (hdf2.trans hdf1)
        have h92 : d2.regs.r9.toBitVec = BitVec.ofInt 64 (s.count (cell1 + 1)) := by rw [hr2]
        have h102 : d2.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) := by rw [hr2]; exact h10
        simp only [ntCellsE, TP.par_n, TP.par_level, hcl, ↓reduceIte] at h
        split at h
        · exact absurd h (by simp)
        rename_i hgtn
        simp only [show ¬ s.ptn cell1 ≤ (P.level : Int) by omega, ↓reduceIte] at h
        split at h
        · exact absurd h (by simp)
        rename_i cell2 hend
        simp only [endAt] at hend
        have hb : (cell1 : Int) < s.count (cell1 + 1) ∧ s.count (cell1 + 1) < (P.par.n : Int) :=
          Classical.byContradiction fun hb => by rw [if_neg hb] at hend; exact absurd hend (by simp)
        rw [if_pos hb, Option.some.injEq] at hend
        simp only [TP.par_n] at hb
        subst hend
        have h92' : d2.regs.r9.toBitVec = BitVec.ofNat 64 (s.count (cell1 + 1)).toNat := by
          rw [h92, ofInt_toNat64 (by omega)]
        have hc12 : cell1 < (s.count (cell1 + 1)).toNat := by omega
        have hc2 : (s.count (cell1 + 1)).toNat < P.n := by omega
        generalize (s.count (cell1 + 1)).toNat = cell2 at h h92' hc12 hc2
        split at h
        · exact absurd h (by simp)
        · rename_i s1 hcell
          exact m2_cell k ihR ihC t P sp s fr d2 cell1 cell2 s1 false s' hF ha2 hh hmp
            (RegK.mapN hk2 (by simp) hN) hmo hS hI (rk_r hk2 .rcx (by simp) hcx) (rk_r hk2 .r15 (by simp) h15)
            hc12 hc2 (rk_r hk2 .r8 (by simp) h8) h92' h102 (by omega) hcell h hfin
        · rename_i s1 hcell
          exact m2_cell k ihR ihC t P sp s fr d2 cell1 cell2 s1 true s' hF ha2 hh hmp
            (RegK.mapN hk2 (by simp) hN) hmo hS hI (rk_r hk2 .rcx (by simp) hcx) (rk_r hk2 .r15 (by simp) h15)
            hc12 hc2 (rk_r hk2 .r8 (by simp) h8) h92' h102 (by omega) hcell h hfin
    exact ⟨hC, segM2_of (k + 1) hC⟩

/-- **The `t3_m2` cell walk, from `.Lm_cell`.** -/
theorem seg_m2C (k : Nat) : SegM2C k := (seg_m2CR k).1

/-- **The `t3_m2` cell walk** (M2's main spec): from `.Lm_re`, mode 2, `ntCellsE` with fuel `k`, to
`.Ln_done` (`NcDone`). -/
theorem seg_m2 (k : Nat) : SegM2 k := (seg_m2CR k).2

/-- **`t3_m2` from its entry** (`mA 0`, from `t3_rsel`): `cell1 = prev = 0`, then `seg_m2`. -/
theorem m2_start (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData) (s' : St)
    (hF : Fx P) (ha : At t P s fr d) (hl : Loc s fr) (hN : MapN P sp s.ws fr d) (hmo : fr .mode = 2)
    (hS : SpOk P sp) (hI : NcInv P s)
    (h : ntCellsE P.par sp (P.n + 1) 0 0 s = some s') (hfin : s'.numcells < 2 * P.n) :
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, mA 0⟩ := by
  refine eventually_trans _ _ _ _ (lift90 (m2_entry d)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, h8, h11, hk, hm, hro, hdf⟩
  simp only at hpc h8 h11 hk hm hro hdf
  subst hpc
  exact seg_m2 (P.n + 1) t P sp s fr d1 0 0 s' hF (at_regK ha hk (by simp) hm hro hdf) hl
    (RegK.mapN hk (by simp) hN) hmo hS hI hF.n0 (by decide) h8 h11 h hfin

end Track3.Refine.Nc
