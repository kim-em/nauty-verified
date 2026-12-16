import Track4.Fn.T3Refine.PwWalk
import Track4.Fn.T3Refine.WeSame
import Track4.Fn.T3Refine.WeDiff
import Track4.Fn.T3Refine.WeFirst

/-!
# `t3_we`'s cell walk (iteration 16, WE2): `.Lwe_re` to `.Ln_done`

`SegWE k` (at `.Lwe_re`, `wA 21`) and `SegWEC k` (at the walk head `wA 22`, the longcode in `rdi`,
`S_LC` stale): from a mode-3 pass state (window mode, `wn ≠ 1`) whose window interior is zero
(`WeZero`), `ntCellsE` with fuel `k`, to `.Ln_done` with `NcDone` (as `SegPW` in `PwWalk`). A split
cell runs `t3_we`'s own `cmov` loop (`we_mm`), then `.Ln_counted`, the retained split path
(`nc_cellL`) and `.Lm_r` (`m2_disp`, `S_MODE = 3`) back to `.Lwe_re`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Track4.NautyState (Region setF sepList setF_ne)
open Track4.Dense (denseProg)

attribute [local instance] L54 L72 L76 L78 L86 L90 L92 L94

set_option linter.deprecated false

theorem ncNext_ws (P : TP) (s1 : St) (b : Bool) (cell1 cell2 : Nat) (nx : Int) :
    (ncNext P s1 b cell1 cell2 nx).1.ws = s1.ws := by
  unfold ncNext; split <;> rfl

/-- `ntCell` keeps the workset. -/
theorem ntCell_ws {P : Par} {sp : Spl} {cell1 cell2 : Nat} {s s1 : St} {b : Bool}
    (h : ntCell P sp cell1 cell2 s = some (s1, b)) : s1.ws = s.ws := by
  unfold ntCell at h
  split at h
  · exact absurd h (by simp)
  · split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]
    · simp only [Option.some.injEq, Prod.mk.injEq] at h; rw [← h.1]

variable {t : MachineData}

/-- **`.Lwe_done`'s exit** (73): `S_LC := rdi`, to `.Ln_done` with `NcDone`. -/
theorem we_fin (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (ha : At t P s fr d) (hh : fr .hint = s.hint) (hmp : fr .maxpos = s.maxpos)
    (hN : MapN P sp s.ws fr d) (hI : NcInv P s)
    (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 s.longcode) :
    Eventually (step1 denseProg.toExecutable) (NcDone t P s) ⟨d, wA 114⟩ := by
  refine eventually_weaken _ _ _ _ ?_ (lift92 (we_done t P s fr d s.longcode ha
    (by have := hI.lc; omega) hdi))
  rintro st ⟨hpc, ha1, hr⟩
  refine ⟨by rw [hpc]; exact jmp_we_done, _, ha1, ⟨by simp [setF], ?_, ?_⟩, by rw [hr]; exact hN.r12,
    by rw [hr]; exact hN.r14, hI.scr⟩
  · rw [setF_ne _ _ (by decide)]; exact hh
  · rw [setF_ne _ _ (by decide)]; exact hmp

set_option maxRecDepth 100000 in
/-- **The walk head** (3): `seg_ncHeadE` for `t3_we`, `rdi` kept. -/
theorem we_headE (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData) (cell1 prev : Nat)
    (hF : Fx P) (ha : At t P s fr d) (hN : MapN P sp s.ws fr d)
    (hpI : ∀ i < P.n, I32 (s.ptn i)) (hlast : s.ptn (P.n - 1) ≤ P.level)
    (hcI : ∀ i < P.n, I32 (s.count i)) (hc1 : cell1 < 2147483648) (hp : prev < P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h11 : d.regs.r11.toBitVec = BitVec.ofNat 64 prev) :
    Eventually (step1 weProg.toExecutable)
      (fun st =>
        (¬ cell1 < P.n ∧ st.pc = wA 114 ∧ At t P s fr st.data ∧ MapN P sp s.ws fr st.data ∧
          st.data.regs.rdi = d.regs.rdi) ∨
        (cell1 < P.n ∧ s.ptn cell1 ≤ P.level ∧ st.pc = wA 22 ∧
          At t P (if cell1 = 0 then s else { s with count := upd s.count prev (s.count cell1) })
            fr st.data ∧
          MapN P sp s.ws fr st.data ∧
          st.data.regs.r8.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
          st.data.regs.r11.toBitVec = BitVec.ofNat 64 prev ∧ st.data.regs.rdi = d.regs.rdi) ∨
        (cell1 < P.n ∧ (P.level : Int) < s.ptn cell1 ∧ cell1 + 1 < P.n ∧
          st.pc = wA 31 ∧ At t P s fr st.data ∧ MapN P sp s.ws fr st.data ∧
          st.data.regs.r8.toBitVec = BitVec.ofNat 64 cell1 ∧
          st.data.regs.r9.toBitVec = BitVec.ofInt 64 (s.count (cell1 + 1)) ∧
          st.data.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
          st.data.regs.r11.toBitVec = BitVec.ofNat 64 prev ∧ st.data.regs.rdi = d.regs.rdi))
      ⟨d, wA 22⟩ := by
  have hn := hF.nlt
  have hlev := hF.levlt
  refine eventually_trans _ _ _ _
    (we_head_pre t P s fr d cell1 ha hn hlev hcI hc1 h8 hN.r14) ?_
  rintro ⟨d1, pc1⟩ (⟨hc, hpc, hr, hm, hro, hdf⟩ | ⟨hcl, hpc, h10', hsi, hdx, e8, e11, e12, e13,
    e14, e15, ebx, ebp, esp, edi, hm, hro, hdf⟩)
  · obtain rfl : pc1 = wA 114 := hpc
    simp only at hr hm hro hdf
    exact .done _ (Or.inl ⟨hc, rfl, ha.ncCongr (by rw [hr]) hdf hro hm,
      hN.ncCongr (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]) (by rw [hr]),
      by rw [hr]⟩)
  obtain rfl : pc1 = wA 28 := hpc
  simp only at h10' hsi hdx e8 e11 e12 e13 e14 e15 ebx ebp esp edi hm hro hdf
  have ha1 : At t P s fr d1 := ha.ncCongr esp hdf hro hm
  have hN1 : MapN P sp s.ws fr d1 := hN.ncCongr (by rw [e12]) (by rw [e14]) (by rw [ebx])
    (by rw [e13]) (by rw [e15]) (by rw [ebp])
  have h81 : d1.regs.r8.toBitVec = BitVec.ofNat 64 cell1 := by rw [e8]; exact h8
  have h111 : d1.regs.r11.toBitVec = BitVec.ofNat 64 prev := by rw [e11]; exact h11
  have h141 : d1.regs.r14.toBitVec = P.pcnt := by rw [e14]; exact hN.r14
  refine eventually_trans _ _ _ _
    (we_ptn t P s fr d1 cell1 ha1 hn hlev hcl hpI hlast hcI h81 hsi hdx h141) ?_
  rintro ⟨d2, pc2⟩ (⟨hle, hpc2, hr2, hm2, hro2, hdf2⟩ | ⟨hgt, hc1n, hpc2, hr2, hm2, hro2, hdf2⟩)
  · obtain rfl : pc2 = wA 77 := hpc2
    simp only at hr2 hm2 hro2 hdf2
    have ha2 : At t P s fr d2 := ha1.ncCongr (by rw [hr2]) hdf2 hro2 hm2
    refine eventually_trans _ _ _ _
      (we_single t P s fr d2 cell1 prev (s.count cell1) ha2 hn hcl hp (hcI cell1 hcl)
        (by rw [hr2]; exact h81) (by rw [hr2]; exact h10') (by rw [hr2]; exact h111)
        (by rw [hr2]; exact h141)) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, hr3, ha3⟩
    obtain rfl : pc3 = wA 22 := hpc3
    simp only at hr3 ha3
    refine .done _ (Or.inr (Or.inl ⟨hcl, hle, rfl, ha3, ?_, ?_, ?_, ?_⟩))
    · exact hN1.ncCongr (by rw [hr3, hr2]) (by rw [hr3, hr2]) (by rw [hr3, hr2]) (by rw [hr3, hr2])
        (by rw [hr3, hr2]) (by rw [hr3, hr2])
    · rw [hr3, hr2]; exact h10'
    · rw [hr3, hr2]; exact h111
    · rw [hr3, hr2]; exact edi
  · obtain rfl : pc2 = wA 31 := hpc2
    simp only at hr2 hm2 hro2 hdf2
    refine .done _ (Or.inr (Or.inr ⟨hcl, hgt, hc1n, rfl, ha1.ncCongr (by rw [hr2]) hdf2 hro2 hm2,
      ?_, ?_, ?_, ?_, ?_, ?_⟩))
    · exact hN1.ncCongr (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2]) (by rw [hr2])
        (by rw [hr2])
    · rw [hr2]; exact h81
    · rw [hr2]
    · rw [hr2]; exact h10'
    · rw [hr2]; exact h111
    · rw [hr2]; exact edi

/-- **Back to `.Lwe_re`** (mode 3): from `CellPostE` at `.Lm_r`, `m2_disp` with `S_MODE = 3`. -/
theorem nc_backW (P : TP) (sp : Spl) (s1 : St) (prev : Nat) (nx : Int)
    (Q : MachineState → Prop) (st2 : MachineState)
    (h2 : CellPostE t P sp 3 s1 prev nx st2)
    (hk : ∀ (fr2 : SF → Int) (d3 : MachineData), At t P s1 fr2 d3 → Loc s1 fr2 →
      MapN P sp s1.ws fr2 d3 → fr2 .mode = 3 → NcInv P s1 → prev < P.n →
      d3.regs.r8.toBitVec = BitVec.ofInt 64 nx → d3.regs.r11.toBitVec = BitVec.ofNat 64 prev →
      Eventually (step1 denseProg.toExecutable) Q ⟨d3, wA 21⟩) :
    Eventually (step1 denseProg.toExecutable) Q st2 := by
  obtain ⟨hpc2, fr2, ha2, hl2, hN2, hmo, h82, h112, hI2, hp2⟩ := h2
  refine ev_at (pc := mA 69) (by rw [hpc2]; exact jmp_lmr) ?_
  refine eventually_trans _ _ _ _ (lift90 (m2_disp t P _ fr2 st2.data ha2 (Or.inr (Or.inr (Or.inr hmo))))) ?_
  rintro st3 ⟨hr3, hm3, hro3, hdf3, hd⟩
  have hpc3 : st3.pc = wA 21 := by
    rcases hd with ⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩
    · rw [hmo] at h; exact absurd h (by decide)
    · rw [h]; exact jmp_m2re.2
    · rw [hmo] at h; exact absurd h (by decide)
    · rw [hmo] at h; exact absurd h (by decide)
  have k3 : RegK [] st2.data st3.data := fun r _ => by simp only [Reg64s.get64, hr3]
  exact ev_at hpc3 (hk fr2 st3.data (ha2.ncCongr (by rw [hr3]) hdf3 hro3 hm3) hl2
    (RegK.mapN k3 (by simp) hN2) hmo hI2 hp2 (by rw [hr3]; exact h82) (by rw [hr3]; exact h112))

/-- **`.Lwe_re` to `.Ln_done`** (mode 3, fuel `k`). -/
def SegWE (k : Nat) : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → Loc s fr → MapN P sp s.ws fr d → fr .mode = 3 → WeZero s.ws sp.wlo sp.wn → SpOk P sp → NcInv P s →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, wA 21⟩

/-- **The walk head (`wA 22`) to `.Ln_done`** (mode 3, fuel `k`): `S_LC` stale, the longcode in
`rdi`. -/
def SegWEC (k : Nat) : Prop :=
  ∀ (t : MachineData) (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 prev : Nat) (s' : St),
    Fx P → At t P s fr d → fr .hint = s.hint → fr .maxpos = s.maxpos → MapN P sp s.ws fr d →
    fr .mode = 3 → WeZero s.ws sp.wlo sp.wn → SpOk P sp → NcInv P s →
    d.regs.rdi.toBitVec = BitVec.ofNat 64 s.longcode →
    prev < P.n → cell1 < 2147483648 → d.regs.r8.toBitVec = BitVec.ofNat 64 cell1 →
    d.regs.r11.toBitVec = BitVec.ofNat 64 prev →
    ntCellsE P.par sp k cell1 prev s = some s' → s'.numcells < 2 * P.n →
    Eventually (step1 denseProg.toExecutable) (NcDone t P s') ⟨d, wA 22⟩

theorem segWE_of {k : Nat} (h : SegWEC k) : SegWE k := by
  intro t P sp s fr d cell1 prev s' hF ha hl hN hm1 hz hsp hI hp hc1 h8 h11 hk hfin
  refine eventually_trans _ _ _ _ (lift92 (we_re t P s fr d ha)) ?_
  rintro ⟨d1, pc1⟩ ⟨hpc, ha1, hdi, hk1, hro, hdf⟩
  simp only at hpc ha1 hdi hk1 hro hdf
  subst hpc
  exact h t P sp s fr d1 cell1 prev s' hF ha1 hl.hint hl.maxpos (RegK.mapN hk1 (by simp) hN) hm1 hz hsp hI
    (by rw [hdi, hl.lc, BitVec.ofInt_natCast]) hp hc1 (hk1.v .r8 (by simp) h8) (hk1.v .r11 (by simp) h11)
    hk hfin

set_option maxRecDepth 100000 in
/-- **One nonsingleton cell of `t3_we`** (12): either the same path back to the head (`wA 22`, the
cell does not split), or the split path to `CellPostE` at `.Lm_r` (`S_MODE = 3`). -/
theorem we_cell (P : TP) (sp : Spl) (s : St) (fr : SF → Int) (d : MachineData)
    (cell1 cell2 : Nat) (s1 : St) (bb : Bool)
    (hF : Fx P) (ha : At t P s fr d) (hh : fr .hint = s.hint) (hmp : fr .maxpos = s.maxpos)
    (hN : MapN P sp s.ws fr d) (hm1 : fr .mode = 3) (hz : WeZero s.ws sp.wlo sp.wn) (hsp : SpOk P sp)
    (hI : NcInv P s) (hdi : d.regs.rdi.toBitVec = BitVec.ofNat 64 s.longcode)
    (hc12 : cell1 < cell2) (hc2 : cell2 < P.n)
    (h8 : d.regs.r8.toBitVec = BitVec.ofNat 64 cell1) (h9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (h10 : d.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1))
    (hcell : ntCell P.par sp cell1 cell2 s = some (s1, bb)) (hnc : s1.numcells < 2147483648) :
    Eventually (step1 denseProg.toExecutable) (fun st =>
      (st.pc = wA 22 ∧ bb = false ∧ ∃ fr',
        At t P (ncNext P s1 bb cell1 cell2 (s.count cell1)).1 fr' st.data ∧
        fr' .hint = (ncNext P s1 bb cell1 cell2 (s.count cell1)).1.hint ∧
        fr' .maxpos = (ncNext P s1 bb cell1 cell2 (s.count cell1)).1.maxpos ∧
        MapN P sp (ncNext P s1 bb cell1 cell2 (s.count cell1)).1.ws fr' st.data ∧ fr' .mode = 3 ∧
        NcInv P (ncNext P s1 bb cell1 cell2 (s.count cell1)).1 ∧
        st.data.regs.rdi.toBitVec =
          BitVec.ofNat 64 (ncNext P s1 bb cell1 cell2 (s.count cell1)).1.longcode ∧
        st.data.regs.r8.toBitVec = BitVec.ofInt 64 (s.count cell1) ∧
        st.data.regs.r11.toBitVec = BitVec.ofNat 64 cell1) ∨
      CellPostE t P sp 3 (ncNext P s1 bb cell1 cell2 (s.count cell1)).1
        (ncNext P s1 bb cell1 cell2 (s.count cell1)).2 (s.count cell1) st)
      ⟨d, wA 31⟩ := by
  have hnl : P.n < 1073741824 := hF.nlt
  obtain ⟨hpair, hw1⟩ := mode3_win hN.mode hm1
  have hw : 2 ≤ sp.wn := by have := hsp.wn hpair; omega
  have hc := hcell
  unfold ntCell at hc
  split at hc
  · exact absurd hc (by simp)
  rename_i C B bmin bmax hmem
  have hnx := hI.scr.count cell1 (by omega)
  have hlc : s.longcode < 32768 := hI.lc
  refine eventually_trans _ _ _ _ (lift92 (we_count t P sp s fr d cell1 cell2 (C, B, bmin, bmax) hF hsp
    hpair hw hz ha hN hI.lab hI.scr.count hc12 hc2 h8 h9 hmem)) ?_
  rintro ⟨d1, pc1⟩ ⟨b, hb, hk1, hro1, hdf1, cnt, ha1, hcb, hor⟩
  simp only at hk1 hro1 hdf1 ha1 hor
  have hN1 : MapN P sp s.ws fr d1 := RegK.mapN hk1 (by simp) hN
  have h81 : d1.regs.r8.toBitVec = BitVec.ofNat 64 cell1 := hk1.v .r8 (by simp) h8
  have h91 : d1.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := hk1.v .r9 (by simp) h9
  have h101 : d1.regs.r10.toBitVec = BitVec.ofInt 64 (s.count cell1) := hk1.v .r10 (by simp) h10
  have hdi1 : d1.regs.rdi.toBitVec = BitVec.ofNat 64 s.longcode := hk1.v .rdi (by simp) hdi
  rcases hor with ⟨hpc1, hCI⟩ | ⟨i, c, hpc1, hcb', hi1, hi2, hcn, hCI, hsi, hax⟩
  · -- `.Lwe_same`: the cell does not split
    subst hpc1
    have hcell' := wp_same_model P sp s cell1 cell2 C B bmin bmax cnt b hmem hCI hc12
    rw [hcell'] at hcell
    simp only [Option.some.injEq, Prod.mk.injEq] at hcell
    obtain ⟨rfl, rfl⟩ := hcell
    have hcnt := hCI.hcnt
    refine eventually_weaken _ _ _ _ ?_ (lift92 (we_same P { s with count := cnt } fr d1 cell1 cell2 b
      s.longcode (s.count cell1) ha1.mem ha1.rsp ha1.fix.bucket hnl hc12 hc2 hb hcb hnx (by omega)
      h81 h91 h101 hN1.r14 hdi1))
    rintro st ⟨hpc2, hm2', hdi2, h82, h112, hk2, hro2, hdf2⟩
    refine Or.inl ⟨hpc2, rfl, fr, ⟨hk2.v .rsp (by simp) ha1.rsp, hdf2.trans ha1.df, hro2.trans ha1.rom,
      hm2', ha1.fix⟩, hh, hmp, RegK.mapN hk2 (by simp) hN1, hm1, ?_, hdi2, h82, h112⟩
    refine ⟨hI.lab, hI.ptn, hI.last, hI.nc, ⟨fun j hj => ?_, fun j hj => ?_, hI.scr.workperm, ?_⟩,
      mash_lt _ _⟩
    · simp only [ncNext, mS, upd, Bool.false_eq_true, ↓reduceIte]
      split
      · constructor <;> omega
      · split
        · exact hnx
        · exact hcnt j hj
    · simp only [ncNext, mS, upd, Bool.false_eq_true, ↓reduceIte]
      split
      · constructor <;> omega
      · exact hI.scr.bucket j hj
    · have := mash_lt s.longcode (b + cell1)
      simp only [ncNext, mS, Bool.false_eq_true, ↓reduceIte]; omega
  · -- `.Lwe_diff`: the `cmov` loop `.Lwe_mm`, `.Ln_counted`, the split path
    subst hpc1
    refine eventually_trans _ _ _ _ (lift92 (we_diff t P { s with count := cnt } fr d1 cell1 b s.longcode
      (s.count cell1) ha1 hF (by omega) hcb (by omega) (by omega) hnx h81 h101 hN1.r14 hdi1)) ?_
    rintro ⟨d2, pc2⟩ ⟨hpc2, ha2, e82, h102, h112, hk2, hro2, hdf2⟩
    simp only at hpc2 ha2 e82 h102 h112 hk2 hro2 hdf2
    subst hpc2
    have hmo1 : (setF fr .lc (s.longcode : Int)) .mode = 3 := by
      rw [setF_ne _ _ (by decide)]; exact hm1
    have hN2 : MapN P sp s.ws (ncFr (setF fr .lc (s.longcode : Int)) cell1 (s.count cell1)) d2 :=
      (RegK.mapN hk2 (by simp) hN1).ncFr (by simp [ncFr, setF, hm1])
    have h82 : d2.regs.r8.toBitVec = BitVec.ofNat 64 i := by rw [e82]; exact hsi
    have h92 : d2.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := hk2.v .r9 (by simp) h91
    have hax2 : d2.regs.rax.toBitVec = BitVec.ofNat 64 c := hk2.v .rax (by simp) hax
    refine eventually_trans _ _ _ _ (lift92 (we_mm t P sp s _ cell1 cell2 (C, B, bmin, bmax) hF hsp hpair hw
      hz hc2 hI.lab (cell2 - i) i c cnt b b d2 rfl hi2 hcn ⟨by omega, by omega⟩ ⟨by omega, by omega⟩ hCI
      ha2 hN2 h82 h92 hax2 (by rw [h102, BitVec.ofInt_natCast]) (by rw [h112, BitVec.ofInt_natCast]))) ?_
    rintro ⟨d3, pc3⟩ ⟨hpc3, cnt3, bminI, bmaxI, hCI3, ha3, hN3, h93, h103, h113⟩
    simp only at hpc3 ha3 hN3 h93 h103 h113
    rw [jmp_we_cnt] at hpc3
    subst hpc3
    refine eventually_trans _ _ _ _ (lift54 (t7_end t P sp s _ cell1 cell2 _ cnt3 bminI bmaxI d3 hc12
      hCI3 ha3 hN3 h93 h103 h113)) ?_
    intro st hL
    exact eventually_weaken _ _ _ _ (fun st h => Or.inr (by rw [← hmo1]; exact h))
      (nc_cellL t P sp s (setF fr .lc (s.longcode : Int)) cell1 cell2 (s.count cell1) s1 bb C B bmin bmax
        hF ⟨by simp [setF], by rw [setF_ne _ _ (by decide)]; exact hh,
          by rw [setF_ne _ _ (by decide)]; exact hmp⟩ hI hc12 hc2 hnx hmem hcell hnc st hL)

set_option maxRecDepth 100000 in
theorem seg_weC : ∀ k, SegWEC k := by
  intro k
  induction k with
  | zero =>
    intro t P sp s fr d cell1 prev s' hF ha hh hmp hN hm1 hz hsp hI hdi hp hc1 h8 h11 h hfin
    refine eventually_trans _ _ _ _ (lift92 (we_headE P sp s fr d cell1 prev hF ha hN hI.ptn hI.last
      hI.scr.count hc1 hp h8 h11)) ?_
    rintro st (⟨hge, hpc, ha1, hN1, edi⟩ | ⟨hlt, -⟩ | ⟨hlt, -⟩)
    · simp only [ntCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ev_at hpc (we_fin P sp s fr st.data ha1 hh hmp hN1 hI (by rw [edi]; exact hdi))
    · simp [ntCellsE, hlt] at h
    · simp [ntCellsE, hlt] at h
  | succ k ih =>
    intro t P sp s fr d cell1 prev s' hF ha hh hmp hN hm1 hz hsp hI hdi hp hc1 h8 h11 h hfin
    refine eventually_trans _ _ _ _ (lift92 (we_headE P sp s fr d cell1 prev hF ha hN hI.ptn hI.last
      hI.scr.count hc1 hp h8 h11)) ?_
    rintro st (⟨hge, hpc, ha1, hN1, edi⟩ | ⟨hlt, hle, hpc, ha1, hN1, h81, h111, edi⟩ |
      ⟨hlt, hgt, hc1n, hpc, ha1, hN1, h81, h91, h101, h111, edi⟩)
    · simp only [ntCellsE, TP.par_n, hge, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact ev_at hpc (we_fin P sp s fr st.data ha1 hh hmp hN1 hI (by rw [edi]; exact hdi))
    · simp only [ntCellsE, TP.par_n, TP.par_level, hlt, ↓reduceIte] at h
      split at h
      · exact absurd h (by simp)
      rename_i hgt
      simp only [hle, ↓reduceIte] at h
      have hnx := hI.scr.count cell1 hlt
      refine ev_at hpc (ih t P sp _ fr st.data _ prev s' hF ha1 (by split <;> exact hh)
        (by split <;> exact hmp) (by split <;> exact hN1) hm1 (by split <;> exact hz) hsp ?_
        (by split <;> (rw [edi]; exact hdi)) hp (by have := hnx.2; omega)
        (by rw [h81, ofInt_toNat64 (by omega)]) h111 h hfin)
      split
      · exact hI
      · refine ⟨hI.lab, hI.ptn, hI.last, hI.nc, ⟨fun i hi => ?_, hI.scr.bucket, hI.scr.workperm,
          hI.scr.lc⟩, hI.lc⟩
        simp only [upd]; split
        · exact hnx
        · exact hI.scr.count i hi
    · simp only [ntCellsE, TP.par_n, TP.par_level, hlt, ↓reduceIte] at h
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
      have h91' : st.data.regs.r9.toBitVec = BitVec.ofNat 64 (s.count (cell1 + 1)).toNat := by
        rw [h91, ofInt_toNat64 (by omega)]
      have hc12 : cell1 < (s.count (cell1 + 1)).toNat := by omega
      have hc2 : (s.count (cell1 + 1)).toNat < P.n := by omega
      generalize (s.count (cell1 + 1)).toNat = cell2 at h h91' hc12 hc2
      have hnx := hI.scr.count cell1 hlt
      -- the continuation after the cell (both the same path and the split path)
      have cont : ∀ (s1 : St) (bb : Bool), ntCell P.par sp cell1 cell2 s = some (s1, bb) →
          ntCellsE P.par sp k (s.count cell1).toNat (ncNext P s1 bb cell1 cell2 (s.count cell1)).2
            (ncNext P s1 bb cell1 cell2 (s.count cell1)).1 = some s' →
          Eventually (step1 denseProg.toExecutable) (NcDone t P s') st := by
        intro s1 bb hcell h
        have hnc := ntCellsE_nc P.par sp k _ _ _ _ h
        refine ev_at hpc (eventually_trans _ _ _ _ (we_cell P sp s fr st.data cell1 cell2 s1 bb hF ha1 hh
          hmp hN1 hm1 hz hsp hI (by rw [edi]; exact hdi) hc12 hc2 h81 h91' h101 hcell
          (by have := hF.nlt; rw [ncNext_nc] at hnc; omega)) ?_)
        rintro st2 (⟨hpc2, hbb, fr2, ha2, hh2, hmp2, hN2, hmo2, hI2, hdi2, h82, h112⟩ | h2)
        · subst hbb
          exact ev_at hpc2 (ih t P sp _ fr2 st2.data _ _ s' hF ha2 hh2 hmp2 hN2 hmo2 (by rw [ncNext_ws, ntCell_ws hcell]; exact hz) hsp hI2 hdi2
            (by first | omega | (simp only [ncNext, Bool.false_eq_true, ↓reduceIte]; omega)) (by have := hnx.2; omega) (by rw [h82, ofInt_toNat64 (by omega)]) h112 h hfin)
        · refine nc_backW P sp _ _ _ _ st2 h2 ?_
          intro fr3 d3 ha3 hl3 hN3 hmo3 hI3 hp3 h83 h113
          exact segWE_of ih t P sp _ fr3 d3 _ _ s' hF ha3 hl3 hN3 hmo3 (by rw [ncNext_ws, ntCell_ws hcell]; exact hz) hsp hI3 hp3
            (by have := hnx.2; omega) (by rw [h83, ofInt_toNat64 (by omega)]) h113 h hfin
      split at h
      · exact absurd h (by simp)
      · rename_i s1 hcell
        exact cont s1 false hcell h
      · rename_i s1 hcell
        exact cont s1 true hcell h

/-- **`t3_we`'s walk** (`.Lwe_re` to `.Ln_done`, mode 1, every fuel). -/
theorem seg_we : ∀ k, SegWE k := fun k => segWE_of (seg_weC k)

end Track3.Refine.Nc
