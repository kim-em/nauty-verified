import Track4.Fn.T3Refine.NcSplitScan

/-!
# The group scan loop `.Ln_grp` (K5)

`nc_grp_body`: a nonempty group (393 to the head 387); `nc_grp_loop`: the loop from the head
`.Ln_grp` (387) to `.Ln_grouped` (433) computes the model's `scan`.
-/

namespace Track3.Refine.Nc

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The frame slots other than `l` are unchanged. -/
def FrK (l : List SF) (fr fr' : SF → Int) : Prop := ∀ f : SF, f ∉ l → fr' f = fr f

theorem FrK.trans {l : List SF} {a b c : SF → Int} (h1 : FrK l a b) (h2 : FrK l b c) :
    FrK l a c := fun f hf => (h2 f hf).trans (h1 f hf)

theorem FrK.mono {l l' : List SF} {a b : SF → Int} (h : FrK l a b) (hl : ∀ f ∈ l, f ∈ l') :
    FrK l' a b := fun f hf => h f fun h' => hf (hl f h')

theorem FrK.refl (l : List SF) (a : SF → Int) : FrK l a a := fun _ _ => rfl

theorem FrK.setF {l : List SF} {a : SF → Int} (f : SF) (hf : f ∈ l) (v : Int) :
    FrK l a (setF a f v) := fun x hx => Track4.NautyState.setF_ne _ _ (fun e => hx (e ▸ hf))

/-- The model state during the scan. -/
def scS (s : St) (sc : Scan) : St :=
  { s with bucket := sc.bucket, ptn := sc.ptn, active := sc.active, numcells := sc.numcells,
           hint := sc.hint, maxpos := sc.maxpos, longcode := sc.longcode }

/-- The frame after a nonempty group. -/
def grpFr' (fr : SF → Int) (lc i c1 b cell1 : Nat) : SF → Int :=
  if c1 ≠ cell1 ∧ b = 1 then setF (grpFr fr lc i c1 b) .hint c1 else grpFr fr lc i c1 b

/-- The state after a nonempty group's bucket store and active update. -/
def grpS0 (S : St) (i c1 cell1 : Nat) : St :=
  { S with bucket := upd S.bucket i c1,
           active := if c1 = cell1 then S.active else addElt S.active c1,
           numcells := if c1 = cell1 then S.numcells else S.numcells + 1 }

/-- The state after a nonempty group. -/
def grpS (P : TP) (S : St) (i c1 b cell1 cell2 : Nat) : St :=
  if c1 + b ≤ cell2 then { grpS0 S i c1 cell1 with ptn := upd S.ptn (c1 + b - 1) P.level }
  else grpS0 S i c1 cell1

/-- The scan's `numcells` only grows. -/
theorem scanStep_nc (level : Int) (cell1 cell2 i : Nat) (sc : Scan) :
    sc.numcells ≤ (scanStep level cell1 cell2 i sc).numcells := by
  by_cases hb : sc.bucket i = 0
  · simp [scanStep, hb]
  · rw [scanStep_eq _ _ _ _ _ hb]
    dsimp only
    split <;> omega

theorem scan_nc (level : Int) (cell1 cell2 : Nat) :
    ∀ k i (sc : Scan), sc.numcells ≤ (scan level cell1 cell2 k i sc).numcells
  | 0, _, _ => Int.le_refl _
  | k + 1, i, sc => Int.le_trans (scanStep_nc level cell1 cell2 i sc)
      (scan_nc level cell1 cell2 k (i + 1) _)

/-- `Body` sees only the arrays and `*numcells`. -/
theorem body_eq {P : TP} {s s' : St} {fr : SF → Int} (h1 : s'.lab = s.lab) (h2 : s'.ptn = s.ptn)
    (h3 : s'.numcells = s.numcells) (h4 : s'.count = s.count) (h5 : s'.active = s.active)
    (h6 : s'.ws = s.ws) (h7 : s'.workperm = s.workperm) (h8 : s'.bucket = s.bucket) :
    Body P s' fr = Body P s fr := by
  simp only [Body, itemsC, h1, h2, h3, h4, h5, h6, h7, h8]

/-- One nonempty step of the scan, with `c1`, `bucket[i]` as naturals. -/
theorem scanStep_nat (level : Int) (cell1 cell2 i c1 b : Nat) (sc : Scan)
    (hc : sc.c1 = (c1 : Int)) (hb : sc.bucket i = (b : Int)) (hb0 : b ≠ 0) :
    scanStep level cell1 cell2 i sc =
      { c1 := ((c1 + b : Nat) : Int)
        maxcell := if (b : Int) > sc.maxcell then (b : Int) else sc.maxcell
        bucket := upd sc.bucket i (c1 : Int)
        ptn := if c1 + b ≤ cell2 then upd sc.ptn (c1 + b - 1) level else sc.ptn
        active := if c1 = cell1 then sc.active else addElt sc.active c1
        numcells := if c1 = cell1 then sc.numcells else sc.numcells + 1
        hint := if c1 ≠ cell1 ∧ b = 1 then (c1 : Int) else sc.hint
        maxpos := if (b : Int) > sc.maxcell then (c1 : Int) else sc.maxpos
        longcode := mash sc.longcode (i + c1) } := by
  rw [scanStep_eq _ _ _ _ _ (by rw [hb]; exact_mod_cast hb0), hc, hb]
  have e1 : ((c1 : Int) + (b : Int) - 1).toNat = c1 + b - 1 := by omega
  have e2 : ((c1 : Int) + (b : Int) ≤ (cell2 : Int)) = (c1 + b ≤ cell2) := by
    apply propext; omega
  have e3 : ((c1 : Int) ≠ (cell1 : Int)) = (c1 ≠ cell1) := by
    apply propext; omega
  have e4 : ((b : Int) = 1) = (b = 1) := by apply propext; omega
  simp only [e1, e2, e3, e4, Int.toNat_natCast, Int.natCast_add]
  congr 1
  · by_cases h : c1 = cell1 <;> simp [h]
  · by_cases h : c1 = cell1 <;> simp [h]

/-- The machine at the scan's head `.Ln_grp` (387) with the scan state `sc` at index `i`. -/
structure GrpM (P : TP) (s0 : St) (cell1 cell2 bmax : Nat) (i : Nat) (sc : Scan)
    (fr : SF → Int) (d : MachineData) : Prop where
  mem : d.dmem =⋆ Body P (scS s0 sc) fr
  rsp : d.regs.rsp.toBitVec = P.r - 184#64
  lc : fr .lc = (sc.longcode : Int)
  hint : fr .hint = sc.hint
  maxpos : fr .maxpos = sc.maxpos
  maxcell : fr .maxcell = sc.maxcell
  cell1 : fr .cell1 = (cell1 : Int)
  pnc : fr .pnc = P.pnc.toInt
  ptn : fr .ptn = P.pp.toInt
  lev : fr .lev = (P.level : Int)
  r8 : d.regs.r8.toBitVec = BitVec.ofNat 64 sc.c1.toNat
  r9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2
  r10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i
  r11 : d.regs.r11.toBitVec = BitVec.ofNat 64 bmax
  rdi : d.regs.rdi.toBitVec = P.pB

/-- The registers the scan writes. -/
abbrev grpRegs : List Reg64 := [.rax, .rcx, .rdx, .rsi, .r8, .r10]

/-- The frame slots the scan writes. -/
abbrev grpSl : List SF := [.lc, .hint, .maxpos, .maxcell]

theorem grpFr'_k (fr : SF → Int) (lc i c1 b cell1 : Nat) : FrK grpSl fr (grpFr' fr lc i c1 b cell1) := by
  intro f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false, not_or] at hf
  obtain ⟨h1, h2, h3, h4⟩ := hf
  simp only [grpFr', grpFr]
  repeat' split
  all_goals simp [setF, h1, h2, h3, h4]

variable [WellFormedLayout t3Prog]

set_option maxHeartbeats 4000000 in
/-- A nonempty group: from 393 to the head 387. -/
theorem nc_grp_body (P : TP) (S : St) (fr : SF → Int) (d : MachineData) (i c1 b lc cell1 cell2 : Nat)
    (Q : MachineState → Prop)
    (hm : d.dmem =⋆ Body P S fr) (hrsp : d.regs.rsp.toBitVec = P.r - 184#64)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hlv : P.level < 2147483648)
    (hi : i ≤ P.n + 1) (hcb : c1 + b ≤ cell2 + 1) (hb1 : 1 ≤ b) (hc2 : cell2 < P.n)
    (hcell1 : cell1 < P.n)
    (hlc : fr .lc = (lc : Int)) (hlc2 : lc < 2147483648)
    (hmc : -1 ≤ fr .maxcell ∧ fr .maxcell < 1073741824)
    (hcl : fr .cell1 = (cell1 : Int)) (hpnc : fr .pnc = P.pnc.toInt)
    (hptn : fr .ptn = P.pp.toInt) (hlev : fr .lev = (P.level : Int))
    (hnc : 0 ≤ S.numcells ∧ (c1 ≠ cell1 → S.numcells + 1 < 2147483648))
    (hr8 : d.regs.r8.toBitVec = BitVec.ofNat 64 c1) (hr9 : d.regs.r9.toBitVec = BitVec.ofNat 64 cell2)
    (hr10 : d.regs.r10.toBitVec = BitVec.ofNat 64 i) (hrdi : d.regs.rdi.toBitVec = P.pB)
    (hrax : d.regs.rax.toBitVec = BitVec.ofNat 64 b)
    (hk : ∀ d' : MachineData, d'.rom = d.rom → d'.df = d.df →
      RegK [.rcx, .rdx, .rsi, .r8, .r10] d d' →
      d'.regs.r8.toBitVec = BitVec.ofNat 64 (c1 + b) →
      d'.regs.r10.toBitVec = BitVec.ofNat 64 (i + 1) →
      (d'.dmem =⋆ Body P (grpS P S i c1 b cell1 cell2) (grpFr' fr lc i c1 b cell1)) →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 439⟩) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 445⟩ := by
  have hk' := Wrap.mk hk
  clear hk
  refine nc_grp_mash P S fr d i c1 b lc Q hm hrsp hnlt hi (by omega) (by omega) hlc hlc2 hmc
    hr10 hr8 hrax hrdi ?_
  intro d1 hro1 hdf1 hreg1 hm1
  have g1 : ∀ {r : Reg64}, r ∉ [Reg64.rcx, .rdx] → d1.regs.get64 r = d.regs.get64 r :=
    fun h => hreg1 _ h
  have hrsp1 : d1.regs.rsp.toBitVec = P.r - 184#64 := by
    have := g1 (r := .rsp) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrsp
  have h8 : d1.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by
    have := g1 (r := .r8) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr8
  have hax : d1.regs.rax.toBitVec = BitVec.ofNat 64 b := by
    have := g1 (r := .rax) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrax
  have h9 : d1.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := by
    have := g1 (r := .r9) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr9
  have h10 : d1.regs.r10.toBitVec = BitVec.ofNat 64 i := by
    have := g1 (r := .r10) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr10
  have hF : ∀ f : SF, f ≠ .lc → f ≠ .maxcell → f ≠ .maxpos → grpFr fr lc i c1 b f = fr f := by
    intro f h1 h2 h3
    simp only [grpFr]
    split <;> simp [setF, h1, h2, h3]
  have hb1' := hF .cell1 (by decide) (by decide) (by decide)
  have hp1 := hF .pnc (by decide) (by decide) (by decide)
  have hq1 := hF .ptn (by decide) (by decide) (by decide)
  have hv1 := hF .lev (by decide) (by decide) (by decide)
  -- the tail from `.Ln_g2`
  have tail : ∀ (S2 : St) (fr2 : SF → Int) (d2 : MachineData), (d2.dmem =⋆ Body P S2 fr2) →
      d2.rom = d.rom → d2.df = d.df → RegK [.rcx, .rdx, .rsi] d d2 →
      fr2 .ptn = P.pp.toInt → fr2 .lev = (P.level : Int) →
      S2 = grpS0 S i c1 cell1 →
      fr2 = grpFr' fr lc i c1 b cell1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d2, tA 473⟩ := by
    intro S2 fr2 d2 hm2 hro2 hdf2 hreg2 hq2 hv2 hS2 hfr2
    have g2 : ∀ {r : Reg64}, r ∉ [Reg64.rcx, .rdx, .rsi] → d2.regs.get64 r = d.regs.get64 r :=
      fun h => hreg2 _ h
    have hrsp2 : d2.regs.rsp.toBitVec = P.r - 184#64 := by
      have := g2 (r := .rsp) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrsp
    have h8' : d2.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by
      have := g2 (r := .r8) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr8
    have hax' : d2.regs.rax.toBitVec = BitVec.ofNat 64 b := by
      have := g2 (r := .rax) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hrax
    have h9' : d2.regs.r9.toBitVec = BitVec.ofNat 64 cell2 := by
      have := g2 (r := .r9) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr9
    have h10' : d2.regs.r10.toBitVec = BitVec.ofNat 64 i := by
      have := g2 (r := .r10) (by simp); simp only [Reg64s.get64] at this; rw [this]; exact hr10
    refine nc_grp_end P S2 fr2 d2 i c1 b cell2 Q hm2 hrsp2 hnlt (by omega) hb1 hc2 hi hlv hq2 hv2
      h8' hax' h9' h10' ?_
    intro d3 hro3 hdf3 hreg3 h83 h103 hm3
    refine hk'.out d3 (hro3.trans hro2) (hdf3.trans hdf2) (RegK.trans (hreg2.mono (by simp)) hreg3)
      h83 h103 ?_
    subst hS2 hfr2
    exact hm3
  refine nc_grp_act P _ _ d1 c1 cell1 b Q hm1 hrsp1 hnlt hnM (by omega) hcell1
    (by rw [hb1']; exact hcl) (by rw [hp1]; exact hpnc) hnc (by omega) h8 hax ?_
  intro d2 hro2 hdf2 hreg2
  have hreg : RegK [.rcx, .rdx, .rsi] d d2 := RegK.trans (hreg1.mono (by simp)) hreg2
  refine ⟨fun he hm2 => ?_, fun he hm2 => ?_⟩
  · refine tail _ _ d2 (hm2 ▸ hm1) (hro2.trans hro1) (hdf2.trans hdf1) hreg (hq1.trans hptn) (hv1.trans hlev) ?_ ?_
    · simp only [grpS0, he, ite_true]
    · simp only [grpFr', he, ne_eq, not_true_eq_false, false_and, ite_false]
  · refine tail _ _ d2 hm2 (hro2.trans hro1) (hdf2.trans hdf1) hreg ?_ ?_ ?_ ?_
    · split <;> simp [setF, hq1, hptn]
    · split <;> simp [setF, hv1, hlev]
    · simp only [grpS0, he, ite_false]
    · simp only [grpFr']
      by_cases h1 : b = 1
      · simp [he, h1]
      · simp [he, h1]

set_option maxHeartbeats 4000000 in
/-- **The group scan loop** from its head (387) at index `i` to `.Ln_grouped` (433). -/
theorem nc_grp_loop (P : TP) (s0 : St) (cnt : Nat → Int) (cell1 cell2 bmin bmax : Nat)
    (Q : MachineState → Prop)
    (hnlt : P.n < 1073741824) (hnM : P.n ≤ 64 * P.M) (hlv : P.level < 2147483648)
    (hc12 : cell1 ≤ cell2) (hc2 : cell2 < P.n) (hbmax : bmax ≤ P.n + 1) :
    ∀ k i (sc : Scan) (fr : SF → Int) (d : MachineData), bmax + 1 - i = k → bmin ≤ i →
      i ≤ bmax + 1 → GrpM P s0 cell1 cell2 bmax i sc fr d →
      ScanInv P.n P.level cnt cell1 cell2 bmin bmax i sc → 0 ≤ sc.numcells →
      (scan P.level cell1 cell2 k i sc).numcells < 2147483648 →
      (∀ (fr' : SF → Int) (d' : MachineData),
        GrpM P s0 cell1 cell2 bmax (bmax + 1) (scan P.level cell1 cell2 k i sc) fr' d' →
        FrK grpSl fr fr' → RegK grpRegs d d' → d'.rom = d.rom → d'.df = d.df →
        Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA 485⟩) →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 439⟩
  | 0, i, sc, fr, d, hk0, hlo, hi, hM, hI, hn0, hnF, hk => by
    have hi' : i = bmax + 1 := by omega
    subst hi'
    refine nc_grp_head P (scS s0 sc) fr d (bmax + 1) bmax 0 Q hM.mem hnlt hbmax
      (fun h => absurd h (by omega)) (by omega) hM.r10 hM.r11 hM.rdi (by omega) ?_
    intro d' hro hdf hdm hreg
    refine ⟨fun _ h10 => ?_, fun h => absurd h (by omega), fun h => absurd h (by omega)⟩
    refine hk fr d' ⟨hdm ▸ hM.mem, hreg.v .rsp (by simp) hM.rsp, hM.lc, hM.hint, hM.maxpos,
      hM.maxcell, hM.cell1, hM.pnc, hM.ptn, hM.lev, hreg.v .r8 (by simp) hM.r8,
      hreg.v .r9 (by simp) hM.r9, h10, hreg.v .r11 (by simp) hM.r11, hreg.v .rdi (by simp) hM.rdi⟩
      (FrK.refl _ _) (hreg.mono (by simp)) hro hdf
  | k + 1, i, sc, fr, d, hk0, hlo, hi, hM, hI, hn0, hnF, hk => by
    have hib : i ≤ bmax := by omega
    obtain ⟨hbN, hNle, hpos⟩ := hI.visit hib
    have hc1lo := hI.c1_lo
    have hsum := hI.c1_sum
    have hG := G_step (cnt := cnt) (cell1 := cell1) (cell2 := cell2) i
    generalize hNd : N cnt cell1 cell2 i = b at hbN hNle hpos hG
    obtain ⟨c1, hc1⟩ : ∃ c1 : Nat, sc.c1 = (c1 : Int) := ⟨sc.c1.toNat, by omega⟩
    have hIs := hI.step hlo hib
    have hnF' : (scan P.level cell1 cell2 k (i + 1) (scanStep P.level cell1 cell2 i sc)).numcells
        < 2147483648 := hnF
    refine nc_grp_head P (scS s0 sc) fr d i bmax b Q hM.mem hnlt hbmax (fun _ => hbN)
      (by omega) hM.r10 hM.r11 hM.rdi (by omega) ?_
    intro d1 hro1 hdf1 hdm1 hreg1
    refine ⟨fun h => absurd h (by omega), fun _ hb0 h10 => ?_, fun _ hb0 h10 hax => ?_⟩
    · -- an empty group
      have e : scanStep P.level cell1 cell2 i sc = sc := by
        simp [scanStep, hbN, hb0]
      rw [e] at hIs hnF'
      refine nc_grp_loop P s0 cnt cell1 cell2 bmin bmax Q hnlt hnM hlv hc12 hc2 hbmax k (i + 1) sc fr
        d1 (by omega) (by omega) (by omega) ⟨hdm1 ▸ hM.mem, hreg1.v .rsp (by simp) hM.rsp, hM.lc,
          hM.hint, hM.maxpos, hM.maxcell, hM.cell1, hM.pnc, hM.ptn, hM.lev,
          hreg1.v .r8 (by simp) hM.r8, hreg1.v .r9 (by simp) hM.r9, h10,
          hreg1.v .r11 (by simp) hM.r11, hreg1.v .rdi (by simp) hM.rdi⟩ hIs hn0 hnF' ?_
      intro fr' d' hM' hfr hreg hro hdf
      have e2 : scan P.level cell1 cell2 (k + 1) i sc = scan P.level cell1 cell2 k (i + 1) sc := by
        show scan P.level cell1 cell2 k (i + 1) (scanStep P.level cell1 cell2 i sc) = _
        rw [e]
      rw [e2] at hk
      exact hk fr' d' hM' hfr (RegK.trans (hreg1.mono (by simp)) hreg) (hro.trans hro1)
        (hdf.trans hdf1)
    · -- a nonempty group
      obtain ⟨hp1, hp2⟩ := hpos (by omega)
      have hmc0 : -1 ≤ sc.maxcell ∧ sc.maxcell < 1073741824 := by
        rcases hI.max with ⟨-, h⟩ | ⟨h1, h2, -⟩ <;> omega
      have hstep := scanStep_nat P.level cell1 cell2 i c1 b sc hc1 hbN hb0
      have hncs := scan_nc P.level cell1 cell2 k (i + 1) (scanStep P.level cell1 cell2 i sc)
      rw [hstep] at hncs hnF'
      have hnc : 0 ≤ (scS s0 sc).numcells ∧ (c1 ≠ cell1 → (scS s0 sc).numcells + 1 < 2147483648) := by
        refine ⟨hn0, fun hne => ?_⟩
        dsimp only at hncs
        simp only [hne, ite_false] at hncs hnF'
        show sc.numcells + 1 < 2147483648
        omega
      have h8 : d1.regs.r8.toBitVec = BitVec.ofNat 64 c1 := by
        have := hreg1.v .r8 (by simp) hM.r8; rw [hc1, Int.toNat_natCast] at this; exact this
      refine nc_grp_body P (scS s0 sc) fr d1 i c1 b sc.longcode cell1 cell2 Q (hdm1 ▸ hM.mem)
        (hreg1.v .rsp (by simp) hM.rsp) hnlt hnM hlv (by omega) (by omega) (by omega) hc2 (by omega)
        hM.lc (by have := hI.code; omega) (by rw [hM.maxcell]; exact hmc0) hM.cell1 hM.pnc hM.ptn
        hM.lev hnc h8 (hreg1.v .r9 (by simp) hM.r9) h10 (hreg1.v .rdi (by simp) hM.rdi) hax ?_
      intro d2 hro2 hdf2 hreg2 h82 h102 hm2
      have hIs' := hIs
      rw [hstep] at hIs'
      have hfk := grpFr'_k fr sc.longcode i c1 b cell1
      have hmem : d2.dmem =⋆ Body P (scS s0 (scanStep P.level cell1 cell2 i sc))
          (grpFr' fr sc.longcode i c1 b cell1) := by
        rw [body_eq (s := grpS P (scS s0 sc) i c1 b cell1 cell2)] <;>
          first | exact hm2 | (rw [hstep]; by_cases h1 : c1 + b ≤ cell2 <;>
            simp only [scS, grpS, grpS0, h1, ite_true, ite_false])
      have hmcF : fr .maxcell = sc.maxcell := hM.maxcell
      refine nc_grp_loop P s0 cnt cell1 cell2 bmin bmax Q hnlt hnM hlv hc12 hc2 hbmax k (i + 1)
        (scanStep P.level cell1 cell2 i sc) (grpFr' fr sc.longcode i c1 b cell1) d2 (by omega)
        (by omega) (by omega) ⟨hmem, hreg2.v .rsp (by simp) (hreg1.v .rsp (by simp) hM.rsp),
          ?_, ?_, ?_, ?_, (hfk .cell1 (by simp)).trans hM.cell1, (hfk .pnc (by simp)).trans hM.pnc,
          (hfk .ptn (by simp)).trans hM.ptn, (hfk .lev (by simp)).trans hM.lev, ?_,
          hreg2.v .r9 (by simp) (hreg1.v .r9 (by simp) hM.r9), h102,
          hreg2.v .r11 (by simp) (hreg1.v .r11 (by simp) hM.r11),
          hreg2.v .rdi (by simp) (hreg1.v .rdi (by simp) hM.rdi)⟩ hIs ?_ hnF ?_
      · rw [hstep]; simp only [grpFr', grpFr]; repeat' split
        all_goals simp [setF]
      · rw [hstep]; simp only [grpFr', grpFr]
        by_cases h1 : c1 ≠ cell1 ∧ b = 1
        · simp [h1, setF]
        · simp only [h1, ite_false]; split <;> simp [setF, hM.hint]
      · rw [hstep]; simp only [grpFr', grpFr]
        by_cases h1 : (b : Int) > fr .maxcell
        · have h1' : (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_true]; split <;> simp [setF]
        · have h1' : ¬ (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_false]; split <;> simp [setF, hM.maxpos]
      · rw [hstep]; simp only [grpFr', grpFr]
        by_cases h1 : (b : Int) > fr .maxcell
        · have h1' : (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_true]; split <;> simp [setF]
        · have h1' : ¬ (b : Int) > sc.maxcell := hmcF ▸ h1
          simp only [h1, h1', ite_false]; split <;> simp [setF, hmcF]
      · rw [hstep, Int.toNat_natCast]; exact h82
      · exact Int.le_trans hn0 (scanStep_nc _ _ _ _ _)
      · intro fr' d' hM' hfr hreg hro hdf
        exact hk fr' d' hM' (hfk.trans hfr)
          (RegK.trans (hreg1.mono (by simp)) (RegK.trans (hreg2.mono (by simp)) hreg))
          (hro.trans (hro2.trans hro1)) (hdf.trans (hdf2.trans hdf1))

end Track3.Refine.Nc
