import Track4.Fn.T3Refine.TrivPart
import Track4.Fn.T3Refine.TrivSplit
import Track4.Fn.T3Refine.TrivLink
import Track4.Fn.T3Refine.TrivInv

/-!
# The trivial pass: one nonsingleton cell, `.Lt_split` to `.Lt_cell` (model `split`, `trivSplit`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

/-- The list update of `.Lt_link`. -/
def tvLinkS (s : St) (cell1 c1 : Nat) (next : Int) : St :=
  { s with count := upd (upd s.count c1 next) cell1 (c1 : Int) }

variable [WellFormedLayout t3Prog]

/-- `.Lt_addc1` to `.Lt_cell`: `ADDELEMENT(active, c1)`, the hint, the link. -/
theorem t_add_c1 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n) (c1 : Nat) (hc1' : c1 < P.n)
    (hnext : I32 next) (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hEnd : THide (∀ (fr' : SF → Int) (d' : MachineData),
      TvB t P v (tvLinkS (tvAddS s c1 (c1 : Int) (cell2 : Int)) cell1 c1 next) fr' d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next → d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 199⟩ := by
  refine tq_act3 t P v s fr cell1 cell2 next d hF.nlt c1 hc1' hc hrsi
    (THide.mk fun d1 hcx e1 _ hrbx hrax => ?_)
  refine tq_or2 t P v s fr cell1 cell2 next d1 hF hc2 c1 hc1' hcx (by rw [e1]; exact hrsi) hrbx
    hrax (THide.mk fun fr' d2 hcy e3 => ?_)
  refine tq_link t P v _ fr' cell1 cell2 next d2 hF.nlt hc1 c1 hc1' hnext hcy
    (by rw [e3, e1]; exact hrsi) (THide.mk fun d3 hcz e4 => ?_)
  refine tq_next t P v _ fr' d3 hcz.b (THide.mk fun d4 hb4 e5 e6 => ?_)
  exact hEnd.out fr' d4 hb4 (by rw [e5]; exact hcz.r10) (by rw [e6]; exact e4)

/-- `ADDELEMENT(active, cell1)`, the hint, the link, to `.Lt_cell`. -/
theorem t_add_cell1 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hc1 : cell1 < P.n) (c1 c2 : Nat) (hc1' : c1 < P.n) (hc2' : c2 < P.n)
    (hnext : I32 next) (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hEnd : THide (∀ (fr' : SF → Int) (d' : MachineData),
      TvB t P v (tvLinkS (tvAddS s cell1 (c2 : Int) (cell1 : Int)) cell1 c1 next) fr' d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next → d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 187⟩ := by
  refine tq_act2 t P v s fr cell1 cell2 next d hF.nlt cell1 hc1 hc hc.r8
    (THide.mk fun d1 hcx e1 e2 hrbx hrax => ?_)
  refine tq_or1 t P v s fr cell1 cell2 next d1 hF hc1 c2 hc2' hcx (by rw [e2]; exact hrdx) hrbx
    hrax (THide.mk fun fr' d2 hcy e3 => ?_)
  refine tq_link t P v _ fr' cell1 cell2 next d2 hF.nlt hc1 c1 hc1' hnext hcy
    (by rw [e3, e1]; exact hrsi) (THide.mk fun d3 hcz e4 => ?_)
  refine tq_next t P v _ fr' d3 hcz.b (THide.mk fun d4 hb4 e5 e6 => ?_)
  exact hEnd.out fr' d4 hb4 (by rw [e5]; exact hcz.r10) (by rw [e6]; exact e4)

end Track3.Refine

namespace Track3.Refine

theorem tinv_lab {P : TP} {s : St} (hs : TvInv P s) {lab : Nat → Int} (hl : TvLabOk P lab) :
    TvInv P { s with lab := lab } :=
  ⟨hl, hs.ptn, hs.last, hs.nc, ⟨hs.scr.count, hs.scr.bucket, hs.scr.workperm, hs.scr.lc⟩⟩

theorem tinv_link {P : TP} (hn : P.n < 1073741824) (hlev : P.level < 2147483648) {s : St} (hs : TvInv P s)
    (a : Nat) (x y : Int) {cell1 c1 c2 : Nat} {next : Int} (hc1 : c1 < P.n) (hcell : cell1 < P.n)
    (hnext : I32 next) : TvInv P (tvLinkS (tvAddS (tvBumpS P s c2) a x y) cell1 c1 next) where
  lab := hs.lab
  ptn i hi := by
    simp only [tvLinkS, tvAddS, tvBumpS, upd]
    split
    · exact ⟨by omega, by omega⟩
    · exact hs.ptn i hi
  last := by
    simp only [tvLinkS, tvAddS, tvBumpS, upd]
    split
    · exact Int.le_refl _
    · exact hs.last
  nc := by simp only [tvLinkS, tvAddS, tvBumpS]; have := hs.nc; omega
  scr := by
    refine ⟨fun i hi => ?_, hs.scr.bucket, hs.scr.workperm, ?_⟩
    · simp only [tvLinkS, tvAddS, tvBumpS, upd]
      split
      · exact ⟨by omega, by omega⟩
      · split
        · exact hnext
        · exact hs.scr.count i hi
    · simp only [tvLinkS, tvAddS, tvBumpS]; have := tv_mash_lt s.longcode c2; omega

end Track3.Refine

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3Prog]

/-- **A nonsingleton cell** `[cell1, cell2]`, from `.Lt_split`'s second instruction (`c1`, `c2`
set) to `.Lt_cell` with `trivSplit`'s state and `prev`. -/
theorem t_splitcell (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hv : v < P.n) (hc12 : cell1 ≤ cell2) (hc2 : cell2 < P.n) (hnext : I32 next)
    (hinv : TvInv P s) (lab : Nat → Int) (c1 c2 : Int)
    (hsp : split P.par v (cell2 + 1 - cell1) s.lab cell1 cell2 = some (lab, c1, c2))
    (hfin : (trivSplit P.par cell1 cell2 next c1 c2 { s with lab := lab }).1.numcells < 2147483648)
    (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 cell1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofInt 64 (cell2 : Int))
    (hEnd : THide (TvInv P (trivSplit P.par cell1 cell2 next c1 c2 { s with lab := lab }).1 →
      (trivSplit P.par cell1 cell2 next c1 c2 { s with lab := lab }).2 < P.n →
      ∀ (fr' : SF → Int) (d' : MachineData),
      TvB t P v (trivSplit P.par cell1 cell2 next c1 c2 { s with lab := lab }).1 fr' d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next →
      d'.regs.r11.toBitVec =
        BitVec.ofNat 64 (trivSplit P.par cell1 cell2 next c1 c2 { s with lab := lab }).2 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 137⟩ := by
  have hn := hF.nlt
  have hc1n : cell1 < P.n := by omega
  refine t_part t P v fr cell1 cell2 next hF hv hc2 lab c1 c2 s
    (THide.mk fun d1 hc1x e1 e2 heq hlo hhi hlab => ?_) (cell2 + 1 - cell1) s.lab cell1
    (cell2 : Int) d hc hrsi hrdx (Nat.le_refl _) (by omega) (Int.le_refl _) hinv.lab hsp
  refine tq_cond t P v _ fr cell1 cell2 next d1 hn hc1n hc2 c1 c2 ⟨by omega, by omega⟩
    ⟨by omega, by omega⟩ hc1x e1 e2 (THide.mk fun hno d2 hc2x e3 => ?_)
    (THide.mk fun hyes d2 hc2x e3 e4 => ?_)
  · have hr : trivSplit P.par cell1 cell2 next c1 c2 { s with lab := lab } =
        ({ s with lab := lab }, cell1) := by
      rw [trivSplit, if_neg hno]
    rw [hr] at hEnd
    refine tq_next t P v _ fr d2 hc2x.b (THide.mk fun d3 hb3 e5 e6 => ?_)
    exact hEnd.out (tinv_lab hinv hlab) hc1n fr d3 hb3 (by rw [e5]; exact hc2x.r10)
      (by rw [e6]; exact e3)
  · obtain ⟨c2n, rfl⟩ : ∃ k : Nat, c2 = k := ⟨c2.toNat, by omega⟩
    obtain ⟨c1n, rfl⟩ : ∃ k : Nat, c1 = k := ⟨c1.toNat, by omega⟩
    have hc1' : c1n < P.n := by omega
    have hc2' : c2n < P.n := by omega
    have hnc := tv_trivSplit_nc_pos P.par cell1 cell2 next _ _ { s with lab := lab } hyes
    have hs1 : TvInv P { s with lab := lab } := tinv_lab hinv hlab
    have erdx : d2.regs.rdx.toBitVec = BitVec.ofNat 64 c2n := by
      rw [e4, e2, BitVec.ofInt_natCast]
    have ersi : d2.regs.rsi.toBitVec = BitVec.ofNat 64 c1n := by
      rw [e3, e1, BitVec.ofInt_natCast]
    refine tq_bump t P v { s with lab := lab } fr cell1 cell2 next d2 hn hF.levlt c2n hc2'
      hs1.scr.lc ⟨hs1.nc, by have h := hfin; rw [hnc] at h; exact h⟩ hc2x erdx (THide.mk fun d3 hc3 e5 e6 => ?_)
    refine tq_act1 t P v _ _ cell1 cell2 next d3 hn cell1 hc1n hc3 hc3.r8
      (THide.mk fun d4 hc4 e7 e8 hrbx hrax => ?_)
    refine tq_test t P v _ _ cell1 cell2 next d4 hF hc1n hc4 hrbx hrax
      (THide.mk fun hact d5 hc5 e9 e10 => ?_) (THide.mk fun hact d5 hc5 e9 e10 => ?_)
    · have hr : trivSplit P.par cell1 cell2 next c1n c2n { s with lab := lab } =
          (tvLinkS (tvAddS (tvBumpS P { s with lab := lab } c2n) c1n (c1n : Int) (cell2 : Int)) cell1 c1n
            next, c1n) := by
        have hact' : isElt s.active cell1 = true := hact
        simp only [trivSplit, if_pos hyes, Int.toNat_natCast, hact', true_or, ↓reduceIte]
        rfl
      rw [hr] at hEnd
      exact t_add_c1 t P v _ _ cell1 cell2 next d5 hF hc1n hc2 c1n hc1' hnext hc5
        (by rw [e9, e7, e5]; exact ersi)
        (THide.mk fun fr' d6 hb6 e11 e12 =>
          hEnd.out (tinv_link hn hF.levlt hs1 _ _ _ hc1' hc1n hnext) hc1' fr' d6 hb6 e11 e12)
    · have hact' : isElt s.active cell1 = false := hact
      refine tq_size t P v _ _ cell1 cell2 next d5 hn hc1n hc2 c1n c2n (by omega) (by omega) hc5
        (by rw [e9, e7, e5]; exact ersi) (by rw [e10, e8, e6]; exact erdx)
        (THide.mk fun hge d6 hc6 e11 e12 => ?_) (THide.mk fun hge d6 hc6 e11 e12 => ?_)
      · have hr : trivSplit P.par cell1 cell2 next c1n c2n { s with lab := lab } =
            (tvLinkS (tvAddS (tvBumpS P { s with lab := lab } c2n) c1n (c1n : Int) (cell2 : Int)) cell1
              c1n next, c1n) := by
          simp only [trivSplit, if_pos hyes, Int.toNat_natCast, hact', hge, or_true, ↓reduceIte]
          rfl
        rw [hr] at hEnd
        exact t_add_c1 t P v _ _ cell1 cell2 next d6 hF hc1n hc2 c1n hc1' hnext hc6
          (by rw [e11, e9, e7, e5]; exact ersi)
          (THide.mk fun fr' d7 hb7 e13 e14 =>
            hEnd.out (tinv_link hn hF.levlt hs1 _ _ _ hc1' hc1n hnext) hc1' fr' d7 hb7 e13 e14)
      · have hr : trivSplit P.par cell1 cell2 next c1n c2n { s with lab := lab } =
            (tvLinkS (tvAddS (tvBumpS P { s with lab := lab } c2n) cell1 (c2n : Int) (cell1 : Int)) cell1
              c1n next, c1n) := by
          simp only [trivSplit, if_pos hyes, Int.toNat_natCast, hact', hge, Bool.false_eq_true,
            false_or, ↓reduceIte]
          rfl
        rw [hr] at hEnd
        exact t_add_cell1 t P v _ _ cell1 cell2 next d6 hF hc1n c1n c2n hc1' hc2' hnext hc6
          (by rw [e11, e9, e7, e5]; exact ersi) (by rw [e12, e10, e8, e6]; exact erdx)
          (THide.mk fun fr' d7 hb7 e13 e14 =>
            hEnd.out (tinv_link hn hF.levlt hs1 _ _ _ hc1' hc1n hnext) hc1' fr' d7 hb7 e13 e14)

end Track3.Refine
