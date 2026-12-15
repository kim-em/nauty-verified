import Track4.Fn.T3Refine.TrivPart
import Track4.Fn.T3Refine.TrivSplit
import Track4.Fn.T3Refine.TrivLink
import Track4.Fn.T3Refine.TrivInv

/-!
# The trivial pass: one nonsingleton cell, `.Lt_part` to `.Lt_cell` (model `split`, `trivSplitE`)
-/

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open Std.ExtHashMap
open Track4 (cell cellAddr CellsAt)
open Track4.NautyState (Region setF sepList)

variable [WellFormedLayout t3Prog]

/-- `.Lt_addc1` to `.Lt_cell`: `ADDELEMENT(active, c1)`, the hint, the link (CT3). -/
theorem t_add_c1 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n) (c1 c2 : Nat) (hc1' : c1 < P.n)
    (hc2' : c2 < P.n) (hle1 : cell1 ≤ c2) (hle2 : c1 ≤ cell2)
    (hnext : I32 next) (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hEnd : THide (∀ (fr' : SF → Int) (d' : MachineData),
      TvB t P v (tvLinkSE (tvAddS s c1 (c1 : Int) (cell2 : Int)) cell1 cell2 c1 c2 next) fr' d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next → d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 196⟩ := by
  refine tq_act3 t P v s fr cell1 cell2 next d hF.nlt c1 hc1' hc hrsi
    (THide.mk fun d1 hcx e1 e2 hrbx hrax => ?_)
  refine tq_or2 t P v s fr cell1 cell2 next d1 hF hc2 c1 hc1' hcx (by rw [e1]; exact hrsi) hrbx
    hrax (THide.mk fun fr' d2 hcy e3 e4 => ?_)
  refine tq_linkE t P v _ fr' cell1 cell2 next d2 hF.nlt hc1 hc2 c1 c2 hc1' hc2' hle1 hle2 hnext
    hcy (by rw [e3, e1]; exact hrsi) (by rw [e4, e2]; exact hrdx) (THide.mk fun d3 hcz e5 => ?_)
  refine tq_next t P v _ fr' d3 hcz.b (THide.mk fun d4 hb4 e6 e7 => ?_)
  exact hEnd.out fr' d4 hb4 (by rw [e6]; exact hcz.r10) (by rw [e7]; exact e5)

/-- `ADDELEMENT(active, cell1)`, the hint, the link, to `.Lt_cell` (CT3). -/
theorem t_add_cell1 (t : MachineData) (P : TP) (v : Nat) (s : St) (fr : SF → Int)
    (cell1 cell2 : Nat) (next : Int) (d : MachineData) {Q : MachineState → Prop}
    (hF : Fx P) (hc1 : cell1 < P.n) (hc2 : cell2 < P.n) (c1 c2 : Nat) (hc1' : c1 < P.n)
    (hc2' : c2 < P.n) (hle1 : cell1 ≤ c2) (hle2 : c1 ≤ cell2)
    (hnext : I32 next) (hc : TvC t P v s fr cell1 cell2 next d)
    (hrsi : d.regs.rsi.toBitVec = BitVec.ofNat 64 c1)
    (hrdx : d.regs.rdx.toBitVec = BitVec.ofNat 64 c2)
    (hEnd : THide (∀ (fr' : SF → Int) (d' : MachineData),
      TvB t P v (tvLinkSE (tvAddS s cell1 (c2 : Int) (cell1 : Int)) cell1 cell2 c1 c2 next) fr' d' →
      d'.regs.r8.toBitVec = BitVec.ofInt 64 next → d'.regs.r11.toBitVec = BitVec.ofNat 64 c1 →
      Eventually (step1 t3Prog.toExecutable) Q ⟨d', tA kTCell⟩)) :
    Eventually (step1 t3Prog.toExecutable) Q ⟨d, tA 184⟩ := by
  refine tq_act2 t P v s fr cell1 cell2 next d hF.nlt cell1 hc1 hc hc.r8
    (THide.mk fun d1 hcx e1 e2 hrbx hrax => ?_)
  refine tq_or1 t P v s fr cell1 cell2 next d1 hF hc1 c2 hc2' hcx (by rw [e2]; exact hrdx) hrbx
    hrax (THide.mk fun fr' d2 hcy e3 e4 => ?_)
  refine tq_linkE t P v _ fr' cell1 cell2 next d2 hF.nlt hc1 hc2 c1 c2 hc1' hc2' hle1 hle2 hnext
    hcy (by rw [e3, e1]; exact hrsi) (by rw [e4, e2]; exact hrdx) (THide.mk fun d3 hcz e5 => ?_)
  refine tq_next t P v _ fr' d3 hcz.b (THide.mk fun d4 hb4 e6 e7 => ?_)
  exact hEnd.out fr' d4 hb4 (by rw [e6]; exact hcz.r10) (by rw [e7]; exact e5)

end Track3.Refine

namespace Track3.Refine

theorem tinv_lab {P : TP} {s : St} (hs : TvInv P s) {lab : Nat → Int} (hl : TvLabOk P lab) :
    TvInv P { s with lab := lab } :=
  ⟨hl, hs.ptn, hs.last, hs.nc, ⟨hs.scr.count, hs.scr.bucket, hs.scr.workperm, hs.scr.lc⟩⟩

theorem tinv_link {P : TP} (hn : P.n < 1073741824) (hlev : P.level < 2147483648) {s : St} (hs : TvInv P s)
    (a : Nat) (x y : Int) {cell1 cell2 c1 c2 : Nat} {next : Int} (hc1 : c1 < P.n) (hcell : cell1 < P.n)
    (hcell2 : cell2 < P.n) (hc2 : c2 < P.n) (hnext : I32 next) :
    TvInv P (tvLinkSE (tvAddS (tvBumpS P s c2) a x y) cell1 cell2 c1 c2 next) where
  lab := hs.lab
  ptn i hi := by
    simp only [tvLinkSE, tvAddS, tvBumpS, upd]
    split
    · exact ⟨by omega, by omega⟩
    · exact hs.ptn i hi
  last := by
    simp only [tvLinkSE, tvAddS, tvBumpS, upd]
    split
    · exact Int.le_refl _
    · exact hs.last
  nc := by simp only [tvLinkSE, tvAddS, tvBumpS]; have := hs.nc; omega
  scr := by
    refine ⟨fun i hi => ?_, hs.scr.bucket, hs.scr.workperm, ?_⟩
    · have u : ∀ (f : Nat → Int) (j : Nat) (w : Int), (∀ i < P.n, I32 (f i)) → I32 w →
          ∀ i < P.n, I32 (upd f j w i) := by
        intro f j w hf hw i hi
        simp only [upd]; split
        · exact hw
        · exact hf i hi
      have h1 : ∀ i < P.n, I32 (tvE1 s.count cell1 c2 i) := by
        unfold tvE1; split
        · exact u _ _ _ hs.scr.count ⟨by omega, by omega⟩
        · exact hs.scr.count
      have h2 : ∀ i < P.n, I32 (tvE2 (tvE1 s.count cell1 c2) c1 cell2 i) := by
        unfold tvE2; split
        · exact u _ _ _ h1 ⟨by omega, by omega⟩
        · exact h1
      exact u _ _ _ (u _ _ _ h2 hnext) ⟨by omega, by omega⟩ i hi
    · simp only [tvLinkSE, tvAddS, tvBumpS]; have := tv_mash_lt s.longcode c2; omega

end Track3.Refine

namespace Track3.Refine

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

variable [WellFormedLayout t3Prog]

end Track3.Refine
