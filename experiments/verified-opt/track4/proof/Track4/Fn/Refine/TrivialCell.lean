import Track4.Fn.Refine.TrivialSplit

/-!
# The trivial pass: one cell, and the walk over the cells

`tr_cell`: from the cell head `L408500` at `c`, the cell `c..cellEnd c` refined (HexGraphIso's
`trivialCell`) at `L408630`. `tr_loop`: the walk from `c` to the pass's end.
-/

namespace Track4.Fn.RefineP

open Kraken (WellFormedLayout)
open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack
open NautyVerified.Spec (SetRep bitAt)
open Hex.GraphIso.Nauty (VSet RefineSt splitCellLoop trivialCell cellEnd)

section Cell
variable [WellFormedLayout refineProg]

/-- One cell of the pass. -/
theorem tr_cell (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (hF : Fixed t P ctx)
    (v0 : Nat) (hv0 : v0 < P.n) (gRow : VSet P.n)
    (hrow : SetRep (fun w => P.gw (P.M * v0 + w)) P.M gRow) (st0 R : RefineSt P.n)
    {Q : MachineState → Prop}
    (hs0 : st0.ptn.size = P.n) (hl0 : st0.ptn[P.n - 1]! ≤ P.level)
    (hsm0 : ∀ j < P.n, st0.ptn[j]! < 2147483648) (h0 : st0.numcells < P.n)
    (c : Nat) (stc : RefineSt P.n) (V : BV) (s : MachineData)
    (hm : TrM t P v0 V s) (hrep : Rep P V stc) (hS : TrS P gRow st0 R c stc) (hc : c < P.n)
    (hr11 : s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c)
    (hK : THide (∀ (V' : BV) (s' : MachineData), TrM t P v0 V' s' →
      Rep P V' (trivialCell P.level gRow c (cellEnd st0.ptn P.level c) stc) →
      s'.regs.r8.toBitVec.setWidth 32 = BitVec.ofNat 32 (cellEnd st0.ptn P.level c) →
      Eventually (step1 refineProg.toExecutable) Q ⟨s', refineProg.toExecutable.addrOf 592⟩)) :
    Eventually (step1 refineProg.toExecutable) Q ⟨s, refineProg.toExecutable.addrOf 508⟩ := by
  have hn := hF.nlt
  have hlev := hF.levlt
  obtain ⟨hce, hen, hend, hin⟩ := NautyVerified.Spec.cellEnd_spec hs0 hc hl0
  generalize hE : cellEnd st0.ptn P.level c = e at hce hen hend hin hK
  have hok := hS.ok
  refine tr_head t P v0 st0 hn hlev c stc V s hm hrep hc (hS.agree c (Nat.le_refl _) hc)
    (hsm0 c hc) hr11 (.mk fun hlt s1 hm1 hr111 hrax1 => ?_) (.mk fun hle s1 hm1 hr81 => ?_)
  · -- a proper cell: scan, swap, split
    have hce' : c < e := by
      rcases Nat.lt_or_ge c e with h | h
      · exact h
      · have : e = c := by omega
        subst this; omega
    refine tr_scan t P v0 st0 hn hlev c e stc V hrep hin hend hen hS.agree hsm0
      (.mk fun s2 hm2 hr112 hr82 hrcx2 hrsi2 hr122 => ?_) (e - (c + 1)) (c + 1) s1 rfl
      (by omega) (by omega) hm1 hr111 hrax1
    have hW : TrW t P v0 V gRow c e (splitCellLoop gRow (e - c + 2) stc.lab c e) V.lab stc.lab
        c e s2 :=
      ⟨hm2, hrep.lab, hok.labSize, fun j hj => hok.labOk j (by rw [hok.labSize]; exact hj),
        Nat.le_refl _, Nat.le_of_lt hce', Nat.le_refl _, hen, ⟨e - c + 2, by omega, rfl⟩,
        hr112, hr82, hrsi2, hrcx2, hr122⟩
    refine tr_swap t P ctx hF v0 hv0 V gRow hrow c e _
      (.mk fun L lab c1 c2 s3 hX => ?_) (e + 1 - c) V.lab stc.lab c e s2 rfl hW
    have hnc : stc.numcells + 1 < 2147483648 := by have := hS.nc; omega
    refine tr_split t P ctx hF v0 V c e _ L lab c1 c2 s3 hX { stc with lab := lab }
      ⟨hX.hL, hrep.ptn, hrep.nc, hrep.act, hrep.code, hrep.hint, hrep.maxpos⟩ hok.ptnSize hS.code
      hnc (.mk fun V' s' h1 h2 h3 => hK.out V' s' h1 ?_ h3)
    rw [tr_tcell_ne _ _ _ (Nat.ne_of_lt hce'), hX.rs]
    exact h2
  · -- a singleton cell
    have hec : e = c := by
      rcases Nat.lt_or_ge c e with h | h
      · have := hin c (Nat.le_refl _) h; omega
      · omega
    subst hec
    refine hK.out V s1 hm1 ?_ hr81
    rw [tr_tcell_self]; exact hrep

/-- The walk over the cells, from the cell at `c` to the pass's end. -/
theorem tr_loop (t : MachineData) (P : RP) (ctx : Hex.GraphIso.Nauty.Ctx P.n) (hF : Fixed t P ctx)
    (v0 : Nat) (hv0 : v0 < P.n) (gRow : VSet P.n)
    (hrow : SetRep (fun w => P.gw (P.M * v0 + w)) P.M gRow) (st0 R : RefineSt P.n)
    (A : Nat → Int64) (hA : A 458 = refineProg.toExecutable.addrOf 458)
    (hs0 : st0.ptn.size = P.n) (hl0 : st0.ptn[P.n - 1]! ≤ P.level)
    (hsm0 : ∀ j < P.n, st0.ptn[j]! < 2147483648) (h0 : st0.numcells < P.n) :
    ∀ (k c : Nat) (stc : RefineSt P.n) (V : BV) (s : MachineData), P.n - c = k → c < P.n →
      TrM t P v0 V s → Rep P V stc → TrS P gRow st0 R c stc →
      s.regs.r11.toBitVec.setWidth 32 = BitVec.ofNat 32 c →
      Eventually (step1 refineProg.toExecutable) (TrPost t P R A)
        ⟨s, refineProg.toExecutable.addrOf 508⟩ := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih =>
  intro c stc V s hk hc hm hrep hS hr11
  have hn := hF.nlt
  refine tr_cell t P ctx hF v0 hv0 gRow hrow st0 R hs0 hl0 hsm0 h0 c stc V s hm hrep hS hc hr11
    (.mk fun V' s' hm' hrep' hr8' => ?_)
  obtain ⟨hce, hen, -, -⟩ := NautyVerified.Spec.cellEnd_spec hs0 hc hl0
  have hS' := tr_next hS hc hs0 hl0 hF.levlt
  exact tr_tail t P v0 gRow st0 R A hA hn h0 _ _ V' s' hm' hS' hrep' hen hr8'
    (.mk fun s'' hm'' hlt hr11'' =>
      ih (P.n - (cellEnd st0.ptn P.level c + 1)) (by omega) _ _ V' s'' rfl hlt hm'' hrep' hS'
        hr11'')

end Cell

end Track4.Fn.RefineP
