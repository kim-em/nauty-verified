import NautyVerified.Proofs.RefineCore.Pick
import NautyVerified.Proofs.RefineCells.HexList

/-!
# The cell scan builds the list of cells and their ends

`scan_sim`: on a partition `ptn` of size `n` closed at its last position, the model's cell
scan from the entry contents (`count[0] = n`) ends with `count` holding the list of cells
(`CellList.ListOk`) and `posp` each cell's end (`RefineCells.PospI`). The walk is the
splice walk of `CellList.SpliceInv` over all of `[0, n)` (`SpliceInv.built`).
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine
open NautyVerified.RefineCells (upd PospI cvOf cvOf_upd)
open NautyVerified.Proofs.Refine.CellList (SpliceInv ListOk Start IsEnd isEnd_cellEnd)

/-- The ends recorded so far: every start below `c` has its end in `posp`. -/
def PospBelow (posp : Nat → Int) (ptn : Array Nat) (level c : Nat) : Prop :=
  ∀ c' < c, Start ptn level c' → ∃ e : Nat, posp c' = (e : Int) ∧ IsEnd ptn level c' e

theorem scan_sim {level : Nat} {P : Par} {f : Nat → Int} {ptn : Array Nat}
    (hl : P.level = (level : Int)) (hs : ptn.size = P.n) (hlast : ptn[P.n - 1]! ≤ level)
    (hf : ∀ i < P.n, f i = (ptn[i]! : Int)) :
    ∀ (k c prev : Nat) (count posp : Nat → Int), P.n ≤ c + k → c ≤ P.n →
      SpliceInv (cvOf count) ptn level 0 P.n prev c → PospBelow posp ptn level c →
      ∃ count' posp', scan P f k c prev count posp = some (count', posp') ∧
        ListOk (cvOf count') ptn level P.n ∧ PospI posp' ptn level P.n
  | 0, c, prev, count, posp, hk, hcn, hsp, hpb => by
    have hc : c = P.n := by omega
    rw [hc] at hsp hpb ⊢
    refine ⟨count, posp, by simp [scan], ?_, fun c' hc' hst => hpb c' hc' hst⟩
    by_cases hn : 0 < P.n
    · exact SpliceInv.built hn hsp
    · rw [show P.n = 0 by omega]; exact .refl _
  | k + 1, c, prev, count, posp, hk, hcn, hsp, hpb => by
    by_cases hc : c < P.n
    · have hce := isEnd_cellEnd hs hlast hc
      have hend : RefineCells.cellEnd f P.level (P.n - c) c = cellEnd ptn level c := by
        rw [hl, ← hs]
        exact RefineCells.cellEnd_eq f ptn level c (fun j _ hj => hf j (by omega)) _ c
          (Nat.le_refl _) (by omega)
      have hst : Start ptn level c := by
        rcases hsp.skip with ⟨-, h⟩ | h
        · exact .inl h
        · exact .inr h.start
      have hpb' : PospBelow (upd posp c (cellEnd ptn level c)) ptn level (cellEnd ptn level c + 1) :=
        fun c' hc' hs' => by
          by_cases hcc : c' = c
          · subst hcc; exact ⟨_, by simp [upd], hce⟩
          · by_cases hlt : c' < c
            · simp only [upd, ite_eq_right hcc]; exact hpb c' hlt hs'
            · exfalso
              rcases hs' with h0 | h0
              · omega
              · have := hce.run (c' - 1) (by omega) (by omega); omega
      have hrest := scan_sim hl hs hlast hf k (cellEnd ptn level c + 1)
      rw [scan, ite_eq_left hc]
      dsimp only
      rw [hend]
      by_cases hlink : c ≠ cellEnd ptn level c ∧ c ≠ 0
      · rw [ite_eq_left hlink]
        refine hrest c _ _ (by have := hce.le; omega) (by have := hce.size; omega) ?_ hpb'
        rw [cvOf_upd, cvOf_upd]
        have := hsp.link_in hlink.2 hce.le hce.run hce.stop
        simpa [cvOf] using this
      · rw [ite_eq_right hlink]
        refine hrest prev _ _ (by have := hce.le; omega) (by have := hce.size; omega) ?_ hpb'
        by_cases h0 : c = 0
        · subst h0; exact hsp.first hce.le hce.run hce.stop
        · have hcc : c = cellEnd ptn level c := by omega
          have := hsp.single h0 (by have := hce.stop; rw [← hcc] at this; exact this)
          rwa [← hcc]
    · have hc' : c = P.n := by omega
      rw [hc'] at hsp hpb ⊢
      refine ⟨count, posp, by simp [scan], ?_, fun c' hc' hst => hpb c' hc' hst⟩
      by_cases hn : 0 < P.n
      · exact SpliceInv.built hn hsp
      · rw [show P.n = 0 by omega]; exact .refl _

end NautyVerified.RefineCore
