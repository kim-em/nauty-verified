import NautyVerified.Proofs.RefineCore.Step

/-!
# The model of `refine_core` against HexGraphIso's `refine`

`run_refineCore : RunHex` (`Corr.lean`): on `refine`'s entry contents, the model runs,
returns `refine`'s code and leaves `refine`'s labelling, partition, active set and cell
count. The init loop and the cell scan build the list of cells and their ends
(`scan_sim`); each iteration of the main loop is `refineStep` for the splitter `pickSplit`
chooses (`step_sim`); the loop's fuel `4n + 8` is HexGraphIso's, which `refineFuel` shows
is never exhausted (`Spec/RefineFuel.lean`).
-/

namespace NautyVerified.RefineCore

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine
open NautyVerified.RefineCells (upd PospI cvOf cvOf_upd delElt setRep_delElt mash_lt')
open NautyVerified.Proofs.Refine.CellList (ListOk SpliceInv isEnd_cellEnd)

theorem step_sim {n : Nat} {ctx : Ctx n} {level split1 : Nat} {P : Par} (G : Glob ctx level P)
    (hsym : GSymm ctx) {s : St} {st : RefineSt n} (hi : Inv P level s st) (hnc : st.numcells < n)
    (hp : pickSplit st.active st.hint = some split1) :
    ∃ s', step P split1 s = some s' ∧ Inv P level s' (refineStep ctx level split1 st) := by
  have h1n : split1 < n := pickSplit_lt hp
  have hc := hi.corr
  have hs := hi.ok.ptnSize
  have hlast : st.ptn[n - 1]! ≤ level := by have := hi.ok.ptnEnd; rwa [hs] at this
  have hlab : LabOk P.n s.lab := fun i hi' => by
    rw [G.hn] at hi' ⊢
    rw [hc.lab i hi']
    have := hi.ok.labOk i (by rw [hi.ok.labSize]; exact hi')
    omega
  have hce := isEnd_cellEnd hs hlast h1n
  have hend : RefineCells.cellEnd s.ptn P.level (P.n - split1) split1 = cellEnd st.ptn level split1 := by
    have hfu : P.n - split1 = st.ptn.size - split1 := by rw [G.hn, hs]
    rw [G.hl, hfu]
    exact RefineCells.cellEnd_eq (n := n) s.ptn st.ptn level split1
      (fun j _ hj => hc.ptn j hj) _ split1 (Nat.le_refl _) (by omega)
  have h2n : cellEnd st.ptn level split1 < n := by have := hce.size; omega
  have h12 : split1 ≤ cellEnd st.ptn level split1 := hce.le
  -- the state after `DELELEMENT` and `MASH(longcode, split1+split2)`
  have hi2 : Inv P level
      { s with active := delElt s.active split1,
               longcode := RefineCells.mash s.longcode (split1 + cellEnd st.ptn level split1) }
      { st with active := st.active.erase split1,
                longcode := mash st.longcode (split1 + cellEnd st.ptn level split1) } :=
    { corr := { hc with active := setRep_delElt hc.active split1,
                        longcode := by simp only; rw [hc.longcode]; rfl }
      list := hi.list, posp := hi.posp, ok := ⟨hi.ok.labSize, hi.ok.labOk, hi.ok.ptnSize, hi.ok.ptnEnd⟩
      small := hi.small, hint := hi.hint, maxpos := hi.maxpos }
  have hR : refineStep ctx level split1 st =
      if split1 = cellEnd st.ptn level split1 then
        refineTrivial ctx level split1
          { st with active := st.active.erase split1,
                    longcode := mash st.longcode (split1 + cellEnd st.ptn level split1) }
      else refineNontrivial ctx level split1 (cellEnd st.ptn level split1)
          { st with active := st.active.erase split1,
                    longcode := mash st.longcode (split1 + cellEnd st.ptn level split1) } := by
    unfold refineStep
    simp only [beq_iff_eq]
  unfold step
  rw [ite_eq_right (Classical.not_not.mpr (by rw [G.hn]; exact h1n)), ite_eq_right (Classical.not_not.mpr hlab)]
  dsimp only
  rw [hend, ite_eq_right (Classical.not_not.mpr (by rw [G.hn]; exact h2n)), hR]
  by_cases heq : split1 = cellEnd st.ptn level split1
  · rw [ite_eq_left heq, ite_eq_left heq]
    exact trivial_sim G hi2 hnc h1n (mash_lt' _ _)
  · rw [ite_eq_right heq, ite_eq_right heq]
    exact nontrivial_sim G hsym hi2 hnc (by omega) h2n

theorem loop_sim {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (G : Glob ctx level P)
    (hsym : GSymm ctx) :
    ∀ (F : Nat) (s : St) (st : RefineSt n), Inv P level s st → refineFuel st < F →
      ∃ s', loop P F s = some s' ∧ Inv P level s' (refineLoop ctx level F st)
  | 0, _, _, _, hF => absurd hF (Nat.not_lt_zero _)
  | F + 1, s, st, hi, hF => by
    have hc := hi.corr
    by_cases hnc : st.numcells < n
    · have hnc' : s.numcells < P.n := by rw [hc.numcells, G.hn]; exact_mod_cast hnc
      have hh : 0 ≤ s.hint ∧ s.hint < P.n := by
        rw [hc.hint, G.hn]; have := hi.hint; omega
      have hpick : pick P.m s.active s.hint.toNat = pickSplit st.active st.hint := by
        rw [hc.hint, Int.toNat_natCast]; exact pick_eq hc.active hi.hint
      simp only [loop]
      rw [ite_eq_left hnc', ite_eq_right (Classical.not_not.mpr hh), hpick]
      rcases hp : pickSplit st.active st.hint with _ | split1
      · exact ⟨s, rfl, by rw [refineLoop_stop ctx level st (.inr hp)]; exact hi⟩
      · obtain ⟨s1, hs1, hi1⟩ := step_sim G hsym hi hnc hp
        obtain ⟨G', hG', hlt, hloop⟩ := refineLoop_next ctx level hF hnc hp
        have hGF : G' = F := by omega
        subst hGF
        obtain ⟨s2, hs2, hi2⟩ := loop_sim G hsym G' s1 _ hi1 hlt
        refine ⟨s2, ?_, by rw [hloop]; exact hi2⟩
        simp only [hs1]; exact hs2
    · have hnc' : ¬ s.numcells < P.n := by rw [hc.numcells, G.hn]; exact_mod_cast hnc
      simp only [loop]
      rw [ite_eq_right hnc']
      exact ⟨s, rfl, by rw [refineLoop_stop ctx level st (.inl hnc)]; exact hi⟩

theorem run_refineCore : RunHex := by
  intro n ctx level lab ptn active numcells P s hn hl hlv hm31 hn0 hn30 hg hsym hok hsm hnc hlab
    hptn hact hnum
  have G : Glob ctx level P := ⟨hn, hl, hlv, hm31, hn0, hn30, hact.1, hg⟩
  have hs : ptn.size = n := hok.ptnSize
  have hlast : ptn[n - 1]! ≤ level := by have := hok.ptnEnd; simp only at this; rwa [hs] at this
  have hdom : Dom P s := by
    refine ⟨by omega, by omega, by rw [hn]; exact hact.1, hm31, ?_, fun i hi => ?_, ?_⟩
    · rw [hn, hl, hptn _ (by omega)]; exact_mod_cast hlast
    · rw [hn] at hi ⊢
      rw [hlab i hi]
      have := hok.labOk i (by simp only; rw [hok.labSize]; exact hi)
      simp only at this
      omega
    · rw [hnum, hn]; omega
  -- the cell scan
  have hsp : SpliceInv (cvOf (upd (zeroBelow s.count P.n) 0 P.n)) ptn level 0 P.n 0 0 := by
    rw [cvOf_upd]
    simp only [Int.toNat_natCast]
    exact SpliceInv.init _ _ _ _ _
  obtain ⟨count, posp, hscan, hlist, hposp⟩ := scan_sim (P := P) (f := s.ptn) hl (by rw [hs, hn])
    (by rw [hn]; exact hlast) (fun i hi => hptn i (by omega)) P.n 0 0 _ (zeroBelow s.posp P.n)
    (by omega) (Nat.zero_le _) hsp (fun c hc => absurd hc (Nat.not_lt_zero _))
  rw [hn] at hlist hposp
  let st0 : RefineSt n :=
    { lab, ptn, active, numcells, hint := 0, maxpos := 0, longcode := numcells }
  have hi0 : Inv P level
      { init P s with count, posp, longcode := (init P s).numcells.toNat, hint := 0, maxpos := 0 }
      st0 :=
    { corr := ⟨hlab, hptn, hact, hnum, rfl, rfl, by simp only [init]; rw [hnum]; rfl⟩
      list := hlist, posp := hposp, ok := hok, small := hsm, hint := hn0, maxpos := hn0 }
  obtain ⟨s2, hs2, hi2⟩ := loop_sim G hsym (4 * n + 8) _ st0 hi0 (refineFuel_lt_init st0)
  refine ⟨{ s2 with longcode := RefineCells.mash s2.longcode s2.numcells.toNat }, ?_, ?_⟩
  · unfold run
    rw [ite_eq_left hdom]
    dsimp only
    have hscan' : scan P (init P s).ptn P.n 0 0 (init P s).count (init P s).posp =
        some (count, posp) := hscan
    rw [hscan']
    dsimp only
    rw [hn, hs2]
    dsimp only
    have hc := hi2.corr
    rw [hc.longcode, hc.numcells, Int.toNat_natCast]
    split
    · omega
    · rfl
  · have hc := hi2.corr
    exact ⟨hc.lab, hc.ptn, hc.active, hc.numcells⟩

end NautyVerified.RefineCore
