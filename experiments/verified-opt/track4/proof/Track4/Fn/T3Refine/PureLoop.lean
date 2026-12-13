import Track4.Fn.T3Refine.PurePick
import NautyVerified.Spec.RefineFuel

/-!
# The main loop of the model is HexGraphIso's `refineLoop`

`pass_triv`: the trivial pass is `refineTrivial`. `loop_sim`: with fuel above `refineFuel`
(`NautyVerified.Spec.RefineFuel`), the model's `loop` succeeds and leaves `refineLoop`'s state;
the invariant is `R` (track 2's `Corr` on the model state), a valid cell list in `count`, and
`Bnd`.
-/

namespace Track3.Refine.Pure

open NautyVerified.Spec Hex.GraphIso.Nauty NautyVerified.Proofs.Refine

theorem pass_triv {n : Nat} {ctx : Ctx n} {level split1 : Nat} {st : RefineSt n} {P : Par}
    {s : St} (hn : P.n = n) (hl : P.level = level) (hlv : level < 2147483648)
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!)
    (hb : Bnd level st) (h1n : split1 < n) (hr : R P.m s st)
    (hlist : CellList.ListOk (Cells.cvOf s.count) st.ptn level n) :
    ∃ s', pass P split1 split1 s = some s' ∧ R P.m s' (refineTrivial ctx level split1 st) ∧
      CellList.ListOk (Cells.cvOf s'.count) (refineTrivial ctx level split1 st).ptn level n ∧
      Bnd level (refineTrivial ctx level split1 st) := by
  have hok := hb.ok
  rw [pass, ite_eq_left rfl]
  have hv : (s.lab split1).toNat = st.lab[split1]! := by
    rw [show s.lab split1 = (prj s).lab split1 from rfl, hr.lab _ h1n, Int.toNat_natCast]
  have hvn : st.lab[split1]! < n := hok.labOk _ (by rw [hok.labSize]; exact h1n)
  have hadj : ∀ x < n, adj P (s.lab split1).toNat x = (ctx.g[st.lab[split1]!]!).mem x :=
    fun x hx => by rw [hv]; exact adj_eq hg hvn hx
  have hR : refineTrivial ctx level split1 st =
      CellList.passGo (trivialCell level ctx.g[st.lab[split1]!]!) st.ptn level n n 0 st := by
    rw [refineTrivial_eq_fast, refineTrivialFast, CellList.trivialGo_eq]
  have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
  obtain ⟨s', h1, h2, h3, h4, -⟩ := tr_list_sim hadj hn hl hlv hok.ptnSize hend (by omega)
    (P.n + 1) 0 0 s st n (Nat.zero_le _) (by omega) (by omega) hr (fun _ _ _ => rfl) hb
    (CellList.PassL.init hlist)
  exact ⟨s', h1, by rw [hR]; exact h2, by rw [hR]; exact h3, by rw [hR]; exact h4⟩

theorem loop_sim {n : Nat} {ctx : Ctx n} {level : Nat} {P : Par} (hn : P.n = n)
    (hl : P.level = level) (hlv : level < 2147483648) (hnM : n ≤ 64 * P.m)
    (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m ctx.g[v]!) :
    ∀ (k : Nat) (s : St) (st : RefineSt n), NautyVerified.Spec.refineFuel st < k → R P.m s st →
      CellList.ListOk (Cells.cvOf s.count) st.ptn level n → Bnd level st →
      ∃ s', loop P k s = some s' ∧ R P.m s' (refineLoop ctx level k st)
  | 0, _, _, hF, _, _, _ => absurd hF (Nat.not_lt_zero _)
  | k + 1, s, st, hF, hr, hlist, hb => by
    have hok := hb.ok
    have hnc' : s.numcells = (st.numcells : Int) := hr.numcells
    have hh' : s.hint = (st.hint : Int) := hr.hint
    rw [loop, refineLoop]
    by_cases hnc : st.numcells < n
    · have hht : s.hint.toNat = st.hint := by rw [hh', Int.toNat_natCast]
      rw [ite_eq_left (by omega), ite_eq_left hnc, hht,
        pick_eq (a := s.active) hr.active hb.hint]
      rcases hp : pickSplit st.active st.hint with _ | split1
      · exact ⟨s, rfl, hr⟩
      · dsimp only
        have h1n : split1 < n := pickSplit_lt hp
        have hFs := refineFuel_step ctx level hnc hp
        have hend : st.ptn[n - 1]! ≤ level := by have := hok.ptnEnd; rwa [hok.ptnSize] at this
        have hce : cellEnd s.ptn P.level (P.n - split1) split1 =
            Hex.GraphIso.Nauty.cellEnd st.ptn level split1 := by
          rw [cellEnd_eq, hl, Hex.GraphIso.Nauty.cellEnd, hok.ptnSize, hn]
          exact Cells.cellEnd_eq s.ptn st.ptn level split1 (fun j _ h2 => hr.ptn j h2)
            _ _ (Nat.le_refl _) (by omega)
        obtain ⟨e1, e2, -, -⟩ := NautyVerified.Spec.cellEnd_spec hok.ptnSize h1n hend
        rw [hce]
        have hstep : refineStep ctx level split1 st =
            if split1 == Hex.GraphIso.Nauty.cellEnd st.ptn level split1 then
              refineTrivial ctx level split1
                { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + Hex.GraphIso.Nauty.cellEnd st.ptn level split1) }
            else refineNontrivial ctx level split1 (Hex.GraphIso.Nauty.cellEnd st.ptn level split1)
                { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + Hex.GraphIso.Nauty.cellEnd st.ptn level split1) } := rfl
        rw [hstep] at hFs ⊢
        generalize Hex.GraphIso.Nauty.cellEnd st.ptn level split1 = split2 at e1 e2 hFs ⊢
        have hr2 : R P.m { s with active := delElt s.active split1, longcode := mash s.longcode (split1 + split2) }
            { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + split2) } :=
          ⟨hr.lab, hr.ptn, Cells.setRep_delElt hr.active split1, hr.numcells, hr.hint, hr.maxpos,
            by show mash s.longcode _ = Hex.GraphIso.Nauty.mash st.longcode _
               rw [show s.longcode = (prj s).longcode from rfl, hr.longcode]; rfl⟩
        have hb2 : Bnd level { st with active := st.active.erase split1, longcode := Hex.GraphIso.Nauty.mash st.longcode (split1 + split2) } :=
          ⟨⟨hok.labSize, hok.labOk, hok.ptnSize, hok.ptnEnd⟩, hb.ptn, hb.hint, hb.maxpos⟩
        by_cases h12 : split1 = split2
        · subst h12
          rw [ite_eq_left (by simp)] at hFs ⊢
          obtain ⟨s', h1, h2, h3, h4⟩ := pass_triv (ctx := ctx) hn hl hlv hg hb2 h1n hr2 hlist
          rw [h1]
          exact loop_sim hn hl hlv hnM hg k s' _ (by omega) h2 h3 h4
        · rw [ite_eq_right (by simpa using h12)] at hFs ⊢
          have h12' : split1 < split2 := by omega
          obtain ⟨s', h1, h2, h3⟩ := pass_nt (ctx := ctx) hn hl hnM hg hb2.ok h12' e2 hr2 hlist
          obtain ⟨b1, b2, -, b4, b5, -⟩ := Cells.refineNontrivial_bounds (ctx := ctx) hb2.ok hb2.ptn
            hlv hnc hb2.hint hb2.maxpos h12' e2
          rw [h1]
          exact loop_sim hn hl hlv hnM hg k s' _ (by omega) h2 h3 ⟨b1, b2, b4, b5⟩
    · rw [ite_eq_right (by omega), ite_eq_right hnc]
      exact ⟨s, rfl, hr⟩

end Track3.Refine.Pure
