import Track4.Fn.T3Targetcell.PureRows
import Track4.Lib.Target

/-!
# `t3_targetcell`'s model computes HexGraphIso's `targetcell`

`run_targetcell`: on the domain of `targetcellContract` (`PartOk`, `TBounds`, the graph rows'
`SetRep`), with the memory views `P.lab`, `P.ptn` agreeing with `labv`, `ptnv` below `n`, the
model returns `some` of HexGraphIso's `targetcell`, from any work-array contents.
-/

namespace Track3.Targetcell

open NautyVerified.Spec (SetRep)
open NautyVerified.Spec.Bestcell
open Hex.GraphIso.Nauty (VSet cells argmaxLoop)

theorem run_targetcell {n M level tcLevel : Nat} {hint : Int} (rows : Array (VSet n))
    (labv ptnv : Array Nat) (P : Par) (s : St)
    (hpart : Track4.NautyState.PartOk n level labv ptnv)
    (hb : Track4.NautyState.TBounds n M level tcLevel hint)
    (hn : P.n = n) (hm : P.m = M) (hlev : P.level = level) (htc : P.tcLevel = tcLevel)
    (hh : P.hint = hint)
    (hg : ∀ v < n, SetRep (fun w => P.g (M * v + w)) M rows[v]!)
    (hlab : ∀ i < n, P.lab i = (labv[i]! : Int)) (hptn : ∀ i < n, P.ptn i = (ptnv[i]! : Int)) :
    ∃ s', run P s = some (Hex.GraphIso.Nauty.targetcell ⟨rows⟩ labv ptnv level tcLevel hint, s') := by
  have H : Pure.PHyp P n level labv ptnv :=
    ⟨hn, hlev, hpart.ptnSize, hpart.ptnLast, hptn, hlab, hpart.labSmall⟩
  have hg' : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m rows[v]! := by rw [hm]; exact hg
  have hM : n ≤ 64 * P.m := by rw [hm]; exact hb.nM
  have hhn := hb.hintlt
  have hiff : hintOk P ↔
      (hint ≥ 0 ∧ ptnv[hint.toNat]! > level ∧ (hint == 0 ∨ ptnv[hint.toNat - 1]! ≤ level)) := by
    unfold hintOk
    rw [hh]
    by_cases h0 : hint ≥ 0
    · have h1 : hint.toNat < n := by omega
      rw [hptn _ h1, hptn _ (by omega), hlev]
      constructor
      · rintro ⟨a, b, c⟩
        refine ⟨a, by omega, ?_⟩
        rcases c with c | c
        · exact .inl (by simp [c])
        · exact .inr (by omega)
      · rintro ⟨a, b, c⟩
        refine ⟨a, by omega, ?_⟩
        rcases c with c | c
        · exact .inl (by simpa using c)
        · exact .inr (by omega)
    · constructor
      · rintro ⟨a, -⟩; exact absurd a h0
      · rintro ⟨a, -⟩; exact absurd a h0
  unfold run Hex.GraphIso.Nauty.targetcell
  by_cases hH : hintOk P
  · refine ⟨s, ?_⟩
    rw [ite_eq_left hH, ite_eq_left (hiff.1 hH), hh]
  rw [ite_eq_right hH, ite_eq_right (fun h => hH (hiff.2 h))]
  by_cases hF : P.level > P.tcLevel
  · rw [ite_eq_left hF, ite_eq_right (by rw [hlev, htc] at hF; omega)]
    refine ⟨s, ?_⟩
    have hr := Pure.first_spec H P.n 0 (by omega) (by rw [hn]; omega) (fun y hy => by omega)
    revert hr
    generalize first P P.n 0 = r
    intro hr
    have hf := findStart hpart.ptnSize hpart.ptnLast n 0 r (by omega) (by omega) hr.1
      (fun y _ hy => hr.2.1 y hy) hr.2.2
    unfold cells
    rw [hn]
    dsimp only at hf ⊢
    rcases e : List.find? (fun x => decide (x.fst ≠ x.snd)) (cells.go ptnv level n n 0) with _ | ⟨c1, c2⟩
    · rw [e] at hf
      simp only [Option.map_none] at hf
      by_cases hrn : r < n
      · rw [ite_eq_left hrn] at hf; cases hf
      · rw [ite_eq_left (by omega), e]
    · rw [e] at hf
      simp only [Option.map_some] at hf
      by_cases hrn : r < n
      · rw [ite_eq_left hrn] at hf
        have := Option.some.inj hf
        subst this
        rw [ite_eq_right (by omega), e]
      · rw [ite_eq_right hrn] at hf; cases hf
  · rw [ite_eq_right hF, ite_eq_left (by rw [hlev, htc] at hF; omega)]
    obtain ⟨wp', e1, e2⟩ := Pure.starts_run H s.workperm
    rw [e1]
    simp only
    by_cases h0 : (startsOf (cells.go ptnv level n (n - 0) 0)).length = 0
    · rw [ite_eq_left h0, bestcell_nil _ _ _ _ h0, hn]
      exact ⟨_, rfl⟩
    rw [ite_eq_right h0]
    have hi := Pure.init_spec P (startsOf (cells.go ptnv level n (n - 0) 0)).length (startsOf (cells.go ptnv level n (n - 0) 0)).length 0 { s with workperm := wp' } (by omega)
      (fun x hx => by omega)
    obtain ⟨s', e3, hI⟩ := Pure.rows_spec H rows hM hg' (nnt := (startsOf (cells.go ptnv level n (n - 0) 0)).length) rfl (startsOf (cells.go ptnv level n (n - 0) 0)).length 1
      (init P (startsOf (cells.go ptnv level n (n - 0) 0)).length (startsOf (cells.go ptnv level n (n - 0) 0)).length 0 { s with workperm := wp' }) (by omega) (by omega) (by omega)
      ⟨fun i hi' => by rw [(hi i hi').2.1]; exact e2 i hi',
       fun i hi' => by
        rw [(hi i hi').2.2.1]
        show P.lab (wp' i).toNat = _
        rw [e2 i hi']
        have := (Pure.S_get H rows hM hg' (i := i) hi').1
        rw [Int.toNat_natCast, hlab _ this],
       fun x hx => by
        rw [(hi x hx).1]
        simp [get_rep]⟩
    rw [e3]
    simp only
    refine ⟨s', ?_⟩
    rw [bestcell_eq _ _ _ _ h0]
    have hpos : 0 < (startsOf (cells.go ptnv level n (n - 0) 0)).length := by omega
    rw [hI.bk 0 hpos, Pure.argmax_eq _ s'.bucket _ hI.bk _ 1 0 _ (by omega)]
    have hlt : ∀ b, argmaxLoop (List.foldl (rowsStep ⟨rows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray)
        (Array.replicate (startsOf (cells.go ptnv level n (n - 0) 0)).length 0) (List.range' 1 ((startsOf (cells.go ptnv level n (n - 0) 0)).length - 1)))
        (List.range' 1 ((startsOf (cells.go ptnv level n (n - 0) 0)).length - 1)) 0 b < (startsOf (cells.go ptnv level n (n - 0) 0)).length := fun b =>
      argmax_lt _ _ _ 0 b (fun i hi => by rw [List.mem_range'_1] at hi; omega) hpos
    rw [hI.wp _ (hlt _), Int.toNat_natCast]

end Track3.Targetcell
