import Track4.Fn.T3Targetcell.PureRow

/-!
# `t3_targetcell`'s model computes HexGraphIso's `targetcell`

`rows_spec`: the loop `R` gives HexGraphIso's `bestcellRows` counts; `run_eq`: the whole model
returns HexGraphIso's `targetcell`, under `PHyp` (the partition and its memory views), the
graph rows' `SetRep` and the hint bound.
-/

namespace Track3.Targetcell.Pure

open Hex.GraphIso.Nauty (VSet Ctx cells worksetOf argmaxLoop)
open NautyVerified.Spec (SetRep SetwordsMem bitAt getMsbD_bitAt cellEnd_spec)
open NautyVerified.Spec.Bestcell

local notation "hce" => Hex.GraphIso.Nauty.cellEnd

section
variable {P : Par} {n level : Nat} {labv ptnv : Array Nat} (H : PHyp P n level labv ptnv)
include H

/-- A nontrivial cell starting at `s` whose second position ends it is `{s, s+1}`. -/
theorem cellEnd_pair {s : Nat} (hsn : s < n) (h1 : level < ptnv[s]!) (h2 : ptnv[s + 1]! ≤ level) :
    hce ptnv level s = s + 1 := by
  have sp := cellEnd_spec H.ptnSize hsn H.ptnLast
  rcases Nat.lt_or_ge (hce ptnv level s) (s + 1) with h | h
  · have : hce ptnv level s = s := by omega
    rw [this] at sp; omega
  · rcases Nat.lt_or_ge (s + 1) (hce ptnv level s) with h' | h'
    · have := sp.2.2.2 (s + 1) (by omega) h'; omega
    · omega

theorem labNat {i : Nat} (hi : i < n) : (P.lab i).toNat = labv[i]! := by
  rw [H.lab i hi]; rfl

/-- W1. -/
theorem wRange_spec (hM : n ≤ 64 * P.m) {st : Nat} (hst : st < n) :
    ∀ k j lo hi, st ≤ j → j < hce ptnv level st → hce ptnv level st - j ≤ k → hi < P.m →
      lo ≤ hi →
      ∃ lo' hi', wRange P k j lo hi = some (lo', hi') ∧ lo' ≤ lo ∧ hi ≤ hi' ∧ hi' < P.m ∧
        ∀ i, j < i → i ≤ hce ptnv level st → lo' ≤ labv[i]! / 64 ∧ labv[i]! / 64 ≤ hi' := by
  have sp := cellEnd_spec H.ptnSize hst H.ptnLast
  intro k
  induction k with
  | zero => intro j lo hi h1 h2 h3; omega
  | succ k ih =>
    intro j lo hi h1 h2 h3 h4 h5
    have hj1 : j + 1 < n := by omega
    have hl := H.labSmall (j + 1) hj1
    have hw : labv[j + 1]! / 64 < P.m := by omega
    simp only [wRange]
    rw [labNat H hj1]
    by_cases hc : j + 1 < hce ptnv level st
    · rw [ite_eq_left ((gt_iff H hj1).2 (sp.2.2.2 (j + 1) (by omega) hc))]
      obtain ⟨lo', hi', e, a1, a2, a3, a4⟩ := ih (j + 1)
        (if labv[j + 1]! / 64 < lo then labv[j + 1]! / 64 else lo)
        (if labv[j + 1]! / 64 > hi then labv[j + 1]! / 64 else hi) (by omega) hc (by omega)
        (by split <;> omega) (by split <;> split <;> omega)
      refine ⟨lo', hi', e, by split at a1 <;> omega, by split at a2 <;> omega, a3, fun i hi1 hi2 => ?_⟩
      by_cases ei : i = j + 1
      · subst ei; split at a1 <;> split at a2 <;> omega
      · exact a4 i (by omega) hi2
    · have he : j + 1 = hce ptnv level st := by omega
      rw [ite_eq_right (by rw [gt_iff H hj1, he]; omega)]
      refine ⟨_, _, rfl, by split <;> omega, by split <;> omega, by split <;> omega,
        fun i hi1 hi2 => ?_⟩
      have : i = j + 1 := by omega
      subst this
      constructor <;> split <;> omega

/-- W3. -/
theorem wFill_spec {lo hi st : Nat} (hst : st < n)
    (hw : ∀ i, st ≤ i → i ≤ hce ptnv level st → lo ≤ labv[i]! / 64 ∧ labv[i]! / 64 ≤ hi) :
    ∀ k j (ws : Nat → BitVec 64), st ≤ j → j ≤ hce ptnv level st → hce ptnv level st - j < k →
      WinRep ws lo hi (part n labv st (j - st)) →
      ∃ ws', wFill P k j ws = some ws' ∧
        WinRep ws' lo hi (part n labv st (hce ptnv level st + 1 - st)) := by
  have sp := cellEnd_spec H.ptnSize hst H.ptnLast
  intro k
  induction k with
  | zero => intro j ws h1 h2 h3; omega
  | succ k ih =>
    intro j ws h1 h2 h3 h4
    have hjn : j < n := by omega
    simp only [wFill]
    rw [labNat H hjn]
    have h5 : WinRep (addElt ws labv[j]!) lo hi (part n labv st (j + 1 - st)) := by
      rw [show j + 1 - st = (j - st) + 1 by omega, part_succ, show st + (j - st) = j by omega]
      exact winRep_insert h4 (H.labSmall j hjn) (hw j h1 h2).1 (hw j h1 h2).2
    by_cases hc : j < hce ptnv level st
    · rw [ite_eq_left ((gt_iff H hjn).2 (sp.2.2.2 j h1 hc))]
      exact ih (j + 1) _ (by omega) (by omega) (by omega) (by rw [show j + 1 - st = j + 1 - st from rfl]; exact h5)
    · have he : j = hce ptnv level st := by omega
      rw [ite_eq_right (by rw [gt_iff H hjn, he]; omega)]
      exact ⟨_, rfl, by rw [← he]; exact h5⟩

end

/-! ## R -/

section
variable {P : Par} {n level : Nat} {labv ptnv : Array Nat} (H : PHyp P n level labv ptnv)
  (grows : Array (VSet n)) (hM : n ≤ 64 * P.m)
  (hg : ∀ v < n, SetRep (fun w => P.g (P.m * v + w)) P.m grows[v]!)
include H hM hg


theorem S_get {i : Nat} (hi : i < (startsOf (cells.go ptnv level n (n - 0) 0)).length) :
    (startsOf (cells.go ptnv level n (n - 0) 0))[i]! < n ∧ level < ptnv[(startsOf (cells.go ptnv level n (n - 0) 0))[i]!]! := by
  have hm : (startsOf (cells.go ptnv level n (n - 0) 0))[i]! ∈ startsOf (cells.go ptnv level n (n - 0) 0) := by rw [getElem!_pos (startsOf (cells.go ptnv level n (n - 0) 0)) i hi]; exact List.getElem_mem hi
  have := mem_starts H.ptnSize H.ptnLast _ _ _ hm
  exact ⟨this.2.1, this.2.2⟩

/-- The loop `R`'s state facts: `workperm` holds the starts and the cached first vertices, and
`bucket` HexGraphIso's counts after the grows `1 .. v2-1`. -/
structure RInv (nnt v2 : Nat) (s : St) : Prop where
  wp : ∀ i < nnt, s.workperm i = ((startsOf (cells.go ptnv level n (n - 0) 0))[i]! : Int)
  wp2 : ∀ i < nnt, s.workperm (nnt + i) = (labv[(startsOf (cells.go ptnv level n (n - 0) 0))[i]!]! : Int)
  bk : ∀ x < nnt, s.bucket x = ((((List.range' 1 (v2 - 1)).foldl
    (rowsStep ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray) (Array.replicate nnt 0))[x]! : Nat) : Int)

omit hM hg in
theorem bucket_v2_zero {nnt v2 : Nat} (hv : 1 ≤ v2) :
    ((List.range' 1 (v2 - 1)).foldl (rowsStep ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray)
      (Array.replicate nnt 0))[v2]! = 0 := by
  have := rows_bound ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray nnt v2 hv v2
  rw [ite_eq_right (by omega)] at this
  omega

theorem rows_spec {nnt : Nat} (hnnt : (startsOf (cells.go ptnv level n (n - 0) 0)).length = nnt) :
    ∀ k v2 s, 1 ≤ v2 → v2 ≤ nnt → nnt - v2 ≤ k → RInv (level := level) (labv := labv) (ptnv := ptnv) grows nnt v2 s →
      ∃ s', rows P nnt k v2 s = some s' ∧ RInv (level := level) (labv := labv) (ptnv := ptnv) grows nnt nnt s' := by
  intro k
  induction k with
  | zero =>
    intro v2 s h1 h2 h3 hI
    have : v2 = nnt := by omega
    subst this
    exact ⟨s, rfl, hI⟩
  | succ k ih =>
    intro v2 s h1 h2 h3 hI
    by_cases hv : v2 < nnt
    · simp only [rows, ite_eq_left hv]
      have hst := S_get H grows hM hg (i := v2) (by omega)
      have hwp : (s.workperm v2).toNat = (startsOf (cells.go ptnv level n (n - 0) 0))[v2]! := by rw [hI.wp v2 hv]; rfl
      rw [hwp]
      have hs1 : (startsOf (cells.go ptnv level n (n - 0) 0))[v2]! + 1 < n := by
        have := H.ptnLast
        rcases Nat.lt_or_ge ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]! + 1) n with h | h
        · exact h
        · have : (startsOf (cells.go ptnv level n (n - 0) 0))[v2]! = n - 1 := by omega
          rw [this] at hst; omega
      -- the Hex row
      have hsArr : (startsOf (cells.go ptnv level n (n - 0) 0)).toArray[v2]! = (startsOf (cells.go ptnv level n (n - 0) 0))[v2]! := List.getElem!_toArray
      have hD0 : ∀ v < v2, (grows[labv[(startsOf (cells.go ptnv level n (n - 0) 0)).toArray[v]!]!]!) = grows[(s.workperm (nnt + v)).toNat]! := by
        intro v hvv
        rw [hI.wp2 v (by omega), show (startsOf (cells.go ptnv level n (n - 0) 0)).toArray[v]! = (startsOf (cells.go ptnv level n (n - 0) 0))[v]! from List.getElem!_toArray]; rfl
      have hlr : ∀ v < v2, (s.workperm (nnt + v)).toNat < n := by
        intro v hvv
        rw [hI.wp2 v (by omega)]
        exact H.labSmall _ (S_get H grows hM hg (i := v) (by omega)).1
      let B := (List.range' 1 (v2 - 1)).foldl (rowsStep ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray)
        (Array.replicate nnt 0)
      have hB : B.size = nnt := by
        have hsz : ∀ (l : List Nat) (C : Array Nat),
            (l.foldl (rowsStep ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray) C).size = C.size := by
          intro l
          induction l with
          | nil => intro C; rfl
          | cons a l ih => intro C; rw [List.foldl_cons, ih]; unfold rowsStep; rw [size_row]
        simp only [B]; rw [hsz]; simp
      have hnext : (List.range' 1 (v2 + 1 - 1)).foldl (rowsStep ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray)
          (Array.replicate nnt 0) = rowsStep ⟨grows⟩ labv ptnv level (startsOf (cells.go ptnv level n (n - 0) 0)).toArray B v2 := by
        rw [show v2 + 1 - 1 = (v2 - 1) + 1 by omega, List.range'_concat, List.foldl_append,
          show 1 + 1 * (v2 - 1) = v2 by omega]
        rfl
      by_cases hp : P.ptn ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]! + 1) ≤ P.level
      · rw [ite_eq_left hp]
        have hp' : ptnv[(startsOf (cells.go ptnv level n (n - 0) 0))[v2]! + 1]! ≤ level := by
          rw [H.ptn _ hs1, H.lev] at hp; omega
        have he := cellEnd_pair H (by omega) hst.2 hp'
        rw [labNat H hst.1, labNat H hs1, pairRow_eq]
        apply ih (v2 + 1) _ (by omega) (by omega) (by omega)
        refine ⟨hI.wp, hI.wp2, ?_⟩
        intro x hx
        rw [hnext]
        unfold rowsStep
        rw [hsArr, he]
        refine row_spec ⟨grows⟩ labv (startsOf (cells.go ptnv level n (n - 0) 0)).toArray _ v2 nnt _ hv ?_ s.bucket B hB hI.bk
          (bucket_v2_zero H grows (nnt := nnt) h1) x hx
        intro v hvv
        unfold hexTest
        rw [pairCell_test labv _ _ (H.labSmall _ hst.1) (H.labSmall _ hs1), hD0 v hvv,
          adj_eq (hg _ (hlr v hvv)) (H.labSmall _ hst.1),
          adj_eq (hg _ (hlr v hvv)) (H.labSmall _ hs1)]
        simp only [bne_iff_ne, ne_eq]
      · rw [ite_eq_right hp]
        have hsp := cellEnd_spec H.ptnSize hst.1 H.ptnLast
        have hlt : (startsOf (cells.go ptnv level n (n - 0) 0))[v2]! < hce ptnv level ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]!) := by
          rcases Nat.lt_or_ge ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]!) (hce ptnv level ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]!)) with h | h
          · exact h
          · have e : hce ptnv level ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]!) = (startsOf (cells.go ptnv level n (n - 0) 0))[v2]! := by have := hsp.1; omega
            have := hsp.2.2.1; rw [e] at this; have := hst.2; omega
        rw [labNat H hst.1]
        have hw0 : labv[(startsOf (cells.go ptnv level n (n - 0) 0))[v2]!]! / 64 < P.m := by have := H.labSmall _ hst.1; omega
        obtain ⟨lo, hi, e1, a1, a2, a3, a4⟩ := wRange_spec H hM hst.1 P.n ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]!)
          (labv[(startsOf (cells.go ptnv level n (n - 0) 0))[v2]!]! / 64) (labv[(startsOf (cells.go ptnv level n (n - 0) 0))[v2]!]! / 64) (Nat.le_refl _) hlt
          (by rw [H.n_eq]; omega) hw0 (Nat.le_refl _)
        rw [e1]
        simp only
        have hw : ∀ i, (startsOf (cells.go ptnv level n (n - 0) 0))[v2]! ≤ i → i ≤ hce ptnv level ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]!) →
            lo ≤ labv[i]! / 64 ∧ labv[i]! / 64 ≤ hi := by
          intro i hi1 hi2
          by_cases ei : i = (startsOf (cells.go ptnv level n (n - 0) 0))[v2]!
          · subst ei; omega
          · exact a4 i (by omega) hi2
        have hc := wClear_spec hi (hi + 1 - lo) lo s.ws (Nat.le_refl _)
        obtain ⟨ws', e2, hws'⟩ := wFill_spec H hst.1 hw P.n ((startsOf (cells.go ptnv level n (n - 0) 0))[v2]!) (wClear hi (hi + 1 - lo) lo s.ws)
          (Nat.le_refl _) (by omega) (by rw [H.n_eq]; omega)
          (by rw [Nat.sub_self]; exact winRep_empty (fun w h1 h2 => by rw [hc w, ite_eq_left ⟨h1, h2⟩]))
        rw [e2]
        simp only
        rw [winRow_eq]
        apply ih (v2 + 1) _ (by omega) (by omega) (by omega)
        refine ⟨hI.wp, hI.wp2, ?_⟩
        intro x hx
        rw [hnext]
        unfold rowsStep
        rw [hsArr]
        refine row_spec ⟨grows⟩ labv (startsOf (cells.go ptnv level n (n - 0) 0)).toArray _ v2 nnt _ hv ?_ s.bucket B hB hI.bk
          (bucket_v2_zero H grows (nnt := nnt) h1) x hx
        intro v hvv
        rw [decide_eq_true_iff]
        unfold hexTest
        rw [worksetOf_part, hD0 v hvv]
        exact win_test P ws' lo hi _ _ _ hws' a3 (hg _ (hlr v hvv))
    · have : v2 = nnt := by omega
      subst this
      simp only [rows, ite_eq_right hv]
      exact ⟨s, rfl, hI⟩

end

end Track3.Targetcell.Pure
