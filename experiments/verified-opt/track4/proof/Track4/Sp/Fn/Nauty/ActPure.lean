import Track4.Sp.Lib.NautyTop

/-!
# `nauty()`: pure facts for the `ADDELEMENT` loop (indices 940 to 970)

`for (i = 0; i < n; ++i) { ADDELEMENT(active, i); while (ptn[i]) ++i; }` over
`ptn = initPtn n NAUTY_INFINITY ends`: after `j` passes, `i = (nb_actPre ends j).2` (the start of
cell `j`) and `active` holds `(nb_actPre ends j).1`; cell `j` ends at `ends[j]`, the first `ptn`
zero at or after its start. `nb_actPre_all` turns the final value into `initActive n ends`
(copied from the Clight `Proofs/Top/Ptn.lean`, `actStep`/`actPre`).
-/

open Hex.GraphIso.Nauty hiding Search

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

/-- One step of `initActive`'s fold. -/
def nb_actStep {n : Nat} (p : VSet n × Nat) (e : Nat) : VSet n × Nat := (p.1.insert p.2, e + 1)

/-- `initActive`'s fold over the first `j` cell ends. -/
def nb_actPre {n : Nat} (ends : List Nat) (j : Nat) : VSet n × Nat :=
  (ends.take j).foldl nb_actStep (.empty, 0)

theorem nb_actPre_zero {n : Nat} (ends : List Nat) : nb_actPre (n := n) ends 0 = (.empty, 0) := rfl

theorem nb_actPre_succ {n : Nat} (ends : List Nat) {j : Nat} (hj : j < ends.length) :
    nb_actPre (n := n) ends (j + 1) = nb_actStep (nb_actPre ends j) ends[j] := by
  simp only [nb_actPre]
  rw [List.take_succ, List.getElem?_eq_getElem hj, Option.toList_some, List.foldl_append]
  rfl

theorem nb_actPre_all {n : Nat} (ends : List Nat) :
    (nb_actPre (n := n) ends ends.length).1 = initActive n ends := by
  simp only [nb_actPre, List.take_length, initActive]
  rfl

/-- The start of cell `j`: `0`, or one past the previous end. -/
theorem nb_actPre_snd {n : Nat} (ends : List Nat) {j : Nat} (hj : j < ends.length) :
    (nb_actPre (n := n) ends (j + 1)).2 = ends[j] + 1 := by
  rw [nb_actPre_succ ends hj]; rfl

theorem nb_initPtn_get {n a : Nat} {ends : List Nat} {q : Nat} (hq : q < n) :
    (initPtn n a ends)[q]! = if q ∈ ends then 0 else a := by
  unfold initPtn
  suffices ∀ (l : List Nat) (p : Array Nat), p.size = n →
      (l.foldl (fun ptn e => ptn.set! e 0) p)[q]! = if q ∈ l then 0 else p[q]! by
    rw [this ends _ (by simp)]
    simp [hq]
  intro l
  induction l with
  | nil => intro p _; simp
  | cons e l ih =>
    intro p hp
    simp only [List.foldl_cons]
    rw [ih _ (by simp [hp])]
    by_cases hql : q ∈ l
    · simp [hql]
    · by_cases hqe : q = e
      · subst hqe
        rw [if_neg hql, Array.getElem!_set!_self _ _ _ (by omega), if_pos (List.mem_cons_self ..)]
      · rw [if_neg hql, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hqe), if_neg (by simp [hqe, hql])]

/-- Inside cell `j` (from its start, before its end) `ptn` is nonzero; at its end it is zero. -/
theorem nb_cell_scan {n a : Nat} {ends : List Nat} (ha : a ≠ 0) (hsort : ends.Pairwise (· < ·))
    (hlt : ∀ e ∈ ends, e < n) {j : Nat} (hj : j < ends.length) {i : Nat}
    (hi : (nb_actPre (n := n) ends j).2 ≤ i) :
    (i < ends[j] → (initPtn n a ends)[i]! ≠ 0) ∧
      (i = ends[j] → (initPtn n a ends)[i]! = 0) := by
  have hen := hlt _ (List.getElem_mem hj)
  refine ⟨fun hie => ?_, fun hie => ?_⟩
  · rw [nb_initPtn_get (by omega), if_neg ?_]; exact ha
    intro hmem
    obtain ⟨k, hk, hke⟩ := List.getElem_of_mem hmem
    rcases Nat.lt_or_ge k j with hkj | hkj
    · -- `ends[k] ≤ ends[j-1] < start ≤ i`
      cases j with
      | zero => omega
      | succ j' =>
        rw [nb_actPre_snd ends (by omega)] at hi
        have : ends[k] ≤ ends[j'] := by
          rcases Nat.lt_or_ge k j' with h | h
          · exact Nat.le_of_lt (List.pairwise_iff_getElem.1 hsort k j' hk (by omega) h)
          · have : k = j' := by omega
            subst this; exact Nat.le_refl _
        omega
    · rcases Nat.lt_or_ge j k with hjk | hjk
      · have := List.pairwise_iff_getElem.1 hsort j k hj hk hjk; omega
      · have : k = j := by omega
        subst this; omega
  · rw [nb_initPtn_get (by omega), if_pos (hie ▸ List.getElem_mem hj)]

/-- The start of cell `j` is at most its end. -/
theorem nb_start_le {n : Nat} {ends : List Nat} (hsort : ends.Pairwise (· < ·)) {j : Nat}
    (hj : j < ends.length) : (nb_actPre (n := n) ends j).2 ≤ ends[j] := by
  cases j with
  | zero => simp [nb_actPre_zero]
  | succ j' =>
    rw [nb_actPre_snd ends (by omega)]
    exact List.pairwise_iff_getElem.1 hsort j' (j' + 1) (by omega) hj (by omega)

/-- Cells end before `n`, the last one at `n - 1`: a cell's end `+ 1` is below `n` exactly when it
is not the last cell. -/
theorem nb_end_last {n : Nat} {ends : List Nat} (hsort : ends.Pairwise (· < ·))
    (hlt : ∀ e ∈ ends, e < n) (hlast : n - 1 ∈ ends) {j : Nat} (hj : j < ends.length) :
    (ends[j] + 1 < n ↔ j + 1 < ends.length) := by
  have hen := hlt _ (List.getElem_mem hj)
  obtain ⟨t, ht, hte⟩ := List.getElem_of_mem hlast
  constructor
  · intro h
    refine Decidable.byContradiction fun hc => ?_
    have : j = ends.length - 1 := by omega
    have htj : t ≤ j := by omega
    rcases Nat.lt_or_ge t j with h1 | h1
    · have := List.pairwise_iff_getElem.1 hsort t j ht hj h1; omega
    · have : t = j := by omega
      subst this; omega
  · intro h
    have := List.pairwise_iff_getElem.1 hsort j (j + 1) hj h (by omega)
    have := hlt _ (List.getElem_mem h)
    omega

end Track4.Sp.Fn.NautyBody
