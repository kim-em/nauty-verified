import Track4.Sp.Fn.Search.SInv
import HexGraphIso.Nauty.Sparse.GraphProps

/-!
# `SRest` across the sparse classification (hand-maintained; spOtherA)

The dense `SRest.classify` (dense `Fn/Search/SInv.lean`, via `classifyCanon`) restated for the
sparse classification `Track4.Sp.Hx.classify` (`= Sparse.classify`, `Hx.classify_eq`).
Inputs: `sparse_testcanlab_range` (`-1 ≤ c ≤ 1`, prefix `≤ n`; the mvcgen pattern of
`Sparse.testcanlab_bound`) and `Sparse.updatecan_sizes` (for `canongSize`).
-/

namespace Track4.Sp.NautyState

open NautyVerified.Spec NautyVerified.Spec.SearchInf
open Hex.GraphIso.Nauty hiding Search
open Std.Do

set_option mvcgen.warning false
set_option linter.unusedSimpArgs false

variable {n : Nat}

/-- `testcanlab_sg`'s comparison is `-1`, `0` or `1`, and its prefix is at most `n`. -/
theorem sparse_testcanlab_range (g : Sparse.Graph n) (R : Sparse.Rows n) (lab : Array Nat) :
    -1 ≤ (Sparse.testcanlab g R lab).1 ∧ (Sparse.testcanlab g R lab).1 ≤ 1 ∧
      (Sparse.testcanlab g R lab).2 ≤ n := by
  unfold Sparse.testcanlab
  apply Id.of_wp_run_eq rfl (fun r : Int × Nat => -1 ≤ r.1 ∧ r.1 ≤ 1 ∧ r.2 ≤ n)
  mvcgen invariants
  | inv1 => ⇓⟨_, s⟩ => ⌜∀ r, s.1 = some r → -1 ≤ r.1 ∧ r.1 ≤ 1 ∧ r.2 ≤ n⌝
  | inv2 => ⇓⟨_, _⟩ => ⌜True⌝
  | inv3 => ⇓⟨_, _⟩ => ⌜True⌝
  | inv4 => ⇓⟨_, s⟩ => ⌜∀ r, s.1 = some r → -1 ≤ r.1 ∧ r.1 ≤ 1 ∧ r.2 ≤ n⌝
  with grind

/-- `updatecan_sg` keeps the store's offset array size. -/
theorem sparse_update_offsets (g : Sparse.Graph n) (s : Sparse.Storage n) (lab : Array Nat)
    (same : Nat) : (s.update g lab same).offsets.size = s.offsets.size :=
  (Sparse.updatecan_sizes g s.toRows lab same).1

private theorem ite_of {α : Type} {P : α → Prop} {c : Prop} [Decidable c] {a b : α}
    (ha : c → P a) (hb : ¬c → P b) : P (if c then a else b) := by
  by_cases h : c
  · rw [if_pos h]; exact ha h
  · rw [if_neg h]; exact hb h

/-- `SRest` across the canonical-label part of the sparse classification. -/
theorem SRest.classify {ctx : Hex.SparseGraph n} {level numcells : Nat} {st : Search n}
    (h : SRest st) (hlab : ∀ i < n, st.lab[i]! < n) :
    SRest (Track4.Sp.Hx.classify ctx level numcells st).2 ∧
      ∀ sr, (Track4.Sp.Hx.classify ctx level numcells st).1 = .better sr → sr ≤ n := by
  have hc1 : ∀ s : Search n, SRest s → SRest { s with compCanon := 1 } := fun s hs' => by
    have := hs'.scalars
    exact { hs' with scalars := by simp only; omega }
  have hu : ∀ s : Search n, SRest s →
      SRest { s with
          canong := Track4.Sp.Hx.updatecan ctx s.canong s.canonlab s.samerows
          samerows := n
          compCanon := (Track4.Sp.Hx.testcanlab ctx
            (Track4.Sp.Hx.updatecan ctx s.canong s.canonlab s.samerows) s.lab).1 } := fun s hs' => by
    have := hs'.scalars
    obtain ⟨r1, r2, -⟩ : -1 ≤ (Track4.Sp.Hx.testcanlab ctx
        (Track4.Sp.Hx.updatecan ctx s.canong s.canonlab s.samerows) s.lab).1 ∧
        (Track4.Sp.Hx.testcanlab ctx
          (Track4.Sp.Hx.updatecan ctx s.canong s.canonlab s.samerows) s.lab).1 ≤ 1 ∧ True :=
      ⟨(sparse_testcanlab_range _ _ _).1, (sparse_testcanlab_range _ _ _).2.1, trivial⟩
    exact { hs' with
      samerows := Nat.le_refl _
      canongSize := by
        simp only [Track4.Sp.Hx.updatecan, sparse_update_offsets]; exact hs'.canongSize
      scalars := by simp only; omega }
  have hb : ∀ s : Search n, (Track4.Sp.Hx.testcanlab ctx
      (Track4.Sp.Hx.updatecan ctx s.canong s.canonlab s.samerows) s.lab).2 ≤ n := fun s =>
    (sparse_testcanlab_range (.ofGraph ctx) _ s.lab).2.2
  have hsc : ∀ i < n, (Hex.GraphIso.Nauty.scatter st.firstlab st).lab[i]! < n := by
    simpa [NautyVerified.Spec.scatter_eq] using hlab
  have hsf := h.scatter hlab st.firstlab
  unfold Track4.Sp.Hx.classify
  simp only [Id.run, pure, bind]
  refine ⟨?_, fun sr e => ?_⟩
  · simp only [apply_ite Prod.snd]
    generalize Hex.GraphIso.Nauty.scatter st.firstlab st = s1 at hsf hsc ⊢
    repeat' refine ite_of (P := fun x => SRest x) (fun _ => ?_) (fun _ => ?_)
    all_goals first
      | exact h | exact hsf
      | exact hc1 _ hsf | exact hc1 _ h | exact hu _ hsf | exact hu _ h
      | exact (hc1 _ hsf).scatter hsc _ | exact (hc1 _ h).scatter hlab _
      | exact (hu _ hsf).scatter hsc _ | exact (hu _ h).scatter hlab _
      | exact hsf.scatter hsc _ | exact h.scatter hlab _
  · simp only [apply_ite Prod.fst] at e
    generalize Hex.GraphIso.Nauty.scatter st.firstlab st = s1 at hsf hsc e
    revert e
    repeat' refine ite_of (P := fun x => x = Generic.Leaf.better sr → sr ≤ n) (fun _ => ?_) (fun _ => ?_)
    all_goals intro e
    all_goals first
      | (cases e; done) | (cases e; exact Nat.zero_le _) | (cases e; exact hb _)

end Track4.Sp.NautyState
