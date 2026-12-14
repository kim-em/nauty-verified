import HexGraphIso.Nauty.Equitable.Step
import HexGraphIso.Nauty.SmallCell.Count

/-!
# `lab` stays injective through `refine`

`refine`'s callers pass a labelling that is a permutation of `0 .. n-1`
(`lab.toList.Perm (List.range n)`). Each step of HexGraphIso's refinement loop
permutes `lab` within cells, so it stays injective on `0 .. n-1` (`LabInj`), and the
nontrivial pass may use that its splitter's members are distinct.

- `labInj_of_perm_range`: a permutation of `0 .. n-1` is injective;
- `perm_range_of_surj`: a surjective labelling of size `n` is a permutation of `0 .. n-1`
  (a copy of `Dispatch.perm_range_of_surj`, which the refine proofs do not import);
- `GSymm`: the graph's rows are symmetric, which the callers also pass;
- `labInj_refineStep`: one `refineStep` keeps `LabInj` (a copy of HexGraphIso's private
  lemma in `Equitable/Fix.lean`).
-/

namespace NautyVerified.Proofs.Refine

open Hex.GraphIso.Nauty

/-- The graph's rows are symmetric: `w ∈ g[v]` iff `v ∈ g[w]`, for vertices below `n`. -/
def GSymm {n : Nat} (ctx : Ctx n) : Prop :=
  ∀ u w, u < n → w < n → (ctx.g[u]!).mem w = (ctx.g[w]!).mem u

theorem labInj_of_perm_range {lab : Array Nat} {n : Nat} (hs : lab.size = n)
    (hp : lab.toList.Perm (List.range n)) : LabInj lab n := by
  intro i j hi hj he
  have hnd : lab.toList.Nodup := hp.nodup_iff.2 List.nodup_range
  rw [getElem!_pos lab i (by omega), getElem!_pos lab j (by omega)] at he
  have he' : lab.toList[i]'(by simp; omega) = lab.toList[j]'(by simp; omega) := by
    simpa only [Array.getElem_toList] using he
  have hpw := List.pairwise_iff_getElem.1 hnd
  rcases Nat.lt_trichotomy i j with h | h | h
  · exact absurd he' (hpw i j (by simp; omega) (by simp; omega) h)
  · exact h
  · exact absurd he'.symm (hpw j i (by simp; omega) (by simp; omega) h)

/-- A labelling of size `n` taking every value below `n` is a permutation of `0 .. n-1`. -/
theorem perm_range_of_surj {lab : Array Nat} {n : Nat} (hs : lab.size = n)
    (hsurj : ∀ v < n, ∃ i < n, lab[i]! = v) : lab.toList.Perm (List.range n) := by
  refine (Hex.GraphIso.Nauty.perm_of_nodup_subset (List.range n) lab.toList List.nodup_range
    (fun v hv => ?_) (by simp [hs])).symm
  obtain ⟨i, hi, rfl⟩ := hsurj v (List.mem_range.1 hv)
  rw [getElem!_pos lab i (by omega), ← Array.getElem_toList]
  exact List.getElem_mem _

theorem labInj_refineStep {n : Nat} {ctx : Ctx n} {level split1 : Nat} {st : RefineSt n}
    (hok : StOk n level st) (hinj : LabInj st.lab n) :
    LabInj (refineStep ctx level split1 st).lab n := by
  have hps := hok.ptnSize
  have hend := hok.ptnEnd
  have hendn : st.ptn[n - 1]! ≤ level := by
    have h := hend
    rw [hps] at h
    exact h
  have hRI : RefInv level st.lab st.ptn (refineStep ctx level split1 st) :=
    refInv_refineStep ⟨rfl, rfl, fun _ h => h, cellsPerm_refl _ _ _⟩
      (Nat.le_of_eq hps.symm) (hok.labSize.trans hps.symm) hend
  exact labInj_of_perm
    (cellsPerm_segN_perm hRI.perm (Nat.le_of_eq hps.symm) hend hendn).symm hinj

end NautyVerified.Proofs.Refine
