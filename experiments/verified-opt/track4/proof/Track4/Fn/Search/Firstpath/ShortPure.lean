import HexGraphIso.Nauty.Search.State

/-!
# `shortprune` on a nonempty workspace (pure)

`shortprune_last`: verbatim copy of Clight `NautyVerified/Proofs/Search/Node/Prune.lean`'s lemma
(that module is not importable here): with at least one stored pair, `shortprune` intersects
with the last pair's `mcr`.
-/

namespace Track4Sweep

open Hex.GraphIso.Nauty

variable {n : Nat}

/-- The last stored pair's `mcr`. -/
theorem shortprune_last {κ : Type} {cell : VSet n} {st : SearchState n κ} (h : 0 < st.autos.size) :
    shortprune cell st = cell.inter st.autos[st.autos.size - 1]!.2 := by
  unfold shortprune
  rw [Array.back?_eq_getElem?, getElem?_pos st.autos (st.autos.size - 1) (by omega)]
  simp [getElem!_pos st.autos (st.autos.size - 1) (by omega)]

end Track4Sweep
