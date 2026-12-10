import RowSpec
import HexGraphIso.Nauty.Cert.Translator

namespace KrakenPilot

open Hex.GraphIso.Nauty NautyVerified.Proofs.Nextelement

theorem hex_iff_word_rows {n m : Nat} (rows : Array (VSet n)) (perm : Array Nat)
    (word : Nat → Nat → BitVec 64) (p : Nat → Nat)
    (repr : ∀ i < n, ∀ j, rows[i]!.mem j = true ↔ InSet (word i) m j)
    (lookup : ∀ i < n, p i = perm[i]!) (range : ∀ i < n, p i < n) :
    Hex.GraphIso.Nauty.isautom ⟨rows⟩ perm = true ↔ ∀ i < n, RowSpec word m p i i := by
  rw [Hex.GraphIso.Nauty.isautom_iff]
  constructor
  · intro h i hi j lt member
    have hm := (repr i hi j).mpr member
    have hj := VSet.mem_lt hm
    apply (repr _ (range i hi) _).mp
    rw [lookup i hi,lookup j hj]
    exact h i hi j (VSet.mem_toList.mpr hm) lt
  · intro h i hi j member lt
    have hm := VSet.mem_toList.mp member
    have hj := VSet.mem_lt hm
    rw [← lookup i hi,← lookup j hj]
    exact (repr _ (range i hi) _).mpr (h i hi j lt ((repr i hi j).mp hm))

end KrakenPilot
