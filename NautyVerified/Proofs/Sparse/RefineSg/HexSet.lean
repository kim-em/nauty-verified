import NautyVerified.Proofs.Sparse.RefineSg.Model
import NautyVerified.Spec.Setwords

/-!
# The model's set words against `VSet`

`ADDELEMENT`, `DELELEMENT` and `ISELEMENT` on the `active` words (as for dense
`refine_cells`, whose model has the same words).
-/

namespace NautyVerified.Sparse.RefineSg

open NautyVerified.Spec Hex.GraphIso.Nauty

theorem bit_eq (c : Nat) : bit c = bitAt (c % 64) := by
  have h : ∀ j : Fin 64, (1#64 <<< 63) >>> j.val = BitVec.ofNat 64 (2 ^ (63 - j.val)) := by
    decide
  exact h ⟨c % 64, Nat.mod_lt _ (by decide)⟩

theorem setRep_addElt {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) {c : Nat}
    (hc : c < n) : SetRep (addElt a c) M (s.insert c) := by
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_insert_of_lt s hc, ← h.2 u hu]
  simp only [SetwordsMem, addElt, upd, bit_eq]
  by_cases hw : u / 64 = c / 64
  · rw [ite_eq_left hw, BitVec.getMsbD_or,
      getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hw]
    by_cases huc : u = c
    · subst huc; simp
    · have : u % 64 ≠ c % 64 := fun h' => huc (by omega)
      simp [this, Ne.symm huc]
  · rw [ite_eq_right hw]
    have : c ≠ u := fun h' => hw (by rw [h'])
    simp [this]

theorem setRep_delElt {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) (c : Nat) :
    SetRep (delElt a c) M (s.erase c) := by
  refine ⟨h.1, fun u hu => ?_⟩
  rw [VSet.mem_erase, ← h.2 u hu]
  simp only [SetwordsMem, delElt, upd, bit_eq]
  by_cases hw : u / 64 = c / 64
  · rw [ite_eq_left hw, BitVec.getMsbD_and, BitVec.getMsbD_not,
      getMsbD_bitAt (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)), hw]
    by_cases huc : u = c
    · subst huc; simp
    · have : u % 64 ≠ c % 64 := fun h' => huc (by omega)
      simp [this, Ne.symm huc, Nat.mod_lt u (by decide : 64 > 0)]
  · rw [ite_eq_right hw]
    have : c ≠ u := fun h' => hw (by rw [h'])
    simp [this]

theorem and_bitAt_ne (x : BitVec 64) {j : Nat} (hj : j < 64) :
    (x &&& bitAt j != 0) = x.getMsbD j := by
  by_cases hx : x.getMsbD j
  · rw [hx]
    have : x &&& bitAt j ≠ 0 := fun h0 => by
      have := congrArg (fun y => y.getMsbD j) h0
      simp [BitVec.getMsbD_and, getMsbD_bitAt hj hj, hx] at this
    simpa using this
  · simp only [Bool.not_eq_true] at hx
    rw [hx]
    have : x &&& bitAt j = 0 := by
      apply BitVec.eq_of_getMsbD_eq
      intro i hi
      rw [BitVec.getMsbD_and, getMsbD_bitAt hj hi]
      by_cases hij : i = j
      · subst hij; simp [hx]
      · simp [hij]
    simp [this]

theorem isElt_eq {n M : Nat} {a : Nat → BitVec 64} {s : VSet n} (h : SetRep a M s) {c : Nat}
    (hc : c < 64 * M) : isElt a c = s.mem c := by
  rw [← h.2 c hc]
  simp only [isElt, bit_eq, SetwordsMem]
  exact and_bitAt_ne _ (Nat.mod_lt _ (by decide))

end NautyVerified.Sparse.RefineSg
