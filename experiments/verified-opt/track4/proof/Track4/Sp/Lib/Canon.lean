import Track4.Sp.Lib.RomInv
import Track4.Sp.Lib.NautyState
import NautyVerified.Spec.InvPerm

/-!
# Shared lemmas for `fmperm`, `testcanlab` and `updatecan`

* `written`, `written_zero`, `written_succ`, `written_full`, `invPerm_small`: the loop
  `for (i = 0; i < n; ++i) workperm[lab[i]] = i;` (in `testcanlab` and `updatecan`) leaves
  HexGraphIso's `invPerm lab` in `workperm` (Clight `Proofs/Updatecan/Inv.lean`, over `Int`
  cells).
-/

namespace Track4.Sp.Canon

open Hex.GraphIso.Nauty (invPerm)
open NautyVerified.Spec

/-- `workperm`'s cells after writing `lab[0 .. k-1]` over `vals`. -/
def written (lab : Array Nat) (n : Nat) (vals : Nat → Int) (k p : Nat) : Int :=
  if ∃ j < k, lab[j]! = p then ((invPerm.go lab (List.range k) (Array.replicate n 0))[p]! : Int)
  else vals p

theorem written_zero (lab : Array Nat) (n : Nat) (vals : Nat → Int) :
    written lab n vals 0 = vals := by
  funext p; simp [written]

theorem written_succ (lab : Array Nat) (n : Nat) (vals : Nat → Int) (k : Nat) (hk : lab[k]! < n) :
    upd (written lab n vals k) lab[k]! (k : Int) = written lab n vals (k + 1) := by
  funext p
  have hsz : (invPerm.go lab (List.range k) (Array.replicate n 0)).size = n := by
    rw [invPerm_go_size]; simp
  simp only [upd, written, invPerm_go_succ]
  by_cases hp : p = lab[k]!
  · subst hp
    rw [if_pos rfl, if_pos ⟨k, by omega, rfl⟩, Array.getElem!_set!_self _ _ _ (by omega)]
  · rw [if_neg hp, Array.getElem!_set!_ne _ _ _ _ (Ne.symm hp)]
    have : (∃ j < k + 1, lab[j]! = p) ↔ (∃ j < k, lab[j]! = p) :=
      ⟨fun ⟨j, hj, he⟩ => ⟨j, by
        rcases Nat.lt_or_ge j k with h | h
        · exact h
        · exact absurd (show j = k by omega ▸ he).symm hp, he⟩,
       fun ⟨j, hj, he⟩ => ⟨j, by omega, he⟩⟩
    by_cases hex : ∃ j < k, lab[j]! = p
    · rw [if_pos (this.2 hex), if_pos hex]
    · rw [if_neg (fun h => hex (this.1 h)), if_neg hex]

/-- When `lab` hits every vertex, the loop writes HexGraphIso's `invPerm lab`. -/
theorem written_full (lab : Array Nat) (n : Nat) (vals : Nat → Int) (hsz : lab.size = n)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) {p : Nat} (hp : p < n) :
    written lab n vals n p = arrInt (invPerm lab) p := by
  simp only [written, arrInt, if_pos (hsurj p hp), invPerm, hsz]

/-- The cells of `workperm` after the loop are `invPerm lab`'s. -/
theorem written_cells (lab : Array Nat) (n : Nat) (vals : Nat → Int) (hsz : lab.size = n)
    (hsurj : ∀ p < n, ∃ j < n, lab[j]! = p) (a : BitVec 64) :
    CellsAt 4 a (written lab n vals n) n = CellsAt 4 a (arrInt (invPerm lab)) n :=
  CellsAt.congr fun p hp => written_full lab n vals hsz hsurj hp

theorem invPerm_small (lab : Array Nat) (n : Nat) (hsz : lab.size = n) :
    ∀ p < n, (invPerm lab)[p]! < n := by
  intro p hp
  rw [invPerm, hsz]
  exact invPerm_go_lt lab _ n (fun q => by
    by_cases hq : q < n
    · simp [hq]; omega
    · simp [hq]; omega) n (Nat.le_refl _) p

end Track4.Sp.Canon
