import Track4.Fn.T3Refine.State
import Track4.Fn.T3Refine.ModelCE

/-!
# `buildE` keeps `count`'s values `int`s (CT3)

The analogue of `Fast.lean`'s `build_I32` for the iteration-6 list build `buildE`: the stored
cell ends are `cellEnd … ≤ n < 2^30`.
-/

namespace Track3.Refine

theorem cellEnd_le_add (ptn : Nat → Int) (level : Int) : ∀ k j, cellEnd ptn level k j ≤ j + k
  | 0, j => by simp [cellEnd]
  | k + 1, j => by
    rw [cellEnd]; split
    · have := cellEnd_le_add ptn level k (j + 1); omega
    · omega

theorem upd_I32E {c : Nat → Int} {n : Nat} (hc : ∀ i < n, I32 (c i)) (j : Nat) {v : Int}
    (hv : I32 v) : ∀ i < n, I32 (upd c j v i) := by
  intro i hi
  unfold upd
  split
  · exact hv
  · exact hc i hi

theorem buildE_I32 (Q : Par) (hn : Q.n < 2 ^ 30) (ptn : Nat → Int) :
    ∀ (k cell1 prev : Nat) (c : Nat → Int), (∀ i < Q.n, I32 (c i)) →
      ∀ i < Q.n, I32 (buildE Q ptn k cell1 prev c i)
  | 0, _, _, c, hc => hc
  | k + 1, cell1, prev, c, hc => by
    simp only [buildE]
    split
    · rename_i h1
      have he := cellEnd_le_add ptn Q.level (Q.n - cell1) cell1
      have hI : I32 ((cellEnd ptn Q.level (Q.n - cell1) cell1 : Nat) : Int) :=
        ⟨by omega, by omega⟩
      split
      · split
        · exact buildE_I32 Q hn ptn k _ _ _ (upd_I32E (upd_I32E (upd_I32E hc _ hI) _
            ⟨by omega, by omega⟩) _ ⟨by omega, by omega⟩)
        · exact buildE_I32 Q hn ptn k _ _ _ (upd_I32E hc _ hI)
      · exact buildE_I32 Q hn ptn k _ _ c hc
    · exact hc

end Track3.Refine
