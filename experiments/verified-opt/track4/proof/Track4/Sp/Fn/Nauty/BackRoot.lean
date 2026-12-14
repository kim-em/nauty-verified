import Track4.Sp.Fn.Nauty.BackTop

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn
open Track4.Sp.NautyState

/-- **`firstpathnode0`'s result at level 1 is `0` or `1`** (`exitValue 1`, unwind targets `< 1`):
`bk_top`'s `kk`. -/
theorem bk_kk (e : Hex.GraphIso.Nauty.Exit) (x : BitVec 64)
    (hx : x.setWidth 32 = BitVec.ofInt 32 (exitValue 1 e).1)
    (hu : ∀ tg sh, e = .unwind tg sh → tg < 1) :
    ∃ kk, kk ≤ 1 ∧ x.setWidth 32 = BitVec.ofNat 32 kk := by
  cases e with
  | done => exact ⟨1, Nat.le_refl _, by rw [hx]; rfl⟩
  | fuel => exact ⟨1, Nat.le_refl _, by rw [hx]; rfl⟩
  | unwind tg sh =>
    have := hu tg sh rfl
    have h0 : tg = 0 := by omega
    subst h0
    exact ⟨0, Nat.zero_le _, by rw [hx]; rfl⟩

end Track4.Sp.Fn.NautyBody
