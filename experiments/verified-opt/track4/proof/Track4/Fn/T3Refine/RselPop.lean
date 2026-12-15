import Track4.Fn.T3Refine.Model

/-!
# The single-word count (iteration 12, DM-S1): `popcnt(row[w] & mask)` is the bit tests

`t3_rsel`'s count loop computes `POPCOUNT(g[stride v + w] & r13)` for one word `w`:
* pair mode with `v1`, `v2` in one word, `r13 = bit v1 | bit v2`: `pop_pair` (the two bit
  tests of `vcount`, one if `v2 = v1`);
* window mode with `wn = 1`, `r13 = workset[wlo]`: `pop_win` (the one-word `winCount`).
-/

namespace Track3.Refine

theorem bit_twoPow_all : ∀ k : Fin 64, (1#64 <<< 63) >>> k.val = BitVec.twoPow 64 (63 - k.val) := by
  decide +kernel

/-- `bit c` is `2 ^ (63 - c % 64)`. -/
theorem bit_twoPow (c : Nat) : bit c = BitVec.twoPow 64 (63 - c % 64) :=
  bit_twoPow_all ⟨c % 64, Nat.mod_lt _ (by decide)⟩

theorem cpop_twoPow_all : ∀ i : Fin 64, (BitVec.twoPow 64 i.val).cpop.toNat = 1 := by
  decide +kernel

theorem cpop_twoPow2_all : ∀ i j : Fin 64, i ≠ j →
    (BitVec.twoPow 64 i.val ||| BitVec.twoPow 64 j.val).cpop.toNat = 2 := by
  decide +kernel

theorem twoPow_ne_zero64 (i : Nat) (hi : i < 64) : BitVec.twoPow 64 i ≠ 0#64 := by
  intro h
  have := congrArg (fun x => x.getLsbD i) h
  simp [hi] at this

/-- One bit test: `x & bit c ≠ 0` is `x`'s bit at `bit c`'s position. -/
theorem and_bit_ne (x : BitVec 64) (c : Nat) :
    (x &&& bit c != 0) = x.getLsbD (63 - c % 64) := by
  rw [bit_twoPow, BitVec.and_twoPow]
  split
  · rename_i h
    rw [h]; simpa using twoPow_ne_zero64 _ (by omega)
  · rename_i h
    simp [h]

/-- **The pair count**: `v1`, `v2` in one word. -/
theorem pop_pair (x : BitVec 64) (a b : Nat) (hab : a / 64 = b / 64) :
    (x &&& (bit a ||| bit b)).cpop.toNat =
      (if (x &&& bit a != 0) = true then 1 else 0) +
        (if b ≠ a ∧ (x &&& bit b != 0) = true then 1 else 0) := by
  rw [and_bit_ne, and_bit_ne]
  by_cases he : b = a
  · subst he
    rw [BitVec.or_self, bit_twoPow, BitVec.and_twoPow]
    split
    · rename_i h; rw [h, cpop_twoPow_all ⟨63 - b % 64, by omega⟩]; simp
    · rename_i h; simp [h, BitVec.cpop_zero]
  · have hm : a % 64 ≠ b % 64 := by omega
    rw [bit_twoPow, bit_twoPow, BitVec.and_or_distrib_left, BitVec.and_twoPow, BitVec.and_twoPow]
    simp only [ne_eq, he, not_false_eq_true, true_and]
    have hij : (⟨63 - a % 64, by omega⟩ : Fin 64) ≠ ⟨63 - b % 64, by omega⟩ := by
      intro h; have := congrArg Fin.val h; simp at this; omega
    cases ha : x.getLsbD (63 - a % 64) <;> cases hb : x.getLsbD (63 - b % 64)
    · simp
    · simpa using cpop_twoPow_all ⟨63 - b % 64, by omega⟩
    · simpa using cpop_twoPow_all ⟨63 - a % 64, by omega⟩
    · simpa using cpop_twoPow2_all _ _ hij

/-- **The pair-mode `vcount`** from the single-word count (`v1`, `v2` in word `v1 / 64`). -/
theorem vcount_pair_word (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (hp : sp.pair = true)
    (hw : sp.v1 / 64 = sp.v2 / 64) (v : Nat) :
    vcount P ws sp v = (P.g (P.m * v + sp.v1 / 64) &&& (bit sp.v1 ||| bit sp.v2)).cpop.toNat := by
  rw [pop_pair _ _ _ hw]
  simp only [vcount, hp, ↓reduceIte, adj, hw]
  first | rfl | (congr 1 <;> (split <;> split <;> simp_all))

/-- **The window-mode `vcount`** for a one-word window. -/
theorem vcount_win1 (P : Par) (ws : Nat → BitVec 64) (sp : Spl) (hp : sp.pair = false)
    (hw : sp.wn = 1) (v : Nat) :
    vcount P ws sp v = (P.g (P.m * v + sp.wlo) &&& ws sp.wlo).cpop.toNat := by
  simp only [vcount, hp, Bool.false_eq_true, ↓reduceIte, winCount, hw, List.range_one,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, BitVec.and_comm]

end Track3.Refine
