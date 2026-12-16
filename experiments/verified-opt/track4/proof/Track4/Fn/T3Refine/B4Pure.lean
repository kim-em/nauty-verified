import Track4.Fn.T3Refine.NcCountBlocks

/-!
# DQ-B4 (`t3_rb4`): 16-bit lanes, pure part

`t3_rb4` runs on a split cell with `bmax - bmin ≤ 3` and `n ≤ 65535`. It keeps the bucket
entries `bucket[bmin .. bmax]` (at most four) in the 16-bit lanes of one 64-bit register:
`lanes f b m = f b + 2^16 f (b+1) + ... + 2^(16 (m-1)) f (b+m-1)`. With every entry in
`[0, 2^16)` (`LaneOK`), lane `c` is `(lanes / 2^(16 c)) % 2^16` (`lanes_get`), and adding
`2^(16 c)` increments lane `c` (`lanes_inc`) without carrying into lane `c + 1`.

* tally: `rsi = Σ 2^(16 (count[i] - bmin))` over the members is `lanes` of the histogram
  `ncTB` (`lanes_tally`);
* the counts are `≤ len ≤ n < 2^16`, and the positions `≤ cell2 + 1 ≤ n < 2^16`, so no lane ever
  carries (the lemmas' `LaneOK` hypotheses).
-/

namespace Track3.Refine

set_option linter.deprecated false

/-- The lanes `f b, f (b+1), .., f (b+m-1)`, 16 bits each, the first lowest. -/
def lanes (f : Nat → Int) (b : Nat) : Nat → Nat
  | 0 => 0
  | m + 1 => (f b).toNat + 65536 * lanes f (b + 1) m

/-- Every lane value is in `[0, 2^16)`. -/
def LaneOK (f : Nat → Int) (b m : Nat) : Prop := ∀ k < m, 0 ≤ f (b + k) ∧ f (b + k) < 65536

theorem LaneOK.tail {f : Nat → Int} {b m : Nat} (h : LaneOK f b (m + 1)) : LaneOK f (b + 1) m :=
  fun k hk => by have := h (k + 1) (by omega); rwa [show b + (k + 1) = b + 1 + k by omega] at this

theorem LaneOK.head {f : Nat → Int} {b m : Nat} (h : LaneOK f b (m + 1)) : 0 ≤ f b ∧ f b < 65536 := by
  have := h 0 (by omega); rwa [Nat.add_zero] at this

theorem lanes_lt (f : Nat → Int) : ∀ m b, LaneOK f b m → lanes f b m < 65536 ^ m
  | 0, _, _ => by simp [lanes]
  | m + 1, b, h => by
    have ih := lanes_lt f m (b + 1) h.tail
    have h0 := h.head
    simp only [lanes, Nat.pow_succ]
    have : (f b).toNat < 65536 := by omega
    have : 65536 * lanes f (b + 1) m ≤ 65536 * (65536 ^ m - 1) := Nat.mul_le_mul_left _ (by omega)
    have : 65536 * (65536 ^ m - 1) + 65536 = 65536 ^ m * 65536 := by
      have := Nat.one_le_two_pow (n := 16 * m)
      rw [show (65536 : Nat) ^ m = 2 ^ (16 * m) by rw [Nat.pow_mul]]
      rw [Nat.mul_sub, Nat.mul_one, Nat.mul_comm]
      have : 65536 ≤ 2 ^ (16 * m) * 65536 := by omega
      omega
    omega

theorem lanes_mod {f : Nat → Int} {b m : Nat} (h : LaneOK f b (m + 1)) :
    lanes f b (m + 1) % 65536 = (f b).toNat ∧ lanes f b (m + 1) / 65536 = lanes f (b + 1) m := by
  have h0 := h.head
  simp only [lanes]
  constructor <;> omega

theorem lanes_get (f : Nat → Int) : ∀ m b c, c < m → LaneOK f b m →
    lanes f b m / 2 ^ (16 * c) % 65536 = (f (b + c)).toNat
  | 0, _, _, hc, _ => absurd hc (by omega)
  | m + 1, b, 0, _, h => by simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]; exact (lanes_mod h).1
  | m + 1, b, c + 1, hc, h => by
    have ih := lanes_get f m (b + 1) c (by omega) h.tail
    rw [show 16 * (c + 1) = 16 + 16 * c by omega, Nat.pow_add, ← Nat.div_div_eq_div_mul,
      show (2 : Nat) ^ 16 = 65536 by rfl, (lanes_mod h).2, ih, show b + 1 + c = b + (c + 1) by omega]

theorem lanes_congr (f g : Nat → Int) : ∀ m b, (∀ k < m, f (b + k) = g (b + k)) →
    lanes f b m = lanes g b m
  | 0, _, _ => rfl
  | m + 1, b, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    simp only [lanes, h0]
    rw [lanes_congr f g m (b + 1) (fun k hk => by
      have := h (k + 1) (by omega); rwa [show b + (k + 1) = b + 1 + k by omega] at this)]

theorem lanes_inc (f : Nat → Int) : ∀ m b c, c < m → 0 ≤ f (b + c) →
    lanes (upd f (b + c) (f (b + c) + 1)) b m = lanes f b m + 2 ^ (16 * c)
  | 0, _, _, hc, _ => absurd hc (by omega)
  | m + 1, b, 0, _, h => by
    simp only [Nat.add_zero, Nat.mul_zero, Nat.pow_zero] at h ⊢
    have e : lanes (upd f b (f b + 1)) (b + 1) m = lanes f (b + 1) m :=
      lanes_congr _ _ m (b + 1) (fun k _ => by simp only [upd]; rw [if_neg (by omega)])
    simp only [lanes, e, upd, ite_true]; omega
  | m + 1, b, c + 1, hc, h => by
    have ih := lanes_inc f m (b + 1) c (by omega) (by rwa [show b + 1 + c = b + (c + 1) by omega])
    rw [show b + 1 + c = b + (c + 1) by omega] at ih
    simp only [lanes, ih]
    have : upd f (b + (c + 1)) (f (b + (c + 1)) + 1) b = f b := by simp only [upd]; rw [if_neg (by omega)]
    rw [this, show 16 * (c + 1) = 16 * c + 16 by omega, Nat.pow_add]
    rw [Nat.mul_add, show (2 : Nat) ^ 16 = 65536 by rfl, Nat.mul_comm (2 ^ (16 * c)) 65536]; omega

theorem lanes_zero (f : Nat → Int) : ∀ m b, (∀ k < m, f (b + k) = 0) → lanes f b m = 0
  | 0, _, _ => rfl
  | m + 1, b, h => by
    have h0 := h 0 (by omega)
    rw [Nat.add_zero] at h0
    simp only [lanes, h0, lanes_zero f m (b + 1) (fun k hk => by
      have := h (k + 1) (by omega); rwa [show b + (k + 1) = b + 1 + k by omega] at this)]
    rfl

/-- Four lanes fit in 64 bits. -/
theorem lanes_lt64 {f : Nat → Int} {b m : Nat} (h : LaneOK f b m) (hm : m ≤ 4) : lanes f b m < 2 ^ 64 := by
  have := lanes_lt f m b h
  have : 65536 ^ m ≤ 65536 ^ 4 := Nat.pow_le_pow_right (by decide) hm
  have : (65536 : Nat) ^ 4 = 2 ^ 64 := by decide
  omega

/-- The tally's start: no member counted. -/
theorem lanes_tally0 (cnt B0 : Nat → Int) (cell1 bmin bmax : Nat) :
    lanes (ncTB cnt B0 cell1 bmin bmax 0) bmin (bmax + 1 - bmin) = 0 :=
  lanes_zero _ _ _ fun k hk => by
    simp only [ncTB, ncHist_zero]; rw [if_pos ⟨by omega, by omega⟩]

/-- The histogram's lanes are in range while `len < 2^16`. -/
theorem laneOK_tally (cnt B0 : Nat → Int) (cell1 bmin bmax len : Nat) (hl : len < 65536) :
    LaneOK (ncTB cnt B0 cell1 bmin bmax len) bmin (bmax + 1 - bmin) := fun k hk => by
  simp only [ncTB]; rw [if_pos ⟨by omega, by omega⟩]
  have := ncHist_nonneg cnt cell1 len (bmin + k); have := ncHist_le cnt cell1 len (bmin + k)
  omega

/-- **One tally step**: adding `2^(16 (count - bmin))` counts the member in its lane. -/
theorem lanes_tally (cnt B0 : Nat → Int) (cell1 bmin bmax len : Nat)
    (h1 : (bmin : Int) ≤ cnt (cell1 + len)) (h2 : cnt (cell1 + len) ≤ bmax) :
    lanes (ncTB cnt B0 cell1 bmin bmax (len + 1)) bmin (bmax + 1 - bmin) =
      lanes (ncTB cnt B0 cell1 bmin bmax len) bmin (bmax + 1 - bmin) +
        2 ^ (16 * ((cnt (cell1 + len)).toNat - bmin)) := by
  generalize hc : (cnt (cell1 + len)).toNat - bmin = c
  have hcv : cnt (cell1 + len) = ((bmin + c : Nat) : Int) := by omega
  have e : ∀ k < bmax + 1 - bmin, ncTB cnt B0 cell1 bmin bmax (len + 1) (bmin + k) =
      upd (ncTB cnt B0 cell1 bmin bmax len) (bmin + c)
        (ncTB cnt B0 cell1 bmin bmax len (bmin + c) + 1) (bmin + k) := by
    intro k hk
    have hk' : bmin ≤ bmin + k ∧ bmin + k ≤ bmax := ⟨by omega, by omega⟩
    by_cases hkc : k = c
    · subst hkc
      simp only [ncTB, upd, if_pos hk', ite_true, ncHist_succ', hcv]
    · simp only [ncTB, upd, if_pos hk', ncHist_succ', hcv, if_neg (show bmin + k ≠ bmin + c by omega)]
      simp only [show ¬ (((bmin + c : Nat) : Int) = ((bmin + k : Nat) : Int)) by omega, ite_false, Int.add_zero]
  rw [lanes_congr _ _ _ bmin e, lanes_inc _ _ bmin c (by omega)]
  simp only [ncTB]; rw [if_pos ⟨by omega, by omega⟩]; exact ncHist_nonneg _ _ _ _

end Track3.Refine
