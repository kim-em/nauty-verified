/-!
# The last element of a setword

`isautom` visits the members of a nonzero setword `y` from its least
significant set bit, the last element `c` of `y` in nauty's order (`IsLast y c`):
`x = (y & -y) - 1` has the bits after `c` (`low_mask_getMsbD`); clearing the
least significant bit of `x` and decrementing `b` from 63 until `x` is zero
leaves `b = c` (`tz_step`, `tz_done`); `y & (y - 1)` drops `c` from `y`
(`and_sub_one_getMsbD`).
-/

namespace NautyVerified.Proofs.Isautom

/-- `c` is the last element of `y`: bit `c` (from the most significant end) is set,
and no later bit is. -/
def IsLast (y : BitVec 64) (c : Nat) : Prop :=
  c < 64 ∧ y.getMsbD c = true ∧ ∀ j, c < j → j < 64 → y.getMsbD j = false

theorem exists_last_lt (y : BitVec 64) :
    ∀ n, n ≤ 64 → (∃ i < n, y.getMsbD i = true) →
      ∃ c < n, y.getMsbD c = true ∧ ∀ j, c < j → j < n → y.getMsbD j = false
  | 0, _, ⟨_, hi, _⟩ => absurd hi (by omega)
  | n + 1, hn, ⟨i, hi, hyi⟩ => by
    cases hy : y.getMsbD n
    · have hin : i < n := by
        rcases Nat.lt_or_ge i n with h | h
        · exact h
        · rw [show i = n by omega, hy] at hyi; exact absurd hyi (by decide)
      obtain ⟨c, hc, hyc, hl⟩ := exists_last_lt y n (by omega) ⟨i, hin, hyi⟩
      refine ⟨c, by omega, hyc, fun j h1 h2 => ?_⟩
      rcases Nat.lt_or_ge j n with h | h
      · exact hl j h1 h
      · rw [show j = n by omega]; exact hy
    · exact ⟨n, by omega, hy, fun j h1 h2 => absurd h2 (by omega)⟩

theorem exists_last {y : BitVec 64} (hy : y ≠ 0) : ∃ c, IsLast y c := by
  have : ∃ i < 64, y.getMsbD i = true := by
    apply Classical.byContradiction; intro hc
    apply hy
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    cases hv : y.getMsbD i
    · simp
    · exact absurd ⟨i, hi, hv⟩ hc
  obtain ⟨c, hc, h1, h2⟩ := exists_last_lt y 64 (Nat.le_refl _) this
  exact ⟨c, hc, h1, h2⟩

theorem sub_one_eq_not_neg (y : BitVec 64) : y - 1#64 = ~~~(-y) := by
  rw [BitVec.neg_eq_not_add, ← BitVec.not_sub_one_eq_not_add_one, BitVec.not_not]

theorem exists_after_iff {y : BitVec 64} {c : Nat} (h : IsLast y c) (i : Nat) :
    (∃ j < 64, i < j ∧ y.getMsbD j = true) ↔ i < c := by
  obtain ⟨hc, hyc, hl⟩ := h
  constructor
  · rintro ⟨j, hj, hij, hyj⟩
    apply Classical.byContradiction; intro hn
    rw [hl j (by omega) hj] at hyj; exact absurd hyj (by decide)
  · intro hic; exact ⟨c, hc, hic, hyc⟩

theorem after_last {y : BitVec 64} {c i : Nat} (h : IsLast y c) (hi : i < 64)
    (hyi : y.getMsbD i = true) : i ≤ c := by
  apply Classical.byContradiction; intro hn
  rw [h.2.2 i (by omega) hi] at hyi; exact absurd hyi (by decide)

/-- `y & -y` is the last element of `y`. -/
theorem and_neg_getMsbD {y : BitVec 64} {c i : Nat} (h : IsLast y c) (hi : i < 64) :
    (y &&& -y).getMsbD i = decide (i = c) := by
  rw [BitVec.getMsbD_and, BitVec.getMsbD_neg]
  have he := exists_after_iff h i
  cases hyi : y.getMsbD i
  · have : i ≠ c := fun e => by rw [e, h.2.1] at hyi; exact absurd hyi (by decide)
    simp [this]
  · have hle := after_last h hi hyi
    by_cases hic : i < c
    · rw [decide_eq_true (he.2 hic)]; simp; omega
    · rw [decide_eq_false (fun hx => hic (he.1 hx))]; simp; omega

/-- `y & (y - 1)` is `y` without its last element. -/
theorem and_sub_one_getMsbD {y : BitVec 64} {c i : Nat} (h : IsLast y c) (hi : i < 64) :
    (y &&& (y - 1#64)).getMsbD i = (y.getMsbD i && decide (i ≠ c)) := by
  rw [BitVec.getMsbD_and, sub_one_eq_not_neg, BitVec.getMsbD_not, BitVec.getMsbD_neg]
  have he := exists_after_iff h i
  cases hyi : y.getMsbD i
  · simp
  · have hle := after_last h hi hyi
    by_cases hic : i < c
    · rw [decide_eq_true (he.2 hic)]; simp [hi]; omega
    · rw [decide_eq_false (fun hx => hic (he.1 hx))]; simp; omega

/-- `(y & -y) - 1` has the bits after the last element of `y`. -/
theorem low_mask_getMsbD {y : BitVec 64} {c i : Nat} (h : IsLast y c) (hi : i < 64) :
    ((y &&& -y) - 1#64).getMsbD i = decide (c < i) := by
  have hp : IsLast (y &&& -y) c := ⟨h.1, by rw [and_neg_getMsbD h h.1]; simp,
    fun j h1 h2 => by rw [and_neg_getMsbD h h2]; simp; omega⟩
  rw [sub_one_eq_not_neg, BitVec.getMsbD_not, BitVec.getMsbD_neg, and_neg_getMsbD h hi]
  have he := exists_after_iff hp i
  by_cases hic : i < c
  · rw [decide_eq_true (he.2 hic)]; simp [hi]; omega
  · rw [decide_eq_false (fun hx => hic (he.1 hx))]
    by_cases hc : i = c
    · simp [hc]
    · simp [hc, hi]; omega

/-- The count loop's word: the bits after `c` up to `B`. -/
def TzInv (x : BitVec 64) (c B : Nat) : Prop :=
  c ≤ B ∧ B < 64 ∧ ∀ i < 64, x.getMsbD i = decide (c < i ∧ i ≤ B)

theorem tz_start {y : BitVec 64} {c : Nat} (h : IsLast y c) : TzInv ((y &&& -y) - 1#64) c 63 :=
  ⟨by have := h.1; omega, by omega, fun i hi => by
    rw [low_mask_getMsbD h hi]; simp only [decide_eq_decide]; omega⟩

/-- A nonzero count word loses its last bit and the count drops by one. -/
theorem tz_step {x : BitVec 64} {c B : Nat} (h : TzInv x c B) (hx : x ≠ 0) :
    c < B ∧ TzInv (x &&& (x - 1#64)) c (B - 1) := by
  obtain ⟨hcB, hB, hb⟩ := h
  have hlt : c < B := by
    apply Classical.byContradiction; intro hn
    apply hx; apply BitVec.eq_of_getMsbD_eq; intro i hi
    rw [hb i hi]; simp; omega
  have hl : IsLast x B := ⟨hB, by rw [hb B hB]; simp; omega,
    fun j h1 h2 => by rw [hb j h2]; simp; omega⟩
  refine ⟨hlt, by omega, by omega, fun i hi => ?_⟩
  rw [and_sub_one_getMsbD hl hi, hb i hi]
  by_cases h1 : c < i <;> by_cases h2 : i ≤ B <;> by_cases h3 : i = B <;>
    simp [h1, h2, h3] <;> omega

/-- A zero count word: the count is `c`. -/
theorem tz_done {x : BitVec 64} {c B : Nat} (h : TzInv x c B) (hx : x = 0) : B = c := by
  obtain ⟨hcB, hB, hb⟩ := h
  apply Classical.byContradiction; intro hn
  have := hb B hB
  rw [hx] at this; simp at this; omega

end NautyVerified.Proofs.Isautom
