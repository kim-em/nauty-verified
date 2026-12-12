/-!
# The halving search for the first element of a setword

`isautom` finds the first element of a nonzero setword `y` (its most
significant set bit) by five halving steps on `x = y` — if the top `s` bits of
`x` are zero, add `s` to `b` and shift `x` left by `s`, for `s = 32, 16, 8, 4,
2` — and a last step for `s = 1` that only adds. `clzOf y` is that `b`;
`clzOf_spec`: bit `b` of `y` is set and no earlier bit is.
-/

namespace NautyVerified.Proofs.Isautom

/-- One step: if the bits of `x` that `K` selects are zero, shift by `s` and count `s`. -/
def hstep (K : BitVec 64) (s : Nat) (p : BitVec 64 × Nat) : BitVec 64 × Nat :=
  if p.1 &&& K = 0 then (p.1 <<< s, p.2 + s) else p

/-- The masks of the top `s` bits. -/
abbrev K32 : BitVec 64 := BitVec.ofInt 64 18446744069414584320
abbrev K16 : BitVec 64 := BitVec.ofInt 64 18446462598732840960
abbrev K8 : BitVec 64 := BitVec.ofInt 64 18374686479671623680
abbrev K4 : BitVec 64 := BitVec.ofInt 64 17293822569102704640
abbrev K2 : BitVec 64 := BitVec.ofInt 64 13835058055282163712
abbrev K1 : BitVec 64 := BitVec.ofInt 64 9223372036854775808

theorem K32_bits : ∀ j < 64, K32.getMsbD j = decide (j < 32) := by decide
theorem K16_bits : ∀ j < 64, K16.getMsbD j = decide (j < 16) := by decide
theorem K8_bits : ∀ j < 64, K8.getMsbD j = decide (j < 8) := by decide
theorem K4_bits : ∀ j < 64, K4.getMsbD j = decide (j < 4) := by decide
theorem K2_bits : ∀ j < 64, K2.getMsbD j = decide (j < 2) := by decide
theorem K1_bits : ∀ j < 64, K1.getMsbD j = decide (j < 1) := by decide

/-- The search's six steps from `(y, 0)`. -/
def clzRun (y : BitVec 64) : BitVec 64 × Nat :=
  hstep K1 1 (hstep K2 2 (hstep K4 4 (hstep K8 8 (hstep K16 16 (hstep K32 32 (y, 0))))))

/-- The first element of `y`. -/
def clzOf (y : BitVec 64) : Nat := (clzRun y).2

/-- The search state for `y`: `x` is `y` shifted by `b`, `y` has no element
before `b`, and one among the `w` from `b`. -/
def CInv (y : BitVec 64) (w : Nat) (p : BitVec 64 × Nat) : Prop :=
  p.1 = y <<< p.2 ∧ p.2 + w ≤ 64 ∧ (∀ j < p.2, y.getMsbD j = false) ∧
    ∃ j < w, y.getMsbD (p.2 + j) = true

theorem and_zero_iff {x K : BitVec 64} {s : Nat} (hK : ∀ j < 64, K.getMsbD j = decide (j < s))
    (hs : s ≤ 64) : x &&& K = 0 ↔ ∀ i < s, x.getMsbD i = false := by
  constructor
  · intro h i hi
    have := congrArg (fun z => z.getMsbD i) h
    simp only [BitVec.getMsbD_and, hK i (by omega)] at this
    simpa [hi] using this
  · intro h
    apply BitVec.eq_of_getMsbD_eq
    intro i hi
    simp only [BitVec.getMsbD_and, hK i hi]
    by_cases his : i < s
    · simp [h i his]
    · simp [his]

theorem hstep_inv {y : BitVec 64} {K : BitVec 64} {s : Nat} {p : BitVec 64 × Nat}
    (hK : ∀ j < 64, K.getMsbD j = decide (j < s)) (h : CInv y (2 * s) p) :
    CInv y s (hstep K s p) := by
  obtain ⟨hx, hb, hz, j, hj, hjy⟩ := h
  have hiff := and_zero_iff (x := p.1) hK (by omega)
  have hbit : ∀ i, p.1.getMsbD i = y.getMsbD (i + p.2) := fun i => by
    rw [hx, BitVec.getMsbD_shiftLeft]
  unfold hstep
  split
  · rename_i h0
    have hzs := hiff.1 h0
    have hjs : s ≤ j := by
      apply Classical.byContradiction; intro hc
      have := hzs j (by omega); rw [hbit, Nat.add_comm] at this; rw [this] at hjy; exact absurd hjy (by simp)
    refine ⟨by rw [hx, ← BitVec.shiftLeft_add], by simp only; omega, fun i hi => ?_,
      j - s, by omega, by simp only; rw [show p.2 + s + (j - s) = p.2 + j by omega]; exact hjy⟩
    simp only at hi
    by_cases hib : i < p.2
    · exact hz i hib
    · have := hzs (i - p.2) (by omega); rw [hbit, show i - p.2 + p.2 = i by omega] at this; exact this
  · rename_i h0
    have : ∃ i < s, p.1.getMsbD i = true := by
      apply Classical.byContradiction; intro hc
      exact h0 (hiff.2 fun i hi => by
        cases hv : p.1.getMsbD i
        · rfl
        · exact absurd ⟨i, hi, hv⟩ hc)
    obtain ⟨i, hi, hiy⟩ := this
    exact ⟨hx, by omega, hz, i, hi, by rw [hbit, Nat.add_comm] at hiy; exact hiy⟩

theorem cinv_start {y : BitVec 64} (hy : y ≠ 0) : CInv y 64 (y, 0) := by
  refine ⟨by simp, by simp, fun j hj => absurd hj (by omega), ?_⟩
  apply Classical.byContradiction; intro hc
  apply hy
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  cases hv : y.getMsbD i
  · simp
  · exact absurd ⟨i, hi, by simpa using hv⟩ hc

theorem clzRun_inv {y : BitVec 64} (hy : y ≠ 0) : CInv y 1 (clzRun y) :=
  hstep_inv K1_bits <| hstep_inv K2_bits <|
    hstep_inv K4_bits <| hstep_inv K8_bits <|
    hstep_inv K16_bits <| hstep_inv K32_bits (cinv_start hy)

/-- The first element of a nonzero setword. -/
theorem clzOf_spec {y : BitVec 64} (hy : y ≠ 0) :
    clzOf y < 64 ∧ y.getMsbD (clzOf y) = true ∧ ∀ j < clzOf y, y.getMsbD j = false := by
  obtain ⟨-, hb, hz, j, hj, hjy⟩ := clzRun_inv hy
  refine ⟨by unfold clzOf; omega, ?_, hz⟩
  rw [show j = 0 by omega, Nat.add_zero] at hjy
  exact hjy

end NautyVerified.Proofs.Isautom
