import IaBits
import NautyVerified.Proofs.PermsetCore.Model

/-!
# Bit facts for `permset_core`

The asm visits the elements of a word greatest first: `tzcnt` gives `63 - b` for the greatest
element `b` left in the word `x` (nauty's bit order: `bit(b) = 1 << 63 >> b`), `x & (x - 1)`
clears it. `bitsLo` is that loop; the model's `bits` takes the least element first (the C's
`clzOf`). `bitsLo_eq_bits`: both give the same `set2`, since the result only depends on the set
of elements visited (`Res`: bit `j` of word `q` of the result is set iff it is set in the start
contents or `perm[64 w + b] = 64 q + j` for an element `b` of `x`). `top_shr_bit`:
`(1 << 63) >> (pos & 63)` is `bit pos`.
-/

namespace NautyVerified.Hybrid.PsAsm

set_option linter.deprecated false

open NautyVerified.PermsetCore
open NautyVerified.IsautomCore (bitmask)
open NautyVerified.RefineCells (bit addElt)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)

/-- `ADDELEMENT`'s bit: `(1 << 63) >> (pos & 63)`. -/
theorem top_shr_bit (p : Nat) : 0x8000000000000000#64 >>> (p % 64) = bit p := by
  unfold bit
  rfl

/-- `bits` of `0`. -/
theorem bits_zero (P : Par) (w : Nat) (s : Nat → BitVec 64) : ∀ f, bits P w f 0#64 s = some s
  | 0 => by simp [bits]
  | _ + 1 => by simp [bits]


theorem testBit_pred_odd (m : Nat) (hm : m % 2 = 1) (t : Nat) :
    (m - 1).testBit t = (m.testBit t && t ≠ 0) := by
  have e1 : m - 1 = 2 ^ 1 * (m / 2) + 0 := by omega
  have e2 : m = 2 ^ 1 * (m / 2) + 1 := by omega
  rw [e1, Nat.testBit_two_pow_mul_add _ (by decide)]
  conv => rhs; rw [e2, Nat.testBit_two_pow_mul_add _ (by decide)]
  rcases t with _ | t
  · simp
  · simp

/-- `w & (w - 1)` is `w` without its lowest set bit. -/
theorem getLsbD_clear (w : BitVec 64) (hw : w ≠ 0) (j : Nat) :
    (w &&& (w - 1)).getLsbD j = (w.getLsbD j && j ≠ w.ctz.toNat) := by
  rw [BitVec.getLsbD_and]
  generalize hc : w.ctz.toNat = c
  have hlow : ∀ i < c, w.getLsbD i = false := fun i hi => BitVec.getLsbD_false_of_lt_ctz (by omega)
  have hcb : w.getLsbD c = true := hc ▸ BitVec.getLsbD_true_ctz_of_ne_zero hw
  by_cases hj : j < c
  · rw [hlow j hj]; simp
  have hn0 : w.toNat ≠ 0 := fun h0 => hw (BitVec.eq_of_toNat_eq (by simp [h0]))
  have hlt := w.isLt
  have hsub : (w - 1).toNat = w.toNat - 1 := by
    rw [BitVec.toNat_sub, show (1 : BitVec 64).toNat = 1 from rfl]
    omega
  have hmod : w.toNat % 2 ^ c = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < c
    · simp only [hi, decide_true, Bool.true_and]; rw [BitVec.testBit_toNat]; exact hlow i hi
    · simp [hi]
  have hm : w.toNat / 2 ^ c % 2 = 1 := by
    have := hcb
    rw [← BitVec.testBit_toNat, Nat.testBit_eq_decide_div_mod_eq] at this
    simpa using this
  have hpos : 0 < 2 ^ c := Nat.two_pow_pos c
  generalize hmd : w.toNat / 2 ^ c = m at hm
  have hdec : w.toNat = 2 ^ c * m + 0 := by
    have := Nat.div_add_mod w.toNat (2 ^ c); rw [hmd] at this; omega
  have hm1 : 1 ≤ m := by omega
  have hdec' : w.toNat - 1 = 2 ^ c * (m - 1) + (2 ^ c - 1) := by
    rw [Nat.mul_sub_one]
    have : 2 ^ c ≤ 2 ^ c * m := Nat.le_mul_of_pos_right _ hm1
    omega
  have hA : (w - 1).getLsbD j = (m - 1).testBit (j - c) := by
    rw [← BitVec.testBit_toNat, hsub, hdec', Nat.testBit_two_pow_mul_add _ (by omega), if_neg hj]
  have hB : w.getLsbD j = m.testBit (j - c) := by
    rw [← BitVec.testBit_toNat, hdec, Nat.testBit_two_pow_mul_add _ hpos, if_neg hj]
  rw [hA, hB, testBit_pred_odd _ hm]
  by_cases hjc : j = c
  · subst hjc; simp
  · have : j - c ≠ 0 := by omega
    simp [this, hjc]

/-! ## The asm's order -/

/-- The asm's `.Lb` loop on the word `x` of word index `w`, from the contents `s` of `set2`, at
most `k` rounds: the greatest element `b = 63 - tzcnt x` first, `x &= x - 1`,
`ADDELEMENT(set2, perm[64 w + b])`. -/
def bitsLo (P : Par) (w : Nat) : Nat → BitVec 64 → (Nat → BitVec 64) → Option (Nat → BitVec 64)
  | 0, x, s => if x = 0#64 then some s else none
  | k + 1, x, s =>
    if x = 0#64 then some s else
    bitsLo P w k (x &&& (x - 1)) (addElt s (P.perm (64 * w + (63 - x.ctz.toNat))).toNat)

/-- `bitsLo` of `0`. -/
theorem bitsLo_zero (P : Par) (w : Nat) (s : Nat → BitVec 64) : ∀ f, bitsLo P w f 0#64 s = some s
  | 0 => by simp [bitsLo]
  | _ + 1 => by simp [bitsLo]

theorem ctz_lt' {x : BitVec 64} (hx : x ≠ 0) : x.ctz.toNat < 64 := by
  simpa [BitVec.lt_def] using BitVec.ctz_lt_iff_ne_zero.mpr hx

/-- The element `63 - tzcnt x` of a nonzero `x`. -/
theorem getMsbD_ctz {x : BitVec 64} (hx : x ≠ 0) : x.getMsbD (63 - x.ctz.toNat) = true := by
  have hc := ctz_lt' hx
  rw [BitVec.getMsbD_eq_getLsbD, show 64 - 1 - (63 - x.ctz.toNat) = x.ctz.toNat by omega]
  simpa [show 63 - x.ctz.toNat < 64 by omega] using BitVec.getLsbD_true_ctz_of_ne_zero hx

/-- `x & (x - 1)` is `x` without its greatest element. -/
theorem getMsbD_clear {x : BitVec 64} (hx : x ≠ 0) (j : Nat) (hj : j < 64) :
    (x &&& (x - 1)).getMsbD j = (x.getMsbD j && j ≠ 63 - x.ctz.toNat) := by
  have hc := ctz_lt' hx
  rw [BitVec.getMsbD_eq_getLsbD, BitVec.getMsbD_eq_getLsbD, getLsbD_clear x hx]
  simp only [hj, decide_true, Bool.true_and]
  by_cases h : j = 63 - x.ctz.toNat
  · simp [h]; omega
  · simp [h]; omega

/-- The elements `x` leaves after the bits loop's rounds: a word whose bits below `64 - (f + 1)`
(by `getLsbD`) are clear keeps that property, one round on. -/
theorem bitsLo_step {x : BitVec 64} {f : Nat} (hx : x ≠ 0) (h : ∀ j < 64 - (f + 1), x.getLsbD j = false) :
    ∀ j < 64 - f, (x &&& (x - 1)).getLsbD j = false := by
  have hc : 64 - (f + 1) ≤ x.ctz.toNat := by
    apply Nat.le_of_not_lt
    intro hlt
    have := BitVec.getLsbD_true_ctz_of_ne_zero hx
    rw [h _ hlt] at this; cases this
  intro j hj
  rw [getLsbD_clear x hx]
  by_cases hjc : j = x.ctz.toNat
  · simp [hjc]
  · have : j < x.ctz.toNat := by omega
    rw [BitVec.getLsbD_false_of_lt_ctz this]; simp

theorem eq_zero_of_lsb {x : BitVec 64} (h : ∀ j < 64 - 0, x.getLsbD j = false) : x = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [h i hi]; simp

/-- `bitsLo` does not run out of fuel. -/
theorem bitsLo_some (P : Par) (w : Nat) :
    ∀ (f : Nat) (x : BitVec 64) (s : Nat → BitVec 64), (∀ j < 64 - f, x.getLsbD j = false) →
      ∃ r, bitsLo P w f x s = some r := by
  intro f
  induction f with
  | zero =>
    intro x s h
    rw [eq_zero_of_lsb h]; exact ⟨s, bitsLo_zero P w s 0⟩
  | succ f ih =>
    intro x s h
    by_cases hx : x = 0#64
    · subst hx; exact ⟨s, bitsLo_zero P w s _⟩
    · unfold bitsLo
      rw [if_neg hx]
      exact ih _ _ (bitsLo_step hx h)

/-- The model's `bits` does not run out of fuel. -/
theorem bits_some (P : Par) (w : Nat) :
    ∀ (f : Nat) (x : BitVec 64) (s : Nat → BitVec 64), (∀ j < 64 - f, x.getMsbD j = false) →
      ∃ r, bits P w f x s = some r := by
  intro f
  induction f with
  | zero =>
    intro x s h
    rw [IaAsm.bits_fuel h]; exact ⟨s, bits_zero P w s 0⟩
  | succ f ih =>
    intro x s h
    by_cases hx : x = 0#64
    · subst hx; exact ⟨s, bits_zero P w s _⟩
    · unfold bits
      rw [if_neg hx]
      exact ih _ _ (IaAsm.bits_step hx h)

/-! ## The order does not matter -/

/-- `perm[64 w + b]` as a position of `set2`. -/
def img (P : Par) (w b : Nat) : Nat := (P.perm (64 * w + b)).toNat

/-- `r` is `s` with `perm[64 w + b]` added for every element `b` of `x`. -/
def Res (P : Par) (w : Nat) (x : BitVec 64) (s r : Nat → BitVec 64) : Prop :=
  ∀ q j, j < 64 → ((r q).getMsbD j = true ↔
    ((s q).getMsbD j = true ∨ ∃ b < 64, x.getMsbD b = true ∧ img P w b / 64 = q ∧ img P w b % 64 = j))

theorem Res.unique {P : Par} {w : Nat} {x : BitVec 64} {s r r' : Nat → BitVec 64}
    (h : Res P w x s r) (h' : Res P w x s r') : r = r' := by
  funext q
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  exact Bool.eq_iff_iff.mpr ((h q j hj).trans (h' q j hj).symm)

theorem getMsbD_bit (p j : Nat) (hj : j < 64) : (bit p).getMsbD j = decide (j = p % 64) := by
  unfold bit
  rw [BitVec.getMsbD_ushiftRight, BitVec.getMsbD_shiftLeft, IaAsm.getMsbD_one]
  by_cases h : j < p % 64
  · simp [h]; omega
  · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
    by_cases h' : j = p % 64 <;> simp [h'] <;> omega

theorem getMsbD_addElt (s : Nat → BitVec 64) (p q j : Nat) (hj : j < 64) :
    (addElt s p q).getMsbD j = ((s q).getMsbD j || decide (p / 64 = q ∧ p % 64 = j)) := by
  unfold addElt NautyVerified.RefineCells.upd
  by_cases hq : q = p / 64
  · subst hq
    rw [if_pos rfl, BitVec.getMsbD_or, getMsbD_bit _ _ hj]
    by_cases e : j = p % 64 <;> simp [e, eq_comm]
  · rw [if_neg hq]
    simp [Ne.symm hq]

theorem res_zero (P : Par) (w : Nat) (s : Nat → BitVec 64) : Res P w 0 s s := by
  intro q j _
  simp

/-- One round, in any order: adding the image of an element `c` of `x`, then the rest. -/
theorem res_step {P : Par} {w c : Nat} {x x' : BitVec 64} {s r : Nat → BitVec 64} (hc : c < 64)
    (hxc : x.getMsbD c = true) (hx' : ∀ j < 64, x'.getMsbD j = (x.getMsbD j && j ≠ c))
    (h : Res P w x' (addElt s (img P w c)) r) : Res P w x s r := by
  intro q j hj
  rw [h q j hj, getMsbD_addElt _ _ _ _ hj]
  simp only [Bool.or_eq_true, decide_eq_true_eq]
  constructor
  · rintro ((a | ⟨e1, e2⟩) | ⟨b, hb, hxb, e1, e2⟩)
    · exact Or.inl a
    · exact Or.inr ⟨c, hc, hxc, e1, e2⟩
    · rw [hx' b hb] at hxb
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hxb
      exact Or.inr ⟨b, hb, hxb.1, e1, e2⟩
  · rintro (a | ⟨b, hb, hxb, e1, e2⟩)
    · exact Or.inl (Or.inl a)
    · by_cases hbc : b = c
      · subst hbc; exact Or.inl (Or.inr ⟨e1, e2⟩)
      · refine Or.inr ⟨b, hb, ?_, e1, e2⟩
        rw [hx' b hb, hxb]; simp [hbc]

theorem bits_res (P : Par) (w : Nat) :
    ∀ (f : Nat) (x : BitVec 64) (s r : Nat → BitVec 64), bits P w f x s = some r → Res P w x s r := by
  intro f
  induction f with
  | zero =>
    intro x s r h
    unfold bits at h
    split at h
    · cases h; subst_vars; exact res_zero P w s
    · cases h
  | succ f ih =>
    intro x s r h
    unfold bits at h
    split at h
    · cases h; subst_vars; exact res_zero P w s
    · rename_i hx
      obtain ⟨hlt, hset, hbefore⟩ := clzOf_spec hx
      refine res_step hlt hset ?_ (ih _ _ _ h)
      intro j hj
      rw [BitVec.getMsbD_and, IaAsm.getMsbD_bitmask _ _ hj]
      by_cases h1 : j < clzOf x
      · rw [hbefore j h1]; simp
      · by_cases h2 : j = clzOf x
        · subst h2; simp
        · simp [h2]; omega

theorem bitsLo_res (P : Par) (w : Nat) :
    ∀ (f : Nat) (x : BitVec 64) (s r : Nat → BitVec 64), bitsLo P w f x s = some r → Res P w x s r := by
  intro f
  induction f with
  | zero =>
    intro x s r h
    unfold bitsLo at h
    split at h
    · cases h; subst_vars; exact res_zero P w s
    · cases h
  | succ f ih =>
    intro x s r h
    unfold bitsLo at h
    split at h
    · cases h; subst_vars; exact res_zero P w s
    · rename_i hx
      exact res_step (by have := ctz_lt' hx; omega) (getMsbD_ctz hx) (getMsbD_clear hx) (ih _ _ _ h)

/-- The equivalence: the asm's greatest-first bits loop gives the model's `set2`. -/
theorem bitsLo_eq_bits (P : Par) (w : Nat) (x : BitVec 64) (s : Nat → BitVec 64) :
    bitsLo P w 64 x s = bits P w 64 x s := by
  obtain ⟨r, hr⟩ := bitsLo_some P w 64 x s (fun j hj => absurd hj (by omega))
  obtain ⟨r', hr'⟩ := bits_some P w 64 x s (fun j hj => absurd hj (by omega))
  rw [hr, hr', (bitsLo_res P w 64 x s r hr).unique (bits_res P w 64 x s r' hr')]

end NautyVerified.Hybrid.PsAsm
