import NautyVerified.Proofs.IsautomCore.Corr
import NautyVerified.Proofs.RefineCells.Hex
import HexGraphIso.Nauty.Cert.Translator

/-!
# The model computes HexGraphIso's `isautom`

`run_isautom : RunHex`. Loop by loop: `bits_spec` (the bit loop of a word decides that every
element of the word maps into the row `gp`; it never runs out of fuel, since each step clears
a later bit), `words_spec` (the words of a row from the start word), `rows_spec` (the rows),
and `rowGood_iff` (a row's start word, masked after `i`, and the later words hold exactly the
row's members above `i`, so the row passes iff HexGraphIso's per-row condition holds).
`Inputs.dom`: the inputs are in the model's domain.
-/

namespace NautyVerified.IsautomCore

open NautyVerified.Spec Hex.GraphIso.Nauty
open NautyVerified.RefineCells (isElt isElt_eq)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)

/-- The top bit of the `BITMASK` constant is clear, the others set. -/
theorem mask_bits : ∀ j < 64, (0x7FFFFFFFFFFFFFFF#64).getMsbD j = decide (0 < j) := by decide +kernel

theorem getMsbD_bitmask {b j : Nat} (hj : j < 64) : (bitmask b).getMsbD j = decide (b < j) := by
  rw [bitmask, BitVec.getMsbD_ushiftRight]
  by_cases h : j < b
  · simp [h, show ¬ b < j by omega]
  · rw [mask_bits _ (by omega)]
    simp [hj, h]
    omega

/-- Every element `b` of the word `x` (word index `w`) maps into `gp`. -/
def Good (P : Par) (gp : Nat → BitVec 64) (w : Nat) (x : BitVec 64) : Prop :=
  ∀ b < 64, x.getMsbD b = true → isElt gp (P.perm (64 * w + b)).toNat = true

theorem eq_zero_of {x : BitVec 64} (h : ∀ j < 64, x.getMsbD j = false) : x = 0#64 :=
  BitVec.eq_of_getMsbD_eq fun j hj => by simp [h j hj]

theorem bits_spec (P : Par) (gp : Nat → BitVec 64) (w : Nat) : ∀ k (x : BitVec 64),
    (∀ j < 64 - k, x.getMsbD j = false) → ∃ r, bits P gp w k x = some r ∧ (r = true ↔ Good P gp w x)
  | 0, x, h => by
    have hx := eq_zero_of fun j hj => h j (by omega)
    subst hx
    exact ⟨true, by simp [bits], by simp [Good]⟩
  | k + 1, x, h => by
    by_cases hx : x = 0#64
    · subst hx; exact ⟨true, by simp [bits], by simp [Good]⟩
    · obtain ⟨hb, hxb, hlt⟩ := clzOf_spec hx
      have hbk : 64 - (k + 1) ≤ clzOf x := by
        refine Nat.le_of_not_lt fun hc => ?_
        rw [h _ hc] at hxb
        cases hxb
      have hx' : ∀ j < 64 - k, (x &&& bitmask (clzOf x)).getMsbD j = false := by
        intro j hj
        rw [BitVec.getMsbD_and, getMsbD_bitmask (by omega)]
        by_cases hjb : clzOf x < j
        · omega
        · simp [hjb]
      have hgood : Good P gp w x ↔ isElt gp (P.perm (64 * w + clzOf x)).toNat = true ∧
          Good P gp w (x &&& bitmask (clzOf x)) := by
        constructor
        · intro hg
          refine ⟨hg _ hb hxb, fun j hj hm => hg j hj ?_⟩
          rw [BitVec.getMsbD_and, Bool.and_eq_true] at hm
          exact hm.1
        · rintro ⟨h1, h2⟩ j hj hm
          by_cases hjb : j = clzOf x
          · subst hjb; exact h1
          · apply h2 j hj
            rw [BitVec.getMsbD_and, getMsbD_bitmask hj, hm]
            have : ¬ j < clzOf x := fun hc => by rw [hlt j hc] at hm; cases hm
            simp; omega
      have e : bits P gp w (k + 1) x =
          if isElt gp (P.perm (64 * w + clzOf x)).toNat = true then
            bits P gp w k (x &&& bitmask (clzOf x)) else some false := by
        simp only [bits, hx]; rfl
      rw [e]
      by_cases he : isElt gp (P.perm (64 * w + clzOf x)).toNat = true
      · obtain ⟨r, hr, hd⟩ := bits_spec P gp w k _ hx'
        rw [ite_eq_left he]
        exact ⟨r, hr, by rw [hgood, hd]; simp [he]⟩
      · rw [ite_eq_right he]
        exact ⟨false, rfl, ⟨(fun h => absurd h (by decide)), fun hg => absurd (hgood.1 hg).1 he⟩⟩

/-- The words `w .. w + k` of row `i` from the word `x` at `w`. -/
theorem words_spec (P : Par) (i : Nat) (gp : Nat → BitVec 64) : ∀ k w (x : BitVec 64),
    ∃ r, words P i gp k w x = some r ∧ (r = true ↔ Good P gp w x ∧
      ∀ w', w < w' → w' ≤ w + k → Good P gp w' (row P i w'))
  | k, w, x => by
    obtain ⟨r, hr, hd⟩ := bits_spec P gp w 64 x (fun j hj => by omega)
    rw [words.eq_def]
    simp only [hr]
    cases r with
    | true =>
      have hg := hd.1 rfl
      cases k with
      | zero =>
        exact ⟨true, rfl, by simp only [true_iff]; exact ⟨hg, fun w' h1 h2 => by omega⟩⟩
      | succ k =>
        obtain ⟨r', hr', hd'⟩ := words_spec P i gp k (w + 1) (row P i (w + 1))
        refine ⟨r', hr', ?_⟩
        rw [hd']
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨hg, fun w' a b => ?_⟩
          by_cases hw : w' = w + 1
          · subst hw; exact h1
          · exact h2 w' (by omega) (by omega)
        · rintro ⟨-, h⟩
          exact ⟨h _ (by omega) (by omega), fun w' a b => h w' (by omega) (by omega)⟩
    | false =>
      exact ⟨false, rfl, ⟨(fun h => absurd h (by decide)), fun h => by cases hd.2 h.1⟩⟩

/-- Row `i` passes. -/
def RowGood (P : Par) (i : Nat) : Prop :=
  Good P (row P (P.perm i).toNat) (rowStart P i).1 (rowStart P i).2 ∧
    ∀ w', (rowStart P i).1 < w' → w' ≤ (rowStart P i).1 + (P.m - 1 - (rowStart P i).1) →
      Good P (row P (P.perm i).toNat) w' (row P i w')

theorem rows_spec (P : Par) : ∀ k i, ∃ r, rows P k i = some r ∧
    (r = true ↔ ∀ j, i ≤ j → j < i + k → RowGood P j)
  | 0, i => ⟨true, rfl, by simp only [true_iff]; exact fun j h1 h2 => by omega⟩
  | k + 1, i => by
    obtain ⟨r, hr, hd⟩ := words_spec P i (row P (P.perm i).toNat) (P.m - 1 - (rowStart P i).1)
      (rowStart P i).1 (rowStart P i).2
    simp only [rows, hr]
    cases r with
    | true =>
      have hg : RowGood P i := hd.1 rfl
      obtain ⟨r', hr', hd'⟩ := rows_spec P k (i + 1)
      refine ⟨r', hr', ?_⟩
      rw [hd']
      constructor
      · intro h j a b
        by_cases hj : j = i
        · subst hj; exact hg
        · exact h j (by omega) (by omega)
      · intro h j a b
        exact h j (by omega) (by omega)
    | false =>
      exact ⟨false, rfl, by
        exact ⟨(fun h => absurd h (by decide)), fun h => by cases hd.2 (h i (by omega) (by omega))⟩⟩

section
variable {n : Nat} {ctx : Ctx n} {perm : Array Nat} {P : Par}

theorem mem_of_rows (h : Inputs ctx perm P) {v : Nat} (hv : v < n) {p : Nat} (hp : p < 64 * P.m) :
    (row P v (p / 64)).getMsbD (p % 64) = ctx.g[v]!.mem p :=
  (h.rows v hv).2 p hp

theorem isElt_perm (h : Inputs ctx perm P) {i pos : Nat} (hi : i < n) (hpos : pos < n) :
    isElt (row P (P.perm i).toNat) (P.perm pos).toNat = ctx.g[perm[i]!]!.mem perm[pos]! := by
  rw [h.permEq i hi, h.permEq pos hpos, Int.toNat_natCast, Int.toNat_natCast]
  exact isElt_eq (h.rows _ (h.perm_lt i hi)) (by have := h.perm_lt pos hpos; have := h.n_le; omega)

/-- HexGraphIso's condition on row `i`. -/
def HexRow (ctx : Ctx n) (perm : Array Nat) (i : Nat) : Prop :=
  ∀ pos, ctx.g[i]!.mem pos = true → pos > i → ctx.g[perm[i]!]!.mem perm[pos]! = true

theorem rowGood_iff (h : Inputs ctx perm P) {i : Nat} (hi : i < n) : RowGood P i ↔ HexRow ctx perm i := by
  have hst : rowStart P i = (i / 64, row P i (i / 64) &&& bitmask (i % 64)) := by
    simp [rowStart, h.digraph_eq]
  have hiM : i < 64 * P.m := by have := h.n_le; omega
  have hk : i / 64 + (P.m - 1 - i / 64) = P.m - 1 := by omega
  unfold RowGood
  rw [hst]
  simp only [hk]
  constructor
  · rintro ⟨h0, h1⟩ pos hm hpos
    have hpn := VSet.mem_lt hm
    have hpM : pos < 64 * P.m := by have := h.n_le; omega
    have hb := Nat.mod_lt pos (show 0 < 64 by decide)
    have he : 64 * (pos / 64) + pos % 64 = pos := Nat.div_add_mod pos 64
    rw [← mem_of_rows h hi hpM] at hm
    rw [← isElt_perm h hi hpn, ← he]
    by_cases hw : pos / 64 = i / 64
    · rw [hw] at hm ⊢
      apply h0 _ hb
      rw [BitVec.getMsbD_and, getMsbD_bitmask hb, hm]
      simp; omega
    · exact h1 _ (by omega) (by omega) _ hb hm
  · intro hr
    have key : ∀ w b, w < P.m → b < 64 → (row P i w).getMsbD b = true → i < 64 * w + b →
        isElt (row P (P.perm i).toNat) (P.perm (64 * w + b)).toNat = true := by
      intro w b hw hb hm hlt
      have hp : 64 * w + b < 64 * P.m := by omega
      have e1 : (64 * w + b) / 64 = w := by omega
      have e2 : (64 * w + b) % 64 = b := by omega
      have hm' := mem_of_rows h hi hp
      rw [e1, e2, hm] at hm'
      have hpn := VSet.mem_lt hm'.symm
      rw [isElt_perm h hi hpn]
      exact hr _ hm'.symm hlt
    refine ⟨fun b hb hm => ?_, fun w' a c b hb hm => key w' b (by omega) hb hm (by omega)⟩
    rw [BitVec.getMsbD_and, getMsbD_bitmask hb] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact key _ b (by omega) hb hm.1 (by omega)

theorem Inputs.dom (h : Inputs ctx perm P) : Dom P := by
  refine ⟨h.n_eq ▸ h.n_pos, h.n_eq ▸ h.n_le, h.m_lt, fun i hi => ?_, fun v hv j hj => ?_⟩
  · rw [h.n_eq] at hi ⊢
    rw [h.permEq i hi]
    have := h.perm_lt i hi
    omega
  · rw [h.n_eq] at hv hj ⊢
    rw [mem_of_rows h hv (by omega)]
    cases hm : ctx.g[v]!.mem (n + j)
    · rfl
    · have := VSet.mem_lt hm; omega

end

theorem run_isautom : RunHex := by
  intro n ctx perm P h
  obtain ⟨r, hr, hd⟩ := rows_spec P P.n 0
  rw [run, ite_eq_left h.dom, hr]
  have hiff : isautom ctx perm = true ↔ ∀ j, 0 ≤ j → j < 0 + P.n → RowGood P j := by
    rw [isautom_iff, h.n_eq]
    constructor
    · intro hh j _ hj
      exact (rowGood_iff h (by omega)).2 fun pos hm hpos => hh j (by omega) pos (VSet.mem_toList.2 hm) hpos
    · intro hh j hj pos hm hpos
      exact (rowGood_iff h hj).1 (hh j (by omega) (by omega)) pos (VSet.mem_toList.1 hm) hpos
  have : r = isautom ctx perm := by
    cases hr : r <;> cases ha : isautom ctx perm
    · rfl
    · exact absurd (hd.2 (hiff.1 ha)) (by rw [hr]; decide)
    · exact absurd (hiff.2 (hd.1 hr)) (by rw [ha]; decide)
    · rfl
  subst this
  cases isautom ctx perm <;> rfl

end NautyVerified.IsautomCore
