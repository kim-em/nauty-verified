import NautyVerified.Proofs.IsautomCore.Model

/-!
# Bit facts for `isautom_core`

The model's bit search: the C's six-step search `clzOf x` is `clz x` (`clz_eq_clzOf`); clearing
the first element is `setwd &= BITMASK(b)` (`clear_eq`, `clear_eq_top`). The sign bit of
`pgp[p >> 6] << (p & 63)` is `ISELEMENT` (`isElt_msb`). The model's loop terminates within its 64
rounds (`bits_*`).

The frozen asm (check40) visits the elements greatest first: `b = 63 - tzcnt x`, `x &= x - 1`
(`bitsG`, `topElt_spec`). `bitsG_eq_bits` is the equivalence with the model's `bits`.
-/

namespace NautyVerified.Hybrid.IaAsm

open NautyVerified.IsautomCore
open NautyVerified.RefineCells (isElt bit)
open NautyVerified.Proofs.Isautom (clzOf clzOf_spec)

theorem getMsbD_one (j : Nat) : (1#64).getMsbD j = decide (j = 63) := by
  rw [BitVec.getMsbD_eq_getLsbD, BitVec.getLsbD_one]
  by_cases h : j < 64
  · simp only [h, decide_true, Bool.true_and]
    by_cases h' : j = 63 <;> simp [h'] <;> omega
  · simp only [h, decide_false, Bool.false_and]
    simp; omega

theorem mask_bits : ∀ t < 64, (0x7FFFFFFFFFFFFFFF#64).getMsbD t = decide (0 < t) := by decide

theorem getMsbD_bitmask (c j : Nat) (hj : j < 64) : (bitmask c).getMsbD j = decide (c < j) := by
  unfold bitmask
  rw [BitVec.getMsbD_ushiftRight]
  by_cases h : j < c
  · simp [h, hj]; omega
  · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
    rw [mask_bits _ (by omega)]
    by_cases h' : c < j <;> simp [h'] <;> omega

/-- The bits of `x` are all clear. -/
theorem eq_zero_of_msb {x : BitVec 64} (h : ∀ j < 64, x.getMsbD j = false) : x = 0 := by
  apply BitVec.eq_of_getMsbD_eq
  intro i hi
  rw [h i hi]; simp

/-- The leading zeros counted by `clz` are those counted by the C's search. -/
theorem clz_eq_clzOf {x : BitVec 64} (hx : x ≠ 0) : x.clz.toNat = clzOf x := by
  obtain ⟨hlt, hset, hbefore⟩ := clzOf_spec hx
  have hcl : x.clz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.clz_lt_iff_ne_zero.mpr hx
  have h1 := BitVec.getLsbD_true_clz_of_ne_zero (w := 64) (by decide) hx
  have h2 := BitVec.toNat_lt_two_pow_sub_clz (x := x)
  -- bit `clz` is set, so `clzOf ≤ clz`
  have a : clzOf x ≤ x.clz.toNat := by
    apply Nat.le_of_not_lt
    intro hc
    have := hbefore _ hc
    rw [BitVec.getMsbD_eq_getLsbD] at this
    simp only [show x.clz.toNat < 64 from hcl, decide_true, Bool.true_and] at this
    rw [this] at h1; cases h1
  -- no bit before `clz` is set, so `clz ≤ clzOf`
  have b : x.clz.toNat ≤ clzOf x := by
    apply Nat.le_of_not_lt
    intro hc
    rw [BitVec.getMsbD_eq_getLsbD] at hset
    simp only [hlt, decide_true, Bool.true_and] at hset
    rw [← BitVec.testBit_toNat] at hset
    have : x.toNat < 2 ^ (63 - clzOf x) :=
      Nat.lt_of_lt_of_le h2 (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.testBit_lt_two_pow this] at hset
    cases hset
  omega

/-- Clearing the first element: `x ^ (1 << (63 - b)) = x & BITMASK(b)`. -/
theorem clear_eq {x : BitVec 64} (hx : x ≠ 0) :
    x ^^^ (1#64 <<< (63 - clzOf x)) = x &&& bitmask (clzOf x) := by
  obtain ⟨hlt, hset, hbefore⟩ := clzOf_spec hx
  apply BitVec.eq_of_getMsbD_eq
  intro j hj
  rw [BitVec.getMsbD_xor, BitVec.getMsbD_and, BitVec.getMsbD_shiftLeft, getMsbD_one, getMsbD_bitmask _ _ hj]
  by_cases h1 : j < clzOf x
  · rw [hbefore j h1]; simp; omega
  · by_cases h2 : j = clzOf x
    · subst h2; rw [hset]; simp; omega
    · simp only [show (j + (63 - clzOf x) = 63) = False by simp; omega, decide_false, Bool.xor_false,
        show clzOf x < j by omega, decide_true, Bool.and_true]

theorem top_shr : ∀ c : Fin 64, 0x8000000000000000#64 >>> c.val = 1#64 <<< (63 - c.val) := by decide

/-- Clearing the first element as the asm does: `x ^ ((1 << 63) >> b) = x & BITMASK(b)`. -/
theorem clear_eq_top {x : BitVec 64} (hx : x ≠ 0) :
    x ^^^ (0x8000000000000000#64 >>> clzOf x) = x &&& bitmask (clzOf x) := by
  obtain ⟨hlt, -, -⟩ := clzOf_spec hx
  rw [top_shr ⟨clzOf x, hlt⟩]
  exact clear_eq hx

/-- After clearing, no bit up to `b` is set. -/
theorem clear_before {x : BitVec 64} (j : Nat) (hj : j ≤ clzOf x) :
    (x &&& bitmask (clzOf x)).getMsbD j = false := by
  by_cases h : j < 64
  · rw [BitVec.getMsbD_and, getMsbD_bitmask _ _ h]; simp; omega
  · exact BitVec.getMsbD_of_ge _ _ (by omega)

theorem and_sub {x m : BitVec 64} {j : Nat} (h : (x &&& m).getMsbD j = true) : x.getMsbD j = true := by
  rw [BitVec.getMsbD_and] at h
  cases e : x.getMsbD j <;> simp_all

/-- `ISELEMENT(a, c)` is the sign bit of `a[SETWD(c)] << SETBT(c)`. -/
theorem isElt_msb (a : Nat → BitVec 64) (c : Nat) : isElt a c = (a (c / 64) <<< (c % 64)).msb := by
  have hk : c % 64 < 64 := Nat.mod_lt _ (by decide)
  rw [BitVec.msb_eq_getMsbD_zero, BitVec.getMsbD_shiftLeft, Nat.zero_add]
  unfold isElt bit
  generalize a (c / 64) = y
  generalize c % 64 = k at *
  have hb : ∀ j < 64, ((1#64 <<< 63) >>> k).getMsbD j = decide (j = k) := by
    intro j hj
    rw [BitVec.getMsbD_ushiftRight, BitVec.getMsbD_shiftLeft, getMsbD_one]
    by_cases h : j < k
    · simp [h]; omega
    · simp only [hj, decide_true, h, decide_false, Bool.not_false, Bool.true_and]
      by_cases h' : j = k <;> simp [h'] <;> omega
  cases hy : y.getMsbD k
  · have : y &&& (1#64 <<< 63) >>> k = 0 := by
      apply eq_zero_of_msb
      intro j hj
      rw [BitVec.getMsbD_and, hb j hj]
      by_cases h : j = k
      · subst h; rw [hy]; simp
      · simp [h]
    rw [this]; rfl
  · have : y &&& (1#64 <<< 63) >>> k ≠ 0 := by
      intro e
      have := congrArg (fun z => z.getMsbD k) e
      simp only [BitVec.getMsbD_and, hb k hk, hy, decide_true, Bool.and_true] at this
      simp at this
    simpa using this

/-! ## The bits loop -/

/-- `bits` of `0`. -/
theorem bits_zero (P : Par) (gp : Nat → BitVec 64) (w : Nat) : ∀ f, bits P gp w f 0#64 = some true
  | 0 => by simp [bits]
  | _ + 1 => by simp [bits]

/-- A nonzero word whose bits before `64 - (f + 1)` are clear has its first element at or after
    `64 - (f + 1)`; after clearing it, the bits before `64 - f` are clear. -/
theorem bits_step {x : BitVec 64} {f : Nat} (hx : x ≠ 0) (h : ∀ j < 64 - (f + 1), x.getMsbD j = false) :
    ∀ j < 64 - f, (x &&& bitmask (clzOf x)).getMsbD j = false := by
  obtain ⟨hlt, hset, -⟩ := clzOf_spec hx
  have : 64 - (f + 1) ≤ clzOf x := by
    apply Nat.le_of_not_lt
    intro hc
    rw [h _ hc] at hset; cases hset
  intro j hj
  exact clear_before j (by omega)

/-- With no bit before `64 - 0 = 64`, the word is `0`. -/
theorem bits_fuel {x : BitVec 64} (h : ∀ j < 64 - 0, x.getMsbD j = false) : x = 0 :=
  eq_zero_of_msb h

/-! ## The greatest-first bits loop

The frozen asm visits the elements of a word greatest first in nauty's order (lowest bit first):
`b = 63 - tzcnt x`, then `x &= x - 1`. `bitsG` is that loop; `bitsG_eq_bits` says it has the
model's `bits` result with the model's 64 rounds. Both are `some (allElt ..)`: every element `j`
of the word has `ISELEMENT(pgp, perm[64 w + j])` (`bits_allElt`, `bitsG_allElt`). The early
`FALSE` exit makes the visit order irrelevant for the result; neither loop writes anything. -/

/-- The bits loop of the asm: the greatest element `b = 63 - tzcnt x` first, cleared by
    `x &= x - 1`; at most `k` rounds. -/
def bitsG (P : Par) (gp : Nat → BitVec 64) (w : Nat) : Nat → BitVec 64 → Option Bool
  | 0, x => if x = 0#64 then some true else none
  | k + 1, x =>
    if x = 0#64 then some true else
    let b := 63 - x.ctz.toNat
    if isElt gp (P.perm (64 * w + b)).toNat then bitsG P gp w k (x &&& (x - 1))
    else some false

/-- Every element `j` of the word `x` (word index `w`) has `ISELEMENT(gp, perm[64 w + j])`. -/
def allElt (P : Par) (gp : Nat → BitVec 64) (w : Nat) (x : BitVec 64) : Bool :=
  (List.range 64).all fun j => !x.getMsbD j || isElt gp (P.perm (64 * w + j)).toNat

theorem allElt_zero (P : Par) (gp : Nat → BitVec 64) (w : Nat) : allElt P gp w 0#64 = true := by
  simp [allElt]

/-- Splitting the element `b` off `x` (`y` is `x` without `b`). -/
theorem allElt_split {P : Par} {gp : Nat → BitVec 64} {w : Nat} {x y : BitVec 64} {b : Nat} (hb : b < 64)
    (hy : ∀ j < 64, x.getMsbD j = (y.getMsbD j || decide (j = b))) :
    allElt P gp w x = (isElt gp (P.perm (64 * w + b)).toNat && allElt P gp w y) := by
  apply Bool.eq_iff_iff.mpr
  simp only [allElt, Bool.and_eq_true, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h
    refine ⟨?_, fun j hj => ?_⟩
    · rcases h b hb with h1 | h1
      · rw [hy b hb] at h1; simp at h1
      · exact h1
    · rcases h j hj with h1 | h1
      · left; rw [hy j hj] at h1; simp only [Bool.or_eq_false_iff] at h1; exact h1.1
      · right; exact h1
  · rintro ⟨h1, h2⟩ j hj
    by_cases e : j = b
    · subst e; right; exact h1
    · rcases h2 j hj with h3 | h3
      · left; rw [hy j hj, h3]; simp [e]
      · right; exact h3

/-- The model's `bits`, with the bits before `64 - f` clear, is `allElt`. -/
theorem bits_allElt (P : Par) (gp : Nat → BitVec 64) (w : Nat) :
    ∀ (f : Nat) (x : BitVec 64), (∀ j < 64 - f, x.getMsbD j = false) →
      bits P gp w f x = some (allElt P gp w x)
  | 0, x, h => by
    rw [bits_fuel h]
    exact (bits_zero P gp w 0).trans (congrArg some (allElt_zero P gp w).symm)
  | f + 1, x, h => by
    by_cases hx : x = 0#64
    · subst hx; rw [bits_zero, allElt_zero]
    obtain ⟨hlt, hset, hbefore⟩ := clzOf_spec hx
    have hy : ∀ j < 64, x.getMsbD j = ((x &&& bitmask (clzOf x)).getMsbD j || decide (j = clzOf x)) := by
      intro j hj
      rw [BitVec.getMsbD_and, getMsbD_bitmask _ _ hj]
      by_cases h1 : j < clzOf x
      · rw [hbefore j h1]; simp; omega
      · by_cases h2 : j = clzOf x
        · subst h2; rw [hset]; simp
        · simp [h2, show clzOf x < j by omega]
    rw [allElt_split hlt hy]
    unfold bits
    rw [if_neg hx]
    dsimp only
    by_cases he : isElt gp (P.perm (64 * w + clzOf x)).toNat
    · rw [if_pos he, he, Bool.true_and]
      exact bits_allElt P gp w f _ (bits_step hx h)
    · rw [if_neg he]
      simp [he]

theorem testBit_pred_odd' (m : Nat) (hm : m % 2 = 1) (t : Nat) :
    (m - 1).testBit t = (m.testBit t && t ≠ 0) := by
  have e1 : m - 1 = 2 ^ 1 * (m / 2) + 0 := by omega
  have e2 : m = 2 ^ 1 * (m / 2) + 1 := by omega
  rw [e1, Nat.testBit_two_pow_mul_add _ (by decide)]
  conv => rhs; rw [e2, Nat.testBit_two_pow_mul_add _ (by decide)]
  rcases t with _ | t
  · simp
  · simp

/-- `x & (x - 1)` is `x` without its lowest set bit. -/
theorem getLsbD_clear_low (w : BitVec 64) (hw : w ≠ 0) (j : Nat) :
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
  rw [hA, hB, testBit_pred_odd' _ hm]
  by_cases hjc : j = c
  · subst hjc; simp
  · have : j - c ≠ 0 := by omega
    simp [this, hjc]

/-- The greatest element of a nonzero `x`, `b = 63 - tzcnt x`: below 64, set, and no later
    element; clearing it with `x & (x - 1)` removes exactly `b`. -/
theorem topElt_spec {x : BitVec 64} (hx : x ≠ 0) :
    x.ctz.toNat < 64 ∧ x.getMsbD (63 - x.ctz.toNat) = true ∧
      (∀ j < 64, 63 - x.ctz.toNat < j → x.getMsbD j = false) ∧
      (∀ j < 64, (x &&& (x - 1)).getMsbD j = (x.getMsbD j && decide (j ≠ 63 - x.ctz.toNat))) := by
  have hc : x.ctz.toNat < 64 := by simpa [BitVec.lt_def] using BitVec.ctz_lt_iff_ne_zero.mpr hx
  refine ⟨hc, ?_, ?_, ?_⟩
  · rw [BitVec.getMsbD_eq_getLsbD]
    simp only [show 63 - x.ctz.toNat < 64 by omega, decide_true, Bool.true_and]
    rw [show 64 - 1 - (63 - x.ctz.toNat) = x.ctz.toNat by omega]
    exact BitVec.getLsbD_true_ctz_of_ne_zero hx
  · intro j hj hb
    rw [BitVec.getMsbD_eq_getLsbD]
    simp only [hj, decide_true, Bool.true_and]
    exact BitVec.getLsbD_false_of_lt_ctz (by omega)
  · intro j hj
    rw [BitVec.getMsbD_eq_getLsbD, BitVec.getMsbD_eq_getLsbD]
    simp only [hj, decide_true, Bool.true_and]
    rw [getLsbD_clear_low x hx]
    congr 1
    apply decide_eq_decide.mpr
    omega

/-- `bitsG` of `0`. -/
theorem bitsG_zero (P : Par) (gp : Nat → BitVec 64) (w : Nat) : ∀ f, bitsG P gp w f 0#64 = some true
  | 0 => by simp [bitsG]
  | _ + 1 => by simp [bitsG]

/-- A nonzero word with no element at or after `f + 1` has its greatest element at or before `f`;
    after clearing it, no element is at or after `f`. -/
theorem bitsG_step {x : BitVec 64} {f : Nat} (hx : x ≠ 0) (h : ∀ j < 64, f + 1 ≤ j → x.getMsbD j = false) :
    ∀ j < 64, f ≤ j → (x &&& (x - 1)).getMsbD j = false := by
  obtain ⟨hc, hset, hafter, hclr⟩ := topElt_spec hx
  have : 63 - x.ctz.toNat ≤ f := by
    apply Nat.le_of_not_lt
    intro hlt
    rw [h _ (by omega) hlt] at hset; cases hset
  intro j hj hf
  rw [hclr j hj]
  by_cases e : j = 63 - x.ctz.toNat
  · simp [e]
  · rw [hafter j hj (by omega)]; simp

/-- The asm's `bitsG`, with no element at or after `f`, is `allElt`. -/
theorem bitsG_allElt (P : Par) (gp : Nat → BitVec 64) (w : Nat) :
    ∀ (f : Nat) (x : BitVec 64), (∀ j < 64, f ≤ j → x.getMsbD j = false) →
      bitsG P gp w f x = some (allElt P gp w x)
  | 0, x, h => by
    rw [eq_zero_of_msb (fun j hj => h j hj (Nat.zero_le _))]
    exact (bitsG_zero P gp w 0).trans (congrArg some (allElt_zero P gp w).symm)
  | f + 1, x, h => by
    by_cases hx : x = 0#64
    · subst hx; rw [bitsG_zero, allElt_zero]
    obtain ⟨hc, hset, hafter, hclr⟩ := topElt_spec hx
    have hy : ∀ j < 64, x.getMsbD j = ((x &&& (x - 1)).getMsbD j || decide (j = 63 - x.ctz.toNat)) := by
      intro j hj
      rw [hclr j hj]
      by_cases e : j = 63 - x.ctz.toNat
      · subst e; rw [hset]; simp
      · simp [e]
    rw [allElt_split (by omega) hy]
    unfold bitsG
    rw [if_neg hx]
    dsimp only
    by_cases he : isElt gp (P.perm (64 * w + (63 - x.ctz.toNat))).toNat
    · rw [if_pos he, he, Bool.true_and]
      exact bitsG_allElt P gp w f _ (bitsG_step hx h)
    · rw [if_neg he]
      simp [he]

/-- **The visit-order equivalence.** With the model's 64 rounds, the asm's greatest-first loop
    `bitsG` has the result of the model's least-first `bits` on every word. -/
theorem bitsG_eq_bits (P : Par) (gp : Nat → BitVec 64) (w : Nat) (x : BitVec 64) :
    bitsG P gp w 64 x = bits P gp w 64 x := by
  rw [bitsG_allElt P gp w 64 x (fun j hj h => by omega), bits_allElt P gp w 64 x (fun j hj => by omega)]

end NautyVerified.Hybrid.IaAsm

/-!
# The two-phase model of the check42 `isautom_core` (ia2)

The frozen asm (check42, DP5's ia2: track 3's `t3_iaex` split) first decides `sparse`: not
`digraph`, and `4 k ≤ n` for the number `k` of moved points (`.Lcnt`, budget `n / 4`). Then:

* phase 1 (`rowsS`): check41's row loop `rows`, a row `i` skipped iff `perm[i] - i` is the skip
  offset `skipOff` (`r15`: `0` if `sparse`, else `n`, which `perm[i] - i` never is);
* if `sparse`, phase 2 (`words2`, `.Lw`): for each word `w` with `64 w < n`, `M = mask w` (the
  moved points of word `w`, `.Lm`); unless `M = 0`, rows `i < 64 w` (`rowsA`, `.LiA`) check
  `g[i][w] & M` and rows `64 w ≤ i < min(n, 64 w + 64)` (`rowsB`, `.LiB`) check
  `bits after i & g[i][w] & M` (`rowHit`, `allElt`: every bit `b` needs `perm[64 w + b]` in row
  `perm[i]`; `.LbA`/`.LbB` are `bitsG`).

Each loop is one recursive function whose `if` is the asm's exit compare. `twoPhase_eq_run`: on
`Dom` this is `IsautomCore.run`.
-/

namespace NautyVerified.Hybrid.IaBits

open NautyVerified.IsautomCore
open NautyVerified.Hybrid.IaAsm
open NautyVerified.RefineCells (isElt)

/-- `perm[i] != i`. -/
def moved (P : Par) (i : Nat) : Bool := P.perm i != (i : Int)

/-- The number of moved points `k = |{i < n : perm[i] != i}|`. -/
def nMoved (P : Par) : Nat := (List.range P.n).countP (moved P)

/-- Not `digraph`, and `4 k ≤ n` (`.Lcnt` with the budget `floor(n / 4)`). -/
def sparse (P : Par) : Bool := decide (P.digraph = 0) && decide (4 * nMoved P ≤ P.n)

/-- The skip offset `r15`: `0` if `sparse`, else `n`. -/
def skipOff (P : Par) : Nat := if sparse P then 0 else P.n

/-- Phase 1: check41's `rows`, the row `i` skipped iff `perm[i] - i = s` (`.Lrow`). -/
def rowsS (P : Par) (s : Nat) : Nat → Nat → Option Bool
  | 0, _ => some true
  | k + 1, i =>
    if P.perm i - (i : Int) = (s : Int) then rowsS P s k (i + 1) else
    let st := rowStart P i
    match words P i (row P (P.perm i).toNat) (P.m - 1 - st.1) st.1 st.2 with
    | some true => rowsS P s k (i + 1)
    | r => r

/-- Phase 2's row limit `min(n, 64 w + 64)` (`.Llim`). -/
def lim (P : Par) (w : Nat) : Nat := min P.n (64 * w + 64)

/-- `.Lm`: `acc` or'ed with `bit jj` for every moved `jj` from `jj` below `l`. -/
def mloop (P : Par) (l jj : Nat) (acc : BitVec 64) : BitVec 64 :=
  if l ≤ jj then acc
  else mloop P l (jj + 1) (if moved P jj then acc ||| (0x8000000000000000#64 >>> (jj % 64)) else acc)
termination_by l - jj

/-- The moved points of word `w` (`r13` after `.Lm`). -/
def mask (P : Par) (w : Nat) : BitVec 64 := mloop P (lim P w) (64 * w) 0#64

/-- Row `i`'s check in word `w`: every element of `(a & g[i][w]) & M` maps into row `perm[i]`. -/
def rowHit (P : Par) (w i : Nat) (a M : BitVec 64) : Bool :=
  allElt P (row P (P.perm i).toNat) w ((a &&& row P i w) &&& M)

/-- `.LiA`: the rows `i < 64 w`, unmasked. -/
def rowsA (P : Par) (w : Nat) (M : BitVec 64) (i : Nat) : Bool :=
  if 64 * w ≤ i then true else rowHit P w i (-1#64) M && rowsA P w M (i + 1)
termination_by 64 * w - i

/-- `.LiB`: the rows `i < l`, the bits after `i`. -/
def rowsB (P : Par) (w : Nat) (M : BitVec 64) (l i : Nat) : Bool :=
  if l ≤ i then true else rowHit P w i (bitmask (i % 64)) M && rowsB P w M l (i + 1)
termination_by l - i

/-- One word of phase 2 (`.Lmd` .. `.Lwnext`). -/
def word2 (P : Par) (w : Nat) : Bool :=
  if mask P w = 0#64 then true
  else rowsA P w (mask P w) 0 && rowsB P w (mask P w) (lim P w) (64 * w)

/-- Phase 2's word loop `.Lw`. -/
def words2 (P : Par) (w : Nat) : Bool :=
  if P.n ≤ 64 * w then true else word2 P w && words2 P (w + 1)
termination_by P.n - 64 * w

/-- The two phases, in the asm's order (`testq r15; jne .Ltrue`). -/
def phases (P : Par) : Option Bool :=
  match rowsS P (skipOff P) P.n 0 with
  | some true => some (if sparse P then words2 P 0 else true)
  | r => r

/-- The two-phase `isautom_core`: `1` (`TRUE`) or `0` (`FALSE`). -/
def twoPhase (P : Par) : Option Int := (phases P).map fun r => if r then 1 else 0

/-! ## One-step unfoldings (the asm's exit compare first) -/

theorem mloop_eq (P : Par) (l jj : Nat) (acc : BitVec 64) : mloop P l jj acc =
    if l ≤ jj then acc
    else mloop P l (jj + 1) (if moved P jj then acc ||| (0x8000000000000000#64 >>> (jj % 64)) else acc) := by
  rw [mloop]

theorem rowsA_eq (P : Par) (w : Nat) (M : BitVec 64) (i : Nat) : rowsA P w M i =
    if 64 * w ≤ i then true else rowHit P w i (-1#64) M && rowsA P w M (i + 1) := by
  rw [rowsA]

theorem rowsB_eq (P : Par) (w : Nat) (M : BitVec 64) (l i : Nat) : rowsB P w M l i =
    if l ≤ i then true else rowHit P w i (bitmask (i % 64)) M && rowsB P w M l (i + 1) := by
  rw [rowsB]

theorem words2_eq (P : Par) (w : Nat) : words2 P w =
    if P.n ≤ 64 * w then true else word2 P w && words2 P (w + 1) := by
  rw [words2]

/-! ## Phase 1 and the old row loop, set-based -/

/-- Every element `b` of `x` (word `w`) maps into `gp`. -/
theorem allElt_iff (P : Par) (gp : Nat → BitVec 64) (w : Nat) (x : BitVec 64) :
    allElt P gp w x = true ↔ ∀ b < 64, x.getMsbD b = true → isElt gp (P.perm (64 * w + b)).toNat = true := by
  simp only [allElt, List.all_eq_true, List.mem_range, Bool.or_eq_true, Bool.not_eq_true']
  constructor
  · intro h b hb hx
    rcases h b hb with h1 | h1
    · rw [hx] at h1; cases h1
    · exact h1
  · intro h b hb
    cases hx : x.getMsbD b
    · exact Or.inl rfl
    · exact Or.inr (h b hb hx)

/-- The words of row `i` from the word `x` at `w`, `k` more words. -/
theorem words_allElt (P : Par) (i : Nat) (gp : Nat → BitVec 64) : ∀ k w (x : BitVec 64),
    ∃ r, words P i gp k w x = some r ∧ (r = true ↔ allElt P gp w x = true ∧
      ∀ w', w < w' → w' ≤ w + k → allElt P gp w' (row P i w') = true)
  | k, w, x => by
    have hb := bits_allElt P gp w 64 x (fun j hj => by omega)
    rw [words.eq_def]
    simp only [hb]
    cases ha : allElt P gp w x with
    | true =>
      cases k with
      | zero =>
        exact ⟨true, rfl, by simp only [true_iff]; exact ⟨by trivial, fun w' h1 h2 => by omega⟩⟩
      | succ k =>
        obtain ⟨r', hr', hd'⟩ := words_allElt P i gp k (w + 1) (row P i (w + 1))
        refine ⟨r', hr', ?_⟩
        rw [hd']
        constructor
        · rintro ⟨h1, h2⟩
          refine ⟨by trivial, fun w' a b => ?_⟩
          by_cases hw : w' = w + 1
          · subst hw; exact h1
          · exact h2 w' (by omega) (by omega)
        · rintro ⟨-, h⟩
          exact ⟨h _ (by omega) (by omega), fun w' a b => h w' (by omega) (by omega)⟩
    | false =>
      exact ⟨false, rfl, ⟨(fun h => absurd h (by decide)), fun h => by cases h.1⟩⟩

/-- Row `i` passes check41's row check. -/
def RowOK (P : Par) (i : Nat) : Prop :=
  allElt P (row P (P.perm i).toNat) (rowStart P i).1 (rowStart P i).2 = true ∧
    ∀ w', (rowStart P i).1 < w' → w' ≤ (rowStart P i).1 + (P.m - 1 - (rowStart P i).1) →
      allElt P (row P (P.perm i).toNat) w' (row P i w') = true

/-- Phase 1 with the skip offset `s`: every row not skipped passes. -/
theorem rowsS_spec (P : Par) (s : Nat) : ∀ k i, ∃ r, rowsS P s k i = some r ∧
    (r = true ↔ ∀ j, i ≤ j → j < i + k → ¬ (P.perm j - (j : Int) = (s : Int)) → RowOK P j)
  | 0, i => ⟨true, rfl, by simp only [true_iff]; exact fun j h1 h2 => by omega⟩
  | k + 1, i => by
    by_cases hs : P.perm i - (i : Int) = (s : Int)
    · obtain ⟨r', hr', hd'⟩ := rowsS_spec P s k (i + 1)
      refine ⟨r', by rw [rowsS, if_pos hs]; exact hr', ?_⟩
      rw [hd']
      constructor
      · intro h j a b hj
        by_cases e : j = i
        · subst e; exact absurd hs hj
        · exact h j (by omega) (by omega) hj
      · intro h j a b hj
        exact h j (by omega) (by omega) hj
    · obtain ⟨r, hr, hd⟩ := words_allElt P i (row P (P.perm i).toNat) (P.m - 1 - (rowStart P i).1)
        (rowStart P i).1 (rowStart P i).2
      simp only [rowsS, if_neg hs, hr]
      cases r with
      | true =>
        have hg : RowOK P i := hd.1 rfl
        obtain ⟨r', hr', hd'⟩ := rowsS_spec P s k (i + 1)
        refine ⟨r', hr', ?_⟩
        rw [hd']
        constructor
        · intro h j a b hj
          by_cases e : j = i
          · subst e; exact hg
          · exact h j (by omega) (by omega) hj
        · intro h j a b hj
          exact h j (by omega) (by omega) hj
      | false =>
        exact ⟨false, rfl, ⟨(fun h => absurd h (by decide)),
          fun h => by cases hd.2 (h i (by omega) (by omega) hs)⟩⟩

/-- With the skip offset `n` no row is skipped: phase 1 is check41's `rows`. -/
theorem rowsS_skipN {P : Par} (h : Dom P) : ∀ k i, i + k ≤ P.n → rowsS P P.n k i = rows P k i
  | 0, i, _ => rfl
  | k + 1, i, hk => by
    have hp := h.perm i (by omega)
    have hs : ¬ (P.perm i - (i : Int) = (P.n : Int)) := by omega
    rw [rowsS, rows, if_neg hs]
    dsimp only
    cases words P i (row P (P.perm i).toNat) (P.m - 1 - (rowStart P i).1) (rowStart P i).1 (rowStart P i).2 with
    | none => rfl
    | some b => cases b <;> simp [rowsS_skipN h k (i + 1) (by omega)]

/-! ## Rows and pairs -/

/-- `j ∈ row v`. -/
def edge (P : Par) (v q : Nat) : Bool := (row P v (q / 64)).getMsbD (q % 64)

/-- `perm[q] ∈ row perm[v]`. -/
def maps (P : Par) (v q : Nat) : Bool := isElt (row P (P.perm v).toNat) (P.perm q).toNat

theorem isElt_getMsbD (a : Nat → BitVec 64) (c : Nat) : isElt a c = (a (c / 64)).getMsbD (c % 64) := by
  rw [isElt_msb, BitVec.msb_eq_getMsbD_zero, BitVec.getMsbD_shiftLeft]
  simp

/-- No row has an element in `[n, 64 m)`. -/
theorem edge_lt {P : Par} (h : Dom P) {v q : Nat} (hv : v < P.n) (hq : q < 64 * P.m) (he : edge P v q = true) :
    q < P.n := by
  apply Nat.lt_of_not_le
  intro hn
  have := h.tail v hv (q - P.n) (by omega)
  rw [show P.n + (q - P.n) = q by omega] at this
  unfold edge at he
  rw [this] at he
  cases he

/-- Check41's row check of a non-digraph row: every `q > i` in row `i` maps. -/
theorem rowOK_iff {P : Par} (h : Dom P) (hd : P.digraph = 0) {i : Nat} (hi : i < P.n) :
    RowOK P i ↔ ∀ q, i < q → q < P.n → edge P i q = true → maps P i q = true := by
  have hst : rowStart P i = (i / 64, row P i (i / 64) &&& bitmask (i % 64)) := by
    simp [rowStart, hd]
  have hnm := h.n_le
  have hk : i / 64 + (P.m - 1 - i / 64) = P.m - 1 := by omega
  unfold RowOK
  rw [hst]
  simp only [hk, allElt_iff]
  constructor
  · rintro ⟨h0, h1⟩ q hq hqn hE
    have hb := Nat.mod_lt q (show 0 < 64 by decide)
    have he : 64 * (q / 64) + q % 64 = q := Nat.div_add_mod q 64
    unfold maps
    unfold edge at hE
    rw [← he]
    by_cases hw : q / 64 = i / 64
    · rw [hw] at hE ⊢
      apply h0 _ hb
      rw [BitVec.getMsbD_and, getMsbD_bitmask _ _ hb, hE]
      simp; omega
    · exact h1 _ (by omega) (by omega) _ hb hE
  · intro hr
    have key : ∀ w b, w < P.m → b < 64 → (row P i w).getMsbD b = true → i < 64 * w + b →
        isElt (row P (P.perm i).toNat) (P.perm (64 * w + b)).toNat = true := by
      intro w b hw hb hm hlt
      have e1 : (64 * w + b) / 64 = w := by omega
      have e2 : (64 * w + b) % 64 = b := by omega
      have hE : edge P i (64 * w + b) = true := by unfold edge; rw [e1, e2]; exact hm
      exact hr _ hlt (edge_lt h hi (by omega) hE) hE
    refine ⟨fun b hb hm => ?_, fun w' a c b hb hm => key w' b (by omega) hb hm (by omega)⟩
    rw [BitVec.getMsbD_and, getMsbD_bitmask _ _ hb] at hm
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hm
    exact key _ b (by omega) hb hm.1 (by omega)

theorem moved_false {P : Par} {v : Nat} (h : moved P v = false) : P.perm v = (v : Int) := by
  unfold moved at h; simpa using h

/-- A pair of fixed points maps to itself (track 3's `maps_fixed`). -/
theorem maps_fixed (P : Par) {v q : Nat} (hv : moved P v = false) (hq : moved P q = false) :
    maps P v q = edge P v q := by
  unfold maps edge
  rw [moved_false hv, moved_false hq, Int.toNat_natCast, Int.toNat_natCast, isElt_getMsbD]

/-- **The pair cover** (track 3's `pair_cover`): every row passes iff every moved row passes and
    every pair `v < q < n` with `q` moved and `q ∈ row v` maps. -/
theorem pair_cover {P : Par} (h : Dom P) (hd : P.digraph = 0) :
    (∀ v < P.n, RowOK P v) ↔
      (∀ v < P.n, moved P v = true → RowOK P v) ∧
      (∀ v q, v < q → q < P.n → moved P q = true → edge P v q = true → maps P v q = true) := by
  constructor
  · intro hr
    refine ⟨fun v hv _ => hr v hv, fun v q hvq hq _ he => ?_⟩
    exact (rowOK_iff h hd (by omega)).1 (hr v (by omega)) q hvq hq he
  · rintro ⟨h1, h2⟩ v hv
    cases hmv : moved P v
    · refine (rowOK_iff h hd hv).2 fun q hvq hq he => ?_
      cases hmq : moved P q
      · rw [maps_fixed P hmv hmq]; exact he
      · exact h2 v q hvq hq hmq he
    · exact h1 v hv hmv

/-! ## Phase 2, set-based -/

theorem top_bits : ∀ t < 64, (0x8000000000000000#64).getMsbD t = decide (t = 0) := by decide

theorem ones_bits : ∀ t < 64, (-1#64).getMsbD t = true := by decide

/-- `.Lm`: bit `b` of word `w` is set iff it was, or `64 w + b` is moved and in `[jj, l)`. -/
theorem mloop_bit (P : Par) (w b : Nat) (hb : b < 64) (l jj : Nat) (acc : BitVec 64)
    (hj : 64 * w ≤ jj) (hl : l ≤ 64 * w + 64) :
    (mloop P l jj acc).getMsbD b =
      (acc.getMsbD b || (decide (jj ≤ 64 * w + b) && decide (64 * w + b < l) && moved P (64 * w + b))) := by
  rw [mloop_eq]
  by_cases h : l ≤ jj
  · rw [if_pos h]
    rcases Nat.lt_or_ge (64 * w + b) l with e | e
    · have : ¬ jj ≤ 64 * w + b := by omega
      simp [this]
    · have : ¬ 64 * w + b < l := by omega
      simp [this]
  · rw [if_neg h, mloop_bit P w b hb l (jj + 1) _ (by omega) hl]
    have hm : jj % 64 = jj - 64 * w := by omega
    have hs : ((0x8000000000000000#64) >>> (jj % 64)).getMsbD b = decide (b = jj - 64 * w) := by
      rw [BitVec.getMsbD_ushiftRight, hm]
      by_cases e : b < jj - 64 * w
      · simp [e] <;> omega
      · rw [top_bits _ (by omega)]; simp [e, hb] <;> omega
    have hif : (if moved P jj = true then acc ||| (0x8000000000000000#64 >>> (jj % 64)) else acc).getMsbD b =
        (acc.getMsbD b || (moved P jj && decide (b = jj - 64 * w))) := by
      split
      · next hmv => rw [BitVec.getMsbD_or, hs, hmv]; simp
      · next hmv => simp at hmv; simp [hmv]
    rw [hif]
    by_cases e : 64 * w + b = jj
    · have d1 : decide (b = jj - 64 * w) = true := by simp only [decide_eq_true_eq]; omega
      have d2 : decide (jj + 1 ≤ 64 * w + b) = false := by simp only [decide_eq_false_iff_not]; omega
      have d3 : decide (jj ≤ 64 * w + b) = true := by simp only [decide_eq_true_eq]; omega
      have d4 : decide (64 * w + b < l) = true := by simp only [decide_eq_true_eq]; omega
      rw [d1, d2, d3, d4, e]
      simp
    · have e1 : decide (jj + 1 ≤ 64 * w + b) = decide (jj ≤ 64 * w + b) := by
        apply decide_eq_decide.mpr; omega
      have e2 : decide (b = jj - 64 * w) = false := by simp only [decide_eq_false_iff_not]; omega
      rw [e1, e2]
      simp
termination_by l - jj

/-- The bits of `mask w`: the moved points of word `w` below `n`. -/
theorem mask_bit (P : Par) (w b : Nat) (hb : b < 64) :
    (mask P w).getMsbD b = (decide (64 * w + b < P.n) && moved P (64 * w + b)) := by
  unfold mask
  rw [mloop_bit P w b hb _ _ _ (Nat.le_refl _) (by unfold lim; omega)]
  have : decide (64 * w + b < lim P w) = decide (64 * w + b < P.n) := by
    unfold lim; apply decide_eq_decide.mpr; omega
  simp [this]

theorem rowHit_iff (P : Par) (w i : Nat) (a M : BitVec 64) :
    rowHit P w i a M = true ↔ ∀ b < 64, a.getMsbD b = true → (row P i w).getMsbD b = true →
      M.getMsbD b = true → maps P i (64 * w + b) = true := by
  unfold rowHit maps
  rw [allElt_iff]
  simp only [BitVec.getMsbD_and, Bool.and_eq_true]
  constructor
  · intro h b hb h1 h2 h3; exact h b hb ⟨⟨h1, h2⟩, h3⟩
  · rintro h b hb ⟨⟨h1, h2⟩, h3⟩; exact h b hb h1 h2 h3

theorem rowsA_spec (P : Par) (w : Nat) (M : BitVec 64) (i : Nat) :
    rowsA P w M i = true ↔ ∀ i', i ≤ i' → i' < 64 * w → rowHit P w i' (-1#64) M = true := by
  rw [rowsA_eq]
  by_cases h : 64 * w ≤ i
  · rw [if_pos h]; simp only [true_iff]; intro i' a b; omega
  · rw [if_neg h, Bool.and_eq_true, rowsA_spec P w M (i + 1)]
    constructor
    · rintro ⟨h1, h2⟩ i' a b
      by_cases e : i' = i
      · subst e; exact h1
      · exact h2 i' (by omega) b
    · intro h'; exact ⟨h' i (Nat.le_refl _) (by omega), fun i' a b => h' i' (by omega) b⟩
termination_by 64 * w - i

theorem rowsB_spec (P : Par) (w : Nat) (M : BitVec 64) (l i : Nat) :
    rowsB P w M l i = true ↔ ∀ i', i ≤ i' → i' < l → rowHit P w i' (bitmask (i' % 64)) M = true := by
  rw [rowsB_eq]
  by_cases h : l ≤ i
  · rw [if_pos h]; simp only [true_iff]; intro i' a b; omega
  · rw [if_neg h, Bool.and_eq_true, rowsB_spec P w M l (i + 1)]
    constructor
    · rintro ⟨h1, h2⟩ i' a b
      by_cases e : i' = i
      · subst e; exact h1
      · exact h2 i' (by omega) b
    · intro h'; exact ⟨h' i (Nat.le_refl _) (by omega), fun i' a b => h' i' (by omega) b⟩
termination_by l - i

theorem words2_spec (P : Par) (w : Nat) :
    words2 P w = true ↔ ∀ w', w ≤ w' → 64 * w' < P.n → word2 P w' = true := by
  rw [words2_eq]
  by_cases h : P.n ≤ 64 * w
  · rw [if_pos h]; simp only [true_iff]; intro w' a b; omega
  · rw [if_neg h, Bool.and_eq_true, words2_spec P (w + 1)]
    constructor
    · rintro ⟨h1, h2⟩ w' a b
      by_cases e : w' = w
      · subst e; exact h1
      · exact h2 w' (by omega) b
    · intro h'; exact ⟨h' w (Nat.le_refl _) (by omega), fun w' a b => h' w' (by omega) b⟩
termination_by P.n - 64 * w

/-- One word of phase 2: every row `i < min(n, 64 w + 64)` and moved `q = 64 w + b ∈ (i, n)` of
    row `i` maps. -/
theorem word2_spec (P : Par) (w : Nat) :
    word2 P w = true ↔ ∀ i b, i < lim P w → b < 64 → i < 64 * w + b → 64 * w + b < P.n →
      moved P (64 * w + b) = true → (row P i w).getMsbD b = true → maps P i (64 * w + b) = true := by
  unfold word2
  by_cases h0 : mask P w = 0#64
  · rw [if_pos h0]
    simp only [true_iff]
    intro i b _ hb _ hn hm _
    have := mask_bit P w b hb
    rw [h0] at this
    simp [hn, hm] at this
  · rw [if_neg h0, Bool.and_eq_true, rowsA_spec, rowsB_spec]
    simp only [rowHit_iff]
    constructor
    · rintro ⟨hA, hB⟩ i b hi hb hib hn hm he
      by_cases hiw : i < 64 * w
      · exact hA i (Nat.zero_le _) hiw b hb (ones_bits b hb) he (by rw [mask_bit P w b hb]; simp [hn, hm])
      · refine hB i (by omega) hi b hb ?_ he (by rw [mask_bit P w b hb]; simp [hn, hm])
        rw [getMsbD_bitmask _ _ hb]; simp; omega
    · intro h
      refine ⟨fun i _ hiw b hb _ he hM => ?_, fun i hi1 hi2 b hb hm he hM => ?_⟩
      · rw [mask_bit P w b hb] at hM
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
        exact h i b (by unfold lim; omega) hb (by omega) hM.1 hM.2 he
      · rw [mask_bit P w b hb] at hM
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hM
        rw [getMsbD_bitmask _ _ hb] at hm
        simp only [decide_eq_true_eq] at hm
        exact h i b hi2 hb (by unfold lim at hi2; omega) hM.1 hM.2 he

/-- **Phase 2**: every pair `v < q < n` with `q` moved and `q ∈ row v` maps. -/
theorem words2_iff (P : Par) :
    words2 P 0 = true ↔
      ∀ v q, v < q → q < P.n → moved P q = true → edge P v q = true → maps P v q = true := by
  rw [words2_spec]
  constructor
  · intro h v q hvq hq hm he
    have hb := Nat.mod_lt q (show 0 < 64 by decide)
    have e : 64 * (q / 64) + q % 64 = q := Nat.div_add_mod q 64
    unfold edge at he
    rw [← e] at hm hq ⊢
    exact (word2_spec P (q / 64)).1 (h (q / 64) (Nat.zero_le _) (by omega)) v (q % 64)
      (by unfold lim; omega) hb (by omega) hq hm he
  · intro h w _ hw
    refine (word2_spec P w).2 fun i b _ hb hib hn hm he => h i _ hib hn hm ?_
    unfold edge
    rw [show (64 * w + b) / 64 = w by omega, show (64 * w + b) % 64 = b by omega]
    exact he

/-! ## The equivalence -/

/-- **The two-phase model is `isautom_core`'s model** on its domain, digraphs included. Not
    `sparse` (digraph or `4 k > n`): the skip offset is `n`, phase 1 is check41's `rows`. `sparse`:
    phase 1 checks the moved rows and phase 2 the moved columns, which is every row by the pair
    cover. -/
theorem twoPhase_eq_run (P : Par) (h : Dom P) : twoPhase P = run P := by
  have hrows : rows P P.n 0 = rowsS P P.n P.n 0 := (rowsS_skipN h P.n 0 (by omega)).symm
  unfold twoPhase run phases
  rw [if_pos h, hrows]
  by_cases hs : sparse P = true
  · have hd : P.digraph = 0 := by simp only [sparse, Bool.and_eq_true, decide_eq_true_eq] at hs; exact hs.1
    obtain ⟨r1, h1, hd1⟩ := rowsS_spec P 0 P.n 0
    obtain ⟨r, hr, hdr⟩ := rowsS_spec P P.n P.n 0
    rw [skipOff, if_pos hs, h1, hr]
    have hskip : ∀ j, j < P.n → ¬ (P.perm j - (j : Int) = (P.n : Int)) := by
      intro j hj; have := h.perm j hj; omega
    have hmv : ∀ j, ¬ (P.perm j - (j : Int) = ((0 : Nat) : Int)) ↔ moved P j = true := by
      intro j; unfold moved; simp; omega
    have e : r = (r1 && words2 P 0) := by
      apply Bool.eq_iff_iff.mpr
      have L : (∀ j, 0 ≤ j → j < 0 + P.n → ¬ (P.perm j - (j : Int) = (P.n : Int)) → RowOK P j) ↔
          ∀ v < P.n, RowOK P v :=
        ⟨fun hh v hv => hh v (Nat.zero_le _) (by omega) (hskip v hv), fun hh j _ b _ => hh j (by omega)⟩
      have R : (∀ j, 0 ≤ j → j < 0 + P.n → ¬ (P.perm j - (j : Int) = ((0 : Nat) : Int)) → RowOK P j) ↔
          ∀ v < P.n, moved P v = true → RowOK P v :=
        ⟨fun hh v hv hm => hh v (Nat.zero_le _) (by omega) ((hmv v).2 hm),
          fun hh j _ b hj => hh j (by omega) ((hmv j).1 hj)⟩
      rw [hdr, Bool.and_eq_true, hd1, words2_iff, L, R, pair_cover h hd]
    subst e
    cases r1 <;> simp [hs]
  · have hs' : sparse P = false := by simpa using hs
    rw [skipOff, if_neg hs]
    cases rowsS P P.n P.n 0 with
    | none => rfl
    | some b => cases b <;> simp [hs']

end NautyVerified.Hybrid.IaBits
