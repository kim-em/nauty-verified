import NautyVerified.Proofs.Sparse.RefineSg.HexShell

/-!
# The bitmap sort of `refine_sg.S` (`.Lbm`), as pure functions

`.Lbm` sorts `hcl[0..len-1]` (distinct values in `[base, base + 64 K)`) by setting bit
`(x - base) % 64` of word `(x - base) / 64` of the struct's `bm` for each value (`bmSet`),
then reading the words `0..K-1` in order, zeroing each nonzero one and writing its set bits
lowest first by `tzcnt` and `w & (w - 1)` (`bmWords`, `bmBits`).

`bmSort_eq`: when the `K` words start zero, the result is `shellsort x len` and the words
are zero again (`bm` unchanged). The proof: the written values are the list `wordsOut`,
strictly increasing and with exactly the values of `x` on `[0, len)`, so a sorted
permutation; `HexShell.shellsort_spec` says the same of `shellsort`, and sorted permutations
are equal.
-/

namespace NautyVerified.Hybrid.SgBm

open NautyVerified.Sparse.RefineSg NautyVerified.Sparse.RefineSg.Shell

/-! ## The procedure, step by step as the asm -/

/-- `bm[y >> 6] |= 1 << (y & 63)`. -/
def orBit (bm : Nat → BitVec 64) (y : Nat) : Nat → BitVec 64 :=
  upd bm (y / 64) (bm (y / 64) ||| (1#64 <<< (y % 64)))

/-- `.Lbset`: the values `x[i..i+f-1]`. -/
def bmSet (x : Nat → Int) (base : Nat) : Nat → Nat → (Nat → BitVec 64) → (Nat → BitVec 64)
  | 0, _, bm => bm
  | f + 1, i, bm => bmSet x base f (i + 1) (orBit bm ((x i).toNat - base))

/-- `.Lbb`: the set bits of `w`, lowest first, as `c + tzcnt w` at `y[o], y[o+1], ...`; the
    final output index and `y`. -/
def bmBits (c : Nat) : Nat → BitVec 64 → Nat → (Nat → Int) → Nat × (Nat → Int)
  | 0, _, o, y => (o, y)
  | f + 1, w, o, y =>
    if w = 0 then (o, y) else bmBits c f (w &&& (w - 1)) (o + 1) (upd y o ((c + w.ctz.toNat : Nat) : Int))

/-- `.Lbw`: the words `k..k+f-1`, each nonzero one zeroed, then its bits written. -/
def bmWords (base : Nat) : Nat → Nat → (Nat → BitVec 64) × Nat × (Nat → Int) →
    (Nat → BitVec 64) × Nat × (Nat → Int)
  | 0, _, st => st
  | f + 1, k, (bm, o, y) =>
    if bm k = 0 then bmWords base f (k + 1) (bm, o, y)
    else
      let r := bmBits (base + 64 * k) 64 (bm k) o y
      bmWords base f (k + 1) (upd bm k 0, r.1, r.2)

/-- The whole bitmap sort of `x[0..len-1]` over `K` words from `base`. -/
def bmSort (x : Nat → Int) (len base K : Nat) (bm : Nat → BitVec 64) : (Nat → BitVec 64) × Nat × (Nat → Int) :=
  bmWords base K 0 (bmSet x base len 0 bm, 0, x)

/-! ## Clearing the lowest set bit -/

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

/-! ## The written values as lists -/

/-- The values `bmBits` writes. -/
def bitsOut (c : Nat) : Nat → BitVec 64 → List Int
  | 0, _ => []
  | f + 1, w => if w = 0 then [] else ((c + w.ctz.toNat : Nat) : Int) :: bitsOut c f (w &&& (w - 1))

/-- `l` written at `y[o], y[o+1], ...`. -/
def wr (y : Nat → Int) (o : Nat) : List Int → Nat → Int
  | [] => y
  | v :: l => wr (upd y o v) (o + 1) l

theorem wr_append (y : Nat → Int) (o : Nat) (l₁ l₂ : List Int) :
    wr y o (l₁ ++ l₂) = wr (wr y o l₁) (o + l₁.length) l₂ := by
  induction l₁ generalizing y o with
  | nil => rfl
  | cons v l ih =>
    simp only [List.cons_append, wr, List.length_cons]
    rw [ih, show o + 1 + l.length = o + (l.length + 1) by omega]

theorem wr_out (y : Nat → Int) : ∀ (o : Nat) (l : List Int) (i : Nat), (i < o ∨ o + l.length ≤ i) →
    wr y o l i = y i := by
  intro o l
  induction l generalizing y o with
  | nil => intro i _; rfl
  | cons v l ih =>
    intro i hi
    have hi' : i < o ∨ o + (l.length + 1) ≤ i := by simpa only [List.length_cons] using hi
    have hio : i ≠ o := by omega
    simp only [wr]
    rw [ih _ _ i (by omega)]
    simp only [upd]; rw [if_neg hio]

theorem wr_in (y : Nat → Int) : ∀ (o : Nat) (l : List Int) (j : Nat) (hj : j < l.length),
    wr y o l (o + j) = l[j] := by
  intro o l
  induction l generalizing y o with
  | nil => intro j hj; simp at hj
  | cons v l ih =>
    intro j hj
    simp only [wr]
    rcases j with _ | j
    · rw [wr_out _ _ _ _ (.inl (by omega))]; simp [upd]
    · rw [show o + (j + 1) = (o + 1) + j by omega, ih _ _ j (by simpa using hj)]; rfl

theorem bmBits_eq (c : Nat) : ∀ f w o y, bmBits c f w o y = (o + (bitsOut c f w).length, wr y o (bitsOut c f w)) := by
  intro f
  induction f with
  | zero => intro w o y; rfl
  | succ f ih =>
    intro w o y
    simp only [bmBits, bitsOut]
    split
    · rfl
    · rw [ih]; simp only [List.length_cons, wr]; congr 1; omega

theorem lt64_of_getLsbD {w : BitVec 64} {j : Nat} (hj : w.getLsbD j) : j < 64 :=
  Nat.lt_of_not_le fun hc => by rw [BitVec.getLsbD_of_ge _ _ hc] at hj; exact absurd hj (by simp)

/-- One step of `bmBits` keeps its fuel invariant: the set bits are at or above `64 - f`. -/
theorem clear_fuel {w : BitVec 64} {f : Nat} (h0 : w ≠ 0) (hw : ∀ j, w.getLsbD j → 64 - (f + 1) ≤ j) :
    ∀ j, (w &&& (w - 1)).getLsbD j → 64 - f ≤ j := fun j hj => by
  have hc := BitVec.getLsbD_true_ctz_of_ne_zero h0
  rw [getLsbD_clear _ h0] at hj
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
  have h1 := hw j hj.1
  have h2 := hw _ hc
  by_cases hlt : j < w.ctz.toNat
  · rw [BitVec.getLsbD_false_of_lt_ctz hlt] at hj; exact absurd hj.1 (by simp)
  · omega

/-- With no fuel left, the word is zero. -/
theorem fuel_zero {w : BitVec 64} (hw : ∀ j, w.getLsbD j → 64 - 0 ≤ j) : w = 0 := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  cases hb : w.getLsbD j
  · simp
  · have := hw j hb; omega

/-- The set bits of `w` are at or above `64 - f`: `f` steps of `bmBits` suffice. -/
theorem bitsOut_mem (c : Nat) : ∀ f (w : BitVec 64), (∀ j, w.getLsbD j → 64 - f ≤ j) →
    ∀ v, v ∈ bitsOut c f w ↔ ∃ j, w.getLsbD j ∧ v = ((c + j : Nat) : Int) := by
  intro f
  induction f with
  | zero =>
    intro w hw v
    simp only [bitsOut, List.not_mem_nil, false_iff, not_exists, not_and]
    intro j hj
    have := hw j hj
    have : j < 64 := lt64_of_getLsbD hj
    omega
  | succ f ih =>
    intro w hw v
    simp only [bitsOut]
    split
    · rename_i h0; subst h0; simp
    · rename_i h0
      have hc := BitVec.getLsbD_true_ctz_of_ne_zero h0
      rw [List.mem_cons, ih _ (fun j hj => by
        rw [getLsbD_clear _ h0] at hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        have h1 := hw j hj.1
        have h2 := hw _ hc
        by_cases hlt : j < w.ctz.toNat
        · rw [BitVec.getLsbD_false_of_lt_ctz hlt] at hj; exact absurd hj.1 (by simp)
        · omega)]
      constructor
      · rintro (rfl | ⟨j, hj, rfl⟩)
        · exact ⟨_, hc, rfl⟩
        · rw [getLsbD_clear _ h0] at hj
          simp only [Bool.and_eq_true] at hj
          exact ⟨j, hj.1, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        by_cases hjc : j = w.ctz.toNat
        · subst hjc; exact .inl rfl
        · refine .inr ⟨j, ?_, rfl⟩
          rw [getLsbD_clear _ h0]; simp [hj, hjc]

theorem bitsOut_sorted (c : Nat) : ∀ f (w : BitVec 64), (∀ j, w.getLsbD j → 64 - f ≤ j) →
    (bitsOut c f w).Pairwise (· < ·) := by
  intro f
  induction f with
  | zero => intro w _; simp [bitsOut]
  | succ f ih =>
    intro w hw
    simp only [bitsOut]
    split
    · simp
    · rename_i h0
      have hc := BitVec.getLsbD_true_ctz_of_ne_zero h0
      have hw' : ∀ j, (w &&& (w - 1)).getLsbD j → 64 - f ≤ j := fun j hj => by
        rw [getLsbD_clear _ h0] at hj
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
        have h1 := hw j hj.1
        have h2 := hw _ hc
        by_cases hlt : j < w.ctz.toNat
        · rw [BitVec.getLsbD_false_of_lt_ctz hlt] at hj; exact absurd hj.1 (by simp)
        · omega
      refine List.pairwise_cons.mpr ⟨?_, ih _ hw'⟩
      intro v hv
      obtain ⟨j, hj, rfl⟩ := (bitsOut_mem c f _ hw' v).mp hv
      rw [getLsbD_clear _ h0] at hj
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hj
      by_cases hlt : j < w.ctz.toNat
      · rw [BitVec.getLsbD_false_of_lt_ctz hlt] at hj; exact absurd hj.1 (by simp)
      · omega

theorem all_ge (w : BitVec 64) : ∀ j, w.getLsbD j → 64 - 64 ≤ j := fun _ _ => by omega

/-! ## The words -/

/-- The values `bmWords` writes. -/
def wordsOut (base : Nat) (bm : Nat → BitVec 64) : Nat → Nat → List Int
  | 0, _ => []
  | f + 1, k => bitsOut (base + 64 * k) 64 (bm k) ++ wordsOut base bm f (k + 1)

theorem wordsOut_congr (base : Nat) : ∀ f k (bm bm' : Nat → BitVec 64), (∀ j, k ≤ j → bm j = bm' j) →
    wordsOut base bm f k = wordsOut base bm' f k := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro k bm bm' h
    simp only [wordsOut]
    rw [h k (Nat.le_refl _), ih (k + 1) bm bm' fun j hj => h j (by omega)]

theorem bitsOut_zero (c f : Nat) : bitsOut c f 0 = [] := by cases f <;> simp [bitsOut]

theorem bmWords_eq (base : Nat) : ∀ f k (bm : Nat → BitVec 64) o y, bmWords base f k (bm, o, y) =
    (fun j => if k ≤ j ∧ j < k + f then 0 else bm j, o + (wordsOut base bm f k).length,
      wr y o (wordsOut base bm f k)) := by
  intro f
  induction f with
  | zero =>
    intro k bm o y
    simp only [bmWords, wordsOut, List.length_nil, Nat.add_zero, wr]
    congr 1
    funext j; rw [if_neg (by omega)]
  | succ f ih =>
    intro k bm o y
    simp only [bmWords, wordsOut]
    split
    · rename_i h0
      rw [ih, h0, bitsOut_zero]
      simp only [List.nil_append]
      congr 1
      funext j
      by_cases hj : j = k
      · subst hj; simp [h0]
      · by_cases hr : k + 1 ≤ j ∧ j < k + 1 + f
        · rw [if_pos hr, if_pos (by omega)]
        · rw [if_neg hr, if_neg (by omega)]
    · rw [ih, bmBits_eq, wordsOut_congr base f (k + 1) (upd bm k 0) bm (fun j hj => by
        simp only [upd]; rw [if_neg (by omega)]), wr_append, List.length_append]
      congr 1
      · funext j
        by_cases hj : j = k
        · subst hj; simp [upd]
        · simp only [upd, hj, if_false]
          by_cases hr : k + 1 ≤ j ∧ j < k + 1 + f
          · rw [if_pos hr, if_pos (by omega)]
          · rw [if_neg hr, if_neg (by omega)]
      · congr 1; omega

theorem wordsOut_mem (base : Nat) (bm : Nat → BitVec 64) : ∀ f k v, v ∈ wordsOut base bm f k ↔
    ∃ k' j, k ≤ k' ∧ k' < k + f ∧ (bm k').getLsbD j ∧ v = ((base + 64 * k' + j : Nat) : Int) := by
  intro f
  induction f with
  | zero => intro k v; simp only [wordsOut, List.not_mem_nil, false_iff]; rintro ⟨k', j, h1, h2, -⟩; omega
  | succ f ih =>
    intro k v
    simp only [wordsOut, List.mem_append, ih, bitsOut_mem _ 64 _ (all_ge _)]
    constructor
    · rintro (⟨j, hj, rfl⟩ | ⟨k', j, h1, h2, h3, rfl⟩)
      · exact ⟨k, j, Nat.le_refl _, by omega, hj, by rw [Nat.add_assoc]⟩
      · exact ⟨k', j, by omega, by omega, h3, rfl⟩
    · rintro ⟨k', j, h1, h2, h3, rfl⟩
      by_cases hk : k' = k
      · subst hk; exact .inl ⟨j, h3, by rw [Nat.add_assoc]⟩
      · exact .inr ⟨k', j, by omega, by omega, h3, rfl⟩

theorem wordsOut_sorted (base : Nat) (bm : Nat → BitVec 64) : ∀ f k, (wordsOut base bm f k).Pairwise (· < ·) := by
  intro f
  induction f with
  | zero => intro k; simp [wordsOut]
  | succ f ih =>
    intro k
    simp only [wordsOut]
    refine List.pairwise_append.mpr ⟨bitsOut_sorted _ 64 _ (all_ge _), ih (k + 1), ?_⟩
    intro a ha b hb
    obtain ⟨j, hj, rfl⟩ := (bitsOut_mem _ 64 _ (all_ge _) a).mp ha
    obtain ⟨k', j', h1, -, -, rfl⟩ := (wordsOut_mem base bm f (k + 1) b).mp hb
    have := lt64_of_getLsbD hj
    omega

/-! ## The set phase -/

theorem getLsbD_orBit (bm : Nat → BitVec 64) (y k j : Nat) (hj : j < 64) :
    (orBit bm y k).getLsbD j = ((bm k).getLsbD j || (decide (k = y / 64) && decide (j = y % 64))) := by
  simp only [orBit, upd]
  by_cases hk : k = y / 64
  · subst hk
    simp only [if_true, BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, decide_true,
      Bool.true_and]
    have : y % 64 < 64 := Nat.mod_lt _ (by decide)
    by_cases hjy : j = y % 64
    · subst hjy; simp [hj]
    · have : (decide (j < y % 64) = false ∧ ¬ (j - y % 64 = 0)) ∨ decide (j < y % 64) = true := by
        by_cases h : j < y % 64
        · exact .inr (by simp [h])
        · exact .inl ⟨by simp [h], by omega⟩
      rcases this with ⟨h1, h2⟩ | h1
      · simp [h1, hj, hjy, h2]
      · simp [h1, hjy]
  · simp [hk]

theorem bmSet_bits (x : Nat → Int) (base : Nat) : ∀ f i (bm : Nat → BitVec 64) k j, j < 64 →
    (((bmSet x base f i bm) k).getLsbD j = true ↔
      (bm k).getLsbD j = true ∨ ∃ t < f, (x (i + t)).toNat - base = 64 * k + j) := by
  intro f
  induction f with
  | zero => intro i bm k j _; simp [bmSet]
  | succ f ih =>
    intro i bm k j hj
    simp only [bmSet]
    rw [ih _ _ _ _ hj, getLsbD_orBit _ _ _ _ hj]
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    constructor
    · rintro ((h | ⟨h1, h2⟩) | ⟨t, ht, e⟩)
      · exact .inl h
      · exact .inr ⟨0, by omega, by rw [Nat.add_zero]; omega⟩
      · exact .inr ⟨t + 1, by omega, by rw [← e, Nat.add_assoc, Nat.add_comm 1 t]⟩
    · rintro (h | ⟨t, ht, e⟩)
      · exact .inl (.inl h)
      · rcases t with _ | t
        · rw [Nat.add_zero] at e; exact .inl (.inr ⟨by omega, by omega⟩)
        · exact .inr ⟨t, by omega, by rw [← e, Nat.add_assoc, Nat.add_comm t 1]⟩

theorem bmSet_out (x : Nat → Int) (base : Nat) : ∀ f i (bm : Nat → BitVec 64) k,
    (∀ t < f, ((x (i + t)).toNat - base) / 64 ≠ k) → bmSet x base f i bm k = bm k := by
  intro f
  induction f with
  | zero => intros; rfl
  | succ f ih =>
    intro i bm k h
    simp only [bmSet]
    rw [ih _ _ _ fun t ht => by rw [Nat.add_assoc, Nat.add_comm 1 t]; exact h (t + 1) (by omega)]
    simp only [orBit, upd]
    rw [if_neg (by have := h 0 (by omega); rw [Nat.add_zero] at this; omega)]

/-! ## The bitmap sort is the shellsort -/

theorem vals_nodup (x : Nat → Int) (len : Nat) (hd : ∀ a b, a < b → b < len → x a ≠ x b) :
    (vals x len).Nodup := by
  unfold vals
  rw [List.nodup_iff_pairwise_ne]
  induction len with
  | zero => simp
  | succ len ih =>
    rw [List.range_succ, List.map_append, List.pairwise_append]
    refine ⟨ih fun a b hab hb => hd a b hab (by omega), by simp, ?_⟩
    intro a ha b hb
    simp only [List.mem_map, List.mem_range, List.mem_singleton] at ha hb
    obtain ⟨a', ha', rfl⟩ := ha
    obtain ⟨b', hb', rfl⟩ := hb
    exact hd a' b' (by omega) (by omega)

theorem mem_vals {x : Nat → Int} {len : Nat} {v : Int} : v ∈ vals x len ↔ ∃ i < len, x i = v := by
  simp [vals]

theorem length_vals (x : Nat → Int) (len : Nat) : (vals x len).length = len := by simp [vals]

theorem getElem_vals (x : Nat → Int) (len i : Nat) (h : i < (vals x len).length) :
    (vals x len)[i] = x i := by simp [vals]

/-- The values the words hold after the set phase: a sorted permutation of `x` on `[0, len)`. -/
theorem wordsOut_perm (x : Nat → Int) (len base K : Nat) (bm : Nat → BitVec 64) (hz : ∀ k < K, bm k = 0)
    (hr : ∀ i < len, (base : Int) ≤ x i ∧ x i < base + 64 * K)
    (hd : ∀ a b, a < b → b < len → x a ≠ x b) :
    (wordsOut base (bmSet x base len 0 bm) K 0).Perm (vals x len) ∧
      (wordsOut base (bmSet x base len 0 bm) K 0).Pairwise (· < ·) := by
  generalize hb1 : bmSet x base len 0 bm = bm1
  have hset := bmSet_bits x base len 0 bm
  rw [hb1] at hset
  simp only [Nat.zero_add] at hset
  generalize hL : wordsOut base bm1 K 0 = L
  have hmem : ∀ v, v ∈ L ↔ v ∈ vals x len := by
    intro v
    rw [← hL, wordsOut_mem, mem_vals]
    constructor
    · rintro ⟨k, j, -, hk, hb, rfl⟩
      have hj := lt64_of_getLsbD hb
      rcases (hset k j hj).mp hb with h0 | ⟨t, ht, e⟩
      · rw [hz k (by omega)] at h0; simp at h0
      · refine ⟨t, ht, ?_⟩
        have := hr t ht
        omega
    · rintro ⟨i, hi, rfl⟩
      have := hr i hi
      refine ⟨((x i).toNat - base) / 64, ((x i).toNat - base) % 64, Nat.zero_le _, ?_, ?_, ?_⟩
      · rw [Nat.div_lt_iff_lt_mul (by decide)]; omega
      · exact (hset _ _ (Nat.mod_lt _ (by decide))).mpr (.inr ⟨i, hi, by omega⟩)
      · omega
  have hsort := wordsOut_sorted base bm1 K 0
  rw [hL] at hsort
  exact ⟨(List.perm_ext_iff_of_nodup (hsort.imp fun h => Int.ne_of_lt h) (vals_nodup x len hd)).mpr hmem, hsort⟩

/-- The bitmap sort of distinct values in `[base, base + 64 K)`, over `K` words that start
    zero, writes `shellsort x len` with `len` outputs and leaves the words as they were. -/
theorem bmSort_eq (x : Nat → Int) (len base K : Nat) (bm : Nat → BitVec 64) (hz : ∀ k < K, bm k = 0)
    (hr : ∀ i < len, (base : Int) ≤ x i ∧ x i < base + 64 * K)
    (hd : ∀ a b, a < b → b < len → x a ≠ x b) :
    bmSort x len base K bm = (bm, len, shellsort x len) := by
  obtain ⟨hperm, hsort⟩ := wordsOut_perm x len base K bm hz hr hd
  unfold bmSort
  rw [bmWords_eq]
  have hout := bmSet_out x base len 0 bm
  simp only [Nat.zero_add] at hout
  generalize bmSet x base len 0 bm = bm1 at hperm hsort hout
  generalize wordsOut base bm1 K 0 = L at hperm hsort
  obtain ⟨sp, ss, so⟩ := shellsort_spec x len
  have heq : L = vals (shellsort x len) len :=
    List.Perm.eq_of_pairwise (fun a b _ _ h1 h2 => Int.le_antisymm h1 h2)
      (hsort.imp fun h => Int.le_of_lt h) ss (hperm.trans sp.symm)
  have hlen : L.length = len := by rw [heq, length_vals]
  rw [hlen, Nat.zero_add]
  congr 1
  · funext k
    by_cases hk : k < K
    · rw [if_pos ⟨Nat.zero_le _, by omega⟩, hz k hk]
    · rw [if_neg (by omega), hout k fun t ht => by
        have := hr t ht
        intro e
        apply hk
        rw [← e, Nat.div_lt_iff_lt_mul (by decide)]
        omega]
  · refine Prod.ext (by dsimp only; omega) ?_
    funext i
    dsimp only
    by_cases hi : i < len
    · have := wr_in x 0 L i (by omega)
      rw [Nat.zero_add] at this
      rw [this]
      simp only [heq]
      rw [getElem_vals]
    · rw [wr_out _ _ _ _ (.inr (by omega)), so i (by omega)]

end NautyVerified.Hybrid.SgBm
