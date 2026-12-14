import HexGraphIso.Nauty.Sparse.TouchSort

/-!
# `t3s_sortints`: the pure model of the bitmap sort (sp-iter2-design.md §3, §4)

The bitmap is a function `B : Nat → BitVec 64` (word `j` is the 8-byte stack cell `j`); offset
`o` is bit `o % 64` of word `o / 64` (`getLsbD`). `offs B θ` lists the set offsets below `θ` in
increasing order. The three facts the Kraken proof uses:
* `set_step`: the set loop's step (the repeat test and the `or`) keeps
  "bit `o` ↔ `base + o ∈ pre`";
* `offs_bit` / `offs_zero_word`: the extraction's steps (top bit of the current word, or an empty
  word) peel the last element off `offs B θ`;
* `bitmap_sorted`: at the end, the written list `(offs B (64 W)).map (base + ·)` is `sortCells`
  of the segment (it needs the segment to have no repeats, which the set loop checks).
-/

namespace Track3.SpSortints

open Hex.GraphIso.Nauty.Sparse (sortCells)

/-- The set offsets below `θ`, increasing. -/
def offs (B : Nat → BitVec 64) (θ : Nat) : List Nat :=
  (List.range θ).filter (fun o => (B (o / 64)).getLsbD (o % 64))

theorem offs_succ (B : Nat → BitVec 64) (θ : Nat) :
    offs B (θ + 1) = offs B θ ++ (if (B (θ / 64)).getLsbD (θ % 64) then [θ] else []) := by
  unfold offs
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : (B (θ / 64)).getLsbD (θ % 64) <;> simp [h]

theorem mem_offs {B : Nat → BitVec 64} {θ o : Nat} :
    o ∈ offs B θ ↔ o < θ ∧ (B (o / 64)).getLsbD (o % 64) = true := by
  simp [offs]

/-- Unset offsets in `[θ, θ + r)` do not change `offs`. -/
theorem offs_gap (B : Nat → BitVec 64) (θ : Nat) :
    ∀ r, (∀ o, θ ≤ o → o < θ + r → (B (o / 64)).getLsbD (o % 64) = false) →
      offs B (θ + r) = offs B θ
  | 0, _ => rfl
  | r + 1, h => by
    rw [← Nat.add_assoc, offs_succ, h (θ + r) (by omega) (by omega),
      offs_gap B θ r (fun o h1 h2 => h o h1 (by omega))]
    simp

theorem offs_pairwise (B : Nat → BitVec 64) (θ : Nat) : (offs B θ).Pairwise (· < ·) :=
  List.Pairwise.filter _ List.pairwise_lt_range

theorem offs_prefix (B : Nat → BitVec 64) (θ : Nat) :
    ∀ r, ∃ T, offs B (θ + r) = offs B θ ++ T
  | 0 => ⟨[], by simp⟩
  | r + 1 => by
    obtain ⟨T, hT⟩ := offs_prefix B θ r
    exact ⟨T ++ (if (B ((θ + r) / 64)).getLsbD ((θ + r) % 64) then [θ + r] else []),
      by rw [← Nat.add_assoc, offs_succ, hT, List.append_assoc]⟩

/-- The entries of `offs B θ'` below index `(offs B θ).length` are those of `offs B θ`. -/
theorem offs_getElem_prefix (B : Nat → BitVec 64) {θ θ' q : Nat} (h : θ ≤ θ')
    (hq : q < (offs B θ).length) : (offs B θ')[q]! = (offs B θ)[q]! := by
  obtain ⟨T, hT⟩ := offs_prefix B θ (θ' - θ)
  rw [show θ' = θ + (θ' - θ) by omega, hT]
  simp only [getElem!_pos, hq, List.length_append, show q < (offs B θ).length + T.length by omega]
  rw [List.getElem_append_left hq]

/-! ## The set loop -/

/-- A bit of a word, as the `test` of the asm reads it. -/
theorem and_shl_eq_zero (w : BitVec 64) {j : Nat} (hj : j < 64) :
    (w &&& (1#64 <<< j) = 0#64) ↔ w.getLsbD j = false := by
  constructor
  · intro h
    have := congrArg (fun y => y.getLsbD j) h
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero] at this
    simpa [hj, BitVec.getLsbD_one] using this
  · intro h
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_zero, BitVec.getLsbD_one]
    by_cases hij : i = j
    · subst hij; simp [h]
    · simp only [Bool.and_eq_false_iff]; right; simp; omega

theorem getLsbD_or_shl (w : BitVec 64) {j r : Nat} (hj : j < 64) :
    (w ||| (1#64 <<< j)).getLsbD r = (w.getLsbD r || decide (r = j)) := by
  simp only [BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases h : r = j
  · subst h; simp [hj]
  · simp [h]; omega

/-- The bitmap of the offsets of `pre`, all in the window `[base, base + 64 W)`. -/
def Rep (base W : Nat) (B : Nat → BitVec 64) (pre : List Nat) : Prop :=
  ∀ o < 64 * W, (B (o / 64)).getLsbD (o % 64) = true ↔ base + o ∈ pre

/-- `B` with word `w` replaced. -/
def updW (B : Nat → BitVec 64) (w : Nat) (v : BitVec 64) : Nat → BitVec 64 :=
  fun j => if j = w then v else B j

theorem rep_nil (base W : Nat) : Rep base W (fun _ => 0#64) [] := by
  intro o _; simp

/-- The set loop's step for a value `v` of the window: the bit is set iff `v` repeats, and
otherwise the `or` adds it. -/
theorem set_step {base W : Nat} {B : Nat → BitVec 64} {pre : List Nat} {v : Nat}
    (hB : Rep base W B pre) (h1 : base ≤ v) (h2 : v < base + 64 * W) :
    ((B ((v - base) / 64)).getLsbD ((v - base) % 64) = true ↔ v ∈ pre) ∧
    Rep base W (updW B ((v - base) / 64) (B ((v - base) / 64) ||| (1#64 <<< ((v - base) % 64))))
      (pre ++ [v]) := by
  refine ⟨by rw [hB (v - base) (by omega)]; rw [show base + (v - base) = v by omega], ?_⟩
  intro o ho
  have hm : (v - base) % 64 < 64 := Nat.mod_lt _ (by omega)
  simp only [updW]
  by_cases hw : o / 64 = (v - base) / 64
  · rw [if_pos hw, getLsbD_or_shl _ hm, ← hw, Bool.or_eq_true, hB o ho, List.mem_append,
      List.mem_singleton]
    simp only [decide_eq_true_eq]
    constructor
    · rintro (h | h); exact .inl h; right; omega
    · rintro (h | h); exact .inl h; right; omega
  · rw [if_neg hw, hB o ho, List.mem_append, List.mem_singleton]
    constructor
    · exact .inl
    · rintro (h | h); exact h; exfalso; apply hw; omega

/-! ## The extraction -/

/-- An empty word adds nothing. -/
theorem offs_zero_word (B : Nat → BitVec 64) (j : Nat) (h : B j = 0#64) :
    offs B (64 * (j + 1)) = offs B (64 * j) := by
  rw [show 64 * (j + 1) = 64 * j + 64 by omega]
  apply offs_gap
  intro o h1 h2
  rw [show o / 64 = j by omega, h]; simp

/-- The bit loop's step: if `word` is the bits of `B j` below `c` and `b` is its top set bit, then
the offsets below `64 j + c` are those below `64 j + b`, then `64 j + b`. -/
theorem offs_bit (B : Nat → BitVec 64) (j c b : Nat) (word : BitVec 64) (hc : c ≤ 64)
    (hw : ∀ r < 64, word.getLsbD r = (decide (r < c) && (B j).getLsbD r))
    (hb : b < 64) (hset : word.getLsbD b = true) (htop : ∀ r, b < r → r < 64 → word.getLsbD r = false) :
    b < c ∧ offs B (64 * j + c) = offs B (64 * j + b) ++ [64 * j + b] := by
  have hbc : b < c := by
    have := hw b hb; rw [hset] at this
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 this.symm).1
  refine ⟨hbc, ?_⟩
  have hBb : (B j).getLsbD b = true := by
    have := hw b hb; rw [hset] at this; exact (Bool.and_eq_true_iff.1 this.symm).2
  rw [show 64 * j + c = (64 * j + b + 1) + (c - b - 1) by omega, offs_gap, offs_succ]
  · rw [show (64 * j + b) / 64 = j by omega, show (64 * j + b) % 64 = b by omega, hBb]; rfl
  · intro o h1 h2
    rw [show o / 64 = j by omega]
    have := hw (o % 64) (Nat.mod_lt _ (by omega))
    rw [htop (o % 64) (by omega) (Nat.mod_lt _ (by omega))] at this
    have hlt : o % 64 < c := by omega
    simpa [hlt] using this.symm

/-- The bit loop's new word: clearing the top bit `b` leaves the bits of `B j` below `b`. -/
theorem word_clear (B : Nat → BitVec 64) (j c b : Nat) (word : BitVec 64)
    (hw : ∀ r < 64, word.getLsbD r = (decide (r < c) && (B j).getLsbD r))
    (hb : b < 64) (hset : word.getLsbD b = true)
    (htop : ∀ r, b < r → r < 64 → word.getLsbD r = false) :
    ∀ r < 64, (word ^^^ (1#64 <<< b)).getLsbD r = (decide (r < b) && (B j).getLsbD r) := by
  have hbc : b < c := by
    have := hw b hb; rw [hset] at this
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 this.symm).1
  intro r hr
  simp only [BitVec.getLsbD_xor, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one, hr, decide_true,
    Bool.true_and]
  by_cases h1 : r < b
  · rw [hw r hr]
    simp [h1, show r < c by omega]
  · by_cases h2 : r = b
    · subst h2; simp [hset]
    · rw [htop r (by omega) hr]
      simp [h1]; omega

/-! ## The result -/

/-- **The bitmap's list is `sortCells` of the segment.** `B` represents the segment `xs` (no
repeats, all in the window), and the asm writes `(offs B (64 W)).map (base + ·)`. -/
theorem bitmap_sorted (xs : List Nat) (base W : Nat) (B : Nat → BitVec 64) (hnd : xs.Nodup)
    (hin : ∀ v ∈ xs, base ≤ v ∧ v < base + 64 * W) (hB : Rep base W B xs) :
    (offs B (64 * W)).map (base + ·) = (sortCells xs.toArray).toList := by
  have hlt : ((offs B (64 * W)).map (base + ·)).Pairwise (· < ·) :=
    List.pairwise_map.2 ((offs_pairwise B _).imp (fun h => by omega))
  have hmem : ∀ v, v ∈ (offs B (64 * W)).map (base + ·) ↔ v ∈ xs := by
    intro v
    simp only [List.mem_map, mem_offs]
    constructor
    · rintro ⟨o, ⟨ho, hbit⟩, rfl⟩; exact (hB o ho).1 hbit
    · intro hv
      obtain ⟨h1, h2⟩ := hin v hv
      exact ⟨v - base, ⟨by omega, (hB (v - base) (by omega)).2 (by rwa [show base + (v - base) = v by omega])⟩,
        by omega⟩
  have hp : ((offs B (64 * W)).map (base + ·)).Perm xs :=
    (List.perm_ext_iff_of_nodup (hlt.imp (fun h => Nat.ne_of_lt h)) hnd).2 hmem
  have hs := Hex.GraphIso.Nauty.Sparse.sortCells_perm xs.toArray
  rw [List.toList_toArray] at hs
  exact List.Perm.eq_of_pairwise (le := (· ≤ ·)) (fun a b _ _ h1 h2 => Nat.le_antisymm h1 h2)
    (hlt.imp Nat.le_of_lt) (Hex.GraphIso.Nauty.Sparse.sortCells_order xs.toArray) (hp.trans hs.symm)

theorem offs_length (xs : List Nat) (base W : Nat) (B : Nat → BitVec 64) (hnd : xs.Nodup)
    (hin : ∀ v ∈ xs, base ≤ v ∧ v < base + 64 * W) (hB : Rep base W B xs) :
    (offs B (64 * W)).length = xs.length := by
  have h := congrArg List.length (bitmap_sorted xs base W B hnd hin hB)
  rw [List.length_map] at h
  rw [h, (Hex.GraphIso.Nauty.Sparse.sortCells_perm xs.toArray).length_eq, List.toList_toArray]

/-! ## Splicing the result into the array -/

/-- `X` with `ys` written from `start` on. -/
def splice (X : Array Nat) (start : Nat) (ys : List Nat) : Array Nat :=
  Array.ofFn fun q : Fin X.size =>
    if start ≤ q.1 ∧ q.1 < start + ys.length then ys[q.1 - start]! else X[q.1]!

theorem splice_size (X : Array Nat) (start : Nat) (ys : List Nat) :
    (splice X start ys).size = X.size := by simp [splice]

theorem splice_get (X : Array Nat) (start : Nat) (ys : List Nat) {q : Nat} (hq : q < X.size) :
    (splice X start ys)[q]! =
      if start ≤ q ∧ q < start + ys.length then ys[q - start]! else X[q]! := by
  simp [splice, getElem!_pos, hq]

theorem splice_out (X : Array Nat) (start : Nat) (ys : List Nat) (q : Nat)
    (hq : q < start ∨ start + ys.length ≤ q) : (splice X start ys)[q]! = X[q]! := by
  by_cases h : q < X.size
  · rw [splice_get X start ys h, if_neg (by omega)]
  · have h' : ¬ q < (splice X start ys).size := by rw [splice_size]; exact h
    simp [getElem!_neg, h, h']

theorem splice_extract (X : Array Nat) (start : Nat) (ys : List Nat)
    (hb : start + ys.length ≤ X.size) :
    (splice X start ys).extract start (start + ys.length) = ys.toArray := by
  apply Array.ext
  · simp [splice_size]; omega
  · intro i h1 h2
    simp only [List.size_toArray] at h2
    rw [Array.getElem_extract]
    have := splice_get X start ys (q := start + i) (by omega)
    rw [getElem!_pos _ _ (by rw [splice_size]; omega), if_pos (by omega)] at this
    rw [this]
    simp [getElem!_pos, h2]

end Track3.SpSortints
