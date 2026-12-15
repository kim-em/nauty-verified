import Track4.Sp.Fn.T3Sortints.Inv
import Track4.Fn.T3Isautom.PureBits

/-!
# `t3s_sortints`: pure facts for the extraction (52..75)

`low_bit` (`popcnt (w ^ (w - 1)) - 1` is the lowest set bit, `w & (w - 1)` clears it),
the ascending bit step (`bit_step`, `word_done`), `offs_len_mono`, the bound of a written value,
and the final array (`final_arr`, `final_extract`).
-/

namespace Track3.SpSortints

open Track4 (arrInt)
open Hex.GraphIso.Nauty.Sparse (sortCells)

theorem exists_least (p : Nat → Bool) : ∀ r, p r = true → ∃ b, b ≤ r ∧ p b = true ∧ ∀ j < b, p j = false
  | 0, h => ⟨0, Nat.le_refl _, h, fun j hj => absurd hj (Nat.not_lt_zero _)⟩
  | r + 1, h => by
    by_cases hr : ∃ j, j ≤ r ∧ p j = true
    · obtain ⟨j, hj, hpj⟩ := hr
      obtain ⟨b, hb, hpb, hlt⟩ := exists_least p j hpj
      exact ⟨b, by omega, hpb, hlt⟩
    · refine ⟨r + 1, Nat.le_refl _, h, fun j hj => ?_⟩
      cases hpj : p j
      · rfl
      · exact absurd ⟨j, by omega, hpj⟩ hr

/-- The bits of `w - 1` for a word whose lowest set bit is `b`. -/
theorem getLsbD_sub_one {w : BitVec 64} {b : Nat} (hb : b < 64) (hset : w.getLsbD b = true)
    (hlow : ∀ r < b, w.getLsbD r = false) (r : Nat) :
    (w - 1#64).getLsbD r = (if r < b then decide (r < 64) else if r = b then false else w.getLsbD r) := by
  have hn : w.toNat = 2 ^ b * (w.toNat / 2 ^ b) := by
    have hm : w.toNat % 2 ^ b = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < b
      · simp only [hj, decide_true, Bool.true_and]
        rw [BitVec.testBit_toNat]; exact hlow j hj
      · simp [hj]
    have := Nat.div_add_mod w.toNat (2 ^ b)
    omega
  generalize ha : w.toNat / 2 ^ b = a at hn
  have hbit : ∀ j, w.getLsbD j = (if j < b then false else a.testBit (j - b)) := by
    intro j
    rw [← BitVec.testBit_toNat, hn, show 2 ^ b * a = 2 ^ b * a + 0 by omega,
      Nat.testBit_two_pow_mul_add a (Nat.two_pow_pos b) j]
    simp
  have hodd : a.testBit 0 = true := by
    have := hbit b; rw [hset] at this; simpa using this.symm
  obtain ⟨h, ha2⟩ : ∃ h, a = 2 ^ 1 * h + 1 := by
    refine ⟨a / 2, ?_⟩
    have h1 : a % 2 = 1 := by
      rw [Nat.testBit_zero] at hodd; simpa using hodd
    have := Nat.div_add_mod a 2; omega
  subst ha2
  have hP := Nat.two_pow_pos b
  generalize hPd : 2 ^ b = P at hn hP
  have hn' : w.toNat = P * (2 ^ 1 * h + 0) + P := by
    rw [hn, Nat.mul_add, Nat.mul_add, Nat.mul_one, Nat.mul_zero, Nat.add_zero]
  have hsub : (w - 1#64).toNat = P * (2 ^ 1 * h + 0) + (P - 1) := by
    rw [BitVec.toNat_sub]
    have hlt := w.isLt
    rw [show 2 ^ 64 - (1#64).toNat + w.toNat = (w.toNat - 1) + 2 ^ 64 by simp; omega,
      Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  subst hPd
  rw [← BitVec.testBit_toNat, hsub, Nat.testBit_two_pow_mul_add _ (by omega) r]
  by_cases h1 : r < b
  · have hb64 : 2 ^ b ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    simp [h1]; omega
  · simp only [h1, ↓reduceIte]
    rw [Nat.testBit_two_pow_mul_add _ (by decide) (r - b), hbit r, if_neg h1,
      Nat.testBit_two_pow_mul_add _ (by decide) (r - b)]
    by_cases h2 : r = b
    · subst h2; simp
    · simp only [h2, ↓reduceIte, show ¬ (r - b < 1) by omega]

theorem cpop_low (x : BitVec 64) (b : Nat) (hx : ∀ r < 64, x.getLsbD r = decide (r ≤ b)) :
    ∀ m, m ≤ 64 → x.cpopNatRec m 0 = min m (b + 1)
  | 0, _ => by simp [BitVec.cpopNatRec]
  | m + 1, h => by
    rw [BitVec.cpopNatRec_succ, BitVec.cpopNatRec_eq, cpop_low x b hx m (by omega), hx m (by omega)]
    by_cases hm : m ≤ b <;> simp [hm] <;> omega

/-- **The lowest set bit.** For `w ≠ 0` with lowest set bit `b`: `popcnt (w ^ (w - 1)) = b + 1`
and `w & (w - 1)` clears bit `b`. -/
theorem low_bit {w : BitVec 64} (hw : w ≠ 0#64) :
    ∃ b, b < 64 ∧ w.getLsbD b = true ∧ (∀ r < b, w.getLsbD r = false) ∧
      (w ^^^ (w - 1#64)).cpop = BitVec.ofNat 64 (b + 1) ∧
      ∀ r < 64, (w &&& (w - 1#64)).getLsbD r = (decide (b < r) && w.getLsbD r) := by
  have hex : ∃ r, r < 64 ∧ w.getLsbD r = true := by
    apply Classical.byContradiction
    intro hn
    apply hw
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    simp only [BitVec.getLsbD_zero]
    cases h : w.getLsbD i
    · rfl
    · exact absurd ⟨i, hi, h⟩ hn
  obtain ⟨r0, hr0, hw0⟩ := hex
  obtain ⟨b, hb, hset, hlow⟩ := exists_least (fun r => w.getLsbD r) r0 hw0
  have hs := getLsbD_sub_one (w := w) (by omega) hset hlow
  refine ⟨b, by omega, hset, hlow, ?_, ?_⟩
  · have hx : ∀ r < 64, (w ^^^ (w - 1#64)).getLsbD r = decide (r ≤ b) := by
      intro r hr
      rw [BitVec.getLsbD_xor, hs r]
      by_cases h1 : r < b
      · simp only [if_pos h1, hlow r h1, Bool.false_xor, decide_eq_decide]; omega
      · by_cases h2 : r = b
        · subst h2; simp [hset]
        · simp [h1, h2]; omega
    simp only [BitVec.cpop]
    rw [cpop_low _ b hx 64 (Nat.le_refl _), Nat.min_eq_right (by omega)]
  · intro r hr
    rw [BitVec.getLsbD_and, hs r]
    by_cases h1 : r < b
    · simp [h1, hlow r h1]
    · by_cases h2 : r = b
      · subst h2; simp
      · simp [h1, h2]; omega

/-- `b` is the lowest set bit of `word`, with the facts the bit loop uses. -/
structure LB (word : BitVec 64) (b : Nat) : Prop where
  b64 : b < 64
  set : word.getLsbD b = true
  low : ∀ r < b, word.getLsbD r = false
  pc : (word ^^^ (word - 1#64)).cpop = BitVec.ofNat 64 (b + 1)
  cl : ∀ r < 64, (word &&& (word - 1#64)).getLsbD r = (decide (b < r) && word.getLsbD r)

theorem lb_of_ne {word : BitVec 64} (hw : word ≠ 0#64) : ∃ b, LB word b := by
  obtain ⟨b, h1, h2, h3, h4, h5⟩ := low_bit hw
  exact ⟨b, h1, h2, h3, h4, h5⟩

/-- The bit loop's step (ascending): if `word` is the bits of `B j` from `c` on and `b` is its
lowest set bit, the offsets below `64 j + b + 1` are those below `64 j + c`, then `64 j + b`. -/
theorem bit_step (B : Nat → BitVec 64) (j c b : Nat) (word : BitVec 64)
    (hw : ∀ r < 64, word.getLsbD r = (decide (c ≤ r) && (B j).getLsbD r))
    (hb : b < 64) (hset : word.getLsbD b = true) (hlow : ∀ r < b, word.getLsbD r = false) :
    c ≤ b ∧ offs B (64 * j + (b + 1)) = offs B (64 * j + c) ++ [64 * j + b] := by
  have hcb : c ≤ b := by
    have := hw b hb; rw [hset] at this
    exact of_decide_eq_true (Bool.and_eq_true_iff.1 this.symm).1
  refine ⟨hcb, ?_⟩
  have hBb : (B j).getLsbD b = true := by
    have := hw b hb; rw [hset] at this; exact (Bool.and_eq_true_iff.1 this.symm).2
  rw [← Nat.add_assoc, offs_succ, show 64 * j + b = (64 * j + c) + (b - c) by omega, offs_gap]
  · rw [show (64 * j + c + (b - c)) / 64 = j by omega,
      show (64 * j + c + (b - c)) % 64 = b by omega, hBb]; rfl
  · intro o h1 h2
    rw [show o / 64 = j by omega]
    have := hw (o % 64) (by omega)
    rw [hlow (o % 64) (by omega)] at this
    simpa [show c ≤ o % 64 by omega] using this.symm

/-- A word with no bits left from `c` on adds nothing more. -/
theorem word_done (B : Nat → BitVec 64) (j c : Nat) (word : BitVec 64) (hc : c ≤ 64)
    (hw : ∀ r < 64, word.getLsbD r = (decide (c ≤ r) && (B j).getLsbD r)) (hz : word = 0#64) :
    offs B (64 * (j + 1)) = offs B (64 * j + c) := by
  rw [show 64 * (j + 1) = (64 * j + c) + (64 - c) by omega, offs_gap]
  intro o h1 h2
  rw [show o / 64 = j by omega]
  have := hw (o % 64) (by omega)
  rw [hz] at this
  simpa [show c ≤ o % 64 by omega] using this.symm

theorem offs_len_mono (B : Nat → BitVec 64) {θ θ' : Nat} (h : θ ≤ θ') :
    (offs B θ).length ≤ (offs B θ').length := by
  obtain ⟨T, hT⟩ := offs_prefix B θ (θ' - θ)
  rw [show θ' = θ + (θ' - θ) by omega, hT, List.length_append]; omega

/-- `xs P` as an array is the segment. -/
theorem xs_toArray (P : Par) (hb : P.start + P.len ≤ P.X.size) :
    (xs P).toArray = P.X.extract P.start (P.start + P.len) := by
  apply Array.ext
  · simp [xs]; omega
  · intro q h1 h2
    simp only [xs, List.size_toArray, List.length_map, List.length_range] at h1
    simp [xs, x, getElem!_pos, show P.start + q < P.X.size by omega]

/-- A set offset below `64 W` is an entry's offset, so its value is below `2 ^ 31`. -/
theorem off_val (P : Par) (hB : Base P) {base W : Nat} {B : Nat → BitVec 64}
    (hF : Final P base W B) {o : Nat} (ho : o ∈ offs B (64 * W)) : base + o < 2 ^ 31 := by
  rw [mem_offs] at ho
  have h := (hF.rep o ho.1).1 ho.2
  simp only [xs, List.mem_map, List.mem_range] at h
  obtain ⟨q, hq, e⟩ := h
  have := hB.hx q hq
  rw [← e]; exact this

/-- The final list. -/
abbrev outL (base W : Nat) (B : Nat → BitVec 64) : List Nat := (offs B (64 * W)).map (base + ·)

theorem final_arr (P : Par) (hB : Base P) {base W : Nat} {B : Nat → BitVec 64} {xv : Nat → Int}
    (hF : Final P base W B) (hW : Win P base W) (hwr : Wr P base W B P.len xv) :
    arrInt (splice P.X P.start (outL base W B)) = xv := by
  have hlen : (outL base W B).length = P.len := by
    rw [List.length_map, offs_length (xs P) base W B hF.nd (fun v hv => ?_) hF.rep]
    · simp [xs]
    · simp only [xs, List.mem_map, List.mem_range] at hv
      obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
  have hb := hB.hb
  funext q
  simp only [arrInt]
  by_cases hseg : P.start ≤ q ∧ q < P.start + P.len
  · have hq : q < P.X.size := by omega
    rw [splice_get _ _ _ hq, if_pos (by rw [hlen]; exact hseg)]
    have := hwr.seg (q - P.start) (by omega)
    rw [show P.start + (q - P.start) = q by omega] at this
    rw [this]
    have hql : q - P.start < (offs B (64 * W)).length := by
      rw [List.length_map] at hlen; omega
    simp [outL, getElem!_pos, hql]
  · rw [splice_out _ _ _ q (by rw [hlen]; omega), hwr.out q (by omega)]
    rfl

/-- **The readout order does not affect the result.** Whatever order the extraction visits the
set bits in (ascending via `popcnt` here, descending via `bsr` before), once it has written
`base + (offs B (64 W))[q]` at `start + q` for every `q < n` (`Wr … n`), the array is `X` with the
segment replaced by `sortCells` of the segment. -/
theorem readout_sorted (P : Par) (hB : Base P) {base W : Nat} {B : Nat → BitVec 64}
    {xv : Nat → Int} (hF : Final P base W B) (hW : Win P base W) (hwr : Wr P base W B P.len xv) :
    xv = arrInt (splice P.X P.start
      (sortCells (P.X.extract P.start (P.start + P.len))).toList) := by
  have hin : ∀ v ∈ xs P, base ≤ v ∧ v < base + 64 * W := by
    intro v hv
    simp only [xs, List.mem_map, List.mem_range] at hv
    obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
  rw [← final_arr P hB hF hW hwr, outL, bitmap_sorted (xs P) base W B hF.nd hin hF.rep,
    xs_toArray P hB.hb]

theorem final_extract (P : Par) (hB : Base P) {base W : Nat} {B : Nat → BitVec 64}
    (hF : Final P base W B) (hW : Win P base W) :
    (splice P.X P.start (outL base W B)).extract P.start (P.start + P.len) =
      sortCells (P.X.extract P.start (P.start + P.len)) := by
  have hin : ∀ v ∈ xs P, base ≤ v ∧ v < base + 64 * W := by
    intro v hv
    simp only [xs, List.mem_map, List.mem_range] at hv
    obtain ⟨q, hq, rfl⟩ := hv; exact hW.inw q hq
  have hlen : (outL base W B).length = P.len := by
    rw [List.length_map, offs_length (xs P) base W B hF.nd hin hF.rep]
    simp [xs]
  have e := splice_extract P.X P.start (outL base W B) (by rw [hlen]; exact hB.hb)
  rw [hlen] at e
  rw [e, ← xs_toArray P hB.hb, outL, bitmap_sorted (xs P) base W B hF.nd hin hF.rep]

end Track3.SpSortints
