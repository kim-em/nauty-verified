import Track4.Fn.T3Nvw.Arith
import Track4.Fn.T3NvWrite.Digits

/-!
# `t3_nvw`: digits, bytes and the leading-zero strip (pure)

* `lpad k r`: the `k` low decimal digits of `r` (ASCII, least significant first);
  `lsd_append`: `lsd (a * 10 ^ k + r) = lpad k r ++ lsd a` for `a ≥ 1`, `r < 10 ^ k`.
* `AW x = SW x + 0x3030303030303030`: byte `i` is `48 + x / 10 ^ (7 - i) % 10` (`AW_byte`);
  its 8 bytes are `(lpad 8 x).reverse` (`AW_bytes`); shifted down by `8 (8 - n)` (`n` the
  digit count of `1 ≤ x`), its first `n` bytes are `(lsd x).reverse` (`AW_lead`).
* `SW_low`: for `1 ≤ x < 10 ^ 8`, `SW x = 2 ^ j * o` with `o` odd and
  `8 (8 - n) ≤ j < 8 (8 - n) + 4`, so `bsr (SW x &&& -SW x) &&& 56 = 8 (8 - n)`.
-/

namespace Track3.Nvw

open Track4.Fn (lsd lsd_eq)
open Track3.NvWrite (lsd_spec lsd_len toNat_bytes pow_8_256)
open Track4.Fn (toBytes_getElem)

/-- The `k` low decimal digits of `r`, ASCII, least significant first. -/
def lpad : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, r => (48 + r % 10).toUInt8 :: lpad k (r / 10)

theorem lpad_length : ∀ k r, (lpad k r).length = k
  | 0, _ => rfl
  | k + 1, r => by simp [lpad, lpad_length k]

theorem lpad_get : ∀ k r i (h : i < k), (lpad k r)[i]'(by rw [lpad_length]; exact h) =
    (48 + r / 10 ^ i % 10).toUInt8
  | 0, _, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, r, 0, _ => by simp [lpad]
  | k + 1, r, i + 1, h => by
    simp only [lpad, List.getElem_cons_succ]
    rw [lpad_get k (r / 10) i (by omega), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (10 ^ i) 10]

theorem lsd_append : ∀ k a r, 1 ≤ a → r < 10 ^ k → lsd (a * 10 ^ k + r) = lpad k r ++ lsd a
  | 0, a, r, _, hr => by simp at hr; subst hr; simp [lpad]
  | k + 1, a, r, ha, hr => by
    have hp : 10 ^ (k + 1) = 10 * 10 ^ k := by rw [Nat.pow_succ, Nat.mul_comm]
    have h1 : 1 ≤ 10 ^ k := Nat.one_le_pow _ _ (by decide)
    have hge : 10 ≤ a * 10 ^ (k + 1) + r := by
      rw [hp]; have : 10 ≤ a * (10 * 10 ^ k) := by
        calc 10 ≤ 10 * 10 ^ k := by omega
          _ ≤ a * (10 * 10 ^ k) := Nat.le_mul_of_pos_left _ (by omega)
      omega
    rw [lsd_eq, if_neg (by omega)]
    have e1 : (a * 10 ^ (k + 1) + r) % 10 = r % 10 := by
      rw [hp, show a * (10 * 10 ^ k) = 10 * (a * 10 ^ k) by rw [Nat.mul_left_comm]]; omega
    have e2 : (a * 10 ^ (k + 1) + r) / 10 = a * 10 ^ k + r / 10 := by
      rw [hp, show a * (10 * 10 ^ k) = 10 * (a * 10 ^ k) by rw [Nat.mul_left_comm]]; omega
    rw [e1, e2, lsd_append k a (r / 10) ha (by rw [hp] at hr; omega)]
    rfl

/-! ## Byte words -/

/-- The little-endian word of the bytes `l`. -/
def bw : List Nat → Nat
  | [] => 0
  | c :: l => c + 256 * bw l

theorem bw_append : ∀ a b : List Nat, bw (a ++ b) = bw a + 256 ^ a.length * bw b
  | [], b => by simp [bw]
  | c :: a, b => by
    simp only [List.cons_append, bw, bw_append a b, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 256 (256 ^ a.length), Nat.add_assoc]

theorem bw_lt : ∀ l : List Nat, (∀ c ∈ l, c < 256) → bw l < 256 ^ l.length
  | [], _ => by simp [bw]
  | c :: l, h => by
    have h1 := bw_lt l (fun d hd => h d (List.mem_cons_of_mem _ hd))
    have h2 := h c List.mem_cons_self
    simp only [bw, List.length_cons, Nat.pow_succ]
    have : 256 * bw l + 256 ≤ 256 * 256 ^ l.length := by
      rw [show 256 * bw l + 256 = 256 * (bw l + 1) by omega]; exact Nat.mul_le_mul_left _ h1
    rw [Nat.mul_comm (256 ^ l.length)]; omega

theorem bw_byte : ∀ (l : List Nat) (i : Nat) (hi : i < l.length), (∀ c ∈ l, c < 256) →
    bw l / 256 ^ i % 256 = l[i]
  | [], _, hi, _ => absurd hi (Nat.not_lt_zero _)
  | c :: l, 0, _, h => by
    have := h c List.mem_cons_self
    simp only [bw, Nat.pow_zero, Nat.div_one, List.getElem_cons_zero]; omega
  | c :: l, i + 1, hi, h => by
    have := h c List.mem_cons_self
    simp only [bw, List.getElem_cons_succ]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ i), ← Nat.div_div_eq_div_mul,
      show (c + 256 * bw l) / 256 = bw l by omega]
    exact bw_byte l i (by simp at hi; omega) (fun d hd => h d (List.mem_cons_of_mem _ hd))

theorem bw_rep0 : ∀ z, bw (List.replicate z 0) = 0
  | 0 => rfl
  | z + 1 => by simp [List.replicate_succ, bw, bw_rep0 z]

theorem bw_add48 : ∀ l : List Nat, bw (l.map (· + 48)) = bw l + bw (List.replicate l.length 48)
  | [] => rfl
  | c :: l => by
    simp only [List.map_cons, bw, bw_add48 l, List.length_cons, List.replicate_succ]; omega

/-- The `k` decimal digits of `x`, most significant first. -/
def dgs : Nat → Nat → List Nat
  | 0, _ => []
  | k + 1, x => dgs k (x / 10) ++ [x % 10]

theorem dgs_length : ∀ k x, (dgs k x).length = k
  | 0, _ => rfl
  | k + 1, x => by simp [dgs, dgs_length k]

theorem dgs_lt : ∀ k x, ∀ c ∈ dgs k x, c < 10
  | 0, _ => by simp [dgs]
  | k + 1, x => by
    intro c hc
    simp only [dgs, List.mem_append, List.mem_singleton] at hc
    rcases hc with hc | rfl
    · exact dgs_lt k _ c hc
    · omega

theorem dgs_get : ∀ k x i (hi : i < k), (dgs k x)[i]'(by rw [dgs_length]; exact hi) = x / 10 ^ (k - 1 - i) % 10
  | 0, _, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, x, i, hi => by
    simp only [dgs]
    by_cases h : i < k
    · rw [List.getElem_append_left (by rw [dgs_length]; exact h), dgs_get k (x / 10) i h,
        Nat.div_div_eq_div_mul, show k + 1 - 1 - i = (k - 1 - i) + 1 by omega, Nat.pow_succ,
        Nat.mul_comm (10 ^ (k - 1 - i)) 10]
    · rw [List.getElem_append_right (by rw [dgs_length]; omega)]
      simp only [dgs_length, show i - k = 0 by omega, List.getElem_singleton,
        show k + 1 - 1 - i = 0 by omega, Nat.pow_zero, Nat.div_one]

theorem dgs_split : ∀ (n m x : Nat), dgs (m + n) x = dgs m (x / 10 ^ n) ++ dgs n x
  | 0, m, x => by simp [dgs]
  | n + 1, m, x => by
    rw [show m + (n + 1) = (m + n) + 1 by omega]
    simp only [dgs]
    rw [dgs_split n m (x / 10), Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm (10 ^ n) 10,
      List.append_assoc]

theorem dgs_zero : ∀ m, dgs m 0 = List.replicate m 0
  | 0 => rfl
  | m + 1 => by
    simp only [dgs, dgs_zero m, Nat.zero_div, Nat.zero_mod, List.replicate_succ']

theorem dgs_lead (x n : Nat) (hn : n ≤ 8) (hu : x < 10 ^ n) :
    dgs 8 x = List.replicate (8 - n) 0 ++ dgs n x := by
  rw [show 8 = (8 - n) + n by omega, dgs_split, Nat.div_eq_of_lt hu, dgs_zero]
  congr 2; omega

theorem SW_bw (x : Nat) : SW x = bw (dgs 8 x) := by
  simp only [dgs, bw, List.nil_append, List.cons_append, List.singleton_append, Nat.div_div_eq_div_mul]
  unfold SW
  simp only [Nat.reduceMul, Nat.reducePow]
  omega

/-! ## The ASCII word -/

/-- The ASCII digits of `x < 10 ^ 8`, the most significant in byte 0. -/
def AW (x : Nat) : Nat := SW x + 3472328296227680304

theorem AW_bw (x : Nat) : AW x = bw ((dgs 8 x).map (· + 48)) := by
  rw [bw_add48, dgs_length, AW, SW_bw]; rfl

theorem lt256 (l : List Nat) (h : ∀ c ∈ l, c < 10) : ∀ c ∈ l.map (· + 48), c < 256 := by
  intro c hc; simp only [List.mem_map] at hc; obtain ⟨d, hd, rfl⟩ := hc; have := h d hd; omega

theorem AW_lt (x : Nat) : AW x < 2 ^ 63 := by unfold AW SW; omega

theorem AW_byte (x : Nat) (i : Nat) (hi : i < 8) :
    AW x / 256 ^ i % 256 = 48 + x / 10 ^ (7 - i) % 10 := by
  rw [AW_bw, bw_byte _ i (by simp [dgs_length]; omega) (lt256 _ (dgs_lt 8 x)), List.getElem_map,
    dgs_get 8 x i hi, show 8 - 1 - i = 7 - i by omega]
  omega

theorem toInt_small (a : Nat) (h : a < 2 ^ 63) : (BitVec.ofNat 64 a).toInt = (a : Int) := by
  rw [BitVec.toInt_eq_toNat_cond]
  simp only [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (show a < 2 ^ 64 by omega),
    show 2 * a < 2 ^ 64 by omega, ↓reduceIte]

/-- The 8 bytes of a full chunk. -/
theorem AW_bytes (x : Nat) (hx : x < 100000000) :
    Int.toBytes 8 (BitVec.ofNat 64 (AW x)).toInt = (lpad 8 x).reverse := by
  rw [toInt_small _ (AW_lt x)]
  apply List.ext_getElem
  · simp [Int.toBytes_length, lpad_length]
  intro i h1 h2
  simp only [Int.toBytes_length] at h1
  rw [toBytes_getElem 8 _ i h1, toNat_bytes, AW_byte x i h1, List.getElem_reverse,
    lpad_get 8 x _ (by simp [lpad_length]; omega)]
  simp only [lpad_length]

/-- The digit count of `1 ≤ x < 10 ^ 8`. -/
theorem lsd_n (x : Nat) (hx1 : 1 ≤ x) (hx : x < 100000000) :
    1 ≤ (lsd x).length ∧ (lsd x).length ≤ 8 ∧ x < 10 ^ (lsd x).length ∧
      10 ^ ((lsd x).length - 1) ≤ x := by
  obtain ⟨hl1, hl2⟩ := lsd_len x
  have hn1 : 1 ≤ (lsd x).length := by rw [lsd_eq]; simp
  have hn8 : (lsd x).length ≤ 8 := by
    refine Nat.le_of_not_lt fun h => ?_
    have : 10 ^ 8 ≤ 10 ^ ((lsd x).length - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    rcases hl2 with h' | h' <;> omega
  refine ⟨hn1, hn8, hl1, ?_⟩
  rcases hl2 with h | h
  · rw [h]; simpa using hx1
  · exact h

/-- The lead chunk's ASCII word without its `8 - n` zero digits. -/
theorem AW_div (x n : Nat) (hn : n ≤ 8) (hu : x < 10 ^ n) :
    AW x / 2 ^ (8 * (8 - n)) = bw ((dgs n x).map (· + 48)) := by
  rw [AW_bw, dgs_lead x n hn hu, List.map_append, bw_append, List.length_map, List.length_replicate,
    show 2 ^ (8 * (8 - n)) = 256 ^ (8 - n) by rw [Nat.pow_mul]]
  have hl := bw_lt ((List.replicate (8 - n) 0).map (· + 48)) (by simp)
  simp only [List.length_map, List.length_replicate] at hl
  rw [Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide)), Nat.div_eq_of_lt hl, Nat.zero_add]

/-- The first `n` bytes of the lead chunk, shifted down by its `8 - n` zero digits. -/
theorem AW_lead (x : Nat) (hx1 : 1 ≤ x) (hx : x < 100000000) :
    (Int.toBytes 8 (BitVec.ofNat 64 (AW x / 2 ^ (8 * (8 - (lsd x).length)))).toInt).take (lsd x).length =
      (lsd x).reverse := by
  obtain ⟨hn1, hn8, hl1, hl2⟩ := lsd_n x hx1 hx
  obtain ⟨_, hs⟩ := lsd_spec ((lsd x).length - 1) x
    (by rw [show (lsd x).length - 1 + 1 = (lsd x).length by omega]; exact hl1)
    (by rcases (by omega : (lsd x).length = 1 ∨ 2 ≤ (lsd x).length) with h | h
        · left; omega
        · right; exact hl2)
  generalize hn : (lsd x).length = n at hn1 hn8 hl1 hl2 hs
  have hlt : AW x / 2 ^ (8 * (8 - n)) < 2 ^ 63 := Nat.lt_of_le_of_lt (Nat.div_le_self _ _) (AW_lt x)
  rw [toInt_small _ hlt]
  apply List.ext_getElem
  · simp [Int.toBytes_length, hn]; omega
  intro i h1 h2
  simp only [List.length_take, Int.toBytes_length] at h1
  rw [List.getElem_take, toBytes_getElem 8 _ i (by omega), toNat_bytes, AW_div x n hn8 hl1,
    bw_byte _ i (by simp [dgs_length]; omega) (lt256 _ (dgs_lt n x)), List.getElem_map,
    dgs_get n x i (by omega), List.getElem_reverse]
  have := hs (n - 1 - i) (by omega)
  rw [getElem!_pos _ _ (by omega)] at this
  simp only [hn]
  rw [this, Nat.add_comm]


/-! ## The lowest set bit of the lead's digit word -/

theorem low_odd (W d : Nat) (hd : W % 256 = d) (h1 : 1 ≤ d) (h9 : d ≤ 9) :
    ∃ t o, o % 2 = 1 ∧ W = 2 ^ t * o ∧ t ≤ 3 := by
  by_cases a1 : W % 2 = 1
  · exact ⟨0, W, a1, by simp, by omega⟩
  by_cases a2 : W % 4 = 2
  · exact ⟨1, W / 2, by omega, by simp; omega, by omega⟩
  by_cases a3 : W % 8 = 4
  · exact ⟨2, W / 4, by omega, by simp; omega, by omega⟩
  · exact ⟨3, W / 8, by omega, by simp; omega, by omega⟩

theorem SW_split (x n : Nat) (hn1 : 1 ≤ n) (hn8 : n ≤ 8) (hl : 10 ^ (n - 1) ≤ x) (hu : x < 10 ^ n) :
    SW x = 2 ^ (8 * (8 - n)) * bw (dgs n x) ∧ 1 ≤ bw (dgs n x) % 256 ∧ bw (dgs n x) % 256 ≤ 9 := by
  have e : SW x = 2 ^ (8 * (8 - n)) * bw (dgs n x) := by
    rw [SW_bw, dgs_lead x n hn8 hu, bw_append, bw_rep0, List.length_replicate, Nat.zero_add,
      Nat.pow_mul]
  have hb : bw (dgs n x) % 256 = x / 10 ^ (n - 1) % 10 := by
    have := bw_byte (dgs n x) 0 (by rw [dgs_length]; omega)
      (fun c hc => by have := dgs_lt n x c hc; omega)
    rw [Nat.pow_zero, Nat.div_one] at this
    rw [this, dgs_get n x 0 (by omega), Nat.sub_zero]
  have hq : x / 10 ^ (n - 1) < 10 := by
    have : 10 ^ n = 10 ^ (n - 1) * 10 := by rw [← Nat.pow_succ]; congr 1; omega
    rw [this] at hu
    exact Nat.div_lt_of_lt_mul hu
  have hq1 : 1 ≤ x / 10 ^ (n - 1) := (Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))).2 (by omega)
  refine ⟨e, ?_, ?_⟩ <;> rw [hb] <;> omega

theorem SW_low (x : Nat) (hx1 : 1 ≤ x) (hx : x < 100000000) :
    ∃ j o, o % 2 = 1 ∧ SW x = 2 ^ j * o ∧ 8 * (8 - (lsd x).length) ≤ j ∧ j < 8 * (8 - (lsd x).length) + 4 := by
  obtain ⟨hn1, hn8, hl1, hl2⟩ := lsd_n x hx1 hx
  generalize (lsd x).length = n at hn1 hn8 hl1 hl2
  obtain ⟨e, d1, d9⟩ := SW_split x n hn1 hn8 hl2 hl1
  obtain ⟨t, o, ho, hW, ht⟩ := low_odd _ _ rfl d1 d9
  refine ⟨8 * (8 - n) + t, o, ho, ?_, by omega, by omega⟩
  rw [Nat.pow_add, Nat.mul_assoc, ← hW, ← e]

/-- `j &&& 56` keeps the byte index of a bit position `j < 64`. -/
theorem and56 : ∀ j < 64, j &&& 56 = 8 * (j / 8) := by decide

end Track3.Nvw
