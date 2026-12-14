import RcExit

/-!
# The entry's images: decoded region bytes, and `int` stores

A region of `4n` (`8m`) entry bytes is the image of the `int` (word) array the model decodes
from it (`img_ints_intAt`, `img_words_wordAt`, `img_intBytes_intAt`): encoding the decoded
array gives the bytes back. A 4-byte store of an `int` into an `int` image replaces that entry
(`img_store_int`).
-/

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words intAt wordAt le leBytes upd)
set_option linter.deprecated false

theorem le_div_mod : ∀ (l : List Nat) (k : Nat), (∀ x ∈ l, x < 256) → le l / 256 ^ k % 256 = l.getD k 0
  | [], k, _ => by simp [le]
  | b :: l, 0, h => by
    have := h b (by simp)
    simp only [le, Nat.pow_zero, Nat.div_one, List.getD_cons_zero]
    omega
  | b :: l, k + 1, h => by
    have ih := le_div_mod l k (fun x hx => h x (by simp [hx]))
    have := h b (by simp)
    simp only [le, List.getD_cons_succ]
    rw [Nat.pow_succ, Nat.mul_comm (256 ^ k), ← Nat.div_div_eq_div_mul,
      show (b + 256 * le l) / 256 = le l by omega]
    exact ih

theorem getD_chunk (bs : List Nat) (p w i : Nat) (hi : i < w) :
    ((bs.drop p).take w).getD i 0 = bs.getD (p + i) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop, hi]

theorem chunk_lt {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (p w : Nat) : ∀ x ∈ (bs.drop p).take w, x < 256 :=
  fun x hx => hb x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem le_chunk_lt {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (p w : Nat) :
    le ((bs.drop p).take w) < 256 ^ w := by
  have h := le_bound' _ (chunk_lt hb p w)
  have hl : ((bs.drop p).take w).length ≤ w := by simp; omega
  exact Nat.lt_of_lt_of_le h (Nat.pow_le_pow_right (by decide) hl)

/-- The bytes of an `int` decoded from `bs` and encoded again. -/
theorem intByte_intAt {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (i k : Nat) (hk : k < 4) :
    intByte (intAt bs i) k = bs.getD (4 * i + k) 0 := by
  have hlt := le_chunk_lt hb (4 * i) 4
  unfold intByte intAt
  dsimp only
  have e : ((if le ((bs.drop (4 * i)).take 4) < 2 ^ 31 then (le ((bs.drop (4 * i)).take 4) : Int)
      else (le ((bs.drop (4 * i)).take 4) : Int) - 2 ^ 32) % 2 ^ 32).toNat = le ((bs.drop (4 * i)).take 4) := by
    split <;> omega
  rw [e, le_div_mod _ _ (chunk_lt hb _ _), getD_chunk _ _ _ _ hk]

theorem ints_intAt_getD {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (n j : Nat) (hj : j < 4 * n) :
    (ints (intAt bs) n).getD j 0 = bs.getD j 0 := by
  rw [ints_getD _ _ _ hj, intByte_intAt hb _ _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

theorem words_wordAt_getD {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (n j : Nat) (hj : j < 8 * n) :
    (words (wordAt bs) n).getD j 0 = bs.getD j 0 := by
  rw [words_getD _ _ _ hj]
  have hlt := le_chunk_lt hb (8 * (j / 8)) 8
  unfold wordByte wordAt
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (a := le ((bs.drop (8 * (j / 8))).take 8)) (by simpa using hlt), le_div_mod _ _ (chunk_lt hb _ _),
    getD_chunk _ _ _ _ (Nat.mod_lt _ (by decide))]
  congr 1; omega

theorem intBytes_intAt_getD {bs : List Nat} (hb : ∀ x ∈ bs, x < 256) (j : Nat) (hj : j < 4) :
    (intBytes (intAt bs 0)).getD j 0 = bs.getD j 0 := by
  have := intByte_intAt hb 0 j hj
  rw [Nat.mul_zero, Nat.zero_add] at this
  rw [← this]
  simp [intBytes, leBytes, List.getD_eq_getElem?_getD, hj, intByte]

theorem img_ints_intAt {m : DataMem} {b : BitVec 64} {n : Nat} {bs : List Nat} (hb : ∀ x ∈ bs, x < 256)
    (h : Img m (b, 4 * n) bs) : Img m (b, 4 * n) (ints (intAt bs) n) := fun j hj => by
  rw [h j hj, ints_intAt_getD hb n j hj]

theorem img_words_wordAt {m : DataMem} {b : BitVec 64} {n : Nat} {bs : List Nat} (hb : ∀ x ∈ bs, x < 256)
    (h : Img m (b, 8 * n) bs) : Img m (b, 8 * n) (words (wordAt bs) n) := fun j hj => by
  rw [h j hj, words_wordAt_getD hb n j hj]

theorem img_intBytes_intAt {m : DataMem} {b : BitVec 64} {bs : List Nat} (hb : ∀ x ∈ bs, x < 256)
    (h : Img m (b, 4) bs) : Img m (b, 4) (intBytes (intAt bs 0)) := fun j hj => by
  rw [h j hj, intBytes_intAt_getD hb j hj]

/-- A store of `int` `i` into an `int` image. -/
theorem img_store_int {m : DataMem} {b : BitVec 64} {f : Nat → Int} {n : Nat}
    (h : Img m (b, 4 * n) (ints f n)) (hn : 4 * n < 2 ^ 63) {i : Nat} (hi : i < n) (x : Int) :
    Img (Mem.storeInt m (b + BitVec.ofNat 64 (4 * i)) 4 (BitVec.ofInt 32 x).toInt) (b, 4 * n)
      (ints (upd f i x) n) := by
  intro j hj
  rw [store_byte_off _ _ _ _ _ _ (by decide) (by omega) (by omega), ints_getD _ n j hj]
  have e := congrFun (ib_store f i x) j
  try simp only at e
  split
  · rename_i hc; rw [if_pos hc] at e; rw [e]; rfl
  · rename_i hc; rw [if_neg hc] at e; rw [img_ints_byte h hj hj, e]; rfl

end NautyVerified.Hybrid.RcAsm

namespace NautyVerified.Hybrid.RcAsm
open NautyVerified.Hybrid.CellsAsm
open NautyVerified.RefineCells (intBytes ints words intAt wordAt le leBytes upd)
set_option linter.deprecated false

/-! ## Zero stores -/

theorem toBytes_zero (k : Nat) (hk : k = 4 ∨ k = 8) (i : Nat) (hi : i < k) : (Int.toBytes k 0)[i]! = 0 := by
  rcases hk with rfl | rfl
  · rw [toBytes4]; rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3) with rfl | rfl | rfl | rfl <;> rfl
  · exact toBytes8_zero i hi

/-- A zero store keeps a zero byte zero. -/
theorem zero_keep {m : DataMem} {x : BitVec 64} (h : m[x]? = some 0) (a : BitVec 64) (k : Nat)
    (hk : k = 4 ∨ k = 8) : (Mem.storeInt m a k 0)[x]? = some 0 := by
  rw [getElem?_storeInt _ _ _ _ _ (by omega)]
  split
  · rename_i h1; rw [toBytes_zero k hk _ h1]
  · exact h

/-- A zero store zeroes its bytes. -/
theorem zero_set (m : DataMem) (a : BitVec 64) (k : Nat) (hk : k = 4 ∨ k = 8) (t : Nat) (ht : t < k) :
    (Mem.storeInt m a k 0)[a + BitVec.ofNat 64 t]? = some 0 := by
  rw [getElem?_storeInt _ _ _ _ _ (by omega), show a + BitVec.ofNat 64 t - a = BitVec.ofNat 64 t by bv_omega,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega), if_pos ht, toBytes_zero k hk _ ht]

theorem zw2_keep (C W : BitVec 64) : ∀ (j k : Nat) (m : DataMem) (x : BitVec 64), m[x]? = some 0 →
    (zw2 C W m k j)[x]? = some 0 := by
  intro j
  induction j with
  | zero => intro k m x h; exact h
  | succ j ih => intro k m x h; exact ih _ _ _ (zero_keep (zero_keep h _ 8 (.inr rfl)) _ 8 (.inr rfl))

theorem zw1_keep (B : BitVec 64) : ∀ (j k : Nat) (m : DataMem) (x : BitVec 64), m[x]? = some 0 →
    (zw1 B m k j)[x]? = some 0 := by
  intro j
  induction j with
  | zero => intro k m x h; exact h
  | succ j ih => intro k m x h; exact ih _ _ _ (zero_keep h _ 8 (.inr rfl))

theorem off_split (b : BitVec 64) (o t : Nat) (h : o ≤ t) :
    b + BitVec.ofNat 64 t = b + BitVec.ofNat 64 o + BitVec.ofNat 64 (t - o) := by
  rw [add_ofNat_ofNat, Nat.add_sub_cancel' h]

theorem zw2_zero (C W : BitVec 64) : ∀ (j k : Nat) (m : DataMem) (t : Nat), 8 * k ≤ t → t < 8 * (k + j) →
    (zw2 C W m k j)[C + BitVec.ofNat 64 t]? = some 0 ∧ (zw2 C W m k j)[W + BitVec.ofNat 64 t]? = some 0 := by
  intro j
  induction j with
  | zero => intro k m t h1 h2; omega
  | succ j ih =>
    intro k m t h1 h2
    rw [zw2]
    by_cases ht : t < 8 * k + 8
    · refine ⟨zw2_keep _ _ _ _ _ _ (zero_keep ?_ _ 8 (.inr rfl)), zw2_keep _ _ _ _ _ _ ?_⟩
      · rw [off_split C (8 * k) t h1]; exact zero_set _ _ 8 (.inr rfl) _ (by omega)
      · rw [off_split W (8 * k) t h1]; exact zero_set _ _ 8 (.inr rfl) _ (by omega)
    · exact ih (k + 1) _ t (by omega) (by omega)

theorem zw1_zero (B : BitVec 64) : ∀ (j k : Nat) (m : DataMem) (t : Nat), 8 * k ≤ t → t < 8 * (k + j) →
    (zw1 B m k j)[B + BitVec.ofNat 64 t]? = some 0 := by
  intro j
  induction j with
  | zero => intro k m t h1 h2; omega
  | succ j ih =>
    intro k m t h1 h2
    rw [zw1]
    by_cases ht : t < 8 * k + 8
    · refine zw1_keep _ _ _ _ _ ?_
      rw [off_split B (8 * k) t h1]; exact zero_set _ _ 8 (.inr rfl) _ (by omega)
    · exact ih (k + 1) _ t (by omega) (by omega)

/-- After the zeroing, `count` and `workperm` (`4n` bytes) and `bucket` with `posp`
    (`8(n+1)` bytes from `bucket`) read zero. -/
theorem pMem2_zero (m : DataMem) (CNT WP BK : BitVec 64) (n : Nat) :
    (∀ t < 4 * n, (pMem2 m CNT WP BK n)[CNT + BitVec.ofNat 64 t]? = some 0 ∧
      (pMem2 m CNT WP BK n)[WP + BitVec.ofNat 64 t]? = some 0) ∧
    (∀ t < 8 * (n + 1), (pMem2 m CNT WP BK n)[BK + BitVec.ofNat 64 t]? = some 0) := by
  refine ⟨fun t ht => ?_, fun t ht => zw1_zero BK _ 0 _ t (by omega) (by omega)⟩
  unfold pMem2
  have odd : (oddMem (zw2 CNT WP m 0 (n / 2)) CNT WP n)[CNT + BitVec.ofNat 64 t]? = some 0 ∧
      (oddMem (zw2 CNT WP m 0 (n / 2)) CNT WP n)[WP + BitVec.ofNat 64 t]? = some 0 := by
    unfold oddMem
    by_cases h2 : t < 8 * (n / 2)
    · have z := zw2_zero CNT WP (n / 2) 0 m t (by omega) (by omega)
      split
      · exact z
      · exact ⟨zero_keep (zero_keep z.1 _ 4 (.inl rfl)) _ 4 (.inl rfl),
          zero_keep (zero_keep z.2 _ 4 (.inl rfl)) _ 4 (.inl rfl)⟩
    · rw [if_neg (by omega)]
      refine ⟨zero_keep ?_ _ 4 (.inl rfl), ?_⟩
      · rw [off_split CNT (4 * (n - 1)) t (by omega)]; exact zero_set _ _ 4 (.inl rfl) _ (by omega)
      · rw [off_split WP (4 * (n - 1)) t (by omega)]; exact zero_set _ _ 4 (.inl rfl) _ (by omega)
  exact ⟨zw1_keep _ _ _ _ _ odd.1, zw1_keep _ _ _ _ _ odd.2⟩

/-- Zero bytes are the image of an `int` array that is zero below its length. -/
theorem img_zero {m : DataMem} {b : BitVec 64} {n : Nat} (f : Nat → Int) (hz : ∀ i < n, f i = 0)
    (h : ∀ t < 4 * n, m[b + BitVec.ofNat 64 t]? = some 0) : Img m (b, 4 * n) (ints f n) := fun j hj => by
  rw [h j hj, ints_getD _ _ _ hj, hz _ (by omega)]
  simp [intByte]

end NautyVerified.Hybrid.RcAsm
