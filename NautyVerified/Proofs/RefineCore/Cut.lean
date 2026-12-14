import NautyVerified.Proofs.RefineCore.Model

/-!
# The cut contents are the decoded bytes

`RefineCore.trivial` and `RefineCore.nontrivial` give the callees, and keep after them, the
contents cut through bytes (`cutI`, `cutW`, `wrap32`). These are exactly what decoding the
encoded contents gives: `intAt (ints f n) = cutI n f`, `wordAt (words f m) = cutW m f`, and
`intAt (intBytes v) 0 = wrap32 v`. So every state of the model is the decoding
of the memory the routine and its callees see.
-/

namespace NautyVerified.RefineCore

open NautyVerified.RefineCells (le intAt wordAt leBytes intBytes ints words)

/-- A chunk of a list of fixed-width chunks. -/
theorem chunk (g : Nat → List Nat) (w : Nat) (hg : ∀ i, (g i).length = w) :
    ∀ n i, (((List.range n).flatMap g).drop (w * i)).take w = if i < n then g i else []
  | 0, i => by simp
  | n + 1, i => by
    have hlen : ∀ k, ((List.range k).flatMap g).length = w * k := fun k => by
      induction k with
      | zero => simp
      | succ k ih =>
        rw [List.range_succ, List.flatMap_append, List.length_append, ih]
        simp [hg, Nat.mul_succ]
    rw [List.range_succ, List.flatMap_append]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
    by_cases hi : i < n
    · rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.mul_le_mul_left _ (by omega)),
        List.take_append_of_le_length (by
          rw [List.length_drop, hlen, ← Nat.mul_sub]
          exact Nat.le_mul_of_pos_right _ (by omega)),
        chunk g w hg n i, ite_eq_left hi, ite_eq_left (by omega)]
    · by_cases hin : i = n
      · subst hin
        rw [List.drop_append_of_le_length (by rw [hlen]; exact Nat.le_refl _),
          List.drop_eq_nil_of_le (by rw [hlen]; exact Nat.le_refl _), List.nil_append,
          ite_eq_left (by omega)]
        rw [List.take_of_length_le (by rw [hg]; exact Nat.le_refl _)]
      · rw [ite_eq_right (by omega), List.drop_eq_nil_of_le]
        · exact List.take_nil
        · rw [List.length_append, hlen, hg]
          have : n + 1 ≤ i := by omega
          calc w * n + w = w * (n + 1) := by rw [Nat.mul_succ]
            _ ≤ w * i := Nat.mul_le_mul_left _ this

theorem length_leBytes (k v : Nat) : (leBytes k v).length = k := by simp [leBytes]

theorem wordAt_words (f : Nat → BitVec 64) (m k : Nat) : wordAt (words f m) k = cutW m f k := by
  have h := chunk (fun k => leBytes 8 (f k).toNat) 8 (fun _ => length_leBytes _ _) m k
  simp only [wordAt, cutW]
  rw [show words f m = (List.range m).flatMap fun k => leBytes 8 (f k).toNat from rfl, h]
  by_cases hk : k < m
  · rw [ite_eq_left hk, ite_eq_left hk, le_leBytes' 8 _ (by have := (f k).isLt; simpa using this)]
    simp
  · rw [ite_eq_right hk, ite_eq_right hk]; rfl
where
  le_leBytes' : ∀ (k v : Nat), v < 256 ^ k → le (leBytes k v) = v := by
    intro k
    induction k with
    | zero => intro v hv; simp [leBytes, le]; omega
    | succ k ih =>
      intro v hv
      have : leBytes (k + 1) v = v % 256 :: leBytes k (v / 256) := by
        simp only [leBytes, List.range_succ_eq_map, List.map_cons, List.map_map]
        congr 1
        · simp
        · apply List.map_congr_left; intro j _
          simp only [Function.comp, Nat.pow_succ']
          rw [Nat.div_div_eq_div_mul]
      rw [this, le, ih (v / 256) (by rw [Nat.pow_succ] at hv; omega)]
      omega

theorem wrap32_eq (v : Int) : intAt (intBytes v) 0 = wrap32 v := by
  simp only [intAt, intBytes, wrap32, Nat.mul_zero, List.drop_zero]
  have h0 : 0 ≤ v % 2 ^ 32 := Int.emod_nonneg _ (by decide)
  have h1 : v % 2 ^ 32 < 2 ^ 32 := Int.emod_lt_of_pos _ (by decide)
  rw [List.take_of_length_le (by rw [length_leBytes]; exact Nat.le_refl _),
    wordAt_words.le_leBytes' 4 _ (by omega)]
  have : (((v % 2 ^ 32).toNat : Nat) : Int) = v % 2 ^ 32 := Int.toNat_of_nonneg h0
  split <;> split <;> omega

theorem intAt_ints (f : Nat → Int) (n i : Nat) : intAt (ints f n) i = cutI n f i := by
  have h := chunk (fun i => intBytes (f i)) 4 (fun i => length_leBytes _ _) n i
  simp only [cutI, ← wrap32_eq]
  simp only [intAt]
  rw [show ints f n = (List.range n).flatMap fun i => intBytes (f i) from rfl, h]
  by_cases hi : i < n
  · rw [ite_eq_left hi, ite_eq_left hi]
    simp only [Nat.mul_zero, List.drop_zero]
    rw [List.take_of_length_le (by rw [show (intBytes (f i)).length = 4 from length_leBytes _ _]; exact Nat.le_refl _)]
  · rw [ite_eq_right hi, ite_eq_right hi]; rfl

end NautyVerified.RefineCore
