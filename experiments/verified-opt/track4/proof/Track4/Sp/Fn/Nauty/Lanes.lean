import Track4.Sp.Lib.Heap

/-!
# 32-bit lanes of 128-bit vectors

`nauty()` initialises `orbits[i] = i` four cells at a time: `paddd` adds `{4,4,4,4}` lane-wise
and `movups` stores the vector's 16 bytes, which are its four lanes' 4-byte cells.
-/

namespace Track4.Sp.Fn.NautyBody

set_option linter.unusedSimpArgs false

/-- The bytes of `a + b` bytes of a nonnegative value: the low `a`, then the rest. -/
theorem rt_toBytes_add : ∀ (a b : Nat) (x : Nat),
    Int.toBytes (a + b) (x : Int) = Int.toBytes a (x : Int) ++ Int.toBytes b ((x / 256 ^ a : Nat) : Int)
  | 0, b, x => by simp [Int.toBytes]
  | a + 1, b, x => by
    rw [show a + 1 + b = (a + b) + 1 by omega]
    simp only [Int.toBytes, List.cons_append]
    congr 1
    rw [show (x : Int) / 256 = ((x / 256 : Nat) : Int) by omega, rt_toBytes_add a b (x / 256)]
    congr 3
    rw [Nat.pow_succ, Nat.mul_comm, Nat.div_div_eq_div_mul]

/-- 4 bytes of a value depend only on its residue mod `2 ^ 32`. -/
theorem rt_toBytes4_mod (x : Nat) : Int.toBytes 4 (x : Int) = Int.toBytes 4 ((x % 2 ^ 32 : Nat) : Int) := by
  rw [← Int.toBytes_emod 4 (x : Int), ← Int.toBytes_emod 4 ((x % 2 ^ 32 : Nat) : Int)]
  congr 1
  simp only [Int.take]
  omega

/-- The 16 bytes of a 128-bit vector are its four 32-bit lanes' 4 bytes. -/
theorem rt_toBytes16 (v : BitVec 128) :
    Int.toBytes 16 v.toInt =
      Int.toBytes 4 ((v.lane 32 0).toNat : Int) ++ (Int.toBytes 4 ((v.lane 32 1).toNat : Int) ++
      (Int.toBytes 4 ((v.lane 32 2).toNat : Int) ++ Int.toBytes 4 ((v.lane 32 3).toNat : Int))) := by
  rw [toBytes_toInt (n := 16) v]
  simp only [BitVec.lane, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  generalize v.toNat = N
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, rt_toBytes_add, rt_toBytes_add, rt_toBytes_add,
    rt_toBytes4_mod N, rt_toBytes4_mod (N / 256 ^ 4),
    rt_toBytes4_mod (N / 256 ^ 4 / 256 ^ 4),
    rt_toBytes4_mod (N / 256 ^ 4 / 256 ^ 4 / 256 ^ 4)]
  simp only [Nat.div_div_eq_div_mul, Nat.reducePow, Nat.reduceMul, Nat.mul_zero, Nat.pow_zero,
    Nat.div_one]

/-- The lanes of `ofLanes`. -/
theorem rt_lane_ofLanes (f : Nat → BitVec 32) (l : Nat) (hl : l < 4) :
    (BitVec.ofLanes 128 32 f).lane 32 l = f l := by
  simp only [BitVec.ofLanes, show 128 / 32 = 4 from rfl, List.range_succ, List.range_zero,
    List.nil_append, List.foldl_append, List.foldl_cons, List.foldl_nil]
  ext i hi
  simp only [BitVec.lane, BitVec.getElem_extractLsb', BitVec.getLsbD_or, BitVec.getLsbD_shiftLeft,
    BitVec.getLsbD_setWidth, BitVec.getLsbD_zero]
  rcases l with _ | _ | _ | _ | l
  · simp [hi, BitVec.getLsbD_eq_getElem, show i < 64 by omega, show i < 96 by omega,
      show i < 128 by omega]
  · simp [hi, BitVec.getLsbD_eq_getElem, show i < 64 by omega, show i < 96 by omega,
      show 32 + i < 64 by omega, show 32 + i < 96 by omega, show 32 + i < 128 by omega,
      show ¬ 32 + i < 32 by omega, show 32 + i - 32 = i by omega]
    intro _; omega
  · simp [hi, BitVec.getLsbD_eq_getElem, show 64 + i < 96 by omega, show 64 + i < 128 by omega,
      show ¬ 64 + i < 32 by omega, show ¬ 64 + i < 64 by omega, show 64 + i - 64 = i by omega,
      BitVec.getLsbD_of_ge (f 0) (64 + i) (by omega), BitVec.getLsbD_of_ge (f 1) (64 + i - 32) (by omega)]
    intro _; omega
  · simp [hi, BitVec.getLsbD_eq_getElem, show 96 + i < 128 by omega,
      show ¬ 96 + i < 32 by omega, show ¬ 96 + i < 64 by omega, show ¬ 96 + i < 96 by omega,
      show 96 + i - 96 = i by omega, BitVec.getLsbD_of_ge (f 0) (96 + i) (by omega),
      BitVec.getLsbD_of_ge (f 1) (96 + i - 32) (by omega),
      BitVec.getLsbD_of_ge (f 2) (96 + i - 64) (by omega)]
    intro _; omega
  · omega

/-- `paddd`'s lanes. -/
theorem rt_lane_padd (a b : BitVec 128) (l : Nat) (hl : l < 4) :
    (BitVec.packedBinOp 32 (· + ·) a b).lane 32 l = a.lane 32 l + b.lane 32 l :=
  rt_lane_ofLanes _ l hl

/-- The cells' bytes split at a cell. -/
theorem rt_cellBytes_split (k : Nat) (vs : Nat → Int) : ∀ n i, i < n →
    ∃ Y, cellBytes k vs n = cellBytes k vs i ++ (Int.toBytes k (vs i) ++ Y)
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | n + 1, i, h => by
    by_cases hi : i = n
    · subst hi; exact ⟨[], by simp [cellBytes]⟩
    · obtain ⟨Y, hY⟩ := rt_cellBytes_split k vs n i (by omega)
      exact ⟨Y ++ Int.toBytes k (vs n), by simp [cellBytes, hY]⟩

/-- Cell `i`'s bytes. -/
theorem rt_cellBytes_cell (k : Nat) (vs : Nat → Int) (n i : Nat) (hi : i < n) :
    ((cellBytes k vs n).drop (k * i)).take k = Int.toBytes k (vs i) := by
  obtain ⟨Y, hY⟩ := rt_cellBytes_split k vs n i hi
  have hl : (cellBytes k vs i).length = k * i := cellBytes_length k vs i
  rw [hY, ← hl, List.drop_left]
  exact List.take_left' (Int.toBytes_length k _)

/-- Four consecutive 4-byte cells' bytes. -/
theorem rt_cellBytes_quad (vs : Nat → Int) (n j : Nat) (hj : 4 * j + 4 ≤ n) :
    ((cellBytes 4 vs n).drop (16 * j)).take 16 =
      Int.toBytes 4 (vs (4 * j)) ++ (Int.toBytes 4 (vs (4 * j + 1)) ++
      (Int.toBytes 4 (vs (4 * j + 2)) ++ Int.toBytes 4 (vs (4 * j + 3)))) := by
  have e : ∀ l, l < 4 → (((cellBytes 4 vs n).drop (16 * j)).drop (4 * l)).take 4 =
      Int.toBytes 4 (vs (4 * j + l)) := by
    intro l hl
    rw [List.drop_drop, show 16 * j + 4 * l = 4 * (4 * j + l) by omega]
    exact rt_cellBytes_cell 4 vs n _ (by omega)
  generalize (cellBytes 4 vs n).drop (16 * j) = B at e ⊢
  have e0 := e 0 (by omega); have e1 := e 1 (by omega); have e2 := e 2 (by omega)
  have e3 := e 3 (by omega)
  simp only [Nat.mul_zero, List.drop_zero, Nat.add_zero, Nat.reduceMul] at e0 e1 e2 e3
  rw [show (16 : Nat) = 4 + 12 from rfl, List.take_add, show (12 : Nat) = 4 + 8 from rfl,
    List.take_add, show (8 : Nat) = 4 + 4 from rfl, List.take_add]
  simp only [List.drop_drop, Nat.reduceAdd, e0, e1, e2, e3]

end Track4.Sp.Fn.NautyBody
