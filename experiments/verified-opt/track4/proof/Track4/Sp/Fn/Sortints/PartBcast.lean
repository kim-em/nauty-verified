import Track4.Sp.Fn.Sortindirect.PartSimd

/-!
# `sortints`'s block copies: the broadcast of the pivot

The vector chunks of the left/right block copies store `pshufd $0` (16 bytes) or the low quadword of
`pshufd $0xe0` (8 bytes) of `movd %eax`: four (two) copies of the `int` `v`. `bc4`/`bc2` say these
bytes are the block of 4 (2) cells of an array holding `v` there. The bit-level lemmas are copied
from `Track4.Sp.Fn.Distvals.Quad` (not imported: it pulls in `Track4.Sparse.All`).
-/

namespace Track4.Sp.Fn.Sortints.Part

open Track4
open Track4.Sp.Fn.Sortindirect.Part (blk)

theorem toBytes_add_len (a b : Nat) : ∀ v : Int,
    Int.toBytes (a + b) v = Int.toBytes a v ++ Int.toBytes b (v / 256 ^ a) := by
  induction a with
  | zero => intro v; simp [Int.toBytes]
  | succ a ih =>
    intro v
    rw [show a + 1 + b = (a + b) + 1 by omega, Int.toBytes, Int.toBytes, ih,
      Int.ediv_ediv_of_nonneg (by decide), Int.pow_succ, Int.mul_comm]
    rfl

theorem toBytes4_add (k m : Int) : Int.toBytes 4 (k + 4294967296 * m) = Int.toBytes 4 k := by
  rw [← Int.toBytes_emod 4 (k + 4294967296 * m), ← Int.toBytes_emod 4 k]
  simp only [Int.take]
  congr 1
  rw [show 8 * 4 = 32 from rfl, show (4294967296 : Int) = 2 ^ 32 from rfl, Int.add_mul_emod_self_left]

theorem ofLanes_getLsbD (w c : Nat) (f : Nat → BitVec c) (n : Nat) (j : Nat) (hj : j < w) :
    ((List.range n).foldl (fun acc i => acc ||| ((f i).setWidth w <<< (c * i))) 0#w).getLsbD j =
      (decide (j < c * n) && (f (j / c)).getLsbD (j % c)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil, BitVec.getLsbD_or,
      ih, BitVec.getLsbD_shiftLeft, BitVec.getLsbD_setWidth]
    by_cases h1 : j < c * n
    · have : j < c * (n + 1) := by rw [Nat.mul_succ]; omega
      simp [h1, this]
    · by_cases h2 : j < c * (n + 1)
      · have h2' : j < c * n + c := by rw [Nat.mul_succ] at h2; exact h2
        have e : j / c = n :=
          Nat.div_eq_of_lt_le (by rw [Nat.mul_comm]; omega) (by rw [Nat.succ_mul, Nat.mul_comm]; omega)
        have e2 : j % c = j - c * n := by
          rw [Nat.mod_eq_sub_mul_div, e]
        simp [h1, h2, e, e2, hj, show j - c * n < w by omega]
      · have : (f n).getLsbD (j - c * n) = false :=
          BitVec.getLsbD_of_ge (f n) (j - c * n) (by rw [Nat.mul_succ] at h2; omega)
        simp [h1, h2, this]

theorem lane0 (z : BitVec 128) : z.lane 32 0 = z.setWidth 32 := by
  simp only [BitVec.lane]
  apply BitVec.eq_of_getLsbD_eq; intro i hi
  simp [hi]

/-- `pshufd $0` of a register whose low dword is `x`: `x` four times. -/
theorem splat_eq (z : BitVec 128) (x : BitVec 32) (hz : z.setWidth 32 = x) :
    z.shuffleDwords 0#8 = x ++ (x ++ (x ++ x)) := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.shuffleDwords, BitVec.ofLanes, show 128 / 32 = 4 from rfl]
  rw [ofLanes_getLsbD 128 32 _ 4 j hj]
  simp only [show j < 32 * 4 from hj, decide_true, Bool.true_and]
  have e : 4 * (j / 32 / 4) + ((0#8).toNat >>> (2 * (j / 32 % 4))) % 4 = 0 := by
    simp; omega
  rw [e, lane0, hz, BitVec.getLsbD_append, BitVec.getLsbD_append, BitVec.getLsbD_append]
  by_cases h1 : j < 32
  · rw [if_pos (by omega : j < 96), if_pos (by omega : j < 64), if_pos h1, Nat.mod_eq_of_lt h1]
  · by_cases h2 : j < 64
    · rw [if_pos (by omega : j < 96), if_pos h2, if_neg h1, show j % 32 = j - 32 by omega]
    · by_cases h3 : j < 96
      · rw [if_pos h3, if_neg h2, show j % 32 = j - 64 by omega]
      · rw [if_neg h3, show j % 32 = j - 96 by omega]

/-- The low quadword of `pshufd $0xe0` of a register whose low dword is `x`: `x` twice. -/
theorem splat2_eq (z : BitVec 128) (x : BitVec 32) (hz : z.setWidth 32 = x) :
    (z.shuffleDwords 224#8).setWidth 64 = x ++ x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  rw [BitVec.getLsbD_setWidth]
  simp only [BitVec.shuffleDwords, BitVec.ofLanes, show 128 / 32 = 4 from rfl]
  rw [ofLanes_getLsbD 128 32 _ 4 j (by omega)]
  simp only [show j < 32 * 4 by omega, show j < 64 from hj, decide_true, Bool.true_and]
  have e : 4 * (j / 32 / 4) + ((224#8).toNat >>> (2 * (j / 32 % 4))) % 4 = 0 := by
    rcases (show j / 32 = 0 ∨ j / 32 = 1 by omega) with h | h <;> rw [h] <;> decide
  rw [e, lane0, hz, BitVec.getLsbD_append]
  by_cases h1 : j < 32
  · rw [if_pos h1, Nat.mod_eq_of_lt h1]
  · rw [if_neg h1, show j % 32 = j - 32 by omega]

theorem toBytes16_eq_nat (v : BitVec 128) : Int.toBytes 16 v.toInt = Int.toBytes 16 (v.toNat : Int) := by
  rw [← Int.toBytes_emod 16 v.toInt, ← Int.toBytes_emod 16 (v.toNat : Int)]
  congr 1
  simp only [Int.take]
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem toBytes8_eq_nat (v : BitVec 64) : Int.toBytes 8 v.toInt = Int.toBytes 8 (v.toNat : Int) := by
  rw [← Int.toBytes_emod 8 v.toInt, ← Int.toBytes_emod 8 (v.toNat : Int)]
  congr 1
  simp only [Int.take]
  have := v.isLt
  rw [BitVec.toInt_eq_toNat_cond]
  split <;> omega

theorem app_toNat {a m : Nat} (x : BitVec a) (y : BitVec m) :
    (x ++ y).toNat = x.toNat * 2 ^ m + y.toNat := by
  rw [BitVec.toNat_append, ← Nat.shiftLeft_add_eq_or_of_lt y.isLt, Nat.shiftLeft_eq]

theorem div_split (k M : Int) (hk : 0 ≤ k) (hk' : k < 4294967296) :
    (k + 4294967296 * M) / 256 ^ 4 = M := by
  rw [show (256 : Int) ^ 4 = 4294967296 from rfl]
  omega

/-- The 16 bytes of `pshufd $0` of `x` (low dword `v`) are 4 cells of `f` holding `v`. -/
theorem bc4 (z : BitVec 128) (v : Nat) (hv : v < 2 ^ 31) (hz : z.setWidth 32 = BitVec.ofNat 32 v)
    (f : Nat → Int) (q : Nat) (hy : ∀ u, u < 4 → f (q + u) = (v : Int)) :
    Int.toBytes 16 (z.shuffleDwords 0#8).toInt = blk f q 4 := by
  rw [splat_eq z _ hz, toBytes16_eq_nat]
  have hx : (BitVec.ofNat 32 v).toNat = v := by simp; omega
  simp only [app_toNat, hx]
  have hN : v * 2 ^ (32 + (32 + 32)) + (v * 2 ^ (32 + 32) + (v * 2 ^ 32 + v)) =
      v + 4294967296 * (v + 4294967296 * (v + 4294967296 * v)) := by
    simp only [Nat.reducePow, Nat.reduceAdd]; omega
  have hk0 : (0 : Int) ≤ v := by omega
  have hk1 : (v : Int) < 4294967296 := by omega
  rw [hN, show ((v + 4294967296 * (v + 4294967296 * (v + 4294967296 * v)) : Nat) : Int) =
    (v : Int) + 4294967296 * ((v : Int) + 4294967296 * ((v : Int) + 4294967296 * (v : Int))) by
    omega]
  rw [show (16 : Nat) = 4 + (4 + (4 + 4)) from rfl, toBytes_add_len, toBytes_add_len,
    toBytes_add_len, div_split _ _ hk0 hk1, div_split _ _ hk0 hk1, div_split _ _ hk0 hk1,
    toBytes4_add, toBytes4_add, toBytes4_add]
  have h0 := hy 0 (by omega); have h1 := hy 1 (by omega); have h2 := hy 2 (by omega)
  have h3 := hy 3 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [blk, List.nil_append, List.append_assoc, Nat.add_zero, h0, h1, h2, h3]

/-- The 8 bytes of the low quadword of `pshufd $0xe0` of `x` (low dword `v`) are 2 cells of `f`
holding `v`. -/
theorem bc2 (z : BitVec 128) (v : Nat) (hv : v < 2 ^ 31) (hz : z.setWidth 32 = BitVec.ofNat 32 v)
    (f : Nat → Int) (q : Nat) (hy : ∀ u, u < 2 → f (q + u) = (v : Int)) :
    Int.toBytes 8 ((z.shuffleDwords 224#8).setWidth 64).toInt = blk f q 2 := by
  rw [splat2_eq z _ hz, toBytes8_eq_nat]
  have hx : (BitVec.ofNat 32 v).toNat = v := by simp; omega
  simp only [app_toNat, hx]
  have hk0 : (0 : Int) ≤ v := by omega
  have hk1 : (v : Int) < 4294967296 := by omega
  rw [show v * 2 ^ 32 + v = v + 4294967296 * v by omega,
    show ((v + 4294967296 * v : Nat) : Int) = (v : Int) + 4294967296 * (v : Int) by omega]
  rw [show (8 : Nat) = 4 + 4 from rfl, toBytes_add_len, div_split _ _ hk0 hk1, toBytes4_add]
  have h0 := hy 0 (by omega); have h1 := hy 1 (by omega)
  simp only [Nat.add_zero] at h0
  simp only [blk, List.nil_append, Nat.add_zero, h0, h1]

end Track4.Sp.Fn.Sortints.Part
