import Track4.Sp.Fn.T3Cheapautom2.Prog
import Track4.Sp.Fn.T3Cheapautom.Lib
import Track4.Sp.Fn.Distvals.Quad
import Track4.Fn.Nauty.Lanes

/-!
# `t3s_cheapautom2`: the 8-lane block test, as pure facts

The block (indices 15..26) loads `ptn[i..i+4)` and `ptn[i+4..i+8)` (`movdqu`), takes the signed
minimum of each lane with `level + 1` (`pminsd`), compares with `level + 1` (`pcmpeqd`), ors the
two masks (`por`) and ors the two 64-bit halves into `rdx` (`movq`, `psrldq $8`, `movq`, `orq`).
`blk_le`: if `rdx = 0`, every `ptn[i+k] ≤ level` (`k < 8`). Only this direction is used: a
nonzero `rdx` goes to the exact scalar loop.
-/

namespace Track3.SpCheapautom2

open Track4 (CellsAt cellAddr)
open Track4.Sp (arrInt)
open Track4.Sp.Fn.Distvals (quadB cells_quad quadF)

set_option linter.unusedSimpArgs false
set_option maxRecDepth 10000
open Std.ExtHashMap

/-- Four cells of an array behind the return address and stack reservation, as 16 bytes. -/
theorem quad_load₃ {m : Mem 64} {a : BitVec 64} {vs : Nat → Int} {n i : Nat}
    {A B R : Mem 64 → Prop} (h : m =⋆ A ⋆ (B ⋆ (CellsAt 4 a vs n ⋆ R))) (hi : i + 4 ≤ n) :
    ∃ F, m =⋆ Eq ((quadB vs i).At (cellAddr 4 a i)) ⋆ F := by
  rw [cells_quad a vs hi, sep_assoc, sep_comm_l B, sep_comm_l A] at h
  exact ⟨_, h⟩

theorem ofBytes_toBytes4 (x : Nat) (hx : x < 2 ^ 32) : Int.ofBytes (Int.toBytes 4 (x : Int)) = x := by
  rw [ofBytes_toBytes, Int.take]; omega

/-- The 16 bytes of four cells `< 2^31`, as a number. -/
theorem ofBytes_quad (ptn : Array Nat) (i : Nat) (h : ∀ k < 4, ptn[i + k]! < 2 ^ 31) :
    Int.ofBytes (quadB (arrInt ptn) i) =
      ((ptn[i]! + 2 ^ 32 * (ptn[i + 1]! + 2 ^ 32 * (ptn[i + 2]! + 2 ^ 32 * ptn[i + 3]!)) : Nat) : Int) := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  rw [quadB, Int.ofBytes_append, Int.ofBytes_append, Int.ofBytes_append]
  simp only [Int.toBytes_length, arrInt]
  rw [ofBytes_toBytes4 _ (by omega), ofBytes_toBytes4 _ (by omega), ofBytes_toBytes4 _ (by omega),
    ofBytes_toBytes4 _ (by omega)]
  omega

/-- The lanes of the loaded vector. -/
theorem lane_quad (ptn : Array Nat) (i : Nat) (h : ∀ k < 4, ptn[i + k]! < 2 ^ 31) (l : Nat)
    (hl : l < 4) :
    (BitVec.ofInt 128 (Int.ofBytes (quadB (arrInt ptn) i))).lane 32 l = BitVec.ofNat 32 ptn[i + l]! := by
  have h0 := h 0 (by omega); have h1 := h 1 (by omega); have h2 := h 2 (by omega)
  have h3 := h 3 (by omega)
  simp only [Nat.add_zero] at h0
  rw [ofBytes_quad ptn i h, BitVec.ofInt_natCast]
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.lane, BitVec.extractLsb'_toNat, BitVec.toNat_ofNat, Nat.shiftRight_eq_div_pow]
  rcases (by omega : l = 0 ∨ l = 1 ∨ l = 2 ∨ l = 3) with rfl | rfl | rfl | rfl
  · simp only [Nat.mul_zero, Nat.pow_zero, Nat.div_one, Nat.add_zero]; omega
  · simp only [Nat.mul_one]; omega
  · simp only [Nat.reduceMul]; omega
  · simp only [Nat.reduceMul]; omega

theorem lane_packed (f : BitVec 32 → BitVec 32 → BitVec 32) (a b : BitVec 128) (l : Nat)
    (hl : l < 4) : (BitVec.packedBinOp 32 f a b).lane 32 l = f (a.lane 32 l) (b.lane 32 l) :=
  Track4.Fn.NautyBody.rt_lane_ofLanes _ l hl

theorem lane_or {w : Nat} (a b : BitVec w) (c l : Nat) :
    (a ||| b).lane c l = a.lane c l ||| b.lane c l := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.lane, BitVec.getLsbD_extractLsb', hj]

theorem lane_zero {w : Nat} (c l : Nat) : (0#w).lane c l = 0#c := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp [BitVec.lane, BitVec.getLsbD_extractLsb', hj]

/-- A lane of the splat. -/
theorem lane_splat (x : BitVec 32) (l : Nat) (hl : l < 4) : (x ++ (x ++ (x ++ x))).lane 32 l = x := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  simp only [BitVec.lane, BitVec.getLsbD_extractLsb', hj, decide_true, Bool.true_and,
    BitVec.getLsbD_append]
  rcases l with _ | _ | _ | _ | l
  · simp [show j < 96 by omega, show j < 64 by omega, hj]
  · simp [show 32 + j < 96 by omega, show 32 + j < 64 by omega, show ¬ 32 + j < 32 by omega,
      show 32 + j - 32 = j by omega]
  · simp [show 64 + j < 96 by omega, show ¬ 64 + j < 64 by omega, show 64 + j - 64 = j by omega]
  · simp [show ¬ 96 + j < 96 by omega, show 96 + j - 96 = j by omega]
  · omega

/-- The two 64-bit halves or to zero: the vector is zero. -/
theorem zero_of_halves (X : BitVec 128) (h : X.setWidth 64 ||| (X >>> 64).setWidth 64 = 0#64) :
    X = 0#128 := by
  apply BitVec.eq_of_getLsbD_eq; intro j hj
  by_cases hj64 : j < 64
  · have := congrArg (fun y => y.getLsbD j) h
    simp [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, hj64] at this
    simp [this.1]
  · have := congrArg (fun y => y.getLsbD (j - 64)) h
    simp [BitVec.getLsbD_or, BitVec.getLsbD_setWidth, BitVec.getLsbD_ushiftRight,
      show j - 64 < 64 by omega, show 64 + (j - 64) = j by omega] at this
    simp [this.2]

/-- One lane's test: a zero mask lane means `v ≤ level`. -/
theorem lane_test (v level : Nat) (hv : v < 2 ^ 31) (hl : level < 2 ^ 31)
    (h : (if ((if (BitVec.ofNat 32 (level + 1)).slt (BitVec.ofNat 32 v) = true then
        BitVec.ofNat 32 (level + 1) else BitVec.ofNat 32 v) == BitVec.ofNat 32 (level + 1)) = true
        then (-1 : BitVec 32) else 0) = 0) : v ≤ level := by
  by_cases hlt : (BitVec.ofNat 32 (level + 1)).slt (BitVec.ofNat 32 v) = true
  · simp only [hlt, ↓reduceIte, beq_self_eq_true] at h
    exact absurd h (by decide)
  · simp only [hlt, Bool.false_eq_true, ↓reduceIte] at h
    by_cases he : (BitVec.ofNat 32 v == BitVec.ofNat 32 (level + 1)) = true
    · simp only [he, ↓reduceIte] at h; exact absurd h (by decide)
    · simp only [beq_iff_eq] at he
      simp only [Bool.not_eq_true, BitVec.slt, decide_eq_false_iff_not, Int.not_lt] at hlt
      have hne : v ≠ level + 1 := fun e => he (by rw [e])
      rw [Track4.Sp.toInt_ofNat32 hv] at hlt
      by_cases hL : level + 1 < 2 ^ 31
      · rw [Track4.Sp.toInt_ofNat32 hL] at hlt
        omega
      · have e : level + 1 = 2 ^ 31 := by omega
        rw [e, show (BitVec.ofNat 32 (2 ^ 31)).toInt = -2 ^ 31 by decide] at hlt
        omega

end Track3.SpCheapautom2
