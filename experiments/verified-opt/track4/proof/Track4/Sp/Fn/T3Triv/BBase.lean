import Track4.Sp.Fn.T3Triv.Segs

/-!
# TPMC half B: shared arithmetic helpers
-/

namespace Track4.Sp.Fn.T3Triv

theorem bb_mul4 (x : BitVec 64) :
    BitVec.ofInt 64 (x.toInt * ((4 : Nat) : Int)) = BitVec.ofNat 64 (4 * x.toNat) := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofNat, BitVec.toInt_eq_toNat_cond]
  have := x.isLt
  split <;> omega

theorem bb_ofNat4 (c : Nat) :
    BitVec.ofNat 64 (4 * (BitVec.ofNat 64 c).toNat) = BitVec.ofNat 64 (4 * c) := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_ofNat]
  omega

/-- `lea (a, b, 4)` -/
theorem bb_lea4 (a b : BitVec 64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 b.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a + BitVec.ofNat 64 (4 * b.toNat) := by
  rw [BitVec.ofNat_toNat, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.setWidth_eq,
    BitVec.ofInt_toInt, bb_mul4, show Int64.toInt 0 = 0 from rfl]
  simp

end Track4.Sp.Fn.T3Triv

namespace Track4.Sp.Fn.T3Triv

/-- `lea (a, b, 4)` on registers. -/
theorem bb_lea4u (a b : UInt64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 (BitVec.ofNat 64 a.toNat).toInt +
      BitVec.ofInt 64 ((BitVec.ofNat 64 b.toNat).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 0)) = a.toBitVec + BitVec.ofNat 64 (4 * b.toBitVec.toNat) :=
  bb_lea4 a.toBitVec b.toBitVec

end Track4.Sp.Fn.T3Triv
