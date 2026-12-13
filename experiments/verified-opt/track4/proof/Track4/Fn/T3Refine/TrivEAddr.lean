import Track4.Fn.T3Refine.TrivDefs

/-!
# CT3: the address of `4(base, c, 4)` (cell `c + 1` of an `int` array)
-/

namespace Track3.Refine

open Track4 (cellAddr)

/-- `base + c * 4 + 4`, cell `c + 1` of an `int` array (the operand `4(%r14,X,4)`). -/
theorem tv_addr4 (p : BitVec 64) (c : Nat) (hc : c < 2^61) :
    p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((4 : Nat) : Int)) +
      BitVec.ofInt 64 (Int64.toInt 4) = cellAddr 4 p (c + 1) := by
  have h4 : BitVec.ofInt 64 (Int64.toInt 4) = BitVec.ofNat 64 4 := by decide
  rw [idx_addrK 4 _ (by omega), cellAddr, h4, BitVec.add_assoc, ← BitVec.ofNat_add]
  congr 2

end Track3.Refine
