import Track4.Fn.T3Refine.NcCountLib
import Track4.Fn.T3Refine.SegsE

/-! CT3 helpers shared by the nontrivial pass's proofs (`NcCountHead`, `NcRelink`, ...). -/

namespace Track3.Refine

open Track4 (cellAddr)

/-- `base + c * 4 + 4`: cell `c + 1` of an `int` array (the `4(%base,%c,4)` operand). -/
theorem addr_4p4 (p : BitVec 64) (c : Nat) (hc : c + 1 < 2^61) :
    cellAddr 4 p (c + 1) =
      p + BitVec.ofInt 64 ((BitVec.ofNat 64 c).toInt * ((4 : Nat) : Int)) +
        BitVec.ofInt 64 (Int64.toInt 4) := by
  rw [idx_addrK 4 c (by omega), cellAddr, show Int64.toInt 4 = ((4 : Nat) : Int) from rfl,
    BitVec.ofInt_natCast, BitVec.add_assoc, nc_add, Nat.mul_succ]

end Track3.Refine
