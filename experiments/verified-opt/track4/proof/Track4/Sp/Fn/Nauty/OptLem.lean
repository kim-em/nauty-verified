import Track4.Sp.Fn.Nauty.Dyn3
import Track4.Sp.Lib.NautyTop

/-!
# `nauty()`: value normalisers for the option copies

The stores of the option copies (indices 348 to 403) leave the copied value as a round trip
through the loaded register; these lemmas give it back.
-/

namespace Track4.Sp.Fn.NautyBody
open Track4.Fn

/-- A 4-byte option copied through a 32-bit register. -/
theorem opt_st32 (f : Track4.Sp.NautyTop.OptF) (c : Int) (hw : Track4.Sp.NautyTop.optR.width f = 4)
    (h0 : 0 ≤ c) (h1 : c < 2 ^ 31) :
    (BitVec.ofNat 32 (BitVec.ofNat 64 (BitVec.setWidth 64 (BitVec.ofInt 32
      (Int.ofBytes (Int.toBytes (Track4.Sp.NautyTop.optR.width f) c)))).toNat).toNat).toInt = c := by
  rw [hw]
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  have e : (BitVec.setWidth 64 (BitVec.ofInt 32 c)).toNat = c.toNat := by
    simp [BitVec.toNat_ofInt]; omega
  rw [BitVec.toNat_ofNat, e, Nat.mod_eq_of_lt (by omega)]
  have : (c.toNat : Int) = c := by omega
  rw [toInt_ofNat32 (by omega), this]

/-- An 8-byte pointer copied through a 64-bit register. -/
theorem opt_st64 (f : FrF) (x : BitVec 64) (hw : f.width = 8) :
    (BitVec.ofNat 64 (BitVec.ofNat 64 (BitVec.ofInt 64
      (Int.ofBytes (Int.toBytes f.width (x.toNat : Int)))).toNat).toNat).toInt = x.toInt := by
  rw [hw]
  rw [ofInt_ofBytes_toBytes 64 8 rfl]
  simp

/-- The low 32 bits of a 4-byte option loaded into a 32-bit register. -/
theorem opt_lo32 (w : Nat) (hw : w = 4) (c : Nat) (h1 : c < 2 ^ 31) :
    BitVec.setWidth 32 (BitVec.setWidth 64 (BitVec.ofInt 32 (Int.ofBytes (Int.toBytes w (c : Int))))) =
      BitVec.ofNat 32 c := by
  subst hw
  rw [ofInt_ofBytes_toBytes 32 4 rfl]
  apply BitVec.eq_of_toNat_eq; simp

end Track4.Sp.Fn.NautyBody
