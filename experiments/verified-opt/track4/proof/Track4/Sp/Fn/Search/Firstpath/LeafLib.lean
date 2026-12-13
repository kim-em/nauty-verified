import Track4.Sp.Fn.Search.Firstpath.LeafAddr

/-!
# `firstpathnode0`'s leaf path: address normalisation

`laddr` proves the scaled-index address equations `kstep` leaves (`base + index * scale + disp`).
-/

open Kraken.X64

namespace Track4.Sp.Search.Firstpath

theorem lsc1 : BitVec.ofInt 64 ((1 : Nat) : Int) = 1#64 := rfl
theorem lsc2 : BitVec.ofInt 64 ((2 : Nat) : Int) = 2#64 := rfl
theorem lsc4 : BitVec.ofInt 64 ((4 : Nat) : Int) = 4#64 := rfl
theorem lsc8 : BitVec.ofInt 64 ((8 : Nat) : Int) = 8#64 := rfl

/-- Normalise and prove a `kstep` address equation. -/
macro "laddr" : tactic => `(tactic| (simp (config := { zetaDelta := true }) only [cellAddr,
  address_size, Track4.Sp.Fn.ofNat_toNat_u64, BitVec.ofInt_toInt, BitVec.setWidth_eq,
  Track4.Sp.Fn.ofInt_toInt_mul, Track4.Sp.Fn.ofInt_zero64, Track4.Sp.Fn.ofNat_toNat_bv,
  Track4.Sp.Fn.ofInt_disp_zero, BitVec.add_zero, Track4.Sp.Fn.Doref.ofInt_i64, Int64.toBitVec_ofNat,
  lsc1, lsc2, lsc4, lsc8] <;> bv_omega))

end Track4.Sp.Search.Firstpath
