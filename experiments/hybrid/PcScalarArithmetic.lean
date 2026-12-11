import PcScalar

namespace NautyVerified.Hybrid.PcScalar

open CompCert4Lean
open _root_.Float.Model

inductive Binary where
  | add | mul | div

/-- Packed IEEE binary64 arithmetic in round-to-nearest, ties-to-even mode. -/
def packed (op : Binary) (a b : BitVec 64) : BitVec 64 :=
  let fmt := Format.binary64
  let x := UnpackedFloat.unpack fmt a
  let y := UnpackedFloat.unpack fmt b
  UnpackedFloat.pack fmt (match op with
    | .add => UnpackedFloat.add fmt x y
    | .mul => UnpackedFloat.mul fmt x y
    | .div => UnpackedFloat.div fmt x y)

def nanBits (a : BitVec 64) : Bool :=
  a.toNat / 2^52 % 2^11 == 2^11 - 1 && a.toNat % 2^52 != 0

/-- The numerical result of the three legacy scalar arithmetic instructions at
    the default rounding mode, for operands and results outside NaN handling. -/
theorem binary64_agrees (op : Binary) (a b : BitVec 64)
    (ha : nanBits a = false) (hb : nanBits b = false)
    (hr : nanBits (packed op a b) = false) :
    (match op with
     | .add => Lib.Floats.Float.add ⟨a⟩ ⟨b⟩
     | .mul => Lib.Floats.Float.mul ⟨a⟩ ⟨b⟩
     | .div => Lib.Floats.Float.div ⟨a⟩ ⟨b⟩).bits = packed op a b := by
  cases op
  case add =>
    change (if nanBits a || nanBits b then _ else
      if nanBits (packed .add a b) then _ else (⟨packed .add a b⟩ : Lib.Floats.float)).bits = _
    simp [ha, hb, hr]
  case mul =>
    change (if nanBits a || nanBits b then _ else
      if nanBits (packed .mul a b) then _ else (⟨packed .mul a b⟩ : Lib.Floats.float)).bits = _
    simp [ha, hb, hr]
  case div =>
    change (if nanBits a || nanBits b then _ else
      if nanBits (packed .div a b) then _ else (⟨packed .div a b⟩ : Lib.Floats.float)).bits = _
    simp [ha, hb, hr]

end NautyVerified.Hybrid.PcScalar
