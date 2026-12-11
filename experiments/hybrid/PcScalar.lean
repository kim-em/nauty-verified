import ExternalProgram

namespace NautyVerified.Hybrid.PcScalar

open CompCert4Lean Common.Values Foundation.Numbers.Rocq.Coq

inductive Op where
  | move | signedInt | multiply | divide | compare
  deriving DecidableEq, Repr

private def asFloat (n : Nat) : val := .Vfloat ⟨BitVec.ofNat 64 n⟩

private def bits : val → Option Nat
  | .Vfloat x => some x.bits.toNat
  | _ => none

private def flag (rs : X86.Asm.regset) (c : X86.Asm.crbit) : Nat :=
  if rs (.CR c) = Val.of_bool true then 1 else 0

/-- Low binary64 result, or the three COMISD flag bits that CompCert defines.
    For moves the two arguments are the read value and the unused zero operand. -/
def result (op : Op) (a b : Nat) : Option Nat :=
  match op with
  | .move => some a
  | .signedInt => bits (Val.maketotal (Val.floatofint
      (.Vint (Lib.Integers.Int.repr (zOfInt a)))))
  | .multiply => bits (Val.mulf (asFloat a) (asFloat b))
  | .divide => bits (Val.divf (asFloat a) (asFloat b))
  | .compare =>
    let rs := X86.Asm.compare_floats (asFloat a) (asFloat b) (fun _ => .Vundef)
    some (flag rs .CF + 4 * flag rs .PF + 64 * flag rs .ZF)

end NautyVerified.Hybrid.PcScalar
