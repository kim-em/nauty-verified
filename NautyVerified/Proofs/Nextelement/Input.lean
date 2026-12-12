import NautyVerified.Proofs.Nextelement.Leftbit
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Logic.Recorded

namespace NautyVerified.Proofs.Nextelement

open CompCert4Lean CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory
open CompCert4Lean.Lib.Integers CompCert4Lean.Foundation.Numbers.Rocq.Coq
open NautyVerified.Program NautyVerified.Word

/-- The words of the set at `b + ofs`. -/
def WordsAt (m : mem) (b : block) (ofs : ptrofs) (ws : Nat → Lib.Integers.int64) (n : Nat) : Prop :=
  ∀ i : Nat, i < n → Mem.load .Mint64 m b
    (Ptrofs.unsigned (Ptrofs.add ofs (Ptrofs.repr (zOfInt (8 * (i : Int)))))) = some (.Vlong (ws i))

/-- A complete silent leaf call, including the source-domain witnesses and its unique answer. -/
def LeafResult (ge : genv) (args : List val) (m : mem) (r : _root_.Int) : Prop :=
  ∃ (env : NautyEnv ge) (b : block) (ofs : ptrofs) (n : Nat) (pos : _root_.Int) (ws : Nat → Lib.Integers.int64),
    args = [.Vptr b ofs, .Vint (Lib.Integers.Int.repr (zOfInt n)), .Vint (Lib.Integers.Int.repr (zOfInt pos))] ∧
    -1 ≤ pos ∧ pos < 64*n ∧ 1 ≤ n ∧ 64*n < 2147483648 ∧ WordsAt m b ofs ws n ∧
    @LeftbitTable ge env m ∧ NextSpec (fun j => bv64 (ws j)) n pos r

/-- The execution records an entire leaf invocation, or a call of a function in
`Logic.recordedFunctions`, with its certificate. -/
def Ordinary : state → Prop
  | .Callstate (.Internal f) _ _ _ => f ≠ Source.dense.fn.nextelement ∧ Logic.Unrecorded f
  | _ => True

end NautyVerified.Proofs.Nextelement
