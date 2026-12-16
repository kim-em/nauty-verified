import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.Bestcell
import NautyVerified.Spec.Firstterminal
import NautyVerified.Spec.InvPerm
import NautyVerified.Spec.NodeOkOff
import NautyVerified.Spec.PartOk
import NautyVerified.Spec.Processnode
import NautyVerified.Spec.Recover
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.WordCmp

/-! Declarations of `Track4.Fn.Search.Othernode.Newlevel` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Search.Othernode.Newlevel` imports this module. -/

open Kraken (Layout WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap

set_option maxRecDepth 10000

set_option linter.unusedSimpArgs false

namespace Track4.Search.Othernode

open Track4.Search

open Hex.GraphIso.Nauty (Search)




/-- A 32-bit `lea -1(%r), %e`. -/
theorem lea32m1i (r : BitVec 64) (a : Int) (c : Int64) (hr : r.setWidth 32 = BitVec.ofInt 32 a)
    (hc : c.toInt = -1) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofInt 32 (a - 1) := by
  rw [hc, BitVec.setWidth_add _ _ (by decide), hr,
    show BitVec.setWidth 32 (BitVec.ofInt 64 (-1)) = BitVec.ofInt 32 (-1) by decide,
    Int.sub_eq_add_neg, BitVec.ofInt_add]

theorem lea32m1 (r : BitVec 64) (a : Nat) (c : Int64) (hr : r.setWidth 32 = BitVec.ofNat 32 a)
    (hc : c.toInt = -1) :
    BitVec.setWidth 32 (r + BitVec.ofInt 64 c.toInt) = BitVec.ofInt 32 ((a : Int) - 1) :=
  lea32m1i r a c (by rw [hr, BitVec.ofInt_natCast]) hc

theorem toInt32_ofNat {a : Nat} (h : a < 2 ^ 31) : (BitVec.ofNat 32 a).toInt = a := by
  rw [BitVec.toInt_eq_toNat_of_msb] <;> simp [BitVec.msb_eq_decide] <;> omega

end Track4.Search.Othernode
