import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV

/-! Declarations of `Track4.Lib.IO` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Lib.IO` imports this module. -/

namespace Track4.IO

open Std Std.ExtHashMap

open Kraken (WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

theorem rip_addr (A d : Int64) :
    BitVec.setWidth 64 (BitVec.ofInt 64 A.toInt + BitVec.ofInt 64 0 + BitVec.ofInt 64 d.toInt) =
      (A + d).toBitVec := by
  simp

theorem bv_ne_zero {x : BitVec 64} (h : x.toNat ≠ 0) : (x == BitVec.zero 64) = false := by
  simp only [beq_eq_false_iff_ne]; intro h'; exact h (by rw [h']; rfl)


end Track4.IO
