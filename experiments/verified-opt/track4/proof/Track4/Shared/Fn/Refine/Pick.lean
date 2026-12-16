import HexGraphIso.Nauty.Invariant.OrbitComplete
import Kraken.SeparationTactics
import Kraken.Tactics
import Kraken.X64.OmniSemantics
import Kraken.X64.Sep
import Kraken.X64.SysV
import NautyVerified.Proofs.Nextelement.Spec
import NautyVerified.Spec.NodeOk
import NautyVerified.Spec.RefineFuel
import NautyVerified.Spec.Setwords
import NautyVerified.Spec.VSet

/-! Declarations of `Track4.Fn.Refine.Pick` that do not depend on the dense image, moved here verbatim (same
names, namespaces, statements and proofs) so that the sparse proof does not import the dense image.
`Track4.Fn.Refine.Pick` imports this module. -/

namespace Track4.Fn.RefineP

open Kraken (Layout WellFormedLayout)

open Kraken.X64 Kraken.X64.SysV Kraken.X64.Stack

open Std.ExtHashMap




open NautyVerified.Spec (SetRep SetwordsMem bitAt)

open NautyVerified.Proofs.Nextelement (InSet NextSpec)

open Hex.GraphIso.Nauty (VSet RefineSt)

set_option maxRecDepth 100000

theorem pk_hrep {n M : Nat} {aw : Nat → BitVec 64} {s : VSet n} (h : SetRep aw M s) :
    ∀ v, s.mem v = decide (InSet aw M v) := by
  intro v
  by_cases hv : v < 64 * M
  · rw [← h.2 v hv]; simp [SetwordsMem, InSet, hv]
  · rw [Hex.GraphIso.Nauty.VSet.mem_of_ge (by have := h.1; omega)]; simp [InSet, hv]

/-- nauty's result determines `VSet.nextElem` (as `nextElem_of_nextSpec` in the Clight proof). -/
theorem pk_nextElem {nv : Nat} {s : VSet nv} {ws : Nat → BitVec 64}
    {n : Nat} (hrep : ∀ v, s.mem v = decide (InSet ws n v)) (hnv : nv ≤ 64 * n)
    {pos : Option Nat} {r : Int} (h : NextSpec ws n (NautyVerified.Spec.posOf pos) r) :
    s.nextElem pos = if r = -1 then none else some r.toNat := by
  rcases h with ⟨rfl, hnone⟩ | ⟨v, rfl, hv, hin, hmin⟩
  · rw [ite_eq_left rfl]
    exact NautyVerified.Spec.nextElem_eq_none hrep hnv
      (fun u hu1 _ => by simpa using hnone u hu1)
  · rw [ite_eq_right (by omega)]
    rw [NautyVerified.Spec.nextElem_eq_some hrep ⟨hv, by simpa using hin,
      fun u hu1 hu2 => by simpa using hmin u hu1 hu2⟩]
    simp

theorem pk_sw3264 (x : BitVec 32) : BitVec.setWidth 32 (BitVec.setWidth 64 x) = x := by
  apply BitVec.eq_of_toNat_eq; simp only [BitVec.toNat_setWidth]; omega

end Track4.Fn.RefineP
