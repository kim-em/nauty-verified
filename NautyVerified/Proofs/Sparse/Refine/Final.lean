import NautyVerified.Proofs.Sparse.Refine.Satisfies
import NautyVerified.Proofs.Sparse.Refine.Count.Cell
import NautyVerified.Proofs.Sparse.RefineSg.C.Satisfies

/-!
# `refine_sg` meets its specification

`refine_sg_satisfies`: `refine_sg_satisfies_of` with the distance pass's cell
pass (`Count.countPass`), `refine_sg_pure`'s contract
(`RefineSg.refineSgPure_satisfies`, Sparse/RefineSg/C) and the model's
correspondence with HexGraphIso's main loop (`RunHex`, Sparse/RefineSg/Corr.lean).

`runHex` is not yet proved: it is the correspondence half of the `refine_sg_pure`
contract, pending (`sorry`) until its proof lands in Sparse/RefineSg.
-/

namespace NautyVerified.Proofs.Sparse.Refine

open CompCert4Lean CompCert4Lean.Cfrontend.Clight CompCert4Lean.Common.ExternalCalls
open NautyVerified.Logic NautyVerified.Source NautyVerified.Proofs.Sparse
open Hex.GraphIso.Nauty (VSet)

attribute [local instance] NautyVerified.Program.NautyEnv.sparse

variable {xi : ExternalCalls} {n : Nat}

/-- The model of `refine_sg_pure` computes HexGraphIso's main loop (pending: the
`RunHex` half of the `refine_sg_pure` contract). -/
theorem runHex : NautyVerified.Sparse.RefineSg.RunHex := by
  sorry

theorem refine_sg_satisfies (G : Hex.SparseGraph n) (L : Loc) (lab ptn : Array Nat)
    (active : VSet n) (numcells : Nat) :
    Satisfies xi sge (.Internal sparse.fn.refine_sg) (refineSgSpec G L lab ptn active numcells) :=
  refine_sg_satisfies_of Count.countPass NautyVerified.Proofs.RefineSg.refineSgPure_satisfies runHex
    G L lab ptn active numcells

end NautyVerified.Proofs.Sparse.Refine
