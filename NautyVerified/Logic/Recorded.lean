import NautyVerified.Source.Dense
import NautyVerified.Proofs.RefineCells.Spec
import NautyVerified.Source.Sparse
import NautyVerified.Proofs.Sparse.RefineSg.Spec
import NautyVerified.Proofs.RefineTrivial.Spec
import NautyVerified.Proofs.Sparse.BestcellSgCore.Spec
import NautyVerified.Proofs.BestcellCore.Spec
import NautyVerified.Proofs.IsautomCore.Spec
import NautyVerified.Proofs.RefineCore.Spec
import NautyVerified.Proofs.PermsetCore.Spec
import NautyVerified.Proofs.PutCore.Spec
import NautyVerified.Proofs.Sparse.IsautomSgCore.Spec
import NautyVerified.Proofs.CheapautomLeaf.Spec

/-!
# C functions whose calls are recorded whole

`Steps` (in `Logic/Triple.lean`) records every call of the functions listed here
as one silent call with a certificate. It does this for `nextelement` through
its own `leaf` constructor. A replacement of the function can then take the
place of each call, as route (b) of `experiments/hybrid` does for
`nextelement`.

The certificate relates a call's arguments and entry memory to its result and
exit memory. It is the function's specification, and it must be definable
before the program logic. `satisfies_internal` obliges a function's proof to
produce the certificate from its specification. The registry holds naugraph.c's
`refine_cells`, with `RefineCells.Cert` (its footprint semantics, up to the
contents of memory) as the certificate, nausparse.c's `refine_sg_pure`, with
`Sparse.RefineSg.Cert`, naugraph.c's `refine_trivial`, with
`RefineTrivial.Cert`, naugraph.c's `bestcell_core`, with `BestcellCore.Cert`,
nausparse.c's `bestcell_sg_core`, with `Sparse.BestcellSgCore.Cert`, naugraph.c's
`isautom_core`, with `IsautomCore.Cert`, naugraph.c's `refine_core`, with
`RefineCore.Cert`, naugraph.c's `permset_core`, with `PermsetCore.Cert`, and nv_io.c's `nv_put_core` in the dense
and in the sparse link (their locals are numbered differently), with `PutCore.Cert`, and
nausparse.c's `isautom_sg_core`, with `Sparse.IsautomSgCore.Cert`, and naugraph.c's
`cheapautom`, with `CheapautomLeaf.Cert` (nausparse.c's `cheapautom_sg` is the same function,
`Source.sparse.fn.cheapautom_sg_eq`, so the one entry records both). For every other function the obligation is discharged by
default, from its parameter names.
-/

namespace NautyVerified.Logic

open CompCert4Lean CompCert4Lean.Cfrontend.Clight
open CompCert4Lean.Common.Values CompCert4Lean.Common.Memory

/-- A function whose calls `Steps` records whole, and the certificate each
recorded call carries: arguments, entry memory, result and exit memory. -/
structure RecordedFunction where
  fn : function
  cert : genv → List val → mem → val → mem → Prop

/-- The recorded functions, besides `nextelement`: `refine_cells`, `refine_sg_pure`,
`refine_trivial`, `bestcell_core`, `bestcell_sg_core`, `isautom_core`, `refine_core` and
`permset_core`, the two `nv_put_core`s, `isautom_sg_core` and `cheapautom` (also
`cheapautom_sg`). -/
def recordedFunctions : List RecordedFunction :=
  [{ fn := Source.dense.fn.refine_cells
     cert := fun ge args m v m' =>
       RefineCells.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.sparse.fn.refine_sg_pure
     cert := fun ge args m v m' =>
       Sparse.RefineSg.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.dense.fn.refine_trivial
     cert := fun ge args m v m' =>
       RefineTrivial.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.dense.fn.bestcell_core
     cert := fun ge args m v m' =>
       BestcellCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.sparse.fn.bestcell_sg_core
     cert := fun ge args m v m' =>
       Sparse.BestcellSgCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.dense.fn.isautom_core
     cert := fun ge args m v m' =>
       IsautomCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.dense.fn.refine_core
     cert := fun ge args m v m' =>
       RefineCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.dense.fn.permset_core
     cert := fun ge args m v m' =>
       PermsetCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.dense.fn.nv_put_core
     cert := fun ge args m v m' =>
       PutCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.sparse.fn.nv_put_core
     cert := fun ge args m v m' =>
       PutCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.sparse.fn.isautom_sg_core
     cert := fun ge args m v m' =>
       Sparse.IsautomSgCore.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' },
   { fn := Source.dense.fn.cheapautom
     cert := fun ge args m v m' =>
       CheapautomLeaf.Cert (CompCert4Lean.Common.Globalenvs.Genv.to_senv ge.genv_genv) args m v m' }]

/-- Not a recorded function. -/
def Unrecorded (f : function) : Prop := ∀ R ∈ recordedFunctions, R.fn ≠ f

/-- A function whose parameter names differ from every recorded function's is
not recorded. The check runs in the kernel. -/
theorem unrecorded_of_params {f : function}
    (h : (recordedFunctions.all fun R => R.fn.fn_params.map Prod.fst != f.fn_params.map Prod.fst) = true) :
    Unrecorded f := by
  intro R hR eq
  have := List.all_eq_true.mp h R hR
  simp [eq] at this

end NautyVerified.Logic
