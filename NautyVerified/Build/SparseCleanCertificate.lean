import NautyVerified.Build.AllocationDead
import NautyVerified.Build.SparseAllocationInputs
import NautyVerified.Build.LiveCertificate

namespace NautyVerified.Build.SparseCleanCertificate

open Lean Elab Command CompCert4Lean Allocator SparseAllocationCertificate

private def filter (p : XFunction × Liveness) : XFunction × Nat :=
  let (blocks,dead) := AllocationDead.walk (AllocationDead.filterBlock p.1 p.2) 0 0 p.1.blocks.toList
  ({p.1 with blocks := blocks.toArray}, dead)

private theorem of_liveness (f : XFunction) (l : Liveness) (out : XFunction × Nat)
    (hl : analyzeLiveness f = .ok l) (hf : filter (f,l) = out) : AllocationRounds.clean f = .ok out := by
  have he := (AllocationDead.eliminate_eq f l).trans hf
  simp only [AllocationRounds.clean, hl, bind, Except.bind, pure, Except.pure, he]

def verify (o : Output) (f : XFunction) (fn trimmed dead : Ident) : CommandElabM Unit := do
  let live ← checked "liveness before dead-code elimination" (analyzeLiveness f)
  o.save `live live
  let l := o.ref `live
  LiveCertificate.verify (o.path ++ `liveness) f fn l
  elabCommand (← `(kernel_run $(o.id `filtered) using array_get_eq :
    filter ($fn,$l) = ($trimmed,$dead)))
  elabCommand (← `(theorem $(mkIdent o.path) : AllocationRounds.clean $fn = .ok ($trimmed,$dead) :=
    of_liveness _ _ _ $(o.ref `liveness) $(o.ref `filtered)))

end NautyVerified.Build.SparseCleanCertificate
