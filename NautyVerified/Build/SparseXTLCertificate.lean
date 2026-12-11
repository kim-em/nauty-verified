import NautyVerified.Build.LookupTableCertificate
import NautyVerified.Build.FoldRun
import NautyVerified.Build.SparseAllocationInputs
import NautyVerified.Build.SpecializePass
import NautyVerified.Build.XTLSteps

namespace NautyVerified.Build.SparseXTLCertificate

open Lean Elab Command CompCert4Lean Backend Allocator AllocationXTL
open SparseAllocationCertificate (Output)

deriving instance ToExpr for BuildState

/-- Check the range-root lookup once, replay block emission in segments, then
check the entry block and the resulting XTL function. -/
def verify (o : Output) (f : RTL.function) (env : RTLtyping.regenv) (r : RangeState) (ins : Ins)
    (rtl ty ranges params instructions xtl : Term) : CommandElabM Unit := do
  let parents ← `(($ranges).parents)
  LookupTableCertificate.table (o.path ++ `parents) r.parents parents
  elabCommand (← `(def $(o.id `rootAt) := root $(o.ref `parents.read) $(quote r.parents.size)))
  elabCommand (← `(theorem $(o.id `roots_eq) : rangeRoot $parents = $(o.ref `rootAt) :=
    root_eq _ _ _ $(o.ref `parents.correct) rfl))

  elabCommand (← `(def $(o.id `perBlock) := emitStep config $rtl $ty $ranges $instructions))
  elabCommand (← `(specialize_pass $(o.id `generateBlock) := $(o.ref `perBlock) via $(o.ref `roots_eq)
    unfolding emitStep, emitOne, makeBlock))
  let block := o.ref `generateBlock
  let indices := o.ref `indices
  let first := o.ref `beginBlocks
  let last := o.ref `bodyBlocks
  elabCommand (← `(def $(o.id `indices) := List.range ($instructions).size))
  elabCommand (← `(def $(o.id `beginBlocks) := AllocationXTL.initial $ranges))
  elabCommand (← `(noncomputable def $(o.id `chunk) := FoldRun.chunk $block $indices))

  let step := emitStep config f env r ins
  let xs := List.range ins.size
  let s ← SparseAllocationCertificate.checked "XTL block emission" (xs.foldlM step (AllocationXTL.initial r))
  o.save `bodyBlocks s
  FoldRun.verify (o.path ++ `body_eq) xs step (AllocationXTL.initial r) block indices first last (o.ref `chunk)
  elabCommand (← `(def $(o.id `addEntry) := close config $rtl $ranges $params $instructions))
  elabCommand (← `(kernel_run $(o.id `entry_eq) using array_fold_eq, array_for_eq, array_get_eq, array_set_eq :
    $(o.ref `addEntry) $last = .ok $xtl))
  elabCommand (← `(theorem $(o.id `correct) : emitBlocks config $rtl $ty $ranges $params $instructions = .ok $xtl :=
    emit_of_steps _ _ _ _ _ _ _ _ ((congrArg (fun step => List.foldlM step $first $indices)
      $(o.ref `generateBlock.eq_original)).trans $(o.ref `body_eq)) $(o.ref `entry_eq)))

end NautyVerified.Build.SparseXTLCertificate
