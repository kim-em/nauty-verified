import NautyVerified.Build.KernelArrays
import NautyVerified.Build.RangeCertificate
import NautyVerified.Build.SparseXTLCertificate
import NautyVerified.Build.SparseRangeInit

namespace NautyVerified.Build.SparseRangeCertificate

open Lean Elab Command CompCert4Lean Backend Allocator AllocationRanges
open scoped Std.WP

private def initialState (p : RTL.function × RTLtyping.regenv) :=
  initialRanges p.1 p.2 (treeLookup p.1)

private def finish (p : RTL.function × RTLtyping.regenv × RangeState) :=
  finishRanges p.1 p.2.1 (treeLookup p.1) p.2.2

private abbrev SplitResult := RangeState × IndexMap × Array (RTL.node × RTL.instruction)

theorem of_work (f : RTL.function) (ty : RTLtyping.regenv) (i s : RangeState) (out : SplitResult)
    (hi : initialState (f,ty) = .ok i) (hw : solveRanges i = .ok s) (hf : finish (f,ty,s) = .ok out) :
    splitLiveRanges f ty = .ok out := by
  change initialRanges f ty (treeLookup f) = .ok i at hi
  change finishRanges f ty (treeLookup f) s = .ok out at hf
  rw [split_eq]
  allocation_run [hf, hi, hw]

/-- Prove range solving from the production initial queue and its full fuel. -/
def verifyWorklist (name : Name) (i : RangeState) (first last : Term) : CommandElabM Unit := do
  let fuel := (i.entries.size+1)*(i.entries.size+1)*(i.variables.size+1)
  RangeCertificate.verify name (start i) fuel
    (← `(start $first)) (← `(($first).variables)) (quote fuel) last

/-- Certify range solving from the initial queue, then join the parameter merge and XTL emitter. -/
def verify (name : Name) (f : RTL.function) (env : RTLtyping.regenv) (rtl ty xtl : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun k => mkIdent (name ++ k)
  let ref := fun k => Source.rootIdent (ns ++ name ++ k)
  let save {α : Type} [ToExpr α] (k : Name) (v : α) := Source.addDef (ns ++ name ++ k) (toTypeExpr α) (toExpr v)
  let init : SparseAllocationCertificate.Output := ⟨name ++ `initialization, ns⟩
  let i ← SparseRangeInit.verify init f env rtl ty
  elabCommand (← `(abbrev $(id `initial) := $(init.ref `initial)))
  let .ok s := solveRanges i | throwError "{name}: range splitter exhausted its fuel"
  let .ok (r,m,ins) := finish (f,env,s) | throwError "{name}: range parameter merge failed"
  save `solved s
  save `ranges r
  save `parameters m
  save `instructions ins
  let first := ref `initial
  let last := ref `solved
  let out ← `(($(ref `ranges), $(ref `parameters), $(ref `instructions)))
  elabCommand (← `(theorem $(id `initialized) : initialState ($rtl,$ty) = .ok $first := $(init.ref `initial_eq)))
  verifyWorklist (name ++ `worklist) i first last
  elabCommand (← `(kernel_run $(id `finished) using array_get_eq, array_fold_eq, array_set_eq :
    finish ($rtl,$ty,$last) = .ok $out))
  elabCommand (← `(theorem $(id `split) : splitLiveRanges $rtl $ty = .ok $out :=
    of_work _ _ _ _ _ $(ref `initialized) $(ref `worklist) $(ref `finished)))
  SparseXTLCertificate.verify ⟨name ++ `emission, ns⟩ f env r ins rtl ty
    (ref `ranges) (ref `parameters) (ref `instructions) xtl
  elabCommand (← `(theorem $(mkIdent name) : buildXTL config $rtl $ty = .ok $xtl :=
    AllocationXTL.build_of_ranges _ _ _ _ _ _ _ $(ref `split) $(ref `emission.correct)))

end NautyVerified.Build.SparseRangeCertificate
