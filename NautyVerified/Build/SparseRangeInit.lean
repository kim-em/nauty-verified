import NautyVerified.Build.AllocationRanges
import NautyVerified.Build.AllocationVC
import NautyVerified.Build.FoldRun
import NautyVerified.Build.SparseAllocationInputs

namespace NautyVerified.Build.SparseRangeInit

open Lean Elab Command CompCert4Lean Backend Allocator AllocationRanges SparseAllocationCertificate
open scoped Std.WP

def nodeIndexFor (f : RTL.function) : IndexMap :=
  (Lib.Maps.PTree.elements f.fn_code).toArray.foldl (fun m p => m.insert (regKey p.1) m.size) {}

private theorem lookup_eq (f : RTL.function) (m : IndexMap) (h : nodeIndexFor f = m) :
    treeLookup f = fun k => m[k]? := congrArg (fun m : IndexMap => fun k => m[k]?) h

private theorem initialized (f : RTL.function) (ty : RTLtyping.regenv) (lookup : Nat → Option Nat)
    (e i : RangeState) (hl : treeLookup f = lookup)
    (he : enumerateRanges f ty lookup = .ok e) (hi : addPredecessors e = .ok i) :
    initialRanges f ty (treeLookup f) = .ok i := by
  rw [hl]
  allocation_run [initialRanges, hi, he]

/-- Check instruction enumeration and predecessor linking in bounded segments.
The saved node index can also be used by later passes on this RTL body. -/
def verify (o : Output) (f : RTL.function) (env : RTLtyping.regenv) (rtl ty : Term) :
    CommandElabM RangeState := do
  let index := nodeIndexFor f
  let read := fun k : Nat => index[k]?
  let enumerated ← checked "enumerating RTL live ranges" (enumerateRanges f env read)
  let initial ← checked "linking RTL predecessors" (addPredecessors enumerated)
  o.save `nodeIndex index
  o.save `enumerated enumerated
  o.save `initial initial
  let m := o.ref `nodeIndex
  let e := o.ref `enumerated
  let i := o.ref `initial
  elabCommand (← `(kernel_run $(o.id `index_eq) using array_fold_eq : nodeIndexFor $rtl = $m))
  elabCommand (← `(theorem $(o.id `lookup_eq) : treeLookup $rtl = (fun k => ($m)[k]?) :=
    lookup_eq _ _ $(o.ref `index_eq)))

  elabCommand (← `(def $(o.id `instructions) := Lib.Maps.PTree.elements ($rtl).fn_code))
  elabCommand (← `(def $(o.id `extendAt) := extend $ty (fun k => ($m)[k]?)))
  let step := o.ref `extendAt
  let xs := o.ref `instructions
  elabCommand (← `(def $(o.id `extendChunk) := FoldRun.chunk $step $xs))
  FoldRun.verify (o.path ++ `extended_eq) (Lib.Maps.PTree.elements f.fn_code)
    (extend env read) emptyRanges step xs (← `(emptyRanges)) e (o.ref `extendChunk)
  elabCommand (← `(theorem $(o.id `enumerated_eq) :
    enumerateRanges $rtl $ty (fun k => ($m)[k]?) = .ok $e :=
    (enumerate_fold _ _ _).trans $(o.ref `extended_eq)))

  elabCommand (← `(def $(o.id `nodes) := List.range ($e).entries.size))
  let nodes := o.ref `nodes
  elabCommand (← `(def $(o.id `predecessorChunk) := FoldRun.chunk linkPredecessors $nodes))
  FoldRun.verify (o.path ++ `linked_eq) (List.range enumerated.entries.size) linkPredecessors
    enumerated (← `(linkPredecessors)) nodes e i (o.ref `predecessorChunk)
  elabCommand (← `(theorem $(o.id `predecessors_eq) : addPredecessors $e = .ok $i :=
    (predecessor_fold _).trans $(o.ref `linked_eq)))
  elabCommand (← `(theorem $(o.id `initial_eq) : initialRanges $rtl $ty (treeLookup $rtl) = .ok $i :=
    initialized _ _ _ _ _ $(o.ref `lookup_eq) $(o.ref `enumerated_eq) $(o.ref `predecessors_eq)))
  return initial

end NautyVerified.Build.SparseRangeInit
