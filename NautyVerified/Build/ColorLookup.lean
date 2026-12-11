import NautyVerified.Build.SparseAllocationInputs
import NautyVerified.Build.KernelArrays
import NautyVerified.Build.SpecializePass
import NautyVerified.Build.LookupTable

namespace NautyVerified.Build.ColorLookup

open Lean Elab Command CompCert4Lean Backend.Locations Allocator SparseAllocationCertificate

private def locations (n : Nat) (t : RArray loc) : Array loc := (LookupTable.values t.getImpl n 0).toArray

private def lookup (n : Nat) (t : RArray loc) (i : Nat) : Except String loc :=
  if i < n then .ok (t.getImpl i) else .error "allocation references an invalid variable index"

private theorem lookup_of_locations (c : Coloring) (n : Nat) (t : RArray loc)
    (h : c.locations = locations n t) : allocatedLocation c = lookup n t := by
  funext i
  unfold allocatedLocation lookup
  rw [h]
  simp only [locations, List.getElem?_toArray, LookupTable.values_get, Nat.zero_add]
  by_cases hi : i < n <;> simp [hi]

/-- Share one checked register/stack-slot lookup between the spill check and LTL emission. -/
def verifyTable (o : Output) (c : Coloring) (colors : Ident) : CommandElabM Unit := do
  let xs := c.locations
  let t := if h : 0 < xs.size then RArray.ofArray xs h else .leaf (.R .AX)
  let value ← liftTermElabM <| t.toExpr (toTypeExpr loc) toExpr
  Source.addDef (o.root ++ o.path ++ `locations) (mkApp (mkConst ``RArray [0]) (toTypeExpr loc)) value
  let tab := o.ref `locations
  let n := quote xs.size
  elabCommand (← `(kernel_rfl $(o.id `locations_eq) : ($colors).locations = locations $n $tab))
  elabCommand (← `(theorem $(o.id `lookup_eq) : allocatedLocation $colors = lookup $n $tab :=
    lookup_of_locations _ _ _ $(o.ref `locations_eq)))

def verifySpills (o : Output) (colors fn : Ident) (needed : Term) : CommandElabM Unit := do
  elabCommand (← `(def $(o.id `spillPass) (f : XFunction) := neededSpills f $colors))
  elabCommand (← `(specialize_pass $(o.id `spillTable) := $(o.ref `spillPass) via $(o.ref `lookup_eq)
    unfolding neededSpills, allocatedRegister))
  elabCommand (← `(kernel_run $(o.id `spillResult) using array_for_eq, array_fold_eq, array_get_eq :
    $(o.ref `spillTable) $fn = .ok $needed))
  elabCommand (← `(theorem $(o.id `spills) : neededSpills $fn $colors = .ok $needed :=
    (congrFun $(o.ref `spillTable.eq_original) $fn).trans $(o.ref `spillResult)))

def verifyEmission (o : Output) (colors fn target removed words : Ident) : CommandElabM Unit := do
  elabCommand (← `(def $(o.id `emitPass) (f : XFunction) := emitLTL f $colors))
  elabCommand (← `(specialize_pass $(o.id `emitTable) := $(o.ref `emitPass) via $(o.ref `lookup_eq)
    unfolding emitLTL, emitInstruction, allocatedRegister, allocatedTarget))
  elabCommand (← `(kernel_run $(o.id `emitResult) using array_for_eq, array_fold_eq, array_get_eq :
    $(o.ref `emitTable) $fn = .ok ($target,$removed,$words)))
  elabCommand (← `(theorem $(o.id `emitted) : emitLTL $fn $colors = .ok ($target,$removed,$words) :=
    (congrFun $(o.ref `emitTable.eq_original) $fn).trans $(o.ref `emitResult)))

end NautyVerified.Build.ColorLookup
