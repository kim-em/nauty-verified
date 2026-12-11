import NautyVerified.Build.LookupTable
import NautyVerified.Build.KernelArrays

namespace NautyVerified.Build.LookupTableCertificate

open Lean Elab Command

private def emptyRead (_ : Array α) (_ : Nat) : Option α := none

private theorem empty_read_eq (a : Array α) (h : a = #[]) : (fun i => a[i]?) = emptyRead a := by
  subst a
  funext i
  simp [emptyRead]

/-- Generate a balanced lookup tree and check its entries against an existing array. -/
def table {α : Type} [ToExpr α] (name : Name) (xs : Array α) (src : Term) :
    CommandElabM Unit := do
  let ns ← getCurrNamespace
  let ref := fun k => Source.rootIdent (ns ++ name ++ k)
  let id := fun k => mkIdent (name ++ k)
  if h : 0 < xs.size then
    let value ← liftTermElabM <| (RArray.ofArray xs h).toExpr (toTypeExpr α) toExpr
    Source.addDef (ns ++ name ++ `tree) (mkApp (mkConst ``RArray [0]) (toTypeExpr α)) value
    let size := quote xs.size
    let tree := ref `tree
    elabCommand (← `(kernel_rfl $(id `entries) : ($src).toList = LookupTable.values (RArray.getImpl $tree) $size 0))
    elabCommand (← `(def $(id `read) := LookupTable.read $size $tree))
    elabCommand (← `(theorem $(id `correct) : (fun i : Nat => ($src)[i]?) = $(ref `read) :=
      LookupTable.read_eq _ _ _ $(ref `entries)))
  else
    elabCommand (← `(kernel_rfl $(id `entries) : $src = #[]))
    elabCommand (← `(def $(id `read) := emptyRead $src))
    elabCommand (← `(theorem $(id `correct) : (fun i : Nat => ($src)[i]?) = $(ref `read) :=
      empty_read_eq _ $(ref `entries)))

end NautyVerified.Build.LookupTableCertificate
