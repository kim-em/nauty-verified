import NautyVerified.Build.LookupTableCertificate

namespace NautyVerified.Build.ColorWorkMemo
open Lean Elab Command

def memo (f : Nat → α) (n : Nat) (t : RArray α) (i : Nat) :=
  if i < n then t.getImpl i else f i

theorem memo_eq (f : Nat → α) (n : Nat) (t : RArray α)
    (h : LookupTable.values f n 0 = LookupTable.values t.getImpl n 0) :
    f = memo f n t := by
  funext i
  by_cases hi : i < n
  · have e := congrArg (fun (xs : List _) => xs[i]?) h
    simpa [LookupTable.values_get, hi, memo] using e
  · simp [memo, hi]

def save {α : Type} [ToExpr α] (name : Name) (f : Nat → α) (n : Nat) (fn : Term) :
    CommandElabM Unit := do
  let values := (List.range n).toArray.map f
  let ns ← getCurrNamespace
  let id := fun k => mkIdent (name ++ k)
  let ref := fun k => Source.rootIdent (ns ++ name ++ k)
  if h : 0 < values.size then
    let v ← liftTermElabM <| (RArray.ofArray values h).toExpr (toTypeExpr α) toExpr
    Source.addDef (ns ++ name ++ `tree) (mkApp (mkConst ``RArray [0]) (toTypeExpr α)) v
    let len := quote n
    elabCommand (← `(kernel_rfl $(id `checked) : LookupTable.values $fn $len 0 =
      LookupTable.values (RArray.getImpl $(ref `tree)) $len 0))
    elabCommand (← `(def $(id `read) := memo $fn $len $(ref `tree)))
    elabCommand (← `(theorem $(id `correct) : $fn = $(ref `read) :=
      memo_eq _ _ _ $(ref `checked)))
  else
    elabCommand (← `(def $(id `read) := $fn))
    elabCommand (← `(theorem $(id `correct) : $fn = $(ref `read) := rfl))

end NautyVerified.Build.ColorWorkMemo
