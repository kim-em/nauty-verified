import NautyVerified.Build.KernelArrays
import NautyVerified.Build.LiveTrace
import NautyVerified.Build.AllocationCertificateData
import NautyVerified.Build.LookupTable

namespace NautyVerified.Build.LiveCertificate

open Lean Elab Command CompCert4Lean Allocator LiveTrace

deriving instance BEq, Hashable for AllocationIndex.Tree
deriving instance ToExpr for LiveTrace.Work

private structure Dict where
  sets : Array IndexSet
  indices : Std.HashMap (AllocationIndex.Tree Unit) Nat

private def intern (s : IndexSet) (dict : Dict) : Nat × Dict :=
  let tree := AllocationIndex.pack s.inner.inner.inner
  match dict.indices[tree]? with
  | some i => (i, dict)
  | none => (dict.sets.size, ⟨dict.sets.push s, dict.indices.insert tree dict.sets.size⟩)

private def propose (f : XFunction) : Except String (Array IndexSet × List Row × LiveTrace.Work) := do
  let (_, empty) := intern {} ⟨#[], {}⟩
  let mut dict := empty
  let mut w := LiveTrace.start f.blocks.size
  let mut rows := #[]
  for _ in [:LiveTrace.fuel f] do
    let i :: todo := w.pending | return (dict.sets, rows.toList, w)
    let some b := f.blocks[i]? | throw "invalid liveness block"
    let ins := b.successors.map (atId f.blocks.size w.before)
    let a := ins.foldl (fun s k => setUnion s dict.sets[k]!) {}
    let p := b.instructions.foldr (liveBefore f) a
    let (aId, updated) := intern a dict
    let (pId, updated) := intern p updated
    dict := updated
    let old := atId f.blocks.size w.before i
    let r : Row := ⟨i, ins, old, aId, pId, !sameIndexSet p dict.sets[old]!⟩
    w := advance b r todo w
    rows := rows.push r
  throw "liveness exhausted its worklist bound"

private def recover (d : Nat → IndexSet) (n : Nat) (s : Store) :=
  (LookupTable.values (fun i => d (atId n s i)) n 0).toArray

private theorem recover_eq (d : Nat → IndexSet) (n : Nat) (s : Store) : array d n s = recover d n s := by
  apply Array.ext_getElem?
  intro i
  by_cases h : i < n <;> simp [array, recover, LookupTable.values_get, h]

private def restored (d : Nat → IndexSet) (n : Nat) (w : Work) : Liveness :=
  ⟨recover d n w.before, recover d n w.after⟩

private theorem restored_eq (d : Nat → IndexSet) (n : Nat) (w : Work) :
    materialize d n w = restored d n w := by
  unfold materialize restored
  rw [recover_eq, recover_eq]

private theorem all_append (f : Row → Bool) (xs ys : List Row)
    (hx : xs.all f = true) (hy : ys.all f = true) : (xs ++ ys).all f = true := by
  rw [List.all_append, hx, hy]
  rfl

private def saveTable {α : Type} [ToExpr α] (name : Name) (xs : Array α) : CommandElabM Unit := do
  if h : 0 < xs.size then
    let t := RArray.ofArray xs h
    let value ← liftTermElabM <| t.toExpr (toTypeExpr α) toExpr
    Source.addDef name (mkApp (mkConst ``RArray [0]) (toTypeExpr α)) value
  else throwError "empty liveness lookup table"

private def checkData (name : Name) (f : Term) (rows : List Row) :
    CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun (n : Name) => mkIdent (name ++ n)
  let ref := fun (n : Name) => Source.rootIdent (ns ++ name ++ n)
  let set := ref `getSet
  let block := ref `getBlock
  let allRows := ref `rows
  let pred := ref `predicate
  let verify := ref `verifyGroup
  elabCommand (← `(def $(id `predicate) := valid $block (liveBefore $f) $set))
  elabCommand (← `(def $(id `verifyGroup) (rs : List Row) := rs.all $pred))
  let mut groups := #[]
  let mut proofs := #[]
  let mut rest := rows
  while !rest.isEmpty do
    let xs := rest.take 96
    rest := rest.drop 96
    let group := `data ++ .str .anonymous s!"g{groups.size}"
    let th := `data ++ .str .anonymous s!"v{groups.size}"
    Source.addDef (ns ++ name ++ group) (toTypeExpr (List Row)) (toExpr xs)
    elabCommand (← `(kernel_run $(id th) using array_get_eq : $verify $(ref group) = true))
    groups := groups.push (ref group)
    proofs := proofs.push (ref th)
  let mut tail : Term ← `(([] : List Row))
  let mut pf : Term ← `((rfl : $verify [] = true))
  for i in (List.range groups.size).reverse do
    pf ← `(all_append $pred $(groups[i]!) $tail $(proofs[i]!) $pf)
    tail ← `($(groups[i]!) ++ $tail)
  elabCommand (← `(theorem $(id `dataValid) : $verify $allRows = true := $pf))

private def checkControl (name : Name) (f : XFunction) (rows : List Row) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun (n : Name) => mkIdent (name ++ n)
  let ref := fun (n : Name) => Source.rootIdent (ns ++ name ++ n)
  let n := ref `size
  let block := ref `getBlock
  let last := ref `last
  let allRows := ref `rows
  let piece := ref `runGroup
  elabCommand (← `(def $(id `runGroup) (p : List Row × Work) := p.1.foldlM (consume $n $block) p.2))
  let mut groups := #[]
  let mut states := #[(← `(start $n))]
  let mut proofs := #[]
  let mut w := start f.blocks.size
  let mut rest := rows
  while !rest.isEmpty do
    let xs := rest.take 128
    rest := rest.drop 128
    let some next := xs.foldlM (consume f.blocks.size (fun i => f.blocks[i]?)) w
      | throwError "invalid control trace"
    let group := `control ++ .str .anonymous s!"g{groups.size}"
    let th := `control ++ .str .anonymous s!"v{groups.size}"
    Source.addDef (ns ++ name ++ group) (toTypeExpr (List Row)) (toExpr xs)
    let t : Term ← if rest.isEmpty then pure last else do
      let nm := `control ++ .str .anonymous s!"s{groups.size}"
      liftCoreM <| addDecl <| .defnDecl {
        name := ns ++ name ++ nm, levelParams := [], type := toTypeExpr Work, value := toExpr next, hints := .abbrev, safety := .safe }
      pure (ref nm)
    let prev := states.back!
    elabCommand (← `(kernel_run $(id th) : $piece ($(ref group), $prev) = some $t))
    groups := groups.push (ref group)
    proofs := proofs.push (ref th)
    states := states.push t
    w := next
  let mut tail : Term ← `(([] : List Row))
  let mut pf : Term ← `((rfl : replay $n $block [] $last = some $last))
  for i in (List.range groups.size).reverse do
    pf ← `(LiveTrace.join $n $block $(groups[i]!) $tail $(states[i]!) $(states[i+1]!) $last $(proofs[i]!) $pf)
    tail ← `($(groups[i]!) ++ $tail)
  elabCommand (← `(theorem $(id `controlValid) : replay $n $block $allRows (start $n) = some $last := $pf))

/-- Check a trace of CompCert's liveness solver. The caller supplies the concrete
function and the term naming it, and the term for the proposed liveness output. -/
def verify (name : Name) (function : XFunction) (f expected : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun (n : Name) => mkIdent (name ++ n)
  let ref := fun (n : Name) => Source.rootIdent (ns ++ name ++ n)
  let .ok (sets, rows, out) := propose function | throwError "could not propose a liveness trace"
  let save {α : Type} [ToExpr α] (nm : Name) (v : α) := Source.addDef (ns ++ name ++ nm) (toTypeExpr α) (toExpr v)
  saveTable (ns ++ name ++ `blocks) function.blocks
  saveTable (ns ++ name ++ `sets) sets
  save `size function.blocks.size
  save `rows rows
  save `last out
  let n := ref `size
  let table := ref `blocks
  let last := ref `last
  let rowsTerm := ref `rows
  let block := ref `getBlock
  let set := ref `getSet
  elabCommand (← `(def $(id `getBlock) := LookupTable.read $n $table))
  elabCommand (← `(def $(id `getSet) := RArray.getImpl $(ref `sets)))
  elabCommand (← `(kernel_rfl $(id `blockList) : ($f).blocks.toList = LookupTable.values (RArray.getImpl $table) $n 0))
  elabCommand (← `(theorem $(id `blockEq) : (fun i => ($f).blocks[i]?) = $block :=
    LookupTable.read_eq _ _ _ $(ref `blockList)))
  elabCommand (← `(kernel_rfl $(id `zeroEq) : $set 0 = {}))
  elabCommand (← `(theorem $(id `enough) : ($rowsTerm).length < fuel $f := by decide))
  elabCommand (← `(def $(id `decode) := restored $set $n))
  elabCommand (← `(kernel_run $(id `decoded) : $(ref `decode) $last = $expected))
  elabCommand (← `(theorem $(id `endEq) : materialize $set ($f).blocks.size $last = $expected :=
    (restored_eq _ _ _).trans $(ref `decoded)))
  checkData name f rows
  checkControl name function rows
  elabCommand (← `(theorem $(mkIdent name) : analyzeLiveness $f = .ok $expected :=
    analyze_of_trace $f $set $rowsTerm $last $expected $block $(ref `blockEq) $(ref `zeroEq)
      $(ref `dataValid) $(ref `controlValid) $(ref `enough) $(ref `endEq)))
  logInfo m!"{name} checked {rows.length} worklist steps"

end NautyVerified.Build.LiveCertificate
