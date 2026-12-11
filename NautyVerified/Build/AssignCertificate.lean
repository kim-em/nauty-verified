import NautyVerified.Build.AssignTable
import NautyVerified.Build.AssignSort
import NautyVerified.Build.AllocationXTL
import NautyVerified.Build.AllocationCertificateData

namespace NautyVerified.Build.AssignCertificate

open Lean Meta Elab Command CompCert4Lean Allocator Backend.Locations AssignColors

private instance : ToExpr Changes where
  toTypeExpr := mkConst ``Changes
  toExpr m :=
    let checked := mkApp2 (mkConst ``_root_.Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)
    mkApp3 (mkConst ``AllocationIndex.asMap) (toTypeExpr loc)
      (toExpr (AllocationIndex.pack m.inner.inner)) checked

structure Inputs where
  vs : Nat → Option Variable
  adj : Nat → Option IndexSet
  prefs : Nat → Option IndexSet
  costs : Nat → Option SpillCost
  root : Nat → Nat
  size : Nat

def Inputs.base (d : Inputs) (i : Nat) := (d.vs i).map Variable.fixed
def Inputs.info (d : Inputs) := facts d.vs d.adj d.prefs d.costs

private def choose (d : Inputs) := replayPick .empty d.info d.root d.base d.size

private def checkGroup (p : Inputs × List Nat × PartialColors) := p.2.1.foldlM (choose p.1) p.2.2

private def decode (p : Inputs × PartialColors) : Slots :=
  (recover p.1.base p.1.size p.2.1, p.2.2)

private def gather (p : Inputs × IndexSet × (Nat → Option (Option loc))) :=
  (List.range p.1.size).mapM (retrieve .empty p.1.vs p.2.1 p.1.root p.2.2)

private theorem join (d : Inputs) (xs ys : List Nat) (a b z : PartialColors)
    (head : checkGroup (d,xs,a) = .ok b) (tail : ys.foldlM (choose d) b = .ok z) :
    (xs ++ ys).foldlM (choose d) a = .ok z := by
  rw [List.foldlM_append]
  change (xs.foldlM (choose d) a >>= _) = _
  change xs.foldlM (choose d) a = .ok b at head
  rw [head]
  exact tail

-- Table equality is checked at all indices, including out-of-bounds reads.
private def emitTable {α : Type} [ToExpr α] (name : Name) (a : Array α) (orig : Term) :
    CommandElabM Unit := do
  let ns ← getCurrNamespace
  let ref := fun n => Source.rootIdent (ns ++ name ++ n)
  if h : 0 < a.size then
    let t := RArray.ofArray a h
    let v ← liftTermElabM <| t.toExpr (toTypeExpr α) toExpr
    liftCoreM <| addDecl <| .defnDecl {
      name := ns ++ name ++ `tree, levelParams := [],
      type := mkApp (mkConst ``RArray [0]) (toTypeExpr α), value := v, hints := .abbrev, safety := .safe }
  else throwError "expected nonempty array in the color-assignment trace"
  let n := quote a.size
  let table := ref `tree
  elabCommand (← `(kernel_rfl $(mkIdent (name ++ `valuesEq)) :
    ($orig).toList = LookupTable.values (RArray.getImpl $table) $n 0))
  elabCommand (← `(noncomputable def $(mkIdent name) := LookupTable.read $n $table))
  let getter := Source.rootIdent (ns ++ name)
  elabCommand (← `(theorem $(mkIdent (name ++ `eq)) : (fun i => ($orig)[i]?) = $getter :=
    LookupTable.read_eq _ _ _ $(ref `valuesEq)))

private def checkStack (name : Name) (f : XFunction) (s : ColoringState) (state : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let ref := fun n => Source.rootIdent (ns ++ name ++ n)
  let id := fun n => mkIdent (name ++ n)
  let d := ref `inputs
  let base := (initial f).1
  let apply := applyPatch .empty f s (fun i => base[i]?) base.size
  let mut todo := s.stack
  let mut st := startPatches
  let mut states := #[(← `(startPatches))]
  let mut proofs := #[]
  let mut groups := #[]
  while !todo.isEmpty do
    let xs := todo.take 24
    todo := todo.drop 24
    let .ok next := xs.foldlM apply st
      | throwError "color assignment failed"
    let k := proofs.size
    let group := `groups ++ .str .anonymous s!"g{k}"
    let proof := `groups ++ .str .anonymous s!"p{k}"
    let dest := if todo.isEmpty then `last else `groups ++ .str .anonymous s!"s{k}"
    Source.addDef (ns ++ name ++ group) (toTypeExpr (List Nat)) (toExpr xs)
    liftCoreM <| addDecl <| .defnDecl {
      name := ns ++ name ++ dest, levelParams := [], type := toTypeExpr PartialColors,
      value := toExpr next, hints := .abbrev, safety := .safe }
    let r := ref dest
    let prev := states.back!
    elabCommand (← `(kernel_run $(id proof) using sort_eq, array_get_eq, array_set_eq, array_fold_eq, array_for_eq :
      checkGroup ($d, $(ref group), $prev) = .ok $r))
    states := states.push r
    proofs := proofs.push (ref proof)
    groups := groups.push (ref group)
    st := next
  let last := ref `last
  let mut tail : Term ← `(([] : List Nat))
  let mut pf : Term ← `((rfl : List.foldlM (choose $d) $last [] = .ok $last))
  for i in (List.range groups.size).reverse do
    pf ← `(join $d $(groups[i]!) $tail $(states[i]!) $(states[i+1]!) $last $(proofs[i]!) $pf)
    tail ← `($(groups[i]!) ++ $tail)
  elabCommand (← `(theorem $(id `picked) : ($state).stack.foldlM (choose $d) startPatches = .ok $last := $pf))

/-- Check each production location choice and collect the locations for all variables. -/
def verify (name : Name) (f : XFunction) (s : ColoringState) (func state colors : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun n => mkIdent (name ++ n)
  let ref := fun n => Source.rootIdent (ns ++ name ++ n)
  emitTable (name ++ `vs) f.variables (← `(($func).variables))
  emitTable (name ++ `adj) s.graph.adjacency (← `(($state).graph.adjacency))
  emitTable (name ++ `prefs) s.graph.preferences (← `(($state).graph.preferences))
  emitTable (name ++ `costs) s.graph.costs (← `(($state).graph.costs))
  emitTable (name ++ `ps) s.parents (← `(($state).parents))
  let n := quote f.variables.size
  elabCommand (← `(kernel_rfl $(id `nvars) : ($func).variables.size = $n))
  elabCommand (← `(theorem $(id `nv) : (initial $func).1.size = $n :=
    (initial_size _).trans $(ref `nvars)))
  elabCommand (← `(kernel_rfl $(id `np) : ($state).parents.size = $(quote s.parents.size)))
  elabCommand (← `(noncomputable def $(id `roots) := AllocationXTL.root $(ref `ps) $(quote s.parents.size)))
  elabCommand (← `(theorem $(id `rootEq) : rangeRoot ($state).parents = $(ref `roots) :=
    AllocationXTL.root_eq _ _ _ $(ref (`ps ++ `eq)) $(ref `np)))
  let d := ref `inputs
  elabCommand (← `(noncomputable def $(id `inputs) : Inputs :=
    ⟨$(ref `vs), $(ref `adj), $(ref `prefs), $(ref `costs), $(ref `roots), $n⟩))
  let .ok mid := s.stack.foldlM (step (pick .empty f s)) (initial f) | throwError "color assignment failed"
  Source.addDef (ns ++ name ++ `middle) (toTypeExpr Slots) (toExpr mid)
  let middle := ref `middle
  emitTable (name ++ `assigned) mid.1 (← `(($middle).1))
  checkStack name f s state
  let last := ref `last
  elabCommand (← `(kernel_run $(id `decoded) : decode ($d,$last) = $middle))
  elabCommand (← `(kernel_run $(id `gathered) using array_get_eq, array_fold_eq :
    gather ($d, ($state).graph.present, $(ref `assigned)) = .ok ($colors).locations.toList))
  elabCommand (← `(kernel_rfl $(id `countEq) : ($state).coalesced = ($colors).coalesced))
  elabCommand (← `(theorem $(mkIdent name) : assignColors .empty $func $state = .ok $colors :=
    of_loops .empty $func $state $middle $colors
      (pick_of_replay .empty $func $state ($d).base $n $last $middle ($d).root ($d).info
        (base_read _ _ $(ref (`vs ++ `eq))) $(ref `nv) $(ref `rootEq)
        (facts_eq _ _ _ _ _ _ $(ref (`vs ++ `eq)) $(ref (`adj ++ `eq)) $(ref (`prefs ++ `eq)) $(ref (`costs ++ `eq)))
        $(ref `picked) $(ref `decoded))
      (of_gather .empty $func $state $middle _ ($d).vs ($d).root $(ref `assigned)
        $(ref (`vs ++ `eq)) $(ref `rootEq) $(ref (`assigned ++ `eq)) $(ref `gathered))
      $(ref `countEq)))

end NautyVerified.Build.AssignCertificate
