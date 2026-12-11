import NautyVerified.Build.GraphWalk
import NautyVerified.Build.KernelArrays
import NautyVerified.Build.AllocationIndex
import NautyVerified.Build.LookupTable

namespace NautyVerified.Build.GraphCertificate

open Lean Elab Command CompCert4Lean Allocator Lib.Maps GraphStore GraphWalk

-- Array.ofFn pushes one row at a time; its underlying list copies every prefix
-- in the kernel. Materialize the Patricia trie with a single list traversal.
private def listRows {α} (d : α) (n : Nat) (t : PTree.tree α) : Array α :=
  (LookupTable.values (read d t) n 0).toArray

theorem rows_eq : @rows = @listRows := by
  funext α d n t
  apply Array.ext_getElem?
  intro i
  simp [rows, listRows, Array.getElem?_ofFn, LookupTable.values_get]

/-- The tuple is the single closed input consumed by `kernel_run`. -/
def group : Config.CompilerConfig × XFunction × Liveness × Nat × Nat × Store → Store
  | (cfg, f, l, start, count, s) =>
    (List.range' start count).foldl (block operations cfg f l) s

def result : XFunction × Liveness × Store → Interference
  | (f, l, s) => decode f.variables.size (operations.destroyed X86.Machregs.destroyed_at_function_entry
      (l.before[f.entry]?.getD {}) s)

theorem join (cfg : Config.CompilerConfig) (f : XFunction) (l : Liveness)
    (i n : Nat) (a b : Store) (first : group (cfg, f, l, 0, i, {}) = a)
    (next : group (cfg, f, l, i, n, a) = b) : group (cfg, f, l, 0, i+n, {}) = b := by
  simp only [group] at *
  rw [← List.range'_append_1, List.foldl_append, first, Nat.zero_add, next]

theorem complete (cfg : Config.CompilerConfig) (f : XFunction) (l : Liveness) (s : Store) (g : Interference)
    (h : group (cfg, f, l, 0, f.blocks.size, {}) = s)
    (e : result (f, l, s) = g) : buildInterference cfg f l = g := by
  rw [run_eq, finish]
  change result (f, l, group (cfg, f, l, 0, f.blocks.size, {})) = g
  rw [h, e]

-- Share repeated subtrees between checkpoints. The table only proposes constructor
-- terms. The kernel checks each declaration and each transition between stores.
private abbrev Cache := Std.HashMap Expr Expr
private abbrev SaveM := StateT Cache CommandElabM

private def share (ns : Name) (ty e : Expr) : SaveM Expr := do
  if let some ref := (← get).get? e then return ref
  let name := ns ++ .str `data s!"v{(← get).size}"
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type := ty, value := e, hints := .abbrev, safety := .safe }
  let ref := mkConst name
  modify (·.insert e ref)
  return ref

private def encodeTree {α : Type} [ToExpr α] (ns : Name) (tree : PTree.tree α) : SaveM Expr := do
  let ty := toTypeExpr α
  match tree with
  | .Empty => return mkApp (mkConst ``PTree.tree.Empty) ty
  | .Nodes t => return mkApp2 (mkConst ``PTree.tree.Nodes) ty (← node 0 t)
where
  node (depth : Nat) (t : PTree.tree' α) : SaveM Expr := do
    let ty := toTypeExpr α
    let mk (name : Name) (args : Array Expr) := mkAppN (mkApp (mkConst name) ty) args
    let val (x : α) := share ns ty (toExpr x)
    let d := depth + 1
    let e ← match t with
      | .Node001 r => pure <| mk ``PTree.tree'.Node001 #[← node d r]
      | .Node010 v => pure <| mk ``PTree.tree'.Node010 #[← val v]
      | .Node011 v r => pure <| mk ``PTree.tree'.Node011 #[← val v, ← node d r]
      | .Node100 l => pure <| mk ``PTree.tree'.Node100 #[← node d l]
      | .Node101 l r => pure <| mk ``PTree.tree'.Node101 #[← node d l, ← node d r]
      | .Node110 l v => pure <| mk ``PTree.tree'.Node110 #[← node d l, ← val v]
      | .Node111 l v r => pure <| mk ``PTree.tree'.Node111 #[← node d l, ← val v, ← node d r]
    if depth % 4 == 0 then share ns (mkApp (mkConst ``PTree.tree') ty) e else pure e

private def encode [ToExpr SpillCost] (ns : Name) (s : Store) : SaveM Expr := do
  return mkApp4 (mkConst ``Store.mk) (← encodeTree ns s.adjacency) (← encodeTree ns s.preferences)
    (← encodeTree ns s.costs) (← share ns (toTypeExpr IndexSet) (toExpr s.present))

def verify [ToExpr SpillCost] (name : Name) (cfg : Config.CompilerConfig) (function : XFunction)
    (live : Liveness) (cfgTerm f l expected : Term) :
    CommandElabM Unit := do
  let ns := (← getCurrNamespace) ++ name
  let mut cache : Cache := {}
  let mut state : Store := {}
  let mut offset := 0
  let mut prev : Term ← `(({} : Store))
  let mut total : Term ← `((rfl : group ($cfgTerm, $f, $l, 0, 0, {}) = {}))
  while offset < function.blocks.size do
    let n := min 32 (function.blocks.size - offset)
    let next := group (cfg, function, live, offset, n, state)
    let (expr, updated) ← (encode ns next).run cache
    cache := updated
    let label := ns ++ .str `states s!"s{offset+n}"
    liftCoreM <| addDecl <| .defnDecl {
      name := label, levelParams := [], type := mkConst ``Store, value := expr, hints := .abbrev, safety := .safe }
    let nextTerm := Source.rootIdent label
    let checked := name ++ .str `steps s!"s{offset}"
    elabCommand (← `(kernel_run $(mkIdent checked) using array_get_eq :
      group ($cfgTerm, $f, $l, $(quote offset), $(quote n), $prev) = $nextTerm))
    let proof := Source.rootIdent ((← getCurrNamespace) ++ checked)
    total ← `(join $cfgTerm $f $l $(quote offset) $(quote n) $prev $nextTerm $total $proof)
    state := next
    prev := nextTerm
    offset := offset + n
  let chk := name ++ `decoded
  elabCommand (← `(kernel_run $(mkIdent chk) using rows_eq, array_get_eq : result ($f, $l, $prev) = $expected))
  let dec := Source.rootIdent ((← getCurrNamespace) ++ chk)
  elabCommand (← `(theorem $(mkIdent name) : buildInterference $cfgTerm $f $l = $expected :=
    complete $cfgTerm $f $l $prev $expected $total $dec))
  logInfo m!"{name} checked {offset} blocks"

end NautyVerified.Build.GraphCertificate
