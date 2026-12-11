import NautyVerified.Build.ColorWorkState
import NautyVerified.Build.AllocationCertificateData

namespace NautyVerified.Build.ColorWorkSnapshot

open Lean Elab Command CompCert4Lean Allocator ColorWorkState ColorWorkVector

open Std.DTreeMap.Internal

/-- Certified range and balance information for a subtree shared by several checkpoints. -/
structure Tree (α : Type) where
  raw : Impl Nat (fun _ => α)
  lo : Nat
  hi : Nat
  balanced : raw.Balanced
  ordered : raw.Ordered
  bounds : ∀ z ∈ raw.toListModel, lo ≤ z.1 ∧ z.1 ≤ hi

def leaf {α : Type} : Tree α := ⟨.leaf,0,0,.leaf,.nil, by simp⟩

-- Treat an empty subtree as satisfying either side of a range constraint.
private def vacant (t : Tree α) := match t.raw with | .leaf => true | .inner .. => false

private theorem occupied (t : Tree α) {x} (h : x ∈ t.raw.toListModel) : vacant t = false := by
  unfold vacant
  cases ht : t.raw with
  | leaf => simp [ht] at h
  | inner => rfl

private def valid (n lo k hi : Nat) (l r : Tree α) :=
  decide (n = l.raw.size + 1 + r.raw.size) &&
    (l.raw.size + r.raw.size ≤ 1 || (l.raw.size ≤ 3*r.raw.size && r.raw.size ≤ 3*l.raw.size)) &&
    (lo ≤ k && k ≤ hi) &&
    (vacant l || (lo ≤ l.lo && l.hi < k)) && (vacant r || (k < r.lo && r.hi ≤ hi))

private theorem nodeFacts (n lo k hi : Nat) (v : α) (l r : Tree α) (h : valid n lo k hi l r = true) :
    let t := Impl.inner n k v l.raw r.raw
    t.Balanced ∧ t.Ordered ∧ (∀ z ∈ t.toListModel, lo ≤ z.1 ∧ z.1 ≤ hi) := by
  simp only [valid, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨size, bal⟩, lk, kh⟩, hl⟩, hr⟩ := h
  have left {x} (hx : x ∈ l.raw.toListModel) : lo ≤ x.1 ∧ x.1 < k := by
    obtain hv | bounds := hl
    · simp [occupied l hx] at hv
    · have hb := l.bounds _ hx; omega
  have right {x} (hx : x ∈ r.raw.toListModel) : k < x.1 ∧ x.1 ≤ hi := by
    obtain hv | bounds := hr
    · simp [occupied r hx] at hv
    · have hb := r.bounds _ hx; omega
  refine ⟨.inner l.balanced r.balanced bal size, ?_, ?_⟩
  · simp only [Impl.Ordered, Impl.toListModel, List.pairwise_append, List.pairwise_cons]
    refine ⟨l.ordered, ⟨fun x hx => Nat.compare_eq_lt.mpr (right hx).1, r.ordered⟩, ?_⟩
    intro x hx y hy
    apply Nat.compare_eq_lt.mpr
    rcases List.mem_cons.mp hy with rfl | hy
    · exact (left hx).2
    · exact Nat.lt_trans (left hx).2 (right hy).1
  · intro x hx
    simp only [Impl.toListModel, List.mem_append, List.mem_cons] at hx
    rcases hx with hx | rfl | hx
    · have H := left hx; omega
    · exact ⟨lk,kh⟩
    · have H := right hx; omega

-- The raw subtree is available by projection. Proof construction never enters a lookup.
def node (n lo k hi : Nat) (v : α) (l r : Tree α) (h : valid n lo k hi l r = true) : Tree α :=
  let pf := nodeFacts n lo k hi v l r h
  ⟨.inner n k v l.raw r.raw, lo, hi, pf.1, pf.2.1, pf.2.2⟩

def toMap (t : Tree α) : Std.TreeMap Nat α := ⟨⟨t.raw, .wf t.balanced t.ordered⟩⟩
def toSet (t : Tree Unit) : Std.TreeSet Nat := ⟨toMap t⟩


abbrev Cache := Std.HashMap Expr Expr
private abbrev SaveM := StateT Cache CommandElabM

-- Keep a single copy of a subtree or a field shared by multiple checkpoints.
private def intern (ns : Name) (type value : Expr) : SaveM Expr := do
  if let some ref := (← get)[value]? then return ref
  let name := ns ++ .str `data s!"v{(← get).size}"
  liftCoreM <| addDecl <| .defnDecl {
    name, levelParams := [], type, value, hints := .abbrev, safety := .safe }
  let ref := mkConst name
  modify (·.insert value ref)
  return ref

private def checked : Expr := mkApp2 (mkConst ``_root_.Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

private def encodeTree {α : Type} [ToExpr α] (ns : Name) (vcode : α → SaveM Expr)
    (raw : Impl Nat (fun _ => α)) : SaveM Expr := do
  let ty := toTypeExpr α
  let tree := mkApp (mkConst ``Tree) ty
  let rec go (t : Impl Nat (fun _ => α)) (depth : Nat) : SaveM (Nat × Nat × Expr) := do
    match t with
    | .leaf => return (0, 0, mkApp (mkConst ``leaf) ty)
    | .inner n k v l r =>
      let (minL, _, left) ← go l (depth+1)
      let (_, maxR, right) ← go r (depth+1)
      let minKey := if l.size == 0 then k else minL
      let maxKey := if r.size == 0 then k else maxR
      let val ← vcode v
      let raw := mkAppN (mkConst ``node) #[ty, toExpr n, toExpr minKey, toExpr k, toExpr maxKey,
        val, left, right, checked]
      let out ← if depth % 3 == 0 then intern ns tree raw else pure raw
      return (minKey, maxKey, out)
  return (← go raw 0).2.2

private abbrev Map (α : Type) := Std.TreeMap Nat α

private def encodeSet (ns : Name) (s : IndexSet) : SaveM Expr := do
  let t ← encodeTree ns (fun _ : Unit => pure (toExpr ())) s.inner.inner.inner
  intern ns (toTypeExpr IndexSet) (mkApp (mkConst ``toSet) t)

private def encodeMap {α : Type} [ToExpr α] (ns : Name) (vcode : α → SaveM Expr) (m : Std.TreeMap Nat α) : SaveM Expr := do
  let ty := toTypeExpr α
  let packed ← encodeTree ns vcode m.inner.inner
  intern ns (mkApp (mkConst ``Map) ty) (mkApp2 (mkConst ``toMap) ty packed)

def updated (v : Vec α) (changes : Std.TreeMap Nat α) : Vec α :=
  { v with updates := changes }

private def vector {α : Type} [ToExpr α] (ns : Name) (original : Expr) (v : Vec α) (vcode : α → SaveM Expr) : SaveM Expr := do
  let value := mkApp3 (mkConst ``updated) (toTypeExpr α) original (← encodeMap ns vcode v.updates)
  intern ns (mkApp (mkConst ``Vec) (toTypeExpr α)) value

private def saveState [ToExpr SpillCost] (ns : Name) (initial : Expr) (s : ColorWorkState.State) : SaveM Expr := do
  let set := encodeSet ns
  let base := mkApp (mkConst ``State.graph) initial
  let component := fun field => mkApp (mkConst field) initial
  let graph := fun field => mkApp (mkConst field) base
  let g ← intern ns (mkConst ``Graph) (mkApp4 (mkConst ``Graph.mk)
    (← vector ns (graph ``Graph.adj) s.graph.adj set) (← vector ns (graph ``Graph.pref) s.graph.pref set)
    (← vector ns (graph ``Graph.cost) s.graph.cost (pure ∘ toExpr)) (← set s.graph.present))
  let q ← intern ns (mkConst ``ColorWorkQueues.Queues) (mkApp3 (mkConst ``ColorWorkQueues.Queues.mk)
    (← set s.queues.simplify) (← set s.queues.freeze) (← set s.queues.spill))
  let stack ← intern ns (toTypeExpr (List Nat)) (toExpr s.stack)
  return mkAppN (mkConst ``ColorWorkState.State.mk) #[g, ← vector ns (component ``State.parents) s.parents (pure ∘ toExpr),
    ← set s.active, q, ← vector ns (component ``State.nodeMoves) s.nodeMoves set, ← set s.workMoves,
    ← set s.activeMoves, stack, toExpr s.coalesced, ← vector ns (component ``State.degrees) s.degrees (pure ∘ toExpr)]

/-- Save an exact checkpoint while reusing map, vector and field declarations from this window. -/
def save (ns : Name) (name : Name) (original : Expr) (s : ColorWorkState.State) (cache : Cache) :
    CommandElabM Cache := do
  let (value, cache) ← (saveState ns original s).run cache
  liftCoreM <| addDecl <| .defnDecl {
    name, type := mkConst ``ColorWorkState.State, value,
    levelParams := [], hints := .abbrev, safety := .safe }
  return cache

end NautyVerified.Build.ColorWorkSnapshot
