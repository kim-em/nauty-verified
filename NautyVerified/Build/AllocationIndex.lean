import Lean
import CompCert4Lean.Allocator.SplitRanges
import Std.Data.DTreeMap.Internal.Ordered

namespace NautyVerified.Build.AllocationIndex
open Lean Std.DTreeMap.Internal
inductive Tree (α : Type) where
  | leaf
  | node (size key : Nat) (value : α) (left right : Tree α)
  deriving ToExpr

def pack {α : Type} : Impl Nat (fun _ => α) → Tree α
  | .leaf => .leaf
  | .inner size key value l r => .node size key value (pack l) (pack r)

def Tree.impl {α : Type} : Tree α → Impl Nat (fun _ => α)
  | .leaf => .leaf
  | .node size key value l r => .inner size key value l.impl r.impl

def balanced {α : Type} : (t : Tree α) → Decidable t.impl.Balanced
  | .leaf => .isTrue .leaf
  | .node _ _ _ l r =>
    letI := balanced l
    letI := balanced r
    letI : Decidable (Impl.BalancedAtRoot l.impl.size r.impl.size) :=
      inferInstanceAs (Decidable (_ ∨ _ ∧ _))
    decidable_of_iff _ Impl.balanced_inner_iff.symm

-- A strict order is transitive, so checking adjacent keys suffices.
private def increasing {α : Type} (key : α → Nat) : List α → Bool
  | x :: y :: rest => decide (key x < key y) && increasing key (y :: rest)
  | _ => true

private theorem sorted_of_increasing {α : Type} (key : α → Nat) (xs : List α)
    (h : increasing key xs = true) : xs.Pairwise (fun x y => key x < key y) := by
  induction xs with
  | nil => exact .nil
  | cons x rest ih =>
    cases rest with
    | nil => simp
    | cons y ys =>
      obtain ⟨hxy, hys⟩ := Bool.and_eq_true_iff.mp h
      have xy := of_decide_eq_true hxy
      have tail := ih hys
      apply List.pairwise_cons.mpr
      refine ⟨?_, tail⟩
      intro z hz
      rcases List.mem_cons.mp hz with rfl | hz
      · exact xy
      · exact Nat.lt_trans xy ((List.pairwise_cons.mp tail).1 z hz)

private def valid {α : Type} (t : Tree α) : Bool :=
  letI := balanced t
  decide t.impl.Balanced && increasing (fun x => x.1) t.impl.toListModel

-- The proof is erased. Looking up a key in a saved map only traverses its tree.
def asMap {α : Type} (t : Tree α) (h : valid t = true) : Std.TreeMap Nat α := by
  unfold valid at h
  letI := balanced t
  obtain ⟨hb, ho⟩ := Bool.and_eq_true_iff.mp h
  have ordered := sorted_of_increasing _ _ ho
  exact ⟨⟨t.impl, .wf (of_decide_eq_true hb) (ordered.imp (fun h => Nat.compare_eq_lt.mpr h))⟩⟩

def asSet (t : Tree Unit) (h : valid t = true) : Std.TreeSet Nat := ⟨asMap t h⟩

private def checked : Expr := mkApp2 (mkConst ``Eq.refl [.succ .zero]) (mkConst ``Bool) (mkConst ``Bool.true)

instance : ToExpr CompCert4Lean.Allocator.IndexMap where
  toTypeExpr := mkConst ``CompCert4Lean.Allocator.IndexMap
  toExpr m := mkApp3 (mkConst ``asMap) (mkConst ``Nat) (toExpr (pack m.inner.inner)) checked

instance : ToExpr CompCert4Lean.Allocator.IndexSet where
  toTypeExpr := mkConst ``CompCert4Lean.Allocator.IndexSet
  toExpr m := mkApp2 (mkConst ``asSet) (toExpr (pack m.inner.inner.inner)) checked

end NautyVerified.Build.AllocationIndex
