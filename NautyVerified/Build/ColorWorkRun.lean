import CompCert4Lean.Allocator.Coloring

namespace NautyVerified.Build.ColorWorkRun

open CompCert4Lean Allocator

/-- The four worklist choices, in the order the allocator tests them. -/
inductive Choice where
  | remove (index : Nat)
  | coalesce (move : Nat)
  | freeze (index : Nat)
  | spill (index : Nat)
  | done
  deriving BEq

def choose (f : XFunction) (s : ColoringState) : Choice :=
  if let some i := s.simplify.min? then .remove i
  else if let some m := s.workMoves.min? then .coalesce m
  else if let some i := s.freeze.min? then .freeze i
  else if let some first := s.spill.min? then
    .spill (s.spill.foldl (fun best i => if cheaperSpill f s i best then i else best) first)
  else .done

def advance (c : AllocationContext) (f : XFunction) (s : ColoringState) : Choice → ColoringState
  | .remove i => removeNode c f i s
  | .coalesce m => coalesceMove c f m s
  | .freeze i => freezeMoves c f i s
  | .spill i => removeNode c f i (freezeMoves c f i s)
  | .done => s

theorem unfold_run (c : AllocationContext) (f : XFunction) (s : ColoringState) (fuel : Nat) :
    colorWorklists c f (fuel+1) s =
      match choose f s with
      | .done => .ok s
      | q => colorWorklists c f fuel (advance c f s q) := by
  cases hs : s.simplify.min? with
  | some i => simp [colorWorklists, choose, hs, advance]
  | none =>
    cases hm : s.workMoves.min? with
    | some i => simp [colorWorklists, choose, hs, hm, advance]
    | none =>
      cases hf : s.freeze.min? with
      | some i => simp [colorWorklists, choose, hs, hm, hf, advance]
      | none =>
        cases he : s.spill.min? <;> simp [colorWorklists, choose, hs, hm, hf, he, advance, pure, Except.pure]

theorem prepend (c : AllocationContext) (f : XFunction) (s t z : ColoringState) (fuel : Nat)
    (q : Choice) (ch : choose f s = q) (hn : q ≠ .done) (ha : advance c f s q = t)
    (tail : colorWorklists c f fuel t = .ok z) :
    colorWorklists c f (fuel+1) s = .ok z := by
  rw [unfold_run, ch]
  subst t
  cases q <;> first | exact tail | contradiction

theorem finished (c : AllocationContext) (f : XFunction) (s : ColoringState) (fuel : Nat)
    (h : choose f s = .done) : colorWorklists c f (fuel+1) s = .ok s := by
  rw [unfold_run, h]

end NautyVerified.Build.ColorWorkRun
