import NautyVerified.Build.AllocationRounds
import NautyVerified.Build.LiveCertificate
import NautyVerified.Build.GraphCertificate
import NautyVerified.Build.ColoringResult
import NautyVerified.Build.AssignCertificate
import NautyVerified.Build.SparseWorklistCertificate

namespace NautyVerified.Build.SparseColorCertificate

open Lean Elab Command CompCert4Lean Allocator

private def work (p : XFunction × ColoringState) :=
  colorWorklists .empty p.1 (RefineAllocation.colorFuel p.1 p.2) p.2
theorem color_of_liveness (f : XFunction) (l : Liveness) (c : Coloring)
    (hl : analyzeLiveness f = .ok l) (hc : findColoring config .empty f l = .ok c) :
    AllocationRounds.color f = .ok c := by
  simp only [AllocationRounds.color, hl, bind, Except.bind, hc]

private theorem color_eq (f : XFunction) (l : Liveness) (g : Interference)
    (s : ColoringState) (c : Coloring) (hl : analyzeLiveness f = .ok l)
    (hg : buildInterference config f l = g)
    (hw : let i := initialColoring .empty f g
          colorWorklists .empty f (RefineAllocation.colorFuel f i) i = .ok s)
    (ha : assignColors .empty f s = .ok c) : AllocationRounds.color f = .ok c :=
  color_of_liveness _ _ _ hl (RefineAllocation.coloring_of_passes _ _ _ _ _ hg hw ha)

/-- Replay liveness and graph construction independently for a concrete allocation round. -/
def verify (name : Name) (f : XFunction) (fn colors : Term) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  let id := fun k => mkIdent (name ++ k)
  let ref := fun k => Source.rootIdent (ns ++ name ++ k)
  let save {α : Type} [ToExpr α] (k : Name) (x : α) := Source.addDef (ns ++ name ++ k) (toTypeExpr α) (toExpr x)
  let .ok live := analyzeLiveness f | throwError "{name}: liveness failed"
  let graph := buildInterference config f live
  save `live live
  save `graph graph
  let l := ref `live
  let g := ref `graph
  let last := ref `terminal
  LiveCertificate.verify (name ++ `liveness) f fn l
  GraphCertificate.verify (name ++ `interference) config f live (← `(config)) fn l g
  let init ← SparseColorStart.verify ⟨name ++ `initialization, ns⟩ f graph fn g
  let .ok s := work (f, init.state.toState init.layout) | throwError "{name}: coloring exhausted its fuel"
  save `terminal s
  elabCommand (← `(abbrev $(id `initial) := $(init.output.ref `state)))
  elabCommand (← `(theorem $(id `startEq) : initialColoring .empty $fn $g = $(ref `initial) := $(init.output.ref `correct)))
  SparseWorklistCertificate.verify (name ++ `workEq) f init fn g last
  if s.stack.isEmpty then
    elabCommand (← `(def $(id `assign) (p : XFunction × ColoringState) := assignColors .empty p.1 p.2))
    elabCommand (← `(kernel_run $(id `assignEq) using array_get_eq, array_fold_eq, array_for_eq :
      $(ref `assign) ($fn,$last) = .ok $colors))
  else
    AssignCertificate.verify (name ++ `assignEq) f s fn last colors
  elabCommand (← `(theorem $(mkIdent name) : AllocationRounds.color $fn = .ok $colors :=
    color_eq _ _ _ _ _ $(ref `liveness) $(ref `interference) $(ref `workEq) $(ref `assignEq)))

end NautyVerified.Build.SparseColorCertificate
