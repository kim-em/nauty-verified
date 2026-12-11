import CompCert4Lean.Allocator.SplitRanges
import Std.Data.HashMap.Lemmas
import Std.Data.TreeMap.Lemmas
namespace NautyVerified.Build.AllocationRanges
open CompCert4Lean Allocator Backend Lib.Maps
private abbrev HMap := Std.HashMap Nat Nat
private abbrev TMap := Std.TreeMap Nat Nat
private def agree (h : HMap) (t : TMap) : Prop :=
  h.size = t.size ∧ ∀ k : Nat, h[k]? = t[k]?

private theorem agree_insert {h : HMap} {t : TMap} (ok : agree h t) (k : Nat) :
    agree (h.insert k h.size) (t.insert k t.size) := by
  obtain ⟨hs, hv⟩ := ok
  constructor
  · simp only [Std.HashMap.size_insert, Std.TreeMap.size_insert, hs,
      ← Std.HashMap.contains_iff_mem, Std.HashMap.contains_eq_isSome_getElem?,
      Std.TreeMap.contains_eq_isSome_getElem?, hv]
  · intro q
    simp only [Std.HashMap.getElem?_insert, Std.TreeMap.getElem?_insert, beq_iff_eq,
      Std.compare_eq_iff_eq, hs, hv]

private theorem agree_fold (xs : List (RTL.node × RTL.instruction)) (h : HMap) (t : TMap)
    (ok : agree h t) : agree
      (xs.foldl (fun (m : HMap) p => m.insert (regKey p.1) m.size) h)
      (xs.foldl (fun (m : TMap) p => m.insert (regKey p.1) m.size) t) := by
  induction xs generalizing h t with
  | nil => exact ok
  | cons x xs ih => exact ih _ _ (agree_insert ok _)

theorem lookup_indices (xs : Array (RTL.node × RTL.instruction)) (k : Nat) :
    (xs.foldl (fun (m : HMap) p => m.insert (regKey p.1) m.size) {})[k]? =
    (xs.foldl (fun (m : TMap) p => m.insert (regKey p.1) m.size) {})[k]? := by
  simp only [← Array.foldl_toList]
  exact (agree_fold _ _ _ ⟨rfl, by simp⟩).2 k

def treeLookup (source : RTL.function) (k : Nat) :=
  let m : Std.TreeMap Nat Nat := (PTree.elements source.fn_code).toArray.foldl
    (fun m p => m.insert (regKey p.1) m.size) {}
  m[k]?

def enumerateRanges (source : RTL.function) (types : RTLtyping.regenv) (lookup : Nat → Option Nat)
    : Except String RangeState := do
  let instructions := (PTree.elements source.fn_code).toArray
  let initialVariables := X86.Machregs.all_mregs.toArray.map fun register =>
    { type := X86.Machregs.mreg_type register
      fixed := some (.R register) : Variable }
  let mut state : RangeState :=
    { variables := initialVariables
      parents := (List.range initialVariables.size).toArray }
  for (_, instruction) in instructions do
    let (uses, nextState) := addRanges types (RTL.instr_uses instruction) state
    let (definitions, nextState) :=
      addRanges types (RTL.instr_defs instruction).toList nextState
    let successors ← (RTL.successors_instr instruction).mapM fun successor =>
      match lookup (regKey successor) with
      | some index => pure index
      | none => throw "RTL successor has no instruction"
    state := { nextState with entries := nextState.entries.push {
      before := uses, uses, definitions, successors } }
  return state

def emptyRanges : RangeState :=
  let initialVariables := X86.Machregs.all_mregs.toArray.map fun register =>
    { type := X86.Machregs.mreg_type register
      fixed := some (.R register) : Variable }
  { variables := initialVariables
    parents := (List.range initialVariables.size).toArray }

def extend (types : RTLtyping.regenv) (lookup : Nat → Option Nat) (state : RangeState)
    (pair : RTL.node × RTL.instruction) : Except String RangeState := do
  let instruction := pair.2
  let (uses, nextState) := addRanges types (RTL.instr_uses instruction) state
  let (definitions, nextState) :=
    addRanges types (RTL.instr_defs instruction).toList nextState
  let successors ← (RTL.successors_instr instruction).mapM fun successor =>
    match lookup (regKey successor) with
    | some index => pure index
    | none => throw "RTL successor has no instruction"
  return { nextState with entries := nextState.entries.push {
    before := uses, uses, definitions, successors } }

theorem enumerate_fold (f : RTL.function) (types : RTLtyping.regenv) (lookup : Nat → Option Nat) :
    enumerateRanges f types lookup =
      (PTree.elements f.fn_code).foldlM (extend types lookup) emptyRanges := by
  unfold enumerateRanges
  simp only [List.forIn_toArray, bind_pure_comp, List.forIn_yield_eq_foldlM, bind_pure]
  rfl

def addPredecessors (initial : RangeState) : Except String RangeState := do
  let mut state := initial
  for index in [:state.entries.size] do
    for successor in (state.entries[index]?.getD {}).successors do
      let next := state.entries[successor]?.getD {}
      let updated := { next with predecessors := index :: next.predecessors }
      state := { state with entries := state.entries.set! successor updated }
  return state

def linkPredecessors (initial : RangeState) (index : Nat) : Except String RangeState := do
  let mut state := initial
  for successor in (initial.entries[index]?.getD {}).successors do
    let next := state.entries[successor]?.getD {}
    let updated := { next with predecessors := index :: next.predecessors }
    state := { state with entries := state.entries.set! successor updated }
  return state

theorem predecessor_fold (s : RangeState) : addPredecessors s =
    (List.range s.entries.size).foldlM linkPredecessors s := by
  unfold addPredecessors
  simp only [Std.Legacy.Range.forIn_eq_forIn_range', bind_pure_comp, List.forIn_yield_eq_foldlM, bind_pure]
  unfold linkPredecessors
  simp [Std.Legacy.Range.size, List.range_eq_range']

def initialRanges (source : RTL.function) (types : RTLtyping.regenv) (lookup : Nat → Option Nat) := do
  let state ← enumerateRanges source types lookup
  addPredecessors state

def solveRanges (state : RangeState) : Except String RangeState :=
  let worklist := (List.range state.entries.size).reverse
  let fuel := (state.entries.size + 1) * (state.entries.size + 1) * (state.variables.size + 1)
  splitFixpoint fuel worklist (setOfList worklist) state

def finishRanges (source : RTL.function) (types : RTLtyping.regenv) (lookup : Nat → Option Nat)
    (state : RangeState) : Except String (RangeState × IndexMap × Array (RTL.node × RTL.instruction)) := do
  let some entry := lookup (regKey source.fn_entrypoint) | throw "RTL entry point has no instruction"
  let (parameters, nextState) := addRanges types source.fn_params state
  let (_, nextState) := mergeRanges parameters (state.entries[entry]?.getD {}).before nextState
  return (nextState, parameters, (PTree.elements source.fn_code).toArray)

private def splitUsing (source : RTL.function) (types : RTLtyping.regenv) (lookup : Nat → Option Nat) := do
  let state ← initialRanges source types lookup
  let solved ← solveRanges state
  finishRanges source types lookup solved

theorem split_eq (source : RTL.function) (types : RTLtyping.regenv) :
    splitLiveRanges source types = (do
      let initial ← initialRanges source types (treeLookup source)
      let solved ← solveRanges initial
      finishRanges source types (treeLookup source) solved) := by
  let xs := (PTree.elements source.fn_code).toArray
  let index : Std.HashMap Nat Nat := xs.foldl (fun m p => m.insert (regKey p.1) m.size) {}
  calc
    _ = splitUsing source types (fun k => index[k]?) := by
      simp only [splitUsing, initialRanges, enumerateRanges, addPredecessors, solveRanges, finishRanges, bind_assoc, pure_bind]
      rfl
    _ = _ := congrArg (splitUsing source types) (funext (lookup_indices xs))

structure Work where
  pending : List Nat
  queued : IndexSet
  ranges : RangeState

def start (s : RangeState) : Work :=
  let nodes := (List.range s.entries.size).reverse
  ⟨nodes, setOfList nodes, s⟩

-- One production worklist transition, exposed so a proof can stop at a checkpoint.
def next (w : Work) : Work :=
  match w.pending with
  | [] => w
  | index :: pending =>
    let queued := w.queued.erase index
    let (state, changed) := splitStep index w.ranges
    let (pending, queued) := if changed then
      (state.entries[index]?.getD {}).predecessors.foldl (fun (ps, qs) p =>
        if qs.contains p then (ps, qs) else (p :: ps, qs.insert p)) (pending, queued)
      else (pending, queued)
    ⟨pending, queued, state⟩

def steps : Nat → Work → Work
  | 0, w => w
  | n+1, w => steps n (next w)

def run (fuel : Nat) (w : Work) := splitFixpoint fuel w.pending w.queued w.ranges

theorem run_steps (n fuel : Nat) (w : Work) (h : 0 < fuel) :
    run (fuel + n) w = run fuel (steps n w) := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    rw [steps, ← ih]
    rcases w with ⟨pending, queued, ranges⟩
    cases pending with
    | nil =>
      cases fuel with
      | zero => omega
      | succ fuel => simp [run, next, splitFixpoint, Nat.succ_add]
    | cons i pending => rfl

end NautyVerified.Build.AllocationRanges
