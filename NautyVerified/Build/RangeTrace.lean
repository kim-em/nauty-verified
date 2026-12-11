import NautyVerified.Build.RangeTraceStep
import NautyVerified.Build.AllocationXTL
import NautyVerified.Build.AllocationIndex
import NautyVerified.Build.LookupTable
import NautyVerified.Build.LiveTrace

namespace NautyVerified.Build.RangeTrace
open CompCert4Lean Allocator RangePlan

structure Context where
  n : Nat
  m : Nat
  block : Nat → RangeInfo
  dict : Nat → IndexMap

/-- Dictionary indices identify the old, successor, and new maps of a production step. -/
structure Row where
  node : Nat
  oldBefore : Nat
  oldAfter : Nat
  inputs : List Nat
  before : Nat
  after : Nat
  pairs : List Pair
  changed : Bool
  deriving Lean.ToExpr

structure State where
  pending : List Nat
  queued : IndexSet
  before : IndexMap
  after : IndexMap
  parents : IndexMap
  deriving Lean.ToExpr

def atId (n : Nat) (s : IndexMap) (i : Nat) := if i < n then s[i]?.getD 0 else 0

def info (c : Context) (i pre post : Nat) : RangeInfo :=
  { c.block i with before := c.dict pre, after := c.dict post }

def entry (c : Context) (b a : IndexMap) (i : Nat) :=
  info c i (atId c.n b i) (atId c.n a i)

def parent (p : IndexMap) (i : Nat) := p[i]?.getD i

def array {α : Type} (n : Nat) (f : Nat → α) := Array.ofFn (fun i : Fin n => f i)

def parents (n : Nat) (p : IndexMap) := array n (parent p)

def decode (c : Context) (vars : Array Variable) (w : State) : AllocationRanges.Work :=
  ⟨w.pending, w.queued, ⟨vars, parents c.m w.parents, array c.n (entry c w.before w.after)⟩⟩

private def parentAt (n : Nat) (p : IndexMap) (i : Nat) :=
  if i < n then some (parent p i) else none

private theorem roots (n : Nat) (p : IndexMap) :
    rangeRoot (parents n p) = AllocationXTL.root (parentAt n p) n := by
  apply AllocationXTL.root_eq
  · funext i
    by_cases h : i < n <;> simp [parents, array, parentAt, h]
  · simp [parents, array]

private theorem set_parent (n : Nat) (p : IndexMap) (i v : Nat) :
    (parents n p).set! i v = parents n (p.insert i v) := by
  apply Array.ext
  · simp [parents, array]
  · intro k h₁ h₂
    have hk : k < n := by simpa [parents,array] using h₂
    by_cases eq : i = k
    · subst k; simp [parents, array, parent]
    · simp [parents, array, parent, Std.TreeMap.getElem?_insert, eq, hk]

def unite (n : Nat) (x : Pair) (p : IndexMap) :=
  let l := AllocationXTL.root (parentAt n p) n x.1
  let r := AllocationXTL.root (parentAt n p) n x.2
  if l == r then p else p.insert (max l r) (min l r)

private theorem unite_eq (n : Nat) (x : Pair) (p : IndexMap) :
    unify x (parents n p) = parents n (unite n x p) := by
  simp only [unify, roots, unite]
  split
  · rfl
  · apply set_parent

private theorem pairs_eq (n : Nat) (xs : List Pair) (p : IndexMap) :
    applyPairs xs (parents n p) = parents n (xs.foldr (unite n) p) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => exact (congrArg (unify x) ih).trans (unite_eq ..)

private theorem same_map (a b : IndexMap)
    (h : AllocationIndex.pack a.inner.inner = AllocationIndex.pack b.inner.inner) : a = b := by
  have inv (t : Std.DTreeMap.Internal.Impl Nat (fun _ => Nat)) : (AllocationIndex.pack t).impl = t := by
    induction t <;> simp [AllocationIndex.pack, AllocationIndex.Tree.impl, *]
  have e := congrArg AllocationIndex.Tree.impl h
  simp only [inv] at e
  obtain ⟨⟨_, _⟩⟩ := a
  obtain ⟨⟨_, _⟩⟩ := b
  congr

private def same (a b : IndexMap) :=
  decide (AllocationIndex.pack a.inner.inner = AllocationIndex.pack b.inner.inner)

/-- Recompute both maps, the change bit, and every union from the local inputs. -/
def valid (c : Context) (r : Row) :=
  let b := info c r.node r.oldBefore r.oldAfter
  let d := describe b (r.inputs.map c.dict)
  same d.before (c.dict r.before) && same d.after (c.dict r.after) &&
    (d.pairs == r.pairs) && ((d.before.size != b.before.size) == r.changed)

def accept (c : Context) (w : State) (i : Nat) (r : Row) : Bool :=
  i == r.node && decide (i < c.n) && atId c.n w.before i == r.oldBefore &&
  atId c.n w.after i == r.oldAfter && (c.block i).successors.map (atId c.n w.before) == r.inputs

def enqueue (ps : List Nat) (q : IndexSet) (pred : List Nat) (bit : Bool) :=
  if bit then pred.foldl (fun (p,q) k => if q.contains k then (p,q) else (k::p,q.insert k)) (ps,q)
  else (ps,q)

def advance (c : Context) (r : Row) (rest : List Nat) (w : State) : State :=
  let (p,q) := enqueue rest (w.queued.erase r.node) (c.block r.node).predecessors r.changed
  ⟨p,q,w.before.insert r.node r.before, w.after.insert r.node r.after,
    r.pairs.foldr (unite c.m) w.parents⟩

def consume (c : Context) (w : State) (r : Row) : Option State := do
  let i :: ps := w.pending | none
  if accept c w i r then some (advance c r ps w) else none

private theorem succ_before (c : Context) (hz : c.dict 0 = {}) (b a : IndexMap) (i : Nat) :
    (((array c.n (entry c b a))[i]?).getD {}).before = c.dict (atId c.n b i) := by
  by_cases h : i < c.n <;> simp [array, entry, info, atId, h, hz]

private theorem set_entry (c : Context) (b a : IndexMap) (i pre post : Nat) :
    (array c.n (entry c b a)).set! i (info c i pre post) =
      array c.n (entry c (b.insert i pre) (a.insert i post)) := by
  apply Array.ext
  · simp [array]
  · intro k h₁ h₂
    have hk : k < c.n := by simpa [array] using h₂
    by_cases eq : i = k
    · subst k; simp [array, entry, atId]
    · simp [array, entry, atId, hk, Std.TreeMap.getElem?_insert, eq]

private theorem update_eq (c : Context) (hz : c.dict 0 = {}) (vars : Array Variable)
    (r : Row) (w : State) (i : Nat) (ha : accept c w i r = true) (hv : valid c r = true) :
    splitStep i (decode c vars w).ranges =
      (⟨vars, parents c.m (r.pairs.foldr (unite c.m) w.parents),
          array c.n (entry c (w.before.insert i r.before) (w.after.insert i r.after))⟩, r.changed) := by
  simp only [accept, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at ha
  obtain ⟨⟨⟨⟨rfl, hi⟩, oldB⟩, oldA⟩, ins⟩ := ha
  let b := info c r.node r.oldBefore r.oldAfter
  have hb : (decode c vars w).ranges.entries[r.node]? = some b := by
    simp [decode, array, entry, hi, oldB, oldA, b]
  rw [step_eq _ _ _ hb]
  have hinputs : (b.successors.map fun k => ((decode c vars w).ranges.entries[k]?.getD {}).before) =
      r.inputs.map c.dict := by
    rw [← ins, List.map_map]
    simp [decode, b, info, succ_before c hz, Function.comp_def]
  rw [hinputs]
  simp only [valid, Bool.and_eq_true, beq_iff_eq] at hv
  obtain ⟨⟨⟨pre, post⟩, pair⟩, bit⟩ := hv
  have hp := same_map _ _ (of_decide_eq_true pre)
  have hq := same_map _ _ (of_decide_eq_true post)
  rw [hp] at bit
  simp only [b, changed, pair, decode, hp, hq, pairs_eq, bit]
  exact congrArg (fun e => (RangeState.mk vars (parents c.m (r.pairs.foldr (unite c.m) w.parents)) e, r.changed)) (set_entry c _ _ _ _ _)

theorem next_eq (c : Context) (vars : Array Variable) (hz : c.dict 0 = {}) (w t : State) (r : Row)
    (hv : valid c r = true) (h : consume c w r = some t) :
    AllocationRanges.next (decode c vars w) = decode c vars t := by
  cases pend : w.pending with
  | nil => simp [consume, pend] at h
  | cons i ps =>
    cases ha : accept c w i r with
    | false => simp [consume, pend, ha] at h
    | true =>
      have ht : advance c r ps w = t := by simpa [consume, pend, ha] using h
      subst t
      have eq : i = r.node := by simp [accept, Bool.and_eq_true] at ha; exact ha.1.1.1.1
      have hi : i < c.n := by simp [accept, Bool.and_eq_true] at ha; exact ha.1.1.1.2
      rw [AllocationRanges.next]
      change (match w.pending with | [] => _ | _ :: _ => _) = _
      simp only [pend, update_eq c hz vars r w i ha hv]
      simp [advance, decode, enqueue, array, entry, info, hi, ← eq]

/-- Checked local transfers and queue operations reconstruct the production worklist. -/
theorem segment (c : Context) (vars : Array Variable) (hz : c.dict 0 = {}) (xs : List Row) (w t : State)
    (hv : xs.all (valid c) = true) (h : xs.foldlM (consume c) w = some t) :
    AllocationRanges.steps xs.length (decode c vars w) = decode c vars t := by
  induction xs generalizing w with
  | nil => cases Option.some.inj h; rfl
  | cons r rs ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hv
    simp only [List.foldlM_cons] at h
    cases he : consume c w r with
    | none => simp [he] at h
    | some v =>
      simp only [he] at h
      rw [List.length_cons, AllocationRanges.steps, next_eq _ _ hz _ _ _ hv.1 he]
      exact ih v hv.2 h

theorem resume (c : Context) (vars : Array Variable) (hz : c.dict 0 = {}) (xs : List Row) (w t : State)
    (fuel : Nat) (hf : 0 < fuel) (hv : xs.all (valid c) = true) (hr : xs.foldlM (consume c) w = some t) :
    AllocationRanges.run (fuel + xs.length) (decode c vars w) = AllocationRanges.run fuel (decode c vars t) := by
  rw [AllocationRanges.run_steps _ _ _ hf, segment _ _ hz _ _ _ hv hr]

def restored (c : Context) (vars : Array Variable) (w : State) : AllocationRanges.Work :=
  ⟨w.pending, w.queued, ⟨vars, (LookupTable.values (parent w.parents) c.m 0).toArray,
    (LookupTable.values (entry c w.before w.after) c.n 0).toArray⟩⟩

private theorem array_eq {α : Type} (n : Nat) (f : Nat → α) :
    array n f = (LookupTable.values f n 0).toArray := by
  apply Array.ext_getElem?
  intro i
  by_cases h : i < n <;> simp [array, LookupTable.values_get, h]

theorem decode_eq (c : Context) (vars : Array Variable) (w : State) :
    decode c vars w = restored c vars w := by simp [decode, restored, parents, array_eq]

theorem end_run (c : Context) (vars : Array Variable) (w : State) (s : RangeState) (fuel : Nat)
    (hp : w.pending = []) (hr : (restored c vars w).ranges = s) :
    AllocationRanges.run (fuel+1) (decode c vars w) = .ok s := by
  rw [decode_eq]
  change splitFixpoint (fuel+1) w.pending _ _ = _
  rw [hp, splitFixpoint, hr]

end NautyVerified.Build.RangeTrace
